import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s28452 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277089) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 136351119769646) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819341473) (lf 16846094424) (lf 12819341473) (lf 12819341473)) (lf 57731139018789)) (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292621) (lf 138553901154406) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638077641) (lf 84672327663636) (lf 15638077641) (lf 15638077641)) (lf 1958115)) (node (node (lf 10403094675) (lf 15301910628) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 9150566947541339553850) (lf 1466531) (lf 1466531)) (node (lf 123709085573325) (lf 104464342564896) (lf 123709085573325) (lf 123709085573325)) (lf 2007251)) (node (node (lf 120409073868939) (lf 1026933973664432206) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416622761) (lf 855765299705135124) (lf 12416622761) (lf 12416622761)) (lf 136903762043033) (lf 1121530463204868280))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 15503515811) (lf 117660227125306) (lf 15503515811) (lf 15503515811)) (node (lf 13624713411) (lf 103363488743436) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118798918)) (node (node (lf 95117487743115) (lf 3285391) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 9298122870339612098590) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5167996997) (lf 127553281785876) (lf 5167996997) (lf 5167996997)) (lf 7315497005)) (node (node (lf 98966248267908) (lf 1144001175697211422) (lf 98966248267908) (lf 98966248267908)) (node (lf 101716973740181) (lf 9150548944137946316878) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107619411) (lf 118758262374436) (lf 6107619411) (lf 6107619411)) (lf 991349)) (node (node (lf 34636696870927) (lf 1035953267681312868) (lf 34636696870927) (lf 34636696870927)) (node (lf 94905178124557991190806554) (lf 1130507970409906202) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8389402715) (lf 139105000063164))) (node (node (node (lf 1171591) (lf 3547567) (lf 1171591) (lf 1171591)) (node (lf 15637749927) (lf 139651667968076) (lf 15637749927) (lf 15637749927)) (node (lf 98530627489893313900199942) (lf 6493947546356924235790) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 66527500738601)) (node (node (lf 7600770206283894702214) (lf 3416479) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403519221903) (lf 9298185928430976794668) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027697804) (lf 101165136543766) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 8523735087)) (node (node (lf 1677910037) (lf 981880385338818606) (lf 1677910037) (lf 1677910037)) (node (lf 12819308723) (lf 9298194960918998990938) (lf 12819308723) (lf 12819308723)) (node (lf 48934106488855) (lf 127555160834096) (lf 48934106488855) (lf 48934106488855)) (lf 8523817079)) (node (node (lf 10671579287) (lf 112160789856286) (lf 10671579287) (lf 10671579287)) (node (lf 16980091067) (lf 1022421580158320678) (lf 16980091067) (lf 16980091067)) (lf 14698602703) (lf 3227913))) (node (node (node (lf 1646727) (lf 3375445) (lf 1646727) (lf 1646727)) (node (lf 12550791339) (lf 123159932829786) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 7969840194643703595022) (lf 5973286983) (lf 5973286983)) (lf 893027)) (node (node (lf 10805715087) (lf 11678048302) (lf 10805715087) (lf 10805715087)) (node (lf 1450159) (lf 9298167915131978907694) (lf 1450159) (lf 1450159)) (node (lf 131405666967695) (lf 90170288537626) (lf 131405666967695) (lf 131405666967695)) (lf 15638077617)) (node (node (lf 14563877013) (lf 1026922978548154426) (lf 14563877013) (lf 14563877013)) (node (lf 1107986675349635222) (lf 1022420478901846028) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16577650839) (lf 118760409858116) (lf 16577650839) (lf 16577650839)) (lf 66527500640313)) (node (node (lf 15100813471) (lf 119858310889516) (lf 15100813471) (lf 15100813471)) (node (lf 12819325087) (lf 16845865020) (lf 12819325087) (lf 12819325087)) (lf 6510288929) (lf 3293461)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 112162266251316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685090993) (lf 78074720927756) (lf 12685090993) (lf 12685090993)) (lf 130307766132901)) (node (node (lf 10403045515) (lf 3457381) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511141) (lf 139654889193596) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107537483) (lf 90169885884436) (lf 6107537483) (lf 6107537483)) (lf 1859787)) (node (node (lf 12013723795) (lf 15435874311) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 9372080998813587701818) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 114359947362336) (lf 14027448465) (lf 14027448465)) (lf 2023635)) (node (node (lf 981886983952621706) (lf 1008923970718318599) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 16711622825) (lf 15234924564) (lf 16711622825) (lf 16711622825)) (lf 1008925627905540248) (lf 1007707))) (node (node (node (lf 106501) (lf 3211577) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 126456320278586) (lf 2751782949) (lf 2751782949)) (node (lf 8338874188302428700867) (lf 114358605185036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 135805324288167)) (node (node (lf 918813498284261508) (lf 3424627) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189316623) (lf 9298194927933650157598) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448781) (lf 7010456384819777716246) (lf 5436448781) (lf 5436448781)) (lf 1941677)) (node (node (lf 10256524826167014998022) (lf 918828890909671468) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 134702859493557) (lf 9298140911126400680014) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 103365233573926) (lf 14430134419) (lf 14430134419)) (lf 8389566517)) (node (node (lf 10551816850933027127310) (lf 1135032459483644004) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 9224227824150620029098) (lf 1022435873407041568) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 794701) (lf 1720444884832141374))) (node (node (node (lf 139271) (lf 3260743) (lf 139271) (lf 139271)) (node (lf 12416589993) (lf 125358150811726) (lf 12416589993) (lf 12416589993)) (node (lf 127008023060679) (lf 6493974567954688507918) (lf 127008023060679) (lf 127008023060679)) (lf 136904835916005)) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 7896134300734210031662) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 7969876227838769135638) (lf 44535523106831) (lf 44535523106831)) (lf 1958095)) (node (node (lf 2214797333) (lf 1116988373152940039) (lf 2214797333) (lf 2214797333)) (node (lf 16577454265) (lf 9298185957018279116896) (lf 16577454265) (lf 16577454265)) (node (lf 12618104419007622332438) (lf 118759604551736) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8523800663)) (node (node (lf 105014031999119) (lf 123155906297886) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091061) (lf 16845684774) (lf 16980091061) (lf 16980091061)) (lf 14698537119) (lf 3195149))) (node (node (node (lf 1646725) (lf 3424599) (lf 1646725) (lf 1646725)) (node (lf 6862972516324592599178) (lf 138553095848026) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028805) (lf 7969876223440722624526) (lf 7047028805) (lf 7047028805)) (lf 909411)) (node (node (lf 11879456909) (lf 12483354682) (lf 11879456909) (lf 11879456909)) (node (lf 1450157) (lf 9371783757939645825076) (lf 1450157) (lf 1450157)) (node (lf 131405532684431) (lf 103364428267546) (lf 131405532684431) (lf 131405532684431)) (lf 130857723101360)) (node (node (lf 7969822190145161576596) (lf 927853682484691020) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279119897) (lf 1022435872064864268) (lf 66524279119897) (lf 66524279119897)) (lf 6510288983) (lf 113643491687329514818043960)) (node (node (lf 1335331) (lf 136350985551916) (lf 1335331) (lf 1335331)) (node (lf 2089151) (lf 1022435875822960708) (lf 2089151) (lf 2089151)) (lf 15101272273) (lf 3277079)))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855876) (lf 123157382692916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 855787295642878112) (lf 84671790792716) (lf 855787295642878112) (lf 855787295642878112)) (lf 130307497435301)) (node (node (lf 13624369291) (lf 3408231) (lf 13624369291) (lf 13624369291)) (node (lf 130304007577741) (lf 7895990176750040891422) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698520779) (lf 7969822183543728963604) (lf 14698520779) (lf 14698520779)) (lf 1663147)) (node (node (lf 7748434236364146507923) (lf 16643981319) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 9298140910026889052236) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556881) (lf 91270471270436) (lf 123709085556881) (lf 123709085556881)) (lf 2056371)) (node (node (lf 18144022454295) (lf 1008926172358901850) (lf 18144022454295) (lf 18144022454295)) (node (lf 33539064487963) (lf 1022408384944848918) (lf 33539064487963) (lf 33539064487963)) (lf 1117015867454455960) (lf 2056411))) (node (node (node (lf 1155205) (lf 3359035) (lf 1155205) (lf 1155205)) (node (lf 3825541157) (lf 113263388508236) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 81373390077966) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9076870068535266394310)) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 9371756731943835041836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 6789122477532624715798) (lf 112713566560397) (lf 112713566560397)) (lf 16980484301)) (node (node (lf 10671562903) (lf 1116987274514333740) (lf 10671562903) (lf 10671562903)) (node (lf 103915996881045) (lf 9372081009808703979598) (lf 103915996881045) (lf 103915996881045)) (node (lf 5570600981) (lf 127554489745446) (lf 5570600981) (lf 5570600981)) (lf 16980582645)) (node (node (lf 88521357615247) (lf 1144040758115811430) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227823600260169882) (lf 1022418281489170468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 15101288663) (lf 1148555360443678910))) (node (node (node (lf 204817) (lf 3440975) (lf 204817) (lf 204817)) (node (lf 3154485291) (lf 139651802185806) (lf 3154485291) (lf 3154485291)) (node (lf 7896134315035445444742) (lf 7969714093854136991758) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16712016101)) (node (node (lf 5435957263) (lf 3473791) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 9298086850338686091310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322920480632667160590) (lf 114359276273686) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 16040911023)) (node (node (lf 5972959257) (lf 1026919680013271092) (lf 5972959257) (lf 5972959257)) (node (lf 12013854871) (lf 9372081019704308629600) (lf 12013854871) (lf 12013854871)) (node (lf 16577667287) (lf 108864268189756) (lf 16577667287) (lf 16577667287)) (lf 16712130775)) (node (node (lf 7010483411371519295630) (lf 138549069316126) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 1022435875017654328) (lf 1564735) (lf 1564735)) (lf 1144037465285902542) (lf 3162383))) (node (node (node (lf 1384601) (lf 3227993) (lf 1384601) (lf 1384601)) (node (lf 26941055082509) (lf 136354475212896) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 7969930266636251168782) (lf 13490512069) (lf 13490512069)) (lf 1007659)) (node (node (lf 14027202705) (lf 13825531982) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 9298185932829023305780) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 118757591285786) (lf 44535523156041) (lf 44535523156041)) (lf 958515)) (node (node (lf 10404224882845061103626) (lf 1026932874287022156) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1405189058262794264) (lf 1044959917650018318) (lf 1405189058262794264) (lf 1405189058262794264)) (lf 8120967257) (lf 136905641238713)) (node (node (lf 11476967587) (lf 102266258800686) (lf 11476967587) (lf 11476967587)) (node (lf 12819325103) (lf 1044959921408114758) (lf 12819325103) (lf 12819325103)) (lf 123709555343520) (lf 3195163)))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 1204363) (lf 1204363)) (node (lf 11745435815) (lf 138550545711156) (lf 11745435815) (lf 11745435815)) (node (lf 104465954111648) (lf 90169349013516) (lf 104465954111648) (lf 104465954111648)) (lf 8707908163813707907236)) (node (node (lf 9887652990688889487364) (lf 3309929) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6936768500368374268044) (lf 9298077834343338311710) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893197963) (lf 104463537258516) (lf 13893197963) (lf 13893197963)) (lf 7315693645)) (node (node (lf 810731505810817156) (lf 16912539772) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661720085) (lf 9371972922318135263308) (lf 33538661720085) (lf 33538661720085)) (node (lf 8265082710607389065360) (lf 7305757420083579682852) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 9224480056518695862450)) (node (node (lf 34636831121431) (lf 1135026961925505114) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550665770) (lf 1044959918186889238) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14698504347) (lf 139104664527037))) (node (node (node (lf 122887) (lf 3506491) (lf 122887) (lf 122887)) (node (lf 7046897705) (lf 125358016593996) (lf 7046897705) (lf 7046897705)) (node (lf 1026930679425286276) (lf 6789077437138304417806) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1908841)) (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015240155303) (lf 8412679162496524402732) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 90170020102166) (lf 130305886822541) (lf 130305886822541)) (lf 8523735143)) (node (node (lf 14429642899) (lf 837765197128482862) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 8412724223781565628506) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 565269) (lf 107763951239216) (lf 565269) (lf 565269)) (lf 16980549813)) (node (node (lf 10805829775) (lf 94568603549726) (lf 10805829775) (lf 10805829775)) (node (lf 68723570860077) (lf 1044959919126413348) (lf 68723570860077) (lf 68723570860077)) (lf 15101255887) (lf 3514795))) (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 11611234467) (lf 126458199326806) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489704943750) (lf 7969786151448175050766) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16712016073)) (node (node (lf 3288604689) (lf 10604306462) (lf 3288604689) (lf 3288604689)) (node (lf 1369121227842846736) (lf 8412697177994545545262) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 131405666967751) (lf 6789122479731647971354) (lf 131405666967751) (lf 131405666967751)) (lf 16040927409)) (node (node (lf 12416393367) (lf 1116991671687872519) (lf 12416393367) (lf 12416393367)) (node (lf 16577257623) (lf 1022399588180606988) (lf 16577257623) (lf 16577257623)) (node (lf 14430134423) (lf 7969885257028256448574) (lf 14430134423) (lf 14430134423)) (lf 16577781975)) (node (node (lf 10625756950164884619280) (lf 102266124582956) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216607263) (lf 1022431477239513148) (lf 69823216607263) (lf 69823216607263)) (lf 1144037465017401502) (lf 3326223))) (node (node (node (lf 1138699) (lf 3440987) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651620) (lf 136354743648356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399365) (lf 5903633724897170210836) (lf 14027399365) (lf 14027399365)) (lf 1941731)) (node (node (lf 1812111379) (lf 15033171973) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 9150512904345811009594) (lf 12550840499) (lf 12550840499)) (node (lf 101553310987325458780586000) (lf 7969822190140798730272) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 111830139851395718072385586)) (node (node (lf 102815008776331) (lf 1117004866834595916) (lf 102815008776331) (lf 102815008776331)) (node (lf 16711622837) (lf 1022405086275698708) (lf 16711622837) (lf 16711622837)) (lf 123709622509769) (lf 1121531563521933496)) (node (node (lf 1351717) (lf 119858445107246) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 15235416144) (lf 12819226783) (lf 12819226783)) (lf 1892579) (lf 3490079))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 155653) (lf 155653)) (node (lf 99517413531813) (lf 138550143057966) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819308721) (lf 15571116136) (lf 12819308721) (lf 12819308721)) (lf 107598678076773038304280644)) (node (node (lf 10403029131) (lf 3375461) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059301) (lf 139653412798566) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638143177) (lf 6789122476433113088020) (lf 15638143177) (lf 15638143177)) (lf 2056431)) (node (node (lf 12013707411) (lf 15301927012) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 9298140900131284402234) (lf 1466515) (lf 1466515)) (node (lf 14027448525) (lf 107762877497376) (lf 14027448525) (lf 14027448525)) (lf 2007219)) (node (node (lf 837756402512576650) (lf 1026933973798649934) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12416622745) (lf 1022431474555158548) (lf 12416622745) (lf 12416622745)) (lf 136904298930377) (lf 2056315))) (node (node (node (lf 1597603) (lf 3473717) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 119859250413626) (lf 15503581351) (lf 15503581351)) (node (lf 14161584323) (lf 104463000387596) (lf 14161584323) (lf 14161584323)) (lf 108203214782563847118798886)) (node (node (lf 112711552835723) (lf 3482023) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707709976289488437388) (lf 9298140884738121613342) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 42336231399437) (lf 5903651740395191353366) (lf 42336231399437) (lf 42336231399437)) (lf 1941733)) (node (node (lf 1237015) (lf 783720902088310828) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 9298122896727891165262) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107586579) (lf 127554355527716) (lf 6107586579) (lf 6107586579)) (lf 8121131061)) (node (node (lf 34636696838159) (lf 1117018060839911524) (lf 34636696838159) (lf 34636696838159)) (node (lf 105016045559963) (lf 1022431474957811738) (lf 105016045559963) (lf 105016045559963)) (lf 745549) (lf 2089087))) (node (node (node (lf 1237127) (lf 3195205) (lf 1237127) (lf 1237127)) (node (lf 11879653541) (lf 117661569302606) (lf 11879653541) (lf 11879653541)) (node (lf 98531217785703672605851654) (lf 6789095451536813932558) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13282196222757367775272)) (node (node (lf 7600842263877932630150) (lf 3441021) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105904807) (lf 9372080991117006307372) (lf 105015105904807) (lf 105015105904807)) (node (lf 1062962225558880396) (lf 103364159832086) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7449731119)) (node (node (lf 2214797335) (lf 1008901983103090734) (lf 2214797335) (lf 2214797335)) (node (lf 12416606359) (lf 9371981937213971415130) (lf 12416606359) (lf 12416606359)) (node (lf 12618104419557713788998) (lf 7969840217733447778360) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8121147495)) (node (node (lf 105014032031887) (lf 113260301500446) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 1022431475763118118) (lf 139100906021045) (lf 139100906021045)) (lf 17114554583) (lf 3260681))) (node (node (node (lf 1187973) (lf 3424597) (lf 1187973) (lf 1187973)) (node (lf 11745452171) (lf 125358956118106) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 103363622961166) (lf 7047028807) (lf 7047028807)) (lf 1007725)) (node (node (lf 11879456911) (lf 12080685108) (lf 11879456911) (lf 11879456911)) (node (lf 11879686313) (lf 8486529190285791756334) (lf 11879686313) (lf 11879686313)) (node (lf 13893198023) (lf 91269800181786) (lf 13893198023) (lf 13893198023)) (lf 130857723298000)) (node (node (lf 12416458905) (lf 1026922978682372154) (lf 12416458905) (lf 12416458905)) (node (lf 1107989974287171734) (lf 1022421578413490188) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 135804116066455) (lf 8560262142076933308496) (lf 135804116066455) (lf 135804116066455)) (lf 13872496543863466164312)) (node (node (lf 15100813465) (lf 123156845821996) (lf 15100813465) (lf 15100813465)) (node (lf 17114325179) (lf 1022431477373730878) (lf 17114325179) (lf 17114325179)) (lf 6510223393) (lf 3162391)))) (node (node (node (node (lf 1138821) (lf 3227943) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 113261777895476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685090977) (lf 6936642381429482881036) (lf 12685090977) (lf 12685090977)) (lf 134705812644037)) (node (node (lf 11476787339) (lf 3506533) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 8412490003615593103390) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107553867) (lf 91269397528596) (lf 6107553867) (lf 6107553867)) (lf 1859755)) (node (node (lf 14161207443) (lf 15436144742) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286643) (lf 9298086866831360507980) (lf 33538930286643) (lf 33538930286643)) (node (lf 123709085556937) (lf 8560262115688654241824) (lf 123709085556937) (lf 123709085556937)) (lf 2023603)) (node (node (lf 981886983751221386) (lf 1026938371710943318) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16711622809) (lf 16845537300) (lf 16711622809) (lf 16711622809)) (lf 1117015867454570648) (lf 1007675))) (node (node (node (lf 172037) (lf 3227961) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 136351925076026) (lf 3288670247) (lf 3288670247)) (node (lf 1613893) (lf 118756651761676) (lf 1613893) (lf 1613893)) (lf 128108608413863)) (node (node (lf 7527046280383705464964) (lf 3473779) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 8412499018511429255212) (lf 34637904994319) (lf 34637904994319)) (node (lf 5167947789) (lf 7969687076654419230742) (lf 5167947789) (lf 5167947789)) (lf 16980484325)) (node (node (lf 84023517438318590189256710) (lf 981879285692973100) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 8486511193479468286030) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 104464745218086) (lf 14698569923) (lf 14698569923)) (lf 958565)) (node (node (lf 10551816850933027094542) (lf 1144039658604183652) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 9224227824150620029082) (lf 1044959918857977888) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1024097) (lf 1720444884832075838))) (node (node (node (lf 204807) (lf 3342663) (lf 204807) (lf 204807)) (node (lf 15637815465) (lf 126457662455886) (lf 15637815465) (lf 15637815465)) (node (lf 127007486173379) (lf 6789122473134578204686) (lf 127007486173379) (lf 127007486173379)) (lf 16712016103)) (node (node (lf 1140973581) (lf 3383707) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 8265069182209072152622) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920481182758551622) (lf 107762206408726) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1958063)) (node (node (lf 3825410069) (lf 1144009971790233646) (lf 3825410069) (lf 3825410069)) (node (lf 12416508055) (lf 9150621011627589025888) (lf 12416508055) (lf 12416508055)) (node (lf 14564384979) (lf 127555697705016) (lf 14564384979) (lf 14564384979)) (lf 7986798679)) (node (node (lf 10671546511) (lf 125354929586206) (lf 10671546511) (lf 10671546511)) (node (lf 16980091053) (lf 15235153968) (lf 16980091053) (lf 16980091053)) (lf 17114554527) (lf 3244301))) (node (node (node (lf 1253521) (lf 3473751) (lf 1253521) (lf 1253521)) (node (lf 1417261) (lf 139652607492186) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 107761669537806) (lf 5973352521) (lf 5973352521)) (lf 909387)) (node (node (lf 14026940557) (lf 13691297868) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 8265060178308352278580) (lf 11879686289) (lf 11879686289)) (node (lf 16040714383) (lf 7969849208440028119066) (lf 16040714383) (lf 16040714383)) (lf 130857454665904)) (node (node (lf 1269787) (lf 963882479503720524) (lf 1269787) (lf 1269787)) (node (lf 1405154423310975000) (lf 1044959917515800588) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 8120901719) (lf 136905775456473)) (node (node (lf 2617548835) (lf 138550008840236) (lf 2617548835) (lf 2617548835)) (node (lf 12819226783) (lf 15235317828) (lf 12819226783) (lf 12819226783)) (lf 15101272225) (lf 3293463)))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 125356405981236) (lf 1368103) (lf 1368103)) (node (lf 104466222612656) (lf 6493974566855176880140) (lf 104466222612656) (lf 104466222612656)) (lf 134705543946405)) (node (node (lf 7453250302387237781643) (lf 3424615) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 8486285987109820284958) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980235) (lf 101165002326036) (lf 13758980235) (lf 13758980235)) (lf 9224444023323630321834)) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 8412724216084984234060) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027432081) (lf 7231916400593078714404) (lf 14027432081) (lf 14027432081)) (lf 1859795)) (node (node (lf 18144022454287) (lf 1026940570734198874) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638576115755) (lf 1022425977131155478) (lf 34638576115755) (lf 34638576115755)) (lf 1794139) (lf 2056379))) (node (node (node (lf 1220741) (lf 3391803) (lf 1220741) (lf 1220741)) (node (lf 7046766629) (lf 117661435084876) (lf 7046766629) (lf 7046766629)) (node (lf 125907840344261) (lf 5682272792713718054926) (lf 125907840344261) (lf 125907840344261)) (lf 9076870068535266394278)) (node (node (lf 43433863667727) (lf 3424633) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 8412553061706957799468) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323589) (lf 7010483406417541988374) (lf 130306155323589) (lf 130306155323589)) (lf 16980484269)) (node (node (lf 14429659287) (lf 1135001673023848492) (lf 14429659287) (lf 14429659287)) (node (lf 134702322458773) (lf 9298140915524447191126) (lf 134702322458773) (lf 134702322458773)) (node (lf 729157) (lf 101166881374256) (lf 729157) (lf 729157)) (lf 16712114405)) (node (node (lf 105014166282395) (lf 1135043454465704056) (lf 105014166282395) (lf 105014166282395)) (node (lf 1548349) (lf 1022420480512458788) (lf 1548349) (lf 1548349)) (lf 15101288655) (lf 3195139))) (node (node (node (lf 335889) (lf 3457359) (lf 335889) (lf 335889)) (node (lf 3959791659) (lf 119861129461846) (lf 3959791659) (lf 3959791659)) (node (lf 8486430125394151096454) (lf 87970459942926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15638241481)) (node (node (lf 2214731789) (lf 3506559) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 8043744282121173909550) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448523) (lf 118757322850326) (lf 14027448523) (lf 14027448523)) (lf 17114718383)) (node (node (lf 5973155865) (lf 1026919677798285319) (lf 5973155865) (lf 5973155865)) (node (lf 12819161239) (lf 9372081023002843512934) (lf 12819161239) (lf 12819161239)) (node (lf 14564384919) (lf 114361826410556) (lf 14564384919) (lf 14564384919)) (lf 2040055)) (node (node (lf 1318945) (lf 139648580960286) (lf 1318945) (lf 1318945)) (node (lf 34638576082975) (lf 1044959920468590648) (lf 34638576082975) (lf 34638576082975)) (lf 1008926177661403294) (lf 3211535))) (node (node (node (lf 1646745) (lf 3342681) (lf 1646745) (lf 1646745)) (node (lf 33538393350157) (lf 138553498501216) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027399367) (lf 114358739402766) (lf 14027399367) (lf 14027399367)) (lf 614443)) (node (node (lf 7674638256168252850316) (lf 14362402902) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 9298276004821570879540) (lf 3959857203) (lf 3959857203)) (node (lf 53331750412365) (lf 127553684439066) (lf 53331750412365) (lf 53331750412365)) (lf 974947)) (node (node (lf 10404368998033136959498) (lf 1035940073407561804) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11511308765289616048152) (lf 9530269710) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 8120901705) (lf 136905641107641)) (node (node (lf 12013838499) (lf 112161863598126) (lf 12013838499) (lf 12013838499)) (node (lf 12819325087) (lf 16845946950) (lf 12819325087) (lf 12819325087)) (lf 827491) (lf 3244315)))) (node (node (node (node (lf 1335435) (lf 3309873) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 139650057355316) (lf 127005338443943) (lf 127005338443943)) (node (lf 103366442483872) (lf 91268860657676) (lf 103366442483872) (lf 103366442483872)) (lf 9003074083391570215076)) (node (node (lf 9887797105876965343236) (lf 3359083) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488486564) (lf 8486430102297896402974) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504387) (lf 107762072190996) (lf 14698504387) (lf 14698504387)) (lf 7315693613)) (node (node (lf 83572884127876) (lf 17046683653) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593337380) (lf 9298194953222417596492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 103365099356196) (lf 1728595) (lf 1728595)) (lf 2007157)) (node (node (lf 34636831121423) (lf 1117015860944044039) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 16845553686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1126020317460381850) (lf 139105000128748))) (node (node (node (lf 188423) (lf 3522875) (lf 188423) (lf 188423)) (node (lf 11342766245) (lf 126457528238156) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878649892996) (lf 7010438366023221690382) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 66527500755045)) (node (node (lf 113810124955787) (lf 3219847) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318524477583) (lf 9298140892434703007788) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062963875027697860) (lf 91269531746326) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7449927759)) (node (node (lf 14429708439) (lf 918829990421299246) (lf 14429708439) (lf 14429708439)) (node (lf 9002839869819446395028) (lf 9298167939321234718810) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 958485) (lf 108863462883376) (lf 958485) (lf 958485)) (lf 16443547829)) (node (node (lf 12819112095) (lf 95668115193886) (lf 12819112095) (lf 12819112095)) (node (lf 68723570810925) (lf 15235055652) (lf 68723570810925) (lf 68723570810925)) (lf 17114603735) (lf 3383707))) (node (node (node (lf 1187975) (lf 3244369) (lf 1187975) (lf 1187975)) (node (lf 12550774955) (lf 136353804124246) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 96766553096206) (lf 1646665) (lf 1646665)) (lf 16712016041)) (node (node (lf 5436088337) (lf 11543814188) (lf 5436088337) (lf 5436088337)) (node (lf 1369121227708629008) (lf 9150566940944269787182) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912858267791) (lf 7010483408616565243930) (lf 114912858267791) (lf 114912858267791)) (lf 16040730801)) (node (node (lf 14563877015) (lf 1135006071070359604) (lf 14563877015) (lf 14563877015)) (node (lf 855785096216887446) (lf 1022401787203895308) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 118211661586583) (lf 108864402407486) (lf 118211661586583) (lf 118211661586583)) (lf 2023655)) (node (node (lf 1297089471455625232) (lf 112161729380396) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1432179320012783646) (lf 1044959920737026108) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 1144034166482518174) (lf 3178773))) (node (node (node (lf 1006739467) (lf 3539291) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 138553766936676) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564270277) (lf 6789077440436839301140) (lf 14564270277) (lf 14564270277)) (lf 2056429)) (node (node (lf 1812127763) (lf 15033475168) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 9298086856935755857978) (lf 12148170915) (lf 12148170915)) (node (lf 12396644407632502259728) (lf 101165807632416) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023669)) (node (node (lf 120407194820747) (lf 1135019265209892940) (lf 120407194820747) (lf 120407194820747)) (node (lf 1515689) (lf 1022407285298987028) (lf 1515689) (lf 1515689)) (lf 136904298930391) (lf 1121531563521802424)) (node (node (lf 55528894341157) (lf 123156980039726) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 16846028880) (lf 17114325151) (lf 17114325151)) (lf 1859779) (lf 3178785))))) (node (node (node (node (node (lf 548875) (lf 3260709) (lf 548875) (lf 548875)) (node (lf 125905692598437) (lf 139649654702126) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819308705) (lf 5903597691702104670220) (lf 12819308705) (lf 12819308705)) (lf 107598678076773038304280612)) (node (node (lf 11476770955) (lf 3391845) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 138555109113976) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 7969714097152671875092) (lf 1663051) (lf 1663051)) (lf 1958091)) (node (node (lf 14161191059) (lf 15435874309) (lf 14161191059) (lf 14161191059)) (node (lf 12550824099) (lf 9150593969139103825978) (lf 12550824099) (lf 12550824099)) (node (lf 14027448521) (lf 108862389141536) (lf 14027448521) (lf 14027448521)) (lf 2056439)) (node (node (lf 981871590588432522) (lf 1035941172919189582) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622837) (lf 1022435872601735188) (lf 16711622837) (lf 16711622837)) (lf 136904298930329) (lf 1024123))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 123157785346106) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624729795) (lf 7305793435686459179020) (lf 13624729795) (lf 13624729795)) (lf 108203214782563297027211302)) (node (node (lf 112711552868493) (lf 3359091) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 9150593953745941037086) (lf 1433647) (lf 1433647)) (node (lf 5436448837) (lf 6493947550754970746902) (lf 5436448837) (lf 5436448837)) (lf 2072813)) (node (node (lf 47830836387863) (lf 810742499852582956) (lf 47830836387863) (lf 47830836387863)) (node (lf 99517816152213) (lf 8486484171881704013902) (lf 99517816152213) (lf 99517816152213)) (node (lf 14698602707) (lf 96768163708966) (lf 14698602707) (lf 14698602707)) (lf 8389566565)) (node (node (lf 10551681742394114621454) (lf 1117018059967332359) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 103916399583387) (lf 16845586458) (lf 103916399583387) (lf 103916399583387)) (lf 1024091) (lf 1720444884832141422))) (node (node (node (lf 1368199) (lf 3227973) (lf 1368199) (lf 1368199)) (node (lf 12416524453) (lf 119860592590926) (lf 12416524453) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 7010456380421731205134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13282196222757233557544)) (node (node (lf 7600842271574581174406) (lf 3473789) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 96218744414351) (lf 7600896323561772761134) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062963875027648652) (lf 7969849206241004863510) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1958119)) (node (node (lf 3825410071) (lf 1026916381478387758) (lf 3825410071) (lf 3825410071)) (node (lf 12819308711) (lf 9372063002007264231514) (lf 12819308711) (lf 12819308711)) (node (lf 12618104419557713788950) (lf 103366441533496) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8121147479)) (node (node (lf 10671579279) (lf 117658348077086) (lf 10671579279) (lf 10671579279)) (node (lf 139100906021037) (lf 1022435873809694758) (lf 139100906021037) (lf 139100906021037)) (lf 14698602655) (lf 3293449))) (node (node (node (lf 1253509) (lf 3490133) (lf 1253509) (lf 1253509)) (node (lf 12550758563) (lf 126458467762266) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 7969849201842958352398) (lf 5436416069) (lf 5436416069)) (lf 893003)) (node (node (lf 14026940559) (lf 12080701492) (lf 14026940559) (lf 14026940559)) (node (lf 11879686313) (lf 9371972905825460846638) (lf 11879686313) (lf 11879686313)) (node (lf 13893197967) (lf 96767358402586) (lf 13893197967) (lf 13893197967)) (lf 130857723297968)) (node (node (lf 14563942553) (lf 1135009369605242938) (lf 14563942553) (lf 14563942553)) (node (lf 1107989973884518550) (lf 1022425976460066828) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 9076770979996205891734) (lf 118761215164496) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 13872496543863466164280)) (node (node (lf 15100813457) (lf 125355869110316) (lf 15100813457) (lf 15100813457)) (node (lf 1564847) (lf 972881979761164350) (lf 1564847) (lf 1564847)) (lf 53332287299617) (lf 3211543)))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 117659824472116) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685025441) (lf 81373255860236) (lf 12685025441) (lf 12685025441)) (lf 134705812644005)) (node (node (lf 13624270987) (lf 3539301) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 9297933719155262193694) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 6936768486617095995412) (lf 13893214411) (lf 13893214411)) (lf 2056395)) (node (node (lf 12013756563) (lf 16643981317) (lf 12013756563) (lf 12013756563)) (node (lf 31339638579221) (lf 8265123241897275113548) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432137) (lf 118757993938976) (lf 14027432137) (lf 14027432137)) (lf 2056419)) (node (node (lf 8043618172539877081226) (lf 1026938371845161046) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1531963) (lf 1022401787874983958) (lf 1531963) (lf 1531963)) (lf 1117012018962432152) (lf 2072827))) (node (node (node (lf 303109) (lf 3277113) (lf 303109) (lf 303109)) (node (lf 3825541159) (lf 138550948364346) (lf 3825541159) (lf 3825541159)) (node (lf 6778560579) (lf 127552744914956) (lf 6778560579) (lf 6778560579)) (lf 131407143297191)) (node (node (lf 918828891447050372) (lf 3539315) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34637770711055) (lf 9297942734051098345516) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 84672461881366) (lf 114912724082885) (lf 114912724082885)) (lf 15906676941)) (node (node (lf 10256777027746147745798) (lf 1026915281966759980) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702591025317) (lf 9150593980134220103758) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569875) (lf 107763280150566) (lf 14698569875) (lf 14698569875)) (lf 7852564533)) (node (node (lf 10551816850382935736334) (lf 1117019160351539302) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150619963546) (lf 15235022880) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8389402701) (lf 14093884496544902529086))) (node (node (node (lf 335879) (lf 3359055) (lf 335879) (lf 335879)) (node (lf 15637881001) (lf 136353267253326) (lf 15637881001) (lf 15637881001)) (node (lf 127008023044291) (lf 7010483402019495477262) (lf 127008023044291) (lf 127008023044291)) (lf 15638257865)) (node (node (lf 2214731791) (lf 3408255) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 8412643134799017001006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12322920481182758551566) (lf 7969885235038023893014) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 17114718439)) (node (node (lf 5972893717) (lf 837768495663366196) (lf 5972893717) (lf 5972893717)) (node (lf 16577405079) (lf 9298194964217533874272) (lf 16577405079) (lf 16577405079)) (node (lf 119311441748119) (lf 104466221613116) (lf 119311441748119) (lf 119311441748119)) (lf 17114800375)) (node (node (lf 12819095703) (lf 126454441230366) (lf 12819095703) (lf 12819095703)) (node (lf 139100905971885) (lf 16845766704) (lf 139100905971885) (lf 139100905971885)) (lf 14430101663) (lf 3260685))) (node (node (node (lf 1384593) (lf 3490135) (lf 1384593) (lf 1384593)) (node (lf 26941055131661) (lf 125359358771296) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094345) (lf 7969885230639977381902) (lf 7047094345) (lf 7047094345)) (lf 909355)) (node (node (lf 11879587985) (lf 13691314252) (lf 11879587985) (lf 11879587985)) (node (lf 1450153) (lf 8265105214304626065460) (lf 1450153) (lf 1450153)) (node (lf 8781587041621250719886) (lf 104463939911706) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 129757943038128)) (node (node (lf 50031738740763) (lf 981896877879017548) (lf 50031738740763) (lf 50031738740763)) (node (lf 1405189058262892568) (lf 16845471756) (lf 1405189058262892568) (lf 1405189058262892568)) (lf 66526963769431) (lf 136905775325369)) (node (node (lf 3422904355) (lf 139649520484396) (lf 3422904355) (lf 3422904355)) (node (lf 17114325167) (lf 16845930564) (lf 17114325167) (lf 17114325167)) (lf 15101206689) (lf 3326231)))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 1335431) (lf 1335431)) (node (lf 10846892702916925472774) (lf 126455917625396) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 104466222612640) (lf 87970325725196) (lf 104466222612640) (lf 104466222612640)) (lf 9003074085041039229124)) (node (node (lf 1155085) (lf 3457383) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 9297942726354516951070) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893198019) (lf 7969840197942238478356) (lf 13893198019) (lf 13893198019)) (lf 1941613)) (node (node (lf 3556974613) (lf 16912523388) (lf 3556974613) (lf 3556974613)) (node (lf 33538930286613) (lf 9298167931624653324364) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101206729) (lf 96768029491236) (lf 15101206729) (lf 15101206729)) (lf 1859763)) (node (node (lf 34636831121435) (lf 1026940570868416602) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576115739) (lf 1022431474689376278) (lf 34638576115739) (lf 34638576115739)) (lf 12765696388194831515674) (lf 2072701))) (node (node (node (lf 1351813) (lf 3440955) (lf 1351813) (lf 1351813)) (node (lf 3825606697) (lf 119860458373196) (lf 3825606697) (lf 3825606697)) (node (lf 918844288368394372) (lf 5903633721598635327502) (lf 918844288368394372) (lf 918844288368394372)) (lf 9076843046387410583718)) (node (node (lf 81604190059559036492267526) (lf 3449251) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510375) (lf 9371783753541599313964) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724033677) (lf 7969714098252183502870) (lf 114912724033677) (lf 114912724033677)) (lf 15906480301)) (node (node (lf 10671546515) (lf 1144008872278605868) (lf 10671546515) (lf 10671546515)) (node (lf 6936804533563976614036) (lf 9150621006130030886998) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 729109) (lf 103365904662576) (lf 729109) (lf 729109)) (lf 16712114357)) (node (node (lf 10805829787) (lf 1144050653250650119) (lf 10805829787) (lf 10805829787)) (node (lf 33539064504365) (lf 1022421580024102948) (lf 33539064504365) (lf 33539064504365)) (lf 17114603739) (lf 3260675))) (node (node (node (lf 598033) (lf 3490127) (lf 598033) (lf 598033)) (node (lf 3959808043) (lf 123159664394326) (lf 3959808043) (lf 3959808043)) (node (lf 8486466154191170060422) (lf 90169483231246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15638241449)) (node (node (lf 3288473613) (lf 3539327) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 8412679163596036030510) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 127553416003606) (lf 114912858300559) (lf 114912858300559)) (lf 16040714415)) (node (node (lf 10268893333) (lf 1026919680147488820) (lf 10268893333) (lf 10268893333)) (node (lf 16577454247) (lf 1022395190134030348) (lf 16577454247) (lf 16577454247)) (node (lf 119311441649815) (lf 118759872987196) (lf 119311441649815) (lf 119311441649815)) (lf 17114783975)) (node (node (lf 1297054836638023696) (lf 95669054717996) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216705583) (lf 15235219512) (lf 69823216705583) (lf 69823216705583)) (lf 1144037465285902494) (lf 3244303))) (node (node (node (lf 1646761) (lf 3359067) (lf 1646761) (lf 1646761)) (node (lf 59926672416781) (lf 139653010145376) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564270279) (lf 118756785979406) (lf 14564270279) (lf 14564270279)) (lf 109412288176133264657432618)) (node (node (lf 1204243) (lf 14630821978) (lf 1204243) (lf 1204243)) (node (lf 11289668610479358230546) (lf 9372080995515052818484) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 53331750412361) (lf 91270202834976) (lf 53331750412361) (lf 53331750412361)) (lf 974899)) (node (node (lf 102815008776339) (lf 1035940073541779532) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515701) (lf 15234875406) (lf 1515701) (lf 1515701)) (lf 8120901657) (lf 136904835801273)) (node (node (lf 11476983971) (lf 113261375242286) (lf 11476983971) (lf 11476983971)) (node (lf 17114325179) (lf 1022435876628267088) (lf 17114325179) (lf 17114325179)) (lf 843875) (lf 3277083)))) (node (node (node (node (lf 1597579) (lf 3309875) (lf 1597579) (lf 1597579)) (node (lf 15503532199) (lf 112162668904506) (lf 15503532199) (lf 15503532199)) (node (lf 4765294659) (lf 96766418878476) (lf 4765294659) (lf 4765294659)) (lf 1892455)) (node (node (lf 81000834017446539126980612) (lf 3441003) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707655931444491223180) (lf 9150512888952648220702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504331) (lf 108861583835156) (lf 14698504331) (lf 14698504331)) (lf 8389501005)) (node (node (lf 810731505810817156) (lf 17046741118) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93091568025196665124454420) (lf 9371981929517390020684) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 712787) (lf 104464611000356) (lf 712787) (lf 712787)) (lf 8389599349)) (node (node (lf 17044242358287) (lf 1135030260460388448) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550600218) (lf 1022407285701640218) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 794715) (lf 1139548161054703804))) (node (node (node (lf 319495) (lf 3309887) (lf 319495) (lf 319495)) (node (lf 11879653543) (lf 136353133035596) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 82472901722126) (lf 1630279) (lf 1630279)) (lf 66527500755017)) (node (node (lf 113811198828687) (lf 3375485) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403519221927) (lf 9150593961442522431532) (lf 131403519221927) (lf 131403519221927)) (node (lf 936861435992506508) (lf 96767089967126) (lf 936861435992506508) (lf 936861435992506508)) (lf 7449927727)) (node (node (lf 7895918115861830975622) (lf 927837189676056622) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857884217955877012) (lf 8486529214475047567450) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308436063285182484) (lf 114361021104176) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 1135043461982748852)) (node (node (lf 87421577519247) (lf 98966650126366) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685107381) (lf 16845668388) (lf 12685107381) (lf 12685107381)) (lf 15101255839) (lf 3178761))) (node (node (node (lf 1253511) (lf 3260753) (lf 1253511) (lf 1253511)) (node (lf 11611234443) (lf 138552827412566) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 7969822180245194080270) (lf 4899528773) (lf 4899528773)) (lf 9150634525732254580904)) (node (node (lf 5436219409) (lf 11543830572) (lf 5436219409) (lf 5436219409)) (node (lf 11879702701) (lf 9298140893534214635566) (lf 11879702701) (lf 11879702701)) (node (lf 16040730831) (lf 7969714100451206758426) (lf 16040730831) (lf 16040730831)) (lf 15906709681)) (node (node (lf 10805780629) (lf 1144013270325116980) (lf 10805780629) (lf 10805780629)) (node (lf 1107989974287270054) (lf 1022407284762116108) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16577650887) (lf 118760007204926) (lf 16577650887) (lf 16577650887)) (lf 2023639)) (node (node (lf 10805829785) (lf 113261241024556) (lf 10805829785) (lf 10805829785)) (node (lf 1564859) (lf 12617277500) (lf 1564859) (lf 1564859)) (lf 1843297) (lf 3195157))) (node (node (node (lf 1812045835) (lf 3318163) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 139653278580836) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15638012101) (lf 7969669061156398088212) (lf 15638012101) (lf 15638012101)) (lf 1941707)) (node (node (lf 3422740499) (lf 15033171975) (lf 3422740499) (lf 3422740499)) (node (lf 12148170899) (lf 8265105217603160948794) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632368042000) (lf 103364830920736) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2056437)) (node (node (lf 120409073901723) (lf 1144026464464650316) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515673) (lf 1022418280415428628) (lf 1515673) (lf 1515673)) (lf 123709622509721) (lf 9187586568371679461560)) (node (node (lf 88253503491431971867082756) (lf 125356003328046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819341497) (lf 1044959922616074328) (lf 12819341497) (lf 12819341497)) (lf 1859747) (lf 3211553))))) (node (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 102266661453876) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819243169) (lf 6493893502061884063756) (lf 12819243169) (lf 12819243169)) (lf 107598678076771388835266596)) (node (node (lf 13624254603) (lf 3424613) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 139654620758136) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302231115) (lf 87970862596116) (lf 5302231115) (lf 5302231115)) (lf 1958059)) (node (node (lf 10403111059) (lf 15436128358) (lf 10403111059) (lf 10403111059)) (node (lf 12550824083) (lf 9298167921729048674362) (lf 12550824083) (lf 12550824083)) (node (lf 15101206735) (lf 8560226086891635212320) (lf 15101206735) (lf 15101206735)) (lf 2023651)) (node (node (lf 981886983952621714) (lf 1135020364855738446) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136901614280857) (lf 1044959918052671508) (lf 136901614280857) (lf 136901614280857)) (lf 1117015867454570696) (lf 1040507))) (node (node (node (lf 1089541) (lf 3178809) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 125356808634426) (lf 1384489) (lf 1384489)) (node (lf 14161600707) (lf 107761535320076) (lf 14161600707) (lf 14161600707)) (lf 131407277777063)) (node (node (lf 774698310208405636) (lf 3391859) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994343) (lf 8486529181489698734110) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535388872717) (lf 6789095455934860443670) (lf 44535388872717) (lf 44535388872717)) (lf 1941709)) (node (node (lf 47830836371475) (lf 837764097616855084) (lf 47830836371475) (lf 47830836371475)) (node (lf 103916265447573) (lf 9150566958536455831630) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134467) (lf 101166210285606) (lf 14430134467) (lf 14430134467)) (lf 1024117)) (node (node (lf 10551816850933027127318) (lf 1135032459349426276) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 105015911211163) (lf 1022418281220735008) (lf 105015911211163) (lf 105015911211163)) (lf 8389353549) (lf 14093884496544902529086))) (node (node (node (lf 1630343) (lf 3162439) (lf 1630343) (lf 1630343)) (node (lf 15637749925) (lf 123159127523406) (lf 15637749925) (lf 15637749925)) (node (lf 118211393167559) (lf 84671925010446) (lf 118211393167559) (lf 118211393167559)) (lf 15638257893)) (node (node (lf 7600842271574514024582) (lf 3539325) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 9297996778346138517550) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 104463671476246) (lf 1695823) (lf 1695823)) (lf 2089199)) (node (node (lf 5972893719) (lf 1116988374025961518) (lf 5972893719) (lf 5972893719)) (node (lf 12819308695) (lf 9372081016405773746266) (lf 12819308695) (lf 12819308695)) (node (lf 12618104419557713690646) (lf 104465953177656) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 8523800679)) (node (node (lf 12819095707) (lf 119857371365406) (lf 12819095707) (lf 12819095707)) (node (lf 12685058221) (lf 1044959919260631078) (lf 12685058221) (lf 12685058221)) (lf 17114554575) (lf 3178765))) (node (node (node (lf 1384581) (lf 3359063) (lf 1384581) (lf 1384581)) (node (lf 12550758539) (lf 136354072559706) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 104463134605326) (lf 5973286981) (lf 5973286981)) (lf 892971)) (node (node (lf 10805715085) (lf 12483338298) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 8412553066105004310580) (lf 11879686289) (lf 11879686289)) (node (lf 13893165199) (lf 101165404979226) (lf 13893165199) (lf 13893165199)) (lf 1071986469257216176)) (node (node (lf 14564139161) (lf 1144016568860000314) (lf 14564139161) (lf 14564139161)) (node (lf 1515577) (lf 1022431474018287628) (lf 1515577) (lf 1515577)) (lf 1777753) (lf 13872496543863466033208)) (node (node (lf 1008894837821472912) (lf 126455380754476) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1564831) (lf 16845881406) (lf 1564831) (lf 1564831)) (lf 1585320401054597152) (lf 3227927)))) (node (node (node (node (lf 1597573) (lf 3375405) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 119858847760436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12416589985) (lf 82472767504396) (lf 12416589985) (lf 12416589985)) (lf 128108474179749)) (node (node (lf 11476885643) (lf 3359079) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511117) (lf 7600842271570151194654) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980291) (lf 96766955749396) (lf 13758980291) (lf 13758980291)) (lf 2056363)) (node (node (lf 14161240211) (lf 16644087928) (lf 14161240211) (lf 14161240211)) (node (lf 33538661834773) (lf 8412697194487219961932) (lf 33538661834773) (lf 33538661834773)) (node (lf 15101206733) (lf 127554087092256) (lf 15101206733) (lf 15101206733)) (lf 2056403)) (node (node (lf 1302559) (lf 1135024762902249558) (lf 1302559) (lf 1302559)) (node (lf 34638710399003) (lf 1022407285433204758) (lf 34638710399003) (lf 34638710399003)) (lf 9150593986187843141784) (lf 2089211))) (node (node (node (lf 565253) (lf 3309881) (lf 565253) (lf 565253)) (node (lf 7046766631) (lf 139650460008506) (lf 7046766631) (lf 7046766631)) (node (lf 6778626117) (lf 7969660050658608447502) (lf 6778626117) (lf 6778626117)) (lf 135805189808295)) (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91277957943850287122169894) (lf 8412526040109193527340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 6493974572352735019030) (lf 114912724082829) (lf 114912724082829)) (lf 15906676909)) (node (node (lf 10256777031044749778950) (lf 1035922481221517356) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 134702591025301) (lf 9298194954321929224270) (lf 134702591025301) (lf 134702591025301)) (node (lf 679957) (lf 114360350015526) (lf 679957) (lf 679957)) (lf 958517)) (node (node (lf 88521357615255) (lf 1135033558995271782) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224218816401005428890) (lf 16845635616) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1024077) (lf 17114783935))) (node (node (node (lf 139269) (lf 3408207) (lf 139269) (lf 139269)) (node (lf 1400875) (lf 138552290541646) (lf 1400875) (lf 1400875)) (node (lf 127008023109831) (lf 7674566188674247294990) (lf 127008023109831) (lf 127008023109831)) (lf 15638257833)) (node (node (lf 3288473615) (lf 3441023) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 9150512897748741242926) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920481182758518798) (lf 108861718052886) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16040911055)) (node (node (lf 3825475609) (lf 918833288956182580) (lf 3825475609) (lf 3825475609)) (node (lf 12819259543) (lf 9371981940512506298464) (lf 12819259543) (lf 12819259543)) (node (lf 14564384967) (lf 107764756545596) (lf 14564384967) (lf 14564384967)) (lf 16712130791)) (node (node (lf 12819095695) (lf 136350046027806) (lf 12819095695) (lf 12819095695)) (node (lf 1135011022429913260) (lf 1022420481854636088) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 17114521759) (lf 3326221))) (node (node (node (lf 1646737) (lf 3178841) (lf 1646737) (lf 1646737)) (node (lf 33538393350181) (lf 126458870415456) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047159881) (lf 108861181181966) (lf 7047159881) (lf 7047159881)) (lf 811051)) (node (node (lf 14027071633) (lf 13825515598) (lf 14027071633) (lf 14027071633)) (node (lf 1450129) (lf 8412724202890844700724) (lf 1450129) (lf 1450129)) (node (lf 1712209) (lf 114359544709146) (lf 1712209) (lf 1712209)) (lf 974965)) (node (node (lf 50031738707979) (lf 1026932874152804428) (lf 50031738707979) (lf 50031738707979)) (node (lf 11511308765289616048152) (lf 1022431474152505358) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 6510288969) (lf 136905641238745)) (node (node (lf 11208532131) (lf 98967723868206) (lf 11208532131) (lf 11208532131)) (node (lf 17114325151) (lf 1022435875957178438) (lf 17114325151) (lf 17114325151)) (lf 123709622460577) (lf 3162395)))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 136351522422836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 104466222547104) (lf 7231862344203410636812) (lf 104466222547104) (lf 104466222547104)) (lf 9003074085041039229092)) (node (node (lf 42334217707533) (lf 3506535) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739076749) (lf 6862999530218191224862) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698537163) (lf 103364025614356) (lf 14698537163) (lf 14698537163)) (lf 8389501029)) (node (node (lf 10182836929063844724740) (lf 16912449543) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339638464533) (lf 9298185946023162839116) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206673) (lf 7010609514903689986084) (lf 15101206673) (lf 15101206673)) (lf 1728691)) (node (node (lf 18144022421519) (lf 1135026961791287386) (lf 18144022421519) (lf 18144022421519)) (node (lf 32439015923739) (lf 972859989528608790) (lf 32439015923739) (lf 32439015923739)) (lf 14698569883) (lf 14020088513050675347516))) (node (node (node (lf 1613957) (lf 3473723) (lf 1613957) (lf 1613957)) (node (lf 7046832169) (lf 123158993305676) (lf 7046832169) (lf 7046832169)) (node (lf 8412634141899923931268) (lf 6493929531958414721038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9076870067985174806694)) (node (node (lf 81605370651179753903570950) (lf 3473785) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524510351) (lf 8412643133699505373228) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 87970996813846) (lf 130306155323533) (lf 130306155323533)) (lf 1957999)) (node (node (lf 118208171532435) (lf 810743599364210734) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759972) (lf 9372081014206750490710) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973254165) (lf 104465416306736) (lf 5973254165) (lf 5973254165)) (lf 16980549861)) (node (node (lf 10805829783) (lf 1144052852877934716) (lf 10805829783) (lf 10805829783)) (node (lf 68723570860085) (lf 1022431475628900388) (lf 68723570860085) (lf 68723570860085)) (lf 15101288607) (lf 3416479))) (node (node (node (lf 79791760605869320014184452) (lf 3178833) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11745468587) (lf 125358687682646) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489772093574) (lf 91268994875406) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 136904835899593)) (node (node (lf 5435957261) (lf 98965106622469) (lf 5435957261) (lf 5435957261)) (node (lf 26941189365801) (lf 9150548926545760272430) (lf 26941189365801) (lf 26941189365801)) (node (lf 14027448519) (lf 6493974574551758274586) (lf 14027448519) (lf 14027448519)) (lf 16040927441)) (node (node (lf 10805780631) (lf 1116991672560844852) (lf 10805780631) (lf 10805780631)) (node (lf 16577454231) (lf 1022398488668962828) (lf 16577454231) (lf 16577454231)) (node (lf 135804250415255) (lf 127555966140476) (lf 135804250415255) (lf 135804250415255)) (lf 2089207)) (node (node (lf 10625756950164884619280) (lf 98967589650476) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216705567) (lf 16845832248) (lf 69823216705567) (lf 69823216705567)) (lf 1144037465285836958) (lf 3260687))) (node (node (node (lf 7379454317793767374980) (lf 3391835) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 126459138850916) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 127552879132686) (lf 15638012103) (lf 15638012103)) (lf 1958125)) (node (node (lf 1543675923) (lf 14630838362) (lf 1543675923) (lf 1543675923)) (node (lf 1482931) (lf 9298077849736501100602) (lf 1482931) (lf 1482931)) (node (lf 53331750395977) (lf 96767761055776) (lf 53331750395977) (lf 53331750395977)) (lf 679987)) (node (node (lf 120407194820755) (lf 1117004866700378188) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622761) (lf 16845488142) (lf 12416622761) (lf 12416622761)) (lf 103972048137830297584074776) (lf 1121531563521933528)) (node (node (lf 8338730055520019054755) (lf 117659421818926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 105015911243935) (lf 1044959922079203408) (lf 105015911243935) (lf 105015911243935)) (lf 1876195) (lf 3408159)))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 11745419427) (lf 113262180548666) (lf 11745419427) (lf 11745419427)) (node (lf 13356277955) (lf 101164465455116) (lf 13356277955) (lf 13356277955)) (lf 57731273252903)) (node (node (lf 9887797121270329483268) (lf 3457387) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488486540) (lf 9298086841542593069086) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 118757188632596) (lf 1679437) (lf 1679437)) (lf 8389500973)) (node (node (lf 98966046916740) (lf 17046757502) (lf 98966046916740) (lf 98966046916740)) (node (lf 101716973740197) (lf 9372081008709192351820) (lf 101716973740197) (lf 101716973740197)) (node (lf 745555) (lf 107763145932836) (lf 745555) (lf 745555)) (lf 8121131109)) (node (node (lf 34636696870935) (lf 1035953267547095140) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178115550791936065562) (lf 1022408385213284378) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 6510305357) (lf 139105000128700))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 12416524455) (lf 138552156323916) (lf 12416524455) (lf 12416524455)) (node (lf 56630687948871) (lf 5903651735997144842254) (lf 56630687948871) (lf 56630687948871)) (lf 66527500738633)) (node (node (lf 6420178585566483398790) (lf 3391869) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155279) (lf 9298167914032467279916) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 7969822184643240591382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523735119)) (node (node (lf 1253401) (lf 963865986829303854) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 9298185953719744233562) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 118759067680816) (lf 1761367) (lf 1761367)) (lf 2023543)) (node (node (lf 105014032031895) (lf 102265185058846) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107373) (lf 1022420480646676518) (lf 12685107373) (lf 12685107373)) (lf 15101190303) (lf 3211529))) (node (node (node (lf 1384583) (lf 3342673) (lf 1384583) (lf 1384583)) (node (lf 11745452195) (lf 139652339056726) (lf 11745452195) (lf 11745452195)) (node (lf 5436416071) (lf 101164599672846) (lf 5436416071) (lf 5436416071)) (lf 909421)) (node (node (lf 9731956877) (lf 11678031918) (lf 9731956877) (lf 9731956877)) (node (lf 11879702701) (lf 9150593962542034059310) (lf 11879702701) (lf 11879702701)) (node (lf 14027448463) (lf 87971265249306) (lf 14027448463) (lf 14027448463)) (lf 15906513073)) (node (node (lf 12416393365) (lf 918836587491065914) (lf 12416393365) (lf 12416393365)) (node (lf 1107989974287270038) (lf 1022408384273760268) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14430036119) (lf 114362363281476) (lf 14430036119) (lf 14430036119)) (lf 2039929)) (node (node (lf 10805829777) (lf 117659287601196) (lf 10805829777) (lf 10805829777)) (node (lf 12819325103) (lf 15235252284) (lf 12819325103) (lf 12819325103)) (lf 6510288977) (lf 3277077))) (node (node (node (lf 1812062219) (lf 3490145) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292645) (lf 136354877866086) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564335817) (lf 82473304375316) (lf 14564335817) (lf 14564335817)) (lf 1941675)) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (node (lf 1532083) (lf 9298122885732774887482) (lf 1532083) (lf 1532083)) (node (lf 114912858317001) (lf 7969849211738563002400) (lf 114912858317001) (lf 114912858317001)) (lf 2007267)) (node (node (lf 120409073868947) (lf 963883579015348302) (lf 120409073868947) (lf 120409073868947)) (node (lf 2039993) (lf 1022420479438716948) (lf 2039993) (lf 2039993)) (lf 136903762043081) (lf 1121531562716496056)) (node (node (lf 99517413499043) (lf 126455514972206) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819341489) (lf 15235481688) (lf 12819341489) (lf 12819341489)) (lf 1876069) (lf 3244321))))))
set_option maxRecDepth 524288 in
private def p28452 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f845598aaf076a0edc18a8ac113422e2a559c6830f26258c4b08e8b156601da557c7110d061bf4509833900662abc4d480771cf22ace37480ef08352abe1dc89e5134300cc34182e90dd2106c077890300ed26564c187110e0a1e4c37e89950ca22f841c5877b17ae05940b0833917160c545788ae708360ee41748aae932b1c1437e877702ce1de24c9c3bb1565260e38286fd06fe1dec4ca898302ca2eba4c1c9950dfa1c141bf87790cb2196c7408a7b175e264c34686830dd22fec74280ed00ee373c0208bf309da2ddc2648982932b1bf4382837f0ef2192c32c865b0ef63a0453d87910d062ce458986e917f626842bd899493433a143468683161e01dc6e78041134226345f984ed087e260a587c0e916da2fec3c8868d098212a42d28b0e9627196432d89938f2216942d58b1313252ce637e870506fe1de432c877b1d0229ec03285850b0205845c58b391d1a140c21d853917d93a363c8878f0ba12ce63c88bfb132b178c2d28b38932726544c980769d17258c4b08e7896271e4428985171626169c59c4e898b4a298a743c2eb00ed3a165fd868d006e00c425f8bed16da129c4b74e8380820b4a740c7050d061bf432886e508121de273fc0e500ed39f610983609cf7234444a8e528313059c03b4187831200640c34e7985de0bb403b4e7785be39d636582ce9ce705140a985449cd70e7473585949ce30d941ae810702b204f2737ce570b361a4c296852b04ba09640124e6d860e0c142494e6b9076210443d46cd8f1e1d5436687b090d322d44344e6991022152733c1670492399607880769cc7210441d489591462252702c6751c0a20da730c44f0c61232646488310f4f1e1c3d386f50731397e6d188bc9cbb3874349484d917a232c4264e078bea381a72dc7470d721e9272cc0e30181395e34487130b3539561308e1a9ca710fc3104d8784c21e4c1ef83c11b0d380e17f8e029c47140c2764d6d8f2635ac1d78d6d060a0c1c71147ef91721fba728c8010f871f0c02b4d6b8f261a4413282671ad5393e3ff882b915e20aa726c79307821e82417c87d105d392e315865c9c931b2c374489f913e19d2723c6a91c6f125c71b48bf8d960b2a3dbc7b7117d391617f8e0c8f771eec45e87969c87098434944998f4a12644344875919621d23d5c7870f5539063c9826703020eba71fc06f00e6079a71ec44f061d21fe35f87aa8f731ee443f4d7d8f2635f271dc26702f238661f98e189c031e4c17f8e008b1715a42a245878b0e01cc2c54e398eba04ec1b24e378d921a4a24cc8b5119d125624c8495004938d67058e338f0e1d1c35c87a68c4b17d43124e31848208ec30b4e2f8bf217f41124e2d83c60df420a489b8f76226c33a4e2b85c2105a714c7930f35389e46088769c4712747114e25812205fc711c49b004936363c982ff1b19124e249848f004938863c983c11c29387e70488ce9c3b17ec2fe80249c370f7470cc79305fe0ec270bc7490f49385635887a09c271e1c3d34e118bee1abc6ec4e0f83c21062706c75d02760d7a705cdfd1191382645a88929c0f10fc312486b912a228c4354df78f5a37dc1574e059146227a701c6870d063632700c3f3075137fe28e85428f4b1e1c3d24dfd919622f26fdc8a3102d37e63c3825507aa0acc3d68df7902e228c4684df586e2015c41687c391421f0a6f9c3030e32042c1af4df1883e114a313c0450c4e0af4112433f806a08ec0f7820c866b0cd4381833e814f00c414780a69bdf22ec3fe4ded81a607526f5c10502061c626f4c2f9075135a63ae813c9a870bdc1af4c9580661cd4090430f8eb635a2185c30b061a0c3c6a1430b992a0c2c6484de78a96154438c4de583de082c1048de38e760ce26f0c1ef0415377e26985e90a313776022825704b20892161c2c3074e07d413444e389c6376c22b845509ae107c25d4ddb88e211cc25d44e389c6359a6ecc79304b61a4a08cc1010231375e080815f023137563c88dc30152374e12b86b51ba312443494dcf808e11dc03b4dcd8306062408787910e31372e2018cf69b930a4c6e14dc782020cac08c4dc59b8602a435a829a9b8700c40534dc1880a103c69b48479172211a6dfc78f0e9a1b4a6dec50b00ed20ce41988c10fed1b4e36983ed0f6136ee1e980b3035136e607480a89b6f1e3435587370f3936d61c48db3871601da6d8c48100ed36be33086670df20e646d6c8a9116a20d21d6c3e1075936ae07f811e9b5301ac2c44da78a3a15a42a14da582ee05ec0124da3919620c21d6c79304b60efc1d64da18f0e0f5436082550f5636141ce4d7b8be61cb434d8d7a9b3f0bfc3c983c107c21e7433f83a89b3b0be419e4d9b8bee18526ccc7e7115e1f526cbc75d0e3109ee16a827a9b2b1e44248859a9b270e1419c4d9188f61dda6c7c16d074136361ee83a89b171cc43cfc78d0f3d3626394869f07761e5a6c3c2ff075136063c38d869af31e1c6c087bb117a35e441987b7119a361e3d487ab0dde197c3cb4d7987361bc46bc4d85919a360e46088329b031e1c41888c907361bd43d44d7f85e60e626bec2ff04c20ea26bdc1fb0c0d35e61ce86670f2d35de3e888b910ad35d620f84710e6610e26b9c78902da0e726b8c8cb119135be3dc88d29adb166c38b83ae9ad7166c295852d004935a62fc86d1044618da6b3c42508b1) (ReplayFast.packedGroup 6 0x26c2007c05900ce0034034800f00ca3a3a74cc5f31106207c302831b0c720d9c3bc4e978e4a1a5c2f98883103e181c29c831c9d2b1c9434b87978f0a1e5a749c5f91cf53a46174825b05393a3e3a9837f05fe0f7459f835f1c5e089432586c50dc61dfc31885550b12141c2284e8d8e9a260a409c8a310253a2e01980351d0b346c64b83171a893a0601880370a1e13126bfc2551afd39ee325874f12a9205e36080370f8209541798399106e20ec4518841102e2354719899f0c96255471acdb91c0b084c16a82ae9bfb1b2428386e89b73192c4bec6c50dc9259e0fd8d1491931e5c6fe88c890a7228c429494b8d2e17cc3948785006200dc4b38db9129609541798399090a20c446588830c061284261897c8f771eec4184def8f0a38d43cb4db992ce252c12a82f307321af47024db391aa38ca6d6c2e107ca0dfc20c48898636208e44488a310452fce018803505be095c14e4bed84f2204644388b510211e0e39a8782977b1a1c3744b6d9bf620da5a8cdad0df11e0e019803505ee1e0a58bcb1700ad2d2615b82bf07612cfe1bf83dd06b92c4e2178d1e956b140c37149838d8e1ec24bfc37f07ce0d724b6c37f07ce10624b1c031006a1b94343829c92ab1b1431948938ea215ec3bb48718d960b84372485986fe1d4c3bc47c18bee1f0242bc893116a21423e0c7330ca2185227dc4fb006200dc34684c30f221f042d785a3132d1f4645188888f8325ec2d2896c8f070dfc19d47118d721882382c8af0f82015a27dcb130dfa1c144b189830cb61a0c55a86e912aa21644bf8b110c9618e42ff87830e221d7c5fd8baf01b613ec3ba8bd7029e0bbc03b858102b605845cd8b8b007600ac3e88bf308be215c1748211177a08c46fa48578e4a1a5c2f9833b067207e41d986050f2e221c45a88c28fa3115401182e10e221c14112836089f72fec37e870516222ebc06d875f0ef6300423581510bca13ec42d8857115e22e443887d10aee14fc59f84550042107c5f685371716057c08d4b3f8a7e1e443c7868d0d062fcc01f85411736056403b80e901c62db45bb84ed00f6176c0c780b696271bf438289631306196c3418ab50dd225fc588864b0ebe131c5fd8baf01b62cfc3bd8c0102a217945a484571626038c6d94b4997f6300423584c70e1e1c1429f857710e222bc42d84fd16922c4c2b280e3169b056403b4b49893e114c6f8801d17da129c6dc8b6c967f2cfc2c0807701c6153c5894b3f898e1e443c784571626038c03b85850ba12cee15c822496232abc4d3877a90df21bc3f1c8b90fc52b062c28076934f058c4d3497f8d061a34020804709da2c443ba8ac1162625fa453c8c1114e1be2589cbfb17e613245bb497f8e1e010c02387050aca25fc600854117e52b060218b9a956b25544c18963156a1c1437e8ac10ef61b8432d8b131b652ce60eb898f931e1f9a589cc01179a1c3c382868f0d06010c0208045008e2e6c5bb8bc9059a2fcc2b282a90a8224fa3eec8bb0fb92ad64b1895513062b042898b1295632ac41db8ab4962717fc5898c00962f2afc3df4b158ffe076a589c43b0a662fb2560c6e10bfe1d7c3ba8ac1019203bc28b85090a263a3421d8b130a9e2fca589c03f17ae2f345f68baf046a00bc22e814f1be92b063ba865b15822c445734ac18bfe2b0421d8bed162201dc0b0853917152c362d78b0c9583140c5608b11808a010c382871106c12c3e07b812a95831e443c780770b02174242cc9830cb6258c34188590dd20dfc5604b07960e16742d18b14960f2cec2d48b1095e30b641b88819905620623e4cdef0f912b0638286fd0ef62b04388899515ce1e443c783e70bae2b9c28480770b021752573c58515c3145c03b4ac18e0a1bf43bd8be70e221c141e88ae115ce2b0403b4ae787a203bc20c4ae187a21c443828ab3808601141b249b78e5a22a645a88a90df126be3fd89a191721f424c7c8af0ffd216642c87050dfa261e1bf877a90b321644c3898e90d71d2c2a1886b0c41263e3c78791168e16745a8498792c6260c32d878f10b226dc370858500ee03a43c78791168e1a3426085a3163d21664c187750dc2192c32d863912aa17fc2f989630d1a2acc2ee85850af6263c42c87490f061a343418041008a011c4d789a109da1ae43d68e7b130d216603b80c901d2038c260843b17f62db45bb8bed005212a403d846509fa026c42c8abf91761f224c7c98f1cf12ace4c187750c96258c5598b4d15ce056c3a386b90f262c1c16a87830e221c1417482e1157e2b8412983d51cfa37da573c99d1cf12ace4c187050e221dd44ca8ab29583056c1af4ab392c6260c370865b155e2fec2f18bae955f05944d3c0ed00ed2686388870507a20d724cac043008a0d824c9c3b9076e24924c1c6fd0e0a0dfc3bc495592c61c3438286830dfa26544aa86510dca1b8c30a87790c2e0924078803700ee0054124838505d208224aac9630d0626844aa82490cb61b924b1c7050d061bf432c86e308fe1dda4aac9a1132a260c4b18aaf0f262f84177895492c726844ca89830d1e1a0c3c986e9134e2f844aa80eb053e0e144b1899315cd258e1db8a1292ab0e144aa8db512c20edc4a8495592c60edc4aa49a78f222cfc4d389a900ee145c2898b490b3e2c5a4d0c99513061c1437e87790cb619644d04aaf934e26a473c49a197ae)) (q (ReplayFast.packedGroup 6 0x842173c7310ef10b8e17382e300ed379639085710ec5377e21786029bab15b43b14dcb84aa0e826e3c0e30189371612888869b5f107c22a4d8f8c761d8a6bfc56b0ec52d263968e98967f1e447374b3b8f1639aa587c7871bed2b9e0208e8a90d717d443549a78a2a2b9a4bfcab31ce124de01a8de4924700c46ea48cb80623712331c6631b5d18562fb861491831d2c72948bb8d8237e2271c04709c522e63c58d8e90ab17d442a48b58f0e25fa459c793169122be3c58d7e915b00ec58747118bea1c42455c6a9124522963548e909147011459d48a18492269a44fc2ff167d22763a88936824300c4090489988fe377a447c15f1b8d22162028dca873b1e2c1ce46038be6180a08bc02b022d18862fa862083fb00b40fe4431805e10c204ec029013902660148098813700a404d409f8052027a096c03b025904ae01d812a825f00ec0974129807604a205ac039016902de01c80b6842f00f410b4215807a0852221c03f0885111601f8444888300fc22047a98f0e1ea2311c5f50c45220646088848f7f232c3df48679196223a42ec8cb10cd00264508008900b228440247cd91421f323ebc8a10fad2126450885c908b22844244841915e2112405c8af10151f9e45787e6904b2104412481590822052436c88110d9219644088648ff322043fc48879146227a43ec8b51165208645a882090c722d44314873916a221a41fc83f10e5217e41f885e909720fc42542f590fa0bd2421c87d113120f643e883c903721f440d480d90fa20323d9c8bb0f65207645d88428fe322ec3f848079172201a37cc8ad0df11f1645586f88f7f229437c4675913a19d217ac81d05e9015e3e280568f7b1efc02b47b58f7a015a004c7b500111ece3d98008907720ec4208e9f91aa384a74ec3d702da0e6c37b8787073a19cc37a866d1c2621de46688c110ee165243fc78710fd0e663c5839887431e2c1d0439b8f160e6a1cfc78b073d16563c485948c0b17cc30246078be6181a6c8c0411b21252e2fd894a9d1b1e3c74649838f1e260a72cc0411cb125562fc8954902f1a9c40b4e818d4e3a0227dc78d09f539de12b8e769ad3010c6b44627847a189a053c0e9014d38c62fb8e309be3011c6f84e158f1a385274dc6bf1c2d37a63c98de89bc308ec6f042c3811e0b0a6ebc0331bad046601981188da71e3c3694225808a089222ac04708a91166023845888a7011c2294451808e114222bc04708ad359e0238d668f631e3c3d8420b806a082a1d8c7930761166e3c8859a815b00c405640a9806202a20fbc5fd03ed10a62fd8428823f00cc08f411b8066046a061c0410185031e02080c68c6f17e431b4dab806636aa09ec0430279031602080c4817f010405f40c180820302055c031015502be01880ae823b00cc08e4e978066048230bc5f70c2d18d62fc86348c6717e431946318bf218c2104c0350411084601a8210841b00d4106420f806a083a21bc037086d10d601b8434887300dc21c443b806e10ea1d4c79307510eae3c983aa875f1e4c1d74d898f0a362230cc5f70c31186e2fb861a8f431e343d0479d8f1a1e723cdc78d0f3536ce0208db296071e145814921806a24823e0c6a30f812fce3548bf29caf1e4472b4e2f808a38ba6bac0371ae93a3e139826f18313a2e05f808b011b02343494e7b9a8234fc3b08d329cc311542fd84270e3137be345826704ca1c646b7c5270a52009242ac6b90c451eb63c386bf099a1eb46b788549b67039426a8d91811a0302695c26107e20b3a166c041008a0b32688c5f9044639ea581c7890f162c0a560c7330ca21dda4d8c69b03f609e24d5c2ff07e638e24c9c7510d9217e43258e6092ff1af43a387ac92c7121c27984cc8f03319c1548d2a8c2b1ccc6c886148eff1dfc37d878092bb25142f8494b88ea11ec21449458b062b02418c831147d24e60ad81590ef524de2c085649243017c00a820c920f004400981849063168c53448178d92140c37445098d921424374400f8f06003a3ddc83b108236ca0d7c7850f7501666b88882801f0164005806300ca003c17086cb0dd206bc5f9837f07ca24820d7c2e10d9609841ef82cf05fe1d4c1bf8e1b06be10640d781e70a0e0302007c78309f6245400780370f8225144188e8d102e24dc4a8894d12ba1a5c3928255120d24d63a9897e920f0f5449c481789f6245400789451062241c40b4921879e104a483c37f04d60f3c745481791be3a340078031006a019c40b88e707aa0f4c49a89210ea60dfc174829d12da36e46ee81b706c5205e746800f1296205c4834831922a003c4188945806200d41d98923132625341dd892692470ba4151483187a2003c01b87c112461a7c418893712a22534128872507d2257449cc6c111931e14464492d829637d2418c3d10f0a00dc3e0892d128a25846bf8831119622f46c4492d87a21e140fd892d12720bcc12983991062232c74b492d83f6002c031805907ce02fc1bf800d006a019c4968d1b044a0ffc6dc492d806a315474583ff1a220aa468a4923801e258c47183d1001e241c1e88816920f1ca43c280370f82248c493892d1afe1a5c3dd4817801e00c401a82e9053a36e434588df0ea61e1401b87c1120e205c4b04907920e1a5c3948dee92c7258c1f4895c92c70f441f4894b806e1f044d5893505d2258c6dc86391296) (ReplayFast.packedGroup 6 0x221c3238fc29c831e6450184910d4e143c72086ed0dd218e436289ff118317d4460500da0163fde3cc8ff71405402e4fd8fff1c9b1a947264e418d4e3f3417782e913aa1a7c6c4879713de0ecc17c8e411b86130278fc6c71e3d165e38b85971ad60ec2804c5a113f5401e3988e7090cf219c45e50058b6627e2801c7990b4a280a58ac705162940067f28a029ff31e647fc4fe59fca3fda7ffc5ab14053ff60be83aa9ff70f046c64ff9940616c47fbc5a513f13fd61f486cc9fe710ac3014ff18c9621627f7c8cf10fa1d8a7f6c5ab13f53fae12d83bf1b19081e39d82071fd30f1c19b4fe7844a0d727f2c5ab0b6227ea7efc7991405195e3b186570c411e663cc8fdb8d4a1e823cccfe30e6e27f42f9873114021ce44f78fcd07661e647ef83cb07823f6c4ea89f10d36094c0fd8fe51106203c30282790c7218ec16a897d13fd3f963c58fcd0f7e147c28e89f90b6227da1cbc66f072e229a7f1c6a50f353f8632386c50dc53f7e3a2874113ee16ec5024fdd910e1f127edc3c9078227bc17989f09fb33d147094fd7881e1dea7eac24704213f4e23e843a8efb19243be4fd187d21ec27e7c43f10d53f367e6872b13f93f367e6872f13dd3f363938a030d561c9c7828a029f97094c1cc4fc98d623c127e3c25313a93f163ad87189f8717cc4fe4fc18856130a734c8d1119e1f4443e86050eca07e47344fbf85f2367419b815f02353ef610386af05353eee02c86049f731d4c1bc8d429f6f35c43d24fb58e520edc3cb4fb382c21622773c6af1dcd3eb67d6815b027a15341a7876a9f63196c00780769f5f192c22b4fad8212042c3b5c76f0ed61c627d5cdeb1f353ea6066819303a93e9e08581090e313e9604080df1b8602a47b280bf1097123436a8efa8fb3212c3ec4fa38da20b2a7d0c15b0aaa04f27cfc6770d0a12fa262c4c50cfa12f27cec11706d620bc3f04f9b82ba046a163c2c71df5085e30f82169f331f8c4038129042a063c15280be9f2f0cac08e4f958d4619727c9c84b0fd93e46094800704293e3e33b868509813bee35a8efa9f1b05942c74f8b88c61c127abc2f71ead3e263ad86d1044618ca786c6b31e190d8e25784b70d250d6e1b1870b06b53e1e26d80c29f0b22543e24f83821a1c627c0c2f70e3107ce0f9820c9eff091c00f8deb06663df6306820c9ef7040408d4f79869a0d0c38c4f7786a21c627bac60f08713dce26b855f08a13dc604180a89edf01ec05b809b157e1f4a7b6c6af0d260a1430b4f35822e3cd40954f6b883e10d27b4c30300493d2e7a587d48fe703ec0b9812b0fce1fca7b3c7ef0f8d3d9604080df01811e9e6b88da30f4d3d8e38a870706c13d86443883711a21e9a7afce131ebb36141cc4f5b848608327acc24504153d5e3a9835c9eab183c21d4b5196a222ba5a2c7890f0e2d127a9c7670f7e22c27a8c6f507313d3e07d81289e9b01fc05b4f4b8fce04a25fec75b0c6d2f165f78bc50c3e2ff2322c057108619127a4c69f1e8f1c9c3cb4daf88e236ba7a2c87d119d07f60f581fc9e870a2c105483387a609546dd88330739365e3c982ff1b2d3d060b08e969e7f05942c48f3d80de079a79dc0e7015d3ce607080c49e6f045c79ac7dd0fc93cce06f80ae9e631b047094c4d833a3132797c2330f853cb617f83dd07553cae34c8ef69e531d043d44f278d660f143ce4f258ea63baa791c22306c93c86083813c9e3f1d5c1fac3f50f613c7612a8d729dd31d4c7744b0f8d822c3a78dc67f1b193c663678759089e18c278bc1fb0e5a181245ccd8311713c561ec87a89e230f647884de386ea0bdc6f14f13876e22ba788c6c10f553c3e1ee8375077a1052786c7390f393c2e31c86049e131d9c1b3835e8da71d5c3694f0781da079a782c73907921e72781c30104493c061e9825511713bfe17b8379066d3bf612b82ce9df7095c3494ef983f60c6a77bc42f0c0d3bd624586c309a13bce70587a89ddf15ec7774ef18e76366a770c3df1dc13bbe3a88eea9ddb15ac2a24eeb8e6a3ba61c2877a9dcf081c30b4ee58eb218ca6e2c6c31b893b8e16a8edc9dc309846f44edf90fa1d9a76ec0b30d860ac2662c191032a3312728ce5103a93b6e03a80710b213b6605986c312c5162e28e858a9b271cd46c94ed78d220a7a76ac48b01661b0c2664ed380da01c40f34e5d8df61c0c3d88687075120660c0817f074e3972334c6690f490b6e40c82da852b0a543494eb18a3a3ac2768c7dd0f793b3e356843887870f0c3ce4ecd876a0e7a765c25b1bd13b260428dc29bd30ef46f44ec7884610d2762c639087a18c2761c3d91d8302cc6334ebf9c161e5a75ec1f304113aee20f84509d7306446634eb79a1234142648c529d6b20742184eb3820e35a2758c56b0a853abe35587370f353ab657384ec8caf219c45846158cae1852755c8a7119939a61b383369ab3022405f48978e3e18ec3b2486d90fa21e22a4c48b0a42224444b8e271cd221b42ca84d1033a1522666cccd03463562754c15f02393a761eb883b1d393a9e04480c69037343c686876119f50b6602b881b05b13a9631d8ddf8d32377a751c7b30fa53a860968e998fc61ed2748c08901811c463a588d1119e225443487110a8618e42b3877e9d170bcc1d04e718d621e6a737c0e5018939ae358879c9ca703bc0f34df998a6066461e4df78486))) (q (q (ReplayFast.packedGroup 6 0x2da154c19d055202d2790c19d1e99070e0e18d58813b01ec253809c9dd31aa47744f0d82b63c82586c0df1b85138601880e700ed135626a84e10d250f361e68f0c960f41cc58385ab161941ce2d28b06858320c42d285af14690ade15b82c10d2541c60e08f20a0df1504095506d81d612bc04380aaa0d703e418b8116a0d308b41b5460d8c1a0cfa833c15b0aa604f2832c05720c720bc1b5506180de01b421c802304193cbe0168147007611bc797505f828603ec0c88b390251042e2ac810b027941762728d90a0b708c41b5505982c2046a82bc4e708a136a60378da8a0ab1a9c261505381160adc061505188e2139c75d4db181e236c2827c02f08ce1f0a826c07f0169412e0e78ae6979f274c4df83d513752ec6440889096fb022470e4b7b96f62ec45e7831916f92dbe0668b6ea0930c540a58116a08f050407b812883fb0c640fe504581be020405f5023a0460752150c03500620a82821c019023540de3e18761206d410603e80989eb717dc2fe8f5aa07f05842c8503d82360ce281dc47b087140e619c835f16ff055407f811a96f740e45bf831316f540e618a8317176540de416836ea06b034c06d8b66a06728ec31d8a38a063004402d80a8a05f0204061502d88ea1642815c15d1d2d40a6080811ea04f032c3e150258f92075a811c7fb0fc604a2810c5f70bfa262240fcda3103d407e00c80a8a03b050c095501b807e00ec5c950198152006408e50178e0e1c4c2fc85fb0aca135c229501598062ffc3b08bd4a0272fac29b8bfe9eef137c7b24ee985d61ba2773c5f70bf610e2421c84300ad398647188e500ed392e23c84369be70b9412686e4932b1c1c38a8994929300cc4a44bd397722e1c18b8bd2936b057c74b47bb87aa1eec45741d98e0a07624d2c33f0595266e075851882f705ec0bb8e1c9313091410649598e5a180418d495385be1b924a4c10101063872309c73b1dcd158e23b8562809700ec0258c3c8c1719dc33f82ce8ab70c5c1a8c11d18610cce3578d9a809700f462b803f18de012c1a58c5f06a21cd439d835918ea156c23b847118ee0ccc635455b8e761cd401e8c57007e31bc22c8c6b0ac631dc199c55b18aa14dc1998c3086b3056c2aa84750b190d4601e8c570696317c025803f18de36ac618835918ea056c2aa84750b1a35d4399876f18d60cfc1a88c7686b336ac618803f18de14dc63584711b5630c4025803f18de35d420f84590c160d6463b45638482392a2adc7610c02269222cc41f08710d66025803d18ae0d2c62f876112b214dc18b8c6b18aa184c21c435198aa0c5c3008952809700f462b803f18de2ddc025815b0aaa11d42c6804306b20d441a587790c563982025c03d18ae0d4c025834b18bd012e1b3804b18a6055c01e8c57007e31bc5bb8b7506b20d446f98459027a012c0db8c5288b3156c2b18718809700f462b803f18de2ddc5ba804b0ab6158c7bb404d8ffa1f7408b404b98ea404c01e8c57007e31bc024804b009a262422c862b202a31dc1a9834b0446319c3668c5f0ec20dc44a489b510560f640ecc7ff03b1116601e8c57007e31bc5bb8b7513360d4c1ac8351069637cc38c813d084e16fc22c499b80e6115421383591eed262663a803d18ae00fc63789890ad6266c80a8daf18d614dc6188ee91b554056315862f0eed404e01e8c57007e31bc5bb8b750bca31cc23984d71ee6157c22b84270c5e3dda808c1ef0411403e0748dc2a0170bfc3ad835ea013083419f82470c650ea618282650751400630d82471b350fd63a683f49fcb03a407884be9f771a9c28980e709813ede3538f278a0613b47d284c09e3f03846ac4edf8dbe1b6c3494e298a4216524c9cedf119d21361ee841890331bac207877e8deb36d403b865b0efd152e7db88b0878720644fb854b0dea213450186a50785213640c8fe513ed1bd639c90008a9727bc78f8a05103227dc8048a010a9627f442689d50dea280c35287311c511bd634d81fb0ea23f346c483bb118a230c45e87d1104235c43028e5b0c7227fc36289930c6227d42a786bf0efe3c6c1b386f50635213640c89f7201228043a88f1f140a3f343548f2714061a5c80589ff0bf21b144c9864b201a18c46ec89f509de3eec21e84850d7e0ecc265884d0f2d402e8048a011e4e280c34b825b1e3e28147e686b91cb61d1c78d88d1119a0ecc3e887b71f76402a793c7311e4d4036362864b0dc53eee40c89f71f761cc48004fbb8d52096c40c89f70ea23c7c5028fcd1e4e280c34b900d0eee18e432586e113fe0a6c72d81f91f7540362bd8fec8a971d442fb87331582152c6cb500b9b1227543548fcd0d2e0ba414d8f0b8dd607e478550099c9a280c8058e4d14063c7c5028741103227dc3d286bf13ea17042dc900913f139a634b863b1cd1402e46687b71b123fac4ea4ff78fae1fd27e1c5b71fed3c6e75f87a49c8339043bf85830b0a1bb673c86eb8dda19dc3754e418a2e17a428a8db50efd380e353850f0dc52066805879914061e147e688df11c21e4c80685b50b6628144fa86bf1d36234446688950f6e39044f984870d3a1e5c1d98d6d0b3205fc0c08e1d1c063c6c7e188189e370ecc78d481982fe238446f81811c3a16643cc8a030f261b8c40c8dd90dca14542f689d51cf210546c4838313dd3f0e44a8639118227fc3628693049e) (ReplayFast.packedGroup 6 0x2724512818307ae35e408783b70e7628423bec43d148e1afc3a087a511a2214c4e484ef08e6133c26586a7202e02cc33289fb16e61b2c77d869313c609842a8c3b9144914be29285c10b361e443a8852f01de079c353850d02ae058c44e8ac10efe405c22c864b0dae130c22986930106370c12d90ee8a5f1d4429285c10b361e4429790ef0aa215940ab81e700de039c25ec4bd1d9e13022a8c55100de039c29d455183ce01cc22985f90a76020c6e181830d6a043c6ba84ba8a7712f426086ad08b114be3a885250b361e4447f88fb02fe060429785650a7612ec26286b5217114be0ab8f3d0a5d14ee70e8d75083e1c6418280248a5f170452385c314ea272447f8ed302ae079c27083dd01c203b4260860b1d860f0a1d0c51b14c229cc24890f4861b05940f3806f0b22039c0778f3f0a362984539879121ea1c9c26084bd0cf21a5435686b5085629b421c89e321de42445088d8903f623143e88606821b146c1ca85ab0b5229a451f849117ea14942cd810d02ca41f42a881e700de03bc0738591098212f4356843921de0c2e17f83dd21ed04365fa85ab0a3629a42d48a3f092214948798395021a14d42998571150a1d447dd81e71582326c039815708b22272086c5ab17ea146c53485a9147e124429285c1149e166c87f90f30f220e544e8852f061a0434185853b0a723eec35384c31f4a020c1d08c2e8a77293c248879113a23eec35384c31f4a020c63483a18166280c365892286172e1429c8be8821b2a242488fbb03ce01cc773849113a214942e08a4f0b3614bc7dd81e702c604fc8798791061604345018ea718ca30bc62e8401080e03dc6308c59062a08d47ce410d8d4e05ac4e881d30d961a4c0478261145a04341eb8de3035343ec0d4430b8d4e12444e885250b82293c2cd852f1f76079c0b1807302d643cc3c881a30166280c3658693049e023c1308a2d21de10e40868de3119a360c1ce83a107660c2a086c183021a1cfc3a085651b9a35d4542452f8922055c3be430d8b562fd428d8a690b5228fc24885250b82293c2cd816b21fe2a24879839518fa14e429d852f19920c343becfbb03cd0c365cb807302c632fc186873f0e821d1c2b28a85150211646ba877c861b27440e98de30f0e233c46988a90ff20c340d281a7143202cc1eb8a031dc228b26f1c6bf0f492fd62d5839514ba43fc2b48f3f0a3629a42d48a3f09221e442ec8bf509de4402185c30b1bc62862880cfbb0d4e3eac0f384bb0bf617dc039843897eb3eac2818bf4a1ff0fa466650fd81c23a4287dc7f911a543e61ba8d42a1e7057408d8f7b020a166a877c01d004214ac0c1859a9f6f1c0c1af4fab8d4e1b242818fb70976107c6ed84551fc21162632c0b307b23192666c757130531b6047843f01823334636486b8106370a1cac1e1072a146e2ce90ee872b07841ca8a6103c2077487990f5092206ec2e287b90a36172c0f088ff11f6165c3c887130e121c047d581b70b9221aa87bc37f06bd2dce38e8f1a90d71c2438b81e114ea289452a8a470e4e1d2435f886b14e215ac5b9486b8e2e078443590f71e361a5c3288a6ca1ef0ecc1db8d931421146e87a84910a3543d62d78a368a3717142d78a370d4e146a879c1e114e543c635a8dc309893c26362863096e73a6c467887d1e1121ae38487010eed0e562d585a914d228fc24883950e121ee60da859a8bcf10fc31d886a872b16ac2e28a5d0b962a243a483948a37162423f847b09750e560da87870b5216ac51f849103761e4448c891503a6395c2e2859b0372172452e87010a36165c52785691f5628b474d88cf11a621a43dc85430bce13246338c4718622dcc1ca853b115143be2d28a72a1db35a40858718a1d7157c09e50e9957e42b27c1d0a30251043e0878f82a1cf01ec065809aa1cb1ab430b4285850a1a4a871c1eb0429438601784650f854096812809aa1bf11d403b50dd80fe41ca866c02901b6050c0c8803b219937ae3b687731bd5436e0d09072a1b306dc0f350d783963dda86ac4e703723d92869c4b50151434623a81650a9e17ac2c44b1780fa035c58b90b0a19f3e2c3ea8f4ca0b70c5c82d50cd8f860a8e3f4812885330a6433f82a2a1973e4c22250c980423dd2863c75b0cb943167a5904ca18705942704fc5803e08941818fc4a183183c32e404d809a075a85fc47d08710cce1048333041942f60b387750906163285dc0e7015142e60738dc2a16f107c2388434a16b12d428c50b388f61622858c0d7094e026a857c4a9013542b603e809a9673050c0c88b39025542ae1268076a153051411c90a7825242961b890a3905e1faa850c07b019602da84fc6510d461b9284ecfa70279426e0ea8e4f06e142661a783570e31425e23a8450a12b07147d24f0d8102037c0544349837a3c321a0c34906821c626e7c2471b9d424e23f85ef0b1d232e04188caa0b3040482c4f8b807e3e2a848c73505f2379a847c00b002201da64acc9502350cb66f5811a863f0cb418f8718a11b070483e508b8956026a844c06b00de1642843c421086d421645388910c49420e08e8c95992a37aa197c24d0cb90c8608e8321065e1c62840c6cf0c6541fe1938dd6810f02140438692a0fb154c786507b88fe056c2a98588a0f3183c21b4f7588fa3dd283bc2ad0169404611d9010a0eb1ffc0ea50738992)) (q (ReplayFast.packedGroup 6 0x38928acc1ef0539455e28791558d4e124426051538c7235fa8a8c5af1481453e3b185330c0545362458886822304e42948110a297191c7c44e198e0e0bfc1f98e1902f22acc0ba8e1c9bdf1d746f75149961a13b2285c4c10a16130a367c6cf0c611e1639387850a3a448a8a3c16d14d51ab635684bea28b1c042cd51438b4a29aa8a0c6390856366a89fc74f0c6144f602280470c6d44ee0f78224a27316c451051378b5e287289ac9af03ad40960b581ac9e6f01f4069902490b73cdc094404d81f20524026484190b6210421851238bea448a12fc26304be009277fc7351dfd3c8e1fc8f229c0b1d6c70251338d36180a33ac87d0ce944c62fa86bb110d24de49b8334a25f149438c512d8d76226a6bfc7211afd38e680883011c7143ee39090faa2571b5424b8692a25310e4262512784460d726bfc7451afd44962db8fe8a2471d2c454512184260d9c1ae511f82460d8221ac47b0869152621f85491181447601a80310531446e0b68a68a233007401081829ddb1d14776450b8a1610e288bc48d09814456010818c821f043c0c64dd18d4e3742889c75912a9444607480aaa21f1a84443510d82be3dea885c48b0b2912e625884b90d25442604380a8a20f03a405751058cee1a1425d4d7d87e235f2881c021023d4406043900ea1f71d142b58766889b011c2268024a1ef0bfc70689ab047e0892878c0eb10d53ab6343868b0d223ab27d1c2231f453c8e3ad8f22a1df024404184c0a1cb0a7c7868efca1bb0b2c72c82d29c6338c4112503d844a0d6a800c7890a3e229a7dfc61b200208227acc26107ee0ec2056c0830159367617c8fbf020236747ac83389f7f0be47df820b00e2091481e50db85d2434e35486e89c0b1b143738e0512a943360ac813ca183088c3ad8f8906ba18e41b38764a12703fc09e4dbd8d2e1c9430245118a2236f2848cebf1e7f22f43368f3e9c6b38d4749508584ae1aa4349507d88ee1142705cd891c163c420d4c6c1016606a470947b18df61ec283dc3b520f53afe75f8e1295c314545704fcb85e60ed47e5507b85e6094c1cc8837106a204c410872d03f626c418d82d506ce104a83cc5f521093ec632c8fb0985f17a4617432182be0c827cec14b1f393db62fb8f6c9bdf1e4c6f74db182a636c2636c46f18d90b460ce82d0967303ec59c507381a2436a7e2ce2f1f892dce3a08b729f5303ec86642a980fe0aa2338c14f1f510e5e33883969ed711e47b54937847624da29dc3750a7541ae0a5906aa0df034486e505381a241ca817c14720dd0276068809c9fd3126c87741fd845207f26f9c6a91be53dbe0658f6e842f08bc10b48978e86225a6dfc2471b7d35de26f8d7698fb091c63e4f7d848e3df27f0c16521253eee2f4907a9f5f11f483c4f9782be3e5a7abc3791ead230635d88c09f571a8c7f04f7388e63dca7a1c2431e8521563a38854915b050445648a3847a228a44fc753113d04860ae8120911f00cc44749f1878627c2586c08116193d560ae8f7a809700e4025445988e2116206fc0df205d3aee23d8ee68cf711c475d44fb8cf613ea6f8c4711be1378601a8de09e971b5405e82d2913b0bf444e4f3f9b460e6232fc65f0cce3d7a103c2f706ea081a79ec6510e662162778c0b30d860f6470988d11bf6214c159867309a13b3e2418590831309240c44ec38486082272ec43521ca10e26ecc0eb015d373623984d708ad36fe23e90c09b631d841b84d77839639ba6bac2091de2082a30bc7330c2d023607180c320a602326acc0e509be07147484cc98daa13b265fc47d1ea931f6307820c98db08e4634c1530e09319635486e698c303a44354c5d81c6356262ccd7709f10006000800302e530be26b854f1f5e163a5fac19320992fa633b8687053510862108434972f146c53085ab14d12e161258db0811f02440478692930703ac869489d85f60092419c02304151ebe26f877d81ca14623aac6c9091a1d3635386928c5b0adc2e3c0e315cd14ee17b8fe88a5f1c04384877a897b11cc22942d19e4203ec7a542c985a21a1c16443f584ae0b74305829e87c723543d543a18b3614942ec430d8f2212dc0418e57010d0806325877e834b43c425d410d872a04341d0830d1c7e146c7698a6111fe29cc87a81a5040229c41f181e709c212f407080ef0a7643bc7c784ed07ea17621f1d0f50a5e166c0b587911392074c0b1862d0eaa1d342e390ef0ef60ecc1f18e5c8b8f36fc3a685c713f6291c4198a2507c6260a3aac16300d643cc3c889c91c7e18b46df874d0b8e1dec4fd80c5148e1ccc059843918d630c429b8c748a5f23fc38087090a5612f40b1877a897b38fc76981e709c203bc25e4201821a069453983a10a3629841ca830d14aa15ac87a8791040214bc316c5d90a064402297c3e9130508067dd81e702ae1a9c52a879113921c24383859b1f56291c2ec86c70f5e1d543498a6f09c631b20d2c10d14e643d41d0851b14c20e5418685250b86166c53a816b0b82291c35f852f14e21d043d288d30ff208040d2875d0ac906964e488ff1c7e3b4c0e9812302ae069c0d281e709c20f441ec80b101de03b4260860b13f508062e18a750a4a17042cd87911c7e157c2ae877d0f2223fc47d853b01ce020c6e186b5097611646f8841f0bee22740bf8dd904b600943168305040207da44ec5f702d6) (ReplayFast.packedGroup 6 0x107c21b49538d521b2c4a951eb833a1fca8f4c0d31ca138e635f8e38a2d71b148b54ff38dce12ec31c8ff2a3cf17cc34c91e0a3cb0ba48f1c6a91bf947863c586c104aa221a872c25721c9477e1c18ae0a3bb141c72451db817a0fac16e86d51df9476617083eb1c1d475e12b86cb05be0b2a335c66b0b29473628791cca3ab1a946fe4923810e248a55ac6c90d4e2ad28e9c6a510e1474635f8e12a39f436c372864f15c1472e36091caa39b1a9c724427f84fe0a3434951cb8d7e2b42166c257223a1aa43658e4910e20a6c166824715c12a4e28786ea8eb319343ac86c5089218c2547ca8f1e322a4a8e4c5a51445471e0598ef4a38b197c75f4ef7891a3bda8e1c7390f3d46ee00991baa3831aa43724aed8d8a2bb28dfc6c51d8946ee02e811ca373058c0f351a1808601040e8510f8b221592752c2dd1d4937ce1228be91be53efe00f81829f7b0eec75f4f059eca35642604aed8d462bb2767c25515953a9612b8fbc9c73121c8874be58a3a15ac5f288a891f31c84752483b9ade11342b28ecf0c61186e39b861b1c723efa093c1271e0919061708816824f049c41d851f21fe29d48dc8a110e4223f447c91a114da46ec1d983cb0c82278a8dec2e9102d46ee7ed8126a373049c8dbc73907921e7a8dac491097546ce2a9835ea36337841b051af902226c2367c75b0d9d42ee04190ba9b3b0f746ce51ad85aa46ae1b38418a3531cdc73851a79ade15928d0ceaf024d20ee8d0919914c220ec7824d1787b2345a782c1271fb60f045124ef78d92140c8a48459097520ee41d81271ddb0f2c7ed483b824e1a947828fdb0f360ecc380883a903f0bcc12981fb073e207c18e483b8e821e1c2f9872111f223f44f18a111dda094c34d81fb05e6147452a85c1148e1afc41d84850922226c51b88831ded20ee2e08a470d7e17142cd89c902d60f5c41d839ea3471b143ad8ec49c930b8472451a1824e3abc53651418ad61474390886310fa450429e518385e61d047afc3d50d8209547af5141a28235fa8c0c5251b2d42461f38e0c9ddb0ed432042cf8d220b3a37cc6991dee377c0fc863917d21b92320c2f304a61d043c385f30d3607ec3e286f90fa2204c4128e631e2e26c413e831b0732190431f80d506d20f5416c4ecb81620b4a73ecda3110539ce17b837506b92bb632386e495971b0c243889a90c3074c20c482985d2105a218c98f025d049e5398acb07ba2b2c87f8721024e29d43a0843114ea28948488a10903b1a1c14f41279596049c218c3e71391049e87f8acb14ea1d041e883e5103a218445889fb144a2b2c1e887410d82384c46987f9119e21a42d78375031e0bdc1848b9721fe28dc248843114aa43ec0938d7e886314943ae85c10b36291c0b580b3086120766b88e130d8227ea266c4ef099910c657688ba824f08e43a2856b0a3a1c842ec8eed0a8639cc263812708c60dac7ce8827105214f4423881d083a110c31d843095db39f40d64acb972e46645768acb1b3a0bfc4e48a111fd6460c4f183c30d3e0eec6cdc6c116e52b2e5769199172e3b2c5659181144a0f546cd85af1e9228dc4f18a1113f60edc74a8a6d0bee374a8c0ca251d962bb48cc8b971b363d241ba91a09b3722f46b88e9b139217245234d5d8d46366a565c75f1d9615ac5658d5c9d972b2c52a4e318d520a72576d199172e2bb471883d90f2243d447f83c3092239540c0817f230138c67188aed23323fac4f18a1123463622718caed1b3b3b2c17f9193077a0dd47708de90df61d6c1d483ab1b3a19fc19c8e3116fe0d6a576d1992352466439087411596469c576856b0ebe35762c38d5ca34f46648d391a987ae28928d3d19906ea46845128f4923471d047794afd9ae21ea2576cafd21222bb2565cb971596468a8d2c6b505ba0a728d1c5c513912b2e8cc8741172e2b2c8d191a4a30323ec1e18e1d230146962e08a4714223fac6f189e3119a1edc6c451a38eba464c565ca2523321d04390909114221d745cb82f706ea0d742e0837523320f5c3908acb234304344f183c70829467e10f90dca33b18ec42a4acb8e820ee434f8ebf15961ae435f82231655466e354829ea25b17d48965199a1fe29d28cbc63b1e2d189635c8624a1230f5c1db82f30cbe42447da51959afa0ea411251939fd60bfc1de8375126f43e41ae8b7f126d3b163a2856b0a3a21a443e85431d8a35fa7a4c3b91e91464612b82dd1f45463e07c8f9c9ed303840604f1d87a63c72180c3011ed146366ec91070dd1462e51b842f14d92b2e3a08acb1d7d46261918718a30f00d4019833ca12705548494aef885e2bba21dcfd3087611e4371518584ae1aa416f90e4a30705f47ac51818d4e390a8bfc6c90a061b9a12fce5704be166a8bec75b12a945262819149222d45ee6868cd3032233c28bcc23b04492b2e3608acaa2ef14cc3b14dd38f221b2c6e94acb8d7e2b2a721c6cb1c8545d66aa8d4f0a6e325a842c6cb210945ce23d8590a2e306040bf8e1ca2a721f48a9516f8a1a10e273ec1231cf945b61d28692a2d7191c373425f8a5614b412f8692a22f1a9c2819116a2d3140c24684bea2cb048c8b2516788f210ea8b2c3671a85216e07b814110b5457e2b5915e9f8302547e0516388f610ea8b0c037006a186a8afc43f0a85457628e8eeca2b7095c77e90dd1eca4562712d0dd043e)))) (q (q (q (ReplayFast.packedGroup 6 0x2a0437d873901462aac54888cf0b561d0443e8de50c723b1452e8f19149d2ade3a08a290d8a3b1431986311f122bfc109843d158e3c647788afa9523028c3a08e5b0f523c441eb8a290b561ce45728ac6951f2a3c5484aab8b562a9639c89d0953b1d2452d40a3956e16ac05148b587a60e72051c735014643fc5434125a37a2ae2051caab0dfe1bf439a8125014622d454e8b2d0eaa12342818abd0d4e1cec37d8acf15be2b5c1f38aa5244e12ea56bc6fb0e6a1cec35386ff0dfa1d54281848d159e1b247398ad708b2158c8b491010dcd2b5e37d8e7303ea13b4045919304d12b3e36482e107ca1b9c7398563058a13b254ec735024a2aac05188b5153a2b7c5728e5b16952a7639a81251556028c45a86bf1b3a2c143d5c3d50f5522d645a8ab90e6a2b6c8e68acf0d821c0c56b8a9d1c261d245934adba39a2b3c1ea8af895af1cd48e68acf156e3c543a48b210b622bf255cd1cd0a1e1a9c39d86ff0dfa1b243aa88170b7e0bbc7568459220245a245acab92402143c353873b0e6a1c0437f91cd242a12442d88d9509762b5c87788b5166a210c3628b011ba12ae655b8adb0b4a2ae256dc3d10d4e143c3808d950922130425d85b70e762b6c6df8c610dd536fe88c90be96031a1c13486e3004642fa56dc6a70a1e36548778491098237a4807868710f52ae639a91cd15b60f544218b0081472aac55c850f0d4e1cd417483c721b60c7c37592210d0e1a1436281e5053e36fc05181a495b30f9c707431f8e761cd438086ff0dfa1bec35482e9223a106c18f8381070648845f48ae10a2a1b9489e865c8df31aa417483c70df10ca60f083289223094c1eb839c921b0f1c1748f0b2441049639a8a710a162adc4688ad90b5e234c3fc87d10d2e1cd438d870114ce28f448689110b6616dc73386a70922143c6ca91cd1c56273c3a484bb1e0a05ac500842b07b202cc3038603035231cc0d6823308da036c0928b149ea31eac3d4866d1ea1477e35482e9078e477a913c503091a1b24353850b0e761c6c37f86fd0856116427685c70dce18e478880592265489632e86eaa447121c8f388d11e2148863548be90dd13d863c386bf090e3d82443c69b110d487e1098b0e926f1c0c37d837507ca24da90acad90e6a299a7fec3bd1ff9447e1ba84129d131c0c8b24e678b62296a715c73514992c9e8b28b2095f3367457c4afd8b4a2c9a56cc5a5156d2ae639a8a708a931d2c2a44aab95562ade39c873515092aae39a8a8b8b5e28f2194c3eb065238aa285c7350a161cec53c49e58d963742285ce67243a279439d89fd0a1622f46b88ad90e82292636087a48a17142c39d8e670b4a298c4f285b10b6e16cc5458d9d144d142e733873b1d12367428548438df6457a285ce670b5e1cec51c86b50b6e1cec7338ad913ca16bc51c85b10e0216cc5138d9509223fa428580830306041c3a087030df6272c4fe8a4914ae0f640598afd117643ec109884295172b643a08e670e761c0c37d8f4915562a2c55b8ab901663c4445d88cf042621a41ba911f22b92bf657e88b093cb2794572c37507ca486256cd215024e2b9456c52198e061bec89352178a0e1baa7fec3e11ff9457e1ee919293cb27941ee89e50df6464a4f2c73b13ca29da760cea71d8127964f2873b144d279639d915f13ca485c733873b07aa38cc4678869243248762d58126a2bf457c53e521ba17e1baa90cc7430b62295c2d9851d0ad6150c21f8a48a42f399c39d8e88a2bf48540938ae59cce1cec2da8e8895c70ef41d549e58e76279457190ff15c92b8e36989e515b31cec53e4ad5a3ae1aa416f82190dca1ba4240865c959b1a9c72149e5959a1cec56a89e51dc2289a4f2ce670e762b6457188cd0f6e3d242d786ff1472298c6e989e495c738cc53b4ad98b4a399a56acacd242a049c733873b0b4a3b8456a8a2707ae272a56ac5b714c50ca619482e11c1d2b3690a81270e762b8c39d8e670e82169472d8ad9119e21a42d885b315aa2b3428e915ea42b16ac73352138aa6161a8b2c375212142ae38d86fb10d221f42a291650ecd399e39c873b14f5210e1b383608c87210c3214ac188ea115216cc2d9046a08dc3b246158d46194484f8ac10c2a1b8c7338778821f023c0874e8d890242aa1f7c3ef1d1948461bf87530ef5483e098837d06bd48363a087a49f231c643b9859090171f9c4058f90a41701ec05a5209851e3182903c7310f35481669f8c8f0a6e34e208cc15d0231480e2468503097539b63538f590e2a39b4721427b812a09ea43dc6a710f537ce244888685cb0b946f951978d36465a721c7931c8544ae3c8912a9ba31e446e84db1847236c2839c07f20e50aa606782a8a2d71a8c8b54ea5878e3a92900c74923a146461f291909e571cac79546258e8e18928b4c6a722d138663458e189bbf1cac6ef4f178d363c5a734c7251cd1222634d8f1703f622228efc41b0dd20e048ef51ff85c2104a715c3eb1c5547f623f85188f631a9c363850f1c2a39c437483ff0f613f1e12a8fc69f1f143c26084c51f1e123c85f8e0290f7143c3744879a1b6403a337c87910f622a4731866f073d47ee2d48a08a3f328242d78a18a3ef28242d18a0ea3eb0ed456151618bf21b14373808705d2403a355c6ab22c147ce2998c9aa3d701fc8f54f3581ee3cd28f8c255073147be31c8dbca3db) (ReplayFast.packedGroup 6 0x291224cd0630fd50c7e1f9831e8653069c051850b024a23343db85ab024e3a541d983e706ea078420a431f8e361c0c24c41258652069c05187410e761cd439c86ff0dfa1bec09286a70c6a0c7c594848d0a061d547448b3307ce2b3c5558add119e292218fc1a70e0645940d387391086225c59783e7063d225e2e481a69087028c0d385b7024e1d0442186391bca22c46b887a50d82172444b484386521bec05181a70e821ce442191bf119e1e943608ab5112f1ce45728ad0908717245914635824a0ca40d387010df618d41f390f90382365231ac50b014618d409387410d7e1e94467887d1bca18ec0d387390e061bec5a091bf108518d60d387390e0616dc31a8843a2ca2cca31ac1a7065216dc39c91cd15ba26644cb850f0d7e1a9c05187410f0e142c38186fb0ad614742f38b410d8a15cc32690db10f618e455d82ef1cf218d44688e1307a2483a31ac69b0be61c6c37f86fd0fa23714899848508561a4c76484be824b0ca431a80a30e7216740938125149d18d60d380a30e7218d42ce81270b7a297231ac50b014615ac28f86bf0bce0ca40d3873b0e721bfc37e83950b3a049c48a891915021b1435391df10f644047c744999c1a0d9c3b385bd10610ca60d388970652078405187410e721c0c37d916507ce0dd44218e730c6a383c10983b305aa23e4501849911a62bfa24cc7390146225c0d383290e0645940f086350df60f9c87c8123076623e450186c10e8212648ae48f9834e028c3a0850b0d2e169474a8b7311861afc3608aab1592172456948d387aa2ae244bc0a3024e16ac05181270e72211e2d48a3e906315c4093463587ce0dd420a45758d3637121c8c56b0a3a179a0d3cd9d0722069c39c8a2c873b1a5c3a0839c8ae71b147014391834e1bec1c8857322be28a22b9c0a30a161a5c3a0871b073b18ec1ce8e5a863f396c18f88ce885b1b14889863104262a421cec8d1119e1f4443e914e8723028c0d38635024e1d0437d8ae50722457c2d9839d0f4a233c37d915f01461b147629138873b1afc3608ac4872316940d3884314450c7e43e8e090146142c38186fb233a448444b41a7814618d409387410a161ce437d831f0722069c54a83e515ca39cc55482130c761ae43118891110223e48e68a98834f0e4418f81a7014618d409387410a161a5c74a8b73118a230c45e86b90d7e1f446b887a907a221f4051850b0e761cd4184871b0df639cc87c8aab16fe0e745478ae515360b8490b439d8d2e18e42b18dbd0eca1d8c30182310ae615d4216853706d6209c423844119390e460d380a30e82142c1eb83911de63a521c8c31f07ae028c3a0850b0e721bec50183e515ca39cc54082130c761ae43118e1f1c250c7e0d380a30c6a049c3a0850b0be61ce438086c104aa0f5470988cd1b061edc1ce816b1d2a0c7c88d8d95147e1a647b08a9e863f142c05181a70e820f543608e13119a1edc74a8aa48357053c0ed8e4f06d5069e1c880a30e8224dc78a88d10356069c2b587390a1618d4093831f121a17cc380883103a6234c4f5869b23c229742428a8d02d6166c88d4a8d835216e452748d3814618d4093831f035620c40e983910e8224dc78a88d30ff2069c2b587390d5237f452e8a4f0b62446c6dd49378e720c7c1d98937140520c61d986f986ea106a0d3c1a703570b8417482d507221ce40518635024e0c7c486874114063f1c78a88d11bf63b7452781250b6620c20d3c0a30c6a049c1c887390a160c7c48683b30e821c6c38186fb154204948e6887b23961b147098ab711a2233c4698a8d112a21a43fc8367233a106c10981d306c2048c0d3915d035605b437c8a5c957b1b14354911d239d2a861c887390a16028c31a8127063e0ecc51f89370b46280c5349223153f16cc5274a8d8e8218ec35c8fd90ed11be639c81250b622ca40598adc87230c7c39c80a30c6a049c48683b30e820c2438d8937152a1b0412a8e13119e233443188691c4e2af437b83910df22a64353850f024a2a7c546910b15452a3624885b109762a84215856b22ba216c29e46f981461d043608e1311a21f4428587390e361bec37c88f91e56377c5468aa904de18e4362921f0c652af605187410f0e142c2f987390e3622a4800851d154616c455049378e761cd457283e50d962b5449b490d87660f441ea83d7152a0dd48ff431f8766028c1c68635024e1e8c1dc831f07a20f5c4dc8bcf0d520ba436591cd21c90c7e05187410f5223443e8871b0a161a5c1d98635024e2af448685ed063d2af605185af0772169431a812713c20e3439d870113b64494353850f092236547c784bb18c2486a55cc255161d2aae051856b0a3a42aa31acd9d0c692a4621e8ef08c6b2aac54888cf0b5618d4051850b10fa1d046f2863b0c721ce455b8f8914052ade39c8a808c6b2aac37d873901462a44467850b0b561d0443e85711bca18e431d8ab707ae1c6c3b3836711a61fe446888531bf617743d187030d82095455c84c70b3a02cc76c82b3042618d43198b4116360d842488abc8c6b131c1b38aab0bba1e8c39c87030df61a1431a8b4106c22af60919025074118d61b38aab0e061bec31a843d06c2133c09185e303552ae628580a315562a44467887d0e82379431d85ab0e722ae436286c9165d2ae6051850b15562a44467887d0e82379431d85ab0e72)) (q (ReplayFast.packedGroup 6 0x28ba558cab1161247d457a4d6f97222e6430f8b9296fb2df44f64d65951216ac53a417982f23d624dac327136934ae6018beb0c022eea0bcc17502f2387264ec15116292df651783b915112db678b8e7d1f952d4e8478dc2969f11ac27e4b4b8906092c4644ae98d0219e420486e495632ac41dd83b915d12d1e34086790dd12d0e8098b88968309041124b378906232259ac9950e0e1c541af835d02ae1a042fb86790bf21ba4372848101de09047d8865c966317e42fe8b3082230b840884b3185da0b841124b2f87ca0b8420c4b2d8e0e1bfc3bd4b2b878e106a594c5f70bfa00d41218e870415228e38387150bf217f41af88a31ec52c9e33c86ff0f352c9618b8f9c9647072c8334af38dfe2162559c0d9035526ae383871506be3d8c1f2894b848238ba47ac5f70bfa0a24477c243041520ee0838b7c899b1b2c266461b890223222b1ca8714fa18ec54143f38cfe1a1c372426781a608ce0a481d482231b2c69540279c7626ac49b861b04ce0bfc09d8f23004e38641f98e450eba2acc3c982330756173420585bd03a2030c03785631d2e04422b1c2211ade1d747c885628467186c0ba82328ceb326464782ab186108ce01389ab04421d7417f83f3156635bc09d85bd004a158c1338f23046620ec2c886851295099e013875d05fe0fcc5598e45135604ec0b3826702f205d42b1461b93560fcc722823f232a0f0433a861b0b8a23bc2e7914291df173c33a861b151119d611987270e4224dc3978af28c37186c17f83f30eba483c1f98e45135608fc8ca84090cea084c31c88551c12233c72d467587e639144d5823f05fe009c3ae8ab30b8a1bac5708b968c4b11fc73f461b95020bfc1f989ab1c8a08fc8ca83b30466009c1b3875d156617147f5920f0812186c46188bd10fa35c453f87410eca18e43758ae10b9a2bfc59585a11649186e3cb869f13cd113e72d8e1f0c49099e1f98e4502be059c01389ab047e1d7417f8ab302760ec4227811104ce158a093c12714e1158e3ae8221089a469a227cf5904ca089218fc0230442114a119c3f306fe3912013c5c511ea009c2d28914804f361c46f80271fd6236a013c93707e639141bf8feb001a26ac11f82250b9e0194031803700d2171409d875d04a2009c1d98e010cfe08cc48a8d9f0c362c9c227891d11ea243c47789010f0e1b043a0848b0be61a6c33a831e84670eec7304027964624dc1f98e4506fe3fac00689ab047e089401b813b031e1d7429f83c11ff619fc30d8d9f164e158c2278063006600c4013800b006a00dc061804b18c6325c6618d1b1a9e30846ab80cb028222b411984691d312c9e380806500d215942de8590964717142de8b969643178c2f08d64963f225442a4b1d8cb2196c03b4b1b8ea21642582c6c9008e01042468e2296031d0c6c74aff8d7e483257ec05d00c2163257dc64b227d133635482df1cee1ba405884cc95f300d46e74af18042114217cc2f91ff92b9615b8ae683530f640d44ae3815202bc35480868fe7051c3f94adf808e437a56ec2f915c52b6e1eb8f6095af08d45784ad584263b2a569c15920e12b461dc825307aa2b3e360863695930f2c70a4ac78d3e3ef2562c3e7241d2b0e6c2839e957738cc70f8854957311cc22a4ab7878e447a555c7491c252aa6378879695371d2c54d4aa59f963614900492384aa3b745b68d72835f06bc1cf48b584aa22d2464c5f90bee1972377c791124518de46486370de23d7231bce130dde2322319c6cd0449109631b8633084a41f2182c24704150996182826507612a8604380a6953f0bfc0518375077a0cda43accc3032e318a335cd7110ea14843358e1695371aec7034a998e8e3c6a54ac24106b520ee17f813b0eba43dc907883a95231e448974a8f87ae384a546c65f238a3cfc3cb4997814600d4019833a926f0bdc8b245e78d76179a486cc5f1982065c67d40a3a1fe028a47cc63b118122de78086f70b291fde0b6848b1b761fdc7138d830b2a1bdc6e542798e8a10fc35d82788e7322f474a47358e8a37522bac5f30ae9180e24886a721b61ba425f8085201d04963c58ece81470494051915111f1028e092873901462a22285c1f104d10e461e892188147028c49b83910856210c90e43918146243449b83910d221a1c3538735024a028c28587390e36143c2d884c10c062cdc43d8d7f050222dc56187d12265180e2d88735024a028c285871b0c0524de0928739126e450c5a346b78d4e445c1438ef6872323e409291430dfe1bf43aa80a31ba21adc3628391121b487447c43918e6a0494051850b0e721c6c2d8884308560e44301c6970c061f4445b8d7f14bd0e465988b5307222cda421c6a70a1e46d239dc281201d1cd639d850b11f2028c31d81250e6a16bc58e47358e7623e42d787348e771cec28588f9014618ec092890d11f2028c31c88428e7718e42b9873a926f169447c473b8e7623e428580a30c7604942d28b42921b16ac5a7473b8146142c092863b15061bec31c873b1e11234e3a28eb08e771cec22c84910c721bf435388d311f2143c90e80a291f3049439c8a8891a7458425f4897836243f2421c5ab0ae6049a39ac1251fea1ce48a88b1e8caf0f5c1dc8ebe8653169452942798c76195a0d3c27d01aa09e2092c0a3024a48740d385b701461d0409283290f4a1afc2d286358b7e) (ReplayFast.packedGroup 6 0x1bfc37e8d890b5a276450e86a905d2212c2e4850313e226fc7f980591e2110b60fe851b14490d960fe8a25085a28841b28a2b0ada1e64514871b06ca28ac87f8a2f085a28843a481fd144a15b457f88cf10fa1d8c31c87671f1227c41b388690e061bec36289550c62084c21e8ef10a8e26fc09183e706bd10b60fe8a2504f212f43cc8a2921fe28bc38d87030df61d0457f88cf10fa1d9c3b183670c723e2484889f1085a26fa3ccc1fd144a43fc517871b0e8e0d945158aff0c03233c43e87630c76289c28dc73704d912f60fe8a25097a09e613c8a2a897b07f441843af8b3a288a1b2c1fd144a09e6398826d8b5628b20fec1fd145e09b451685b514461ec42d18a1c84db07f451785a50b6a288a0fec1fd14561cc451691c903fa28ac3988a2d075e2764174826d06ca1baa136c1fd14561cc45168279144209b450f83af13b20ba43548db9145210fc28e87490ee21c441b28e4913e216dc78a89be875f07f4515826d143e028c5038731145a1ccc5138279144209ac0fd83bb079e0d941d7864b0cb23f545148457087e34621d7c6eb11d2239c17682ef05c208444a289f10efe16dc2018d17137d09b63988a2d0b4a09b21b2c50f226d0cf61f3841684f316942d88a2284db16cc51141fd8e821bec1368a210ad607f45138737145a169451185b3143e378c46788691d6210fc8df8a2883fb1d7c051871b0bfe1cf40fe86c90d8a287c13c8a2884db1e1c2dc85b1143e288c57f85a50916168c4688a2d143a1cdc5138eed0be6276434d8dc5239a27c210bd0c113e107f639b8a271dda276434d80a3140e07ec3c386a50be61bfc37e81fd0dd21b946fe887b0a2e18e47ea8a1f143a10ec5718ddf0d7e121c2178883182e344c136889a83fb1cdc5138eed13b21a6c0518a0703f61a943d083b30dfe1bf416a8aa105c23e3c3cc8a1d04a22fb4795416f8a36298209bcbeb08562d0a09ac53916f103d626b84bc80ab1c1c38980550ac902ee344867909850156239901680a305740f3404980aa2fac06980cd1796012481a8b550dc236ec5b58b5f026a2d9420e861f00a22d646ac8b5b01f6064405d80f5088a3e4c80e40f5826a2d9429f854116d217a423f8fb281770124069805116b2015481a80cd16aa2f2c6dd8b5f0dc22dac09a8b650c3e35645ad819101762fac20e804101922d5c07a854116d211fc0b740f5a19622b2028c0d300922f2c81a86e116d603345aa8dbb16be04d45b2861f0176010441d805081772fac2fb85f9006a267c3008b5c80a3034c0248b5b179603345aa90350192014447a804901a62f2c0668b551b762d7c5ae8beb206a1b845b58601026a2d9430f85f70bf203d45b1819503962a9a028cb5b1b762d7c3708b6b0d161c545b083af00a202ec5b180f5857e35da05dc5f9071e065451489bf0c3e02ec25e8b6480a336ec5af86e116d601042fc8b3d16c60e3c0ca88e7145226fc70e861f026e2ae45b240499796036c064868b0e2a17dc2fe86ff00623d0c0248b6f12962edc02080811b762f645e1805103fa2e8c1d780f51baa2cf419e8b8317c60c641c7819503962a5a0fec5fd0bee3d0c5db8949170607f41358c6081eb01245e58b6f1b760324383871506ca020415f8e2280a3036c02485fd179617dc7a18bb716de36ec5e181eb008200c40408e1d01ea252c02880530192200c40287df042e3e645ca421797b200c46ea8b830632045a024c0cd00922dd20b7c189114504d626d84bc809335640208031010238745e58dbb0dc217f42fb8f430092032438a8b9d09be396406182a511661f6c25e813501ea2fac34487130bf22e345c78b91172635bc0f5841d042e28a42cd816f101112f62fc85fb09791f6e5e580810192137c06182a5173a01040188e1d01ea36ec37085fd0bee3d0c028805317322f1c5dc8dd5170e2ecc08b87db100e438a5d9cb870bfa17dc7a18bb906322f4c2048bda967b072415f80be82df2fac01785f70bf207ac30087b302de2cf25cecb9d031e3dda5cec08101922e7426f80c2973f10742204b9d8bfa2f2c2fb8f43010201040188e1d1b76014c1528bb50fd62ecc4068b9f21c62e725dac0f500a204a25d9cbcb057e0a9404080a71b7617f42fb8f4300a61fac41e880d176639fc5da90e317812ece5df90e3176539fe1c783da979703645e54e7d88be1f0a733c4630f8536666cc90468387038c0e14e4fa1d21ef204fc7c9013d391654085a514c937560218dd49c5f064c8374bd1829e2f425fac193226a2fd25b7c0db16dd388e0e780be86530ca452e4bf197ee13245f84e0782823cd25f5cbeb1c0e388c7154c6988c231a2715c6810cf21b8a711c4791dcd38662f481b501de38360b281e69c13039c0f34e078bee17ec85f4aa38b4616bc5514e038e0e1c4c700c043008e15926f4c47f0b110dbe116836e965b102c596458f88fe163a6eac0ff1c3937462fb85f92065373e8218dc2964703fc5914dbf80323e6a55cc5f90bf62ae26dec8310aed36ee11e82bb1c5d367e0a5905a9b3b01ec04c41c3857e070a6c7c0db03ad2cc61498b0c929702040534215845a085230dc6810cf22cc430d894b0dc9186e59a867910e23924120861a966b0b8433c86ff06fe0f9420c879b166905e60bc80450d021a2c1fb8e8302f31c540bc4d73a28e274a584c7fb03a92bd650d8a89076e))) (q (q (ReplayFast.packedGroup 6 0x11c02188b291bf3abc48c48b38a4a1d442b248ab8e823fbc6f1485780b600446e1480fa01e45aa405c34f0e31202627584e50d25200e0e6813c8f830a9c115880a8677028c19d415982b2042c7bc47a78c9e25f23a6cdb3018a030428c808b0d961d323b9c00b1d191db687a8a728e7f00a47274731819a2fd2220cc1f185a1d8461540058fae211405b800508811aae0db90ec8caf136c060452782c211ec2c885890ee61db43ba8deb06423e5c2938e5c8c4337640548291010d14de3ae85650276175a298c62110ae132a1afc35b1e060d7a25fc0d321590ebe0b083ae89470dc4851812e862303947c342af828e04aa13bc261059509d63598299053e07c41064269801601dc0c4824b0ef101a635186510c2d018e0058043169900de32686e2801743fc00540358eae3f42019cd35183a09dc68a40318e5a3be2005c00b1239003e35286e8801701a448a800b001e1f040348033006246dc01b803504e2308460683c111c607ec18b88b3183e0f541fe8c22806b003c0058037236e1f041288031006a306413a88e3006a346c1e086ab0f821b0448088e700c60f5417987a7001a1cc439f8b4880c71f044739183121d00de01880351d1d002e00583b31fb601a448a400b80d2002c48a400d85e63d7a005c657001e00cc01a80370d56002c6c5879f17ba346c64b8d4f0e3600340fd842f156500363c3895113460c5c18887410a6e14c47a9400b8f821b0400782510cae1aac03483c10016254445983d51f960bcc41b8f5f1bf61d043a382af1346200c4cf400b8f0e1f04360800f04a2195c1e08031006a00dc34d800b101e238c0fd88091832128c68f400b80c60034005800f04d61e1c3e086c104a2195c35283c104d21e34471869b006200d401b81fb101234545dd84851dbe12fa407c7c104a21b044a7895f13620f543d3880e801f01a40078fdb006200d44558932914b1cc43ce400f80d2237c49986a9114a003c4d948a580d200c401a88eb114a2592475c74107661f040348f5f05e60f1c4ad48df879646dc35283b30f821b0449283c1124e0f5412a82f3115e3d7c41b87410e8e37ec4988e35125d236e1db878387aa1e0a3e0c06311bd1e663628afa8f0709545674637877218da034c79500d2003c35385af11d50a861ea8aa480d30a840348741121d0a864668d830f6e16bc150865700c624ec4a780671b12257c7f58928854316ac740812680d316bc5248063006200dc4a3893b22d22bfc49e406787aa3c4a031c97300c600c401b85af0b5614e429a88fb11d613142f48d6080cb0dfc3bf406392e60a8454b8063071a01941dc878304d625cc3ca83cf00cd01965f988da80c7018c3cc88e680c72a5c4b9806303f616bc0324067806600c4605827105c23232032c9730f2a0a8401b87c1001e1a9c4b7406393020194031806700d239824c0cee111cd25ee6d18d7107ae3d424b9c915129a0a824abc213163d255605183850ef125363529206925709841f88fa29007084c74945478e9e192c3bb42a1929a255415088030e3a00c401b8547073a22f46b88aff125618e47c4898522d216bc4b9492b92aa0a8440187410a8e230c43e88c50fa2253438e892b22ee44ca4a6c9550a8e22f46b88e5b100625541508547117a35c457f88c310fa1c743a089570c721d8c4a686a3229626148ee8830929b200c4aa8547117a35c44ab863915fe230c43e899f130235fc71e898a8a8f0a84495869f10061c743cb83b31afa151c4a64957806a00dc7c4899f0d4618623ccc79911b524ae4ab8bf3054216940188037125224ac4bbc49120a9255e2d782a090070a840188035100624c412b82dd053a1ad42d7897690070a8434f872712aa0f944018797118a22f43e88d711cb626b47c482230eb618e473989571e2e452c4d1480387660eec2a389568543200c55382a111b5200e5538803006200d44bd893304ae4692553c9150d56200c5538900956738544a74aa79fb6243c032803500d22a9c47591cd0b2220c46904aa78792243c0fd894f239a019401880690b2220c41708c2b04e234fa54bc033006a3222401c91500ce019403180690d5624042178803152e3982401c6ab120200d401b8bf31006236a54bc3c90a8d25366c4879707722532548c03b1d4125fe1308e5505fe38f4111875b1e9625fa4acc9591af526de35f8f1a932f17cc4db498f8ada1d143b34799877e1e624b0ccdb189a32ca4aac6d31239252e0a78c9091eb10fc6ff48b392c21aac4b2483b8c163922404c5f31136203c4d848059e2e0ed48d7480383f6347a3edc75d01460bdc54847b1885e35ea3ccc2dd22391aae39b86aa8caf0bdc1ba899685430f2c150460187ae0bcc1db91c48a8f028c17b91868543095c35982a08a37011402086910d0a0b4a238c47123d905d60ba83071eb112f60148039204d10b606890e0875f3d04051832c86cb1a7c32b42798322050c8114217931e07520fec235156501660fe8a2500b228841b28a1f0b820eba02cc1fd144a15a40fe8a2504f243fc517874903fa289438d80591452180472d405983fa28941b28a1f085a289c10b8059145a1a947ed83cb1dee16a450e405983fa28942d080591445085e87f8a2f0e921c6c38188c3117a21f46b887a50f521b041e8821680b30d9450f84970d2e1b2487f8a2f03fa28940518a070e36) (ReplayFast.packedGroup 6 0x30ce67b8c5b032e32f2617ccf7032232f24c2c98518ce34040cb8cc6985b035c0658c7297c708e45f1494b8d1a252a615ccab033233aa614c19f208d305e06d8c16984f052c0a481411961304e0228076842b07ac10a4bd397962f4c0cd81991865301e6038c490196304a612ccdf18a6067465b49558ea62552611cc73032e334260cc14f028631ea60bc0cd18e5301e06980cd180d302e2f18d3c81e73a9c0794c058bc617846b147c182861f025fac0cf01aa3012096c0f702592fce66a819718ed1f060cc87c0961302dc4d08b0897db00fc7334be388de40da003c00704292f7635392028c1721c4170860a97b705948594b178fc6411a3ecc465162d1e3e3c787910ba91ed6264906f0fb22592279c0d70f6a1c144d087cb214213cc04d4bd981fe3e6a405cdab0146202a192c0a3064a1c62559c28b222126be693822b1a6502d60ea89af0169043e3498599021d201617f8ab28e5b0bcc1da8805235a1cb25e9cca919b6065c6224bcb979606840ca819f18692f2e4b08193032230ea405c54d10152f1e25484a518492f0e0a382d091cf239c25484a5184d2f0662d84c91a7509c611882351a2900ce0198e8f04e12efe35d8fce95530ee4129869f15520e6230ac7330c292ee60b180ef0ee51abe12b85f70d5e1a4a31bc2530c6d2ede051918895a31a7c5684625808218925dac1f1041115de07d846b106215da5d9c2390056052c7c5468d829a05440a98c828d071a0c34684ec97471a2434084ec8887132483987d9088520ce30788331f5d081625a80eb08f205744c18dd9206201dc00e82051c952e7e075847921692106232884109f109fe0f78627008a11f43078de104fe124c8434b9d820e43325ccc1650b112e566208cd7032e3292408c1fb136220447954b938f1223425c8c5e519dd2e3e0ee8168971b183c7ea4b85808601141ad4241808a090403b4b83838e10524acc0b30f59208e1da8958806300c44118d7a96333abc58c495985e62db47e58639106e20d43bf87d110420d9c4ac4b7980ea01c42c44b7583ba077c570495b96fe0bee7ab8de10c09082e17d820a903307940f1881915c2160c2f786ec903307940f186f515c2145440c4873846a2c52302c2f706f20cea1f8c71f10e621f4302876503f20d9c19b42d38da209841f882231caa256c86e808905a5265e179899696df18e41098854967f2cfc4b64b6b81a609e2592c0f916491f063e0907496d303dc8244b65805203543e14577828e15dc43782ae96c7035c8564667876e199a5b0c0fb033a05ca475c2611caa0fc428d88ea96bf17dc399871896bb0bdc19b4b5b82c242ca5acc553036e424a5abc3d51e6119263a786490efb1ccc3bc44db88e6136c3be42e79b161a941734b5593d2285c7e58a2a85cf1d3c3258db908120b9a5a6c11306ce0ce25a4c23b22752d0e3c686c50d4a1a4a055c0870155087610e864f22f92cfe56289ac967b077c0ee80768f131e246f94b1f8106060a58ec8c11c3e3a6a588c775083505c607d819f02e12bee18a8f9c8017002c6ea4625801618920bcc00b02f12b860058b1c95bf002c56f461580161852376c00b0dd92b3e0058e6c957b002c8ef430180160c0255cc00b1b49097e005825e9567002c6f7444d80161132288c00b0a212abe0058ae0913b002c44e418980160622553c00b17091bd600586f482f7002c0bd45978016165a552c00b1c810b8e00582e292bb002c4ae49458016251254bc00b16212a3e0058aae9143002c45049a78016269a524c00b1ad526ce0058b3e935b002c73c49a3801635b224ac00b0929124e0058492804b002c0124077801601da4cfc00b1b69096e14f825d04b6060a138cc2104e2346a4ccca9b1c3e4802319c6d30c65262e005847f1cc926166fc81a3033632da4c0c1450251180e343860292ff0ba455e4933814624ca48ac03f122909e607d8278924700fc63447f787a6248a395c3d30fed0e76395839c925f450c54449278d9224ba347c68f124d149e75d85268e1f1c3c1d7442d807210b2402c253100925f60ab90d8884b1a1421249738d7e2a3a423c5ab108d152635d8548903f0ed440f41178282045a4b7c0f92091195e072865692cb11745cf495f81c62cf24adc3f112fd08a611490e292a3032c905453b814614ea19bc0a3066d0ce605183388e7b028c39e494f83623c7a37ec0a31ef90c8637e86ff0e021bec190494782be05843bf493d814639a249dc01b22b524ce17b903892631a9c7c742cd85be0b32497c48d229124a63538ef6924f19fc75648898f0e38e2396c72d1111207e396881e924b1204617424b8016120c1258aae822f03dc08b491d884642fa306c0a30c19245606d8e7c921f0eec50d46678f6e360c1798fb50cce0e62475c00b03021a1424b8e2490af002c8b88e56834b23fc0d288eb008e01042ea849711be005c03085ab121e12ec42b8918921f16a4476485790ae1cdc21c49018b5a23b242bc1a5008e010447585d5092e237c2608e6b0796215a475c8ff034a170447588fb8b3a16ac4cc48eb834a010402388df00ba010c03092070f361bec380910e91bf19dc33e84ec834b237c2eb88eb09220692475c8eb11d9069602d8011002e018421c81a491d723fc47888df002e018424f843709e6127c81888e7985212ac6af48df91be238e2d588fe9167)) (q (ReplayFast.packedGroup 6 0x2f8e6028d070bbe342a58bce6b08352c260668b089253054c5f142a196420a847328e810a061762407c6a70d9224a44938087101e138a558c6a7097644642ec86c90eae13b485f916b09c50a861508b208a272c5c3fd450d87ae0f644f842a19d021244353850d0542097e365825e85433a04281850d09220e8428982a11d060f9c20a42a19fb6140c71c8ab10b56280c5168a5d149e27ac1508a188a273a04248850d0a060e8419ec2e906791436740850d0a26140c2ec81c71cfd3a0e1c183811c95364e775870b1b253a067ed8846913b0dd444e4e7f9cd6105273ec693010e142a73cc6c9092e1aa44d94e6d8dc2106a735c37d06f601da734c3b90776281a3b2c45f20c9152e3a0854b0ec9399e5ff85e1175939960be89a2932f1e2c4cb4e5985ee0de477f87532361393e35f87271e352aa66c187b71551392e289850d00ed391e0f882431ae9096612c80249c8308dc3e14b21964234342ef8d089c7b1e447234bcb819a2f2a055c0eb015521de245887723a138e66aa85e119f938965398a371422289453a89fb0d3a236a70fc67d0d0a1ba2372c6e50a1209026cbc6c91e4d33662ce8a66994f0d8c3744423814a144c2114c4d8d92003a5b3c6c515324892255cbeb095612945b343f987ae313209dc13b07f20d6a626cfcb1b0a3ca23a6c0e50e992f4e6678cd50c3e32ea0c6c18d17a6041c6264c43994e310c0cb8cd89abf1a7c0d74ae98d7e2dca0d7c253035d2a66241847f0dd526ae23d8d5e92e708641ad484d87ce0dec20c44238d4e108a30dc7751355019e3a88067109a186c38a855306c121363ba8ae880cf15fc2c0884d00cd0f8e73183e291f70884012484d88120ffc5c289ac8f771e1c3a38eab1cb502e636580b91df91d5e353917e88473e7c374406780ce1d44211837f07d2216438191b288471dd42a983e90ead019e033858108461bac013884c8847365c033c067084616ac87a4423929a29cc4a6884680cf1d4403380a3070a1de432884230e4e1a9c6dc88171c3e13ec2c083b30f7638e2033c4230d4e36e440b8e1f129a0f3c47d895306fe1d443bc870300b242442d58a11139229bc52389fb0e8e019c6c2897291f725341e784230e4e1a9c6dc88171c3e16041d986511c4a1eee478890312161afc34b8a9888471a9c6dc8e1f0ea225342c0857f0766108c1e389191c4a1bac4a98513133e1de402c8a1915021eec50144238ea225341e780a3070a1de435384fb084616043ed88fa9c732b84211c5130845365e3b78d96909b394c42644238dd21d441d78423220938d600d8fbe9c4b1aa43288ae10a26029486d8f9f0d0e418414e4d978ea20c2c2a68d96909b0dfc4264e1f929a3592379c6bf0d42094c7e58f611cc61bcc74f48fb91f62b826c8cd91056d123e24784c099530104654448f891e44a2663c0cd04f11e06381835c854f1e0415382ab18ad110e22f8442995b331c656819f034230f2656cc47034632b2663cc67198e06746764e1d883a11742224323848e0a4c1914df98fc61fec1334df3915a00143f44def828607526f5c0fb042e04aa3e4c7c91bd914962928d949bab17045834dc5929a0432634c2f718d1252e0a4894a9adf039c6b7412d828204b26ddc15d1c1120ce1238832968717e45a1470f8e121c3a49ec743127914c635d85308e7f034c39f46018e52180212fc79104bd0e8e1d18418999333d465d819718ad09b61368a24933b16ac4e44991810e33220e4c1c9083123ee47d899d0b4a26426c7c1bf0831000e001901c96c301fc5b04d178bc6363a664cd171b850b3e36a82cf199131a66348ebc8cef19dc33f82ca9b4b090c6d24db58e920032496c02b1259369610582109adf407c7cd4d6d81f232b26b5c70306c1301e52785a514892ede06880dd18b51df606a80d71a79108e1bc8605176e108c81d8f750ef92fd65fa8c069ac705240a78c929abf11fc262487590ea33f2693c1c7082d11c6238908709d9347e369822497e72fcc6874a95819a034c60447578d9a2a543ab4c239846342268cc5a5138d345e35a82870d251f263e484be99b7336c6a04bf581b22fd2689c03313710a7e35a829e99d7050c0a78cc099b7349430f8d3a99af09041ad426981d209a2659ccb319be32dc0cf8d008eaf1b4c3ab4cb3996633b40cc8cac9967065475c4ae589ca2b92657c19318cd0c9e05183270ef132ae11a8e50986f323c29c8d38984b309461b8c47032e32b2624c5b5058130de0c9819118792e565ca8c490326064461b4c49989206746574ca981c609a2617cc2f19c90c8e1918ebc994b047484180191b8602ea19ac6790d1212ea105c33904160cd2651c2f7067132468088ebd06b9227644e8338991b01d4646458d80de01ac2c64c8d80e2163204fc09f1bd932265088a73076e2892641ca8514560edc50b4c7b85020a443494c278cfa3b5a40ec6771039306660c8c26852b11d422b428385060a5263cc2f70675125624a84ec850b0a5c1424c45829e426a61fcf5b04860a2475e8718831b006c0c64333866607cc6224c27984e31e40a28c8297a7007488a496197a625820c6c01f03191d5e3ab835e979701fc584496192c22f2c61f81a3194531a602f83009833052460c4431828610c40ea4c4d811e0092622c5fd0e3131067cc88269877011411e8076986b316c672819d1979) (ReplayFast.packedGroup 6 0x1d6c8bc4e7986ea2d72464c06100be2322727c1cd21250cee17b8d4306760d6a316c4e50d92137c31686e8994f01bc32e4c43828a053c65b478f8f1e310a19dc75b22760cea623c6a311dd2e465bf81d0935f2e444d7476d8eda066c0ca8c468d8f1b1c6534e378bae14942ec4e1198fe065c6184cb1803e047a625c81d0532309c708820c9887175471b85d89873310c61c8c4b033a32c261cc193032230e20c2c4df1cdd02460488599030926964d28cf09c4b35542ef8d529bff45143cd4d4b8dd63e543744bef88ba119c5f74b4f969e352a6edc6e90dd6372e362865c9abf161c0414d27a2de25da691c06d00e2406267cc101163d32163ae836098cb039c8dc4c2b827a007c0848fe6977b4224706422f845e2fb213acdb704e92d9e11882391a452d3e18b8d22952b2a545a78c14966b2cd469e4b518d820ac25a0c2a71a6e34941568c5a8acb1d442978564966b34ec62d8d390f6a3392574c67f177907d60fa915895ab18ac5a044a38ec2128a567c76121510d7e3ae835e95231e4c8b64a718d1230aa001c03b0ff61ffc3f180030e0928de0a18a909297006c6e1468d92961a3467c814b029e32122bbc5e50aed256e0b3858891f71b2c8c2427d83f61a6c13e48f58f86234e3f4898082eb05f40ba486b8e9623d2428c2530f1644b21f1c3d507c647c2414c3b31fb51eee4d684128e1717d435e87888d77008c22a466f8eb61b3c840844b11f5198628786a70981172e35d843f10a622542688ad5153515462fa87ba899b31946bf443d84263d5a1fbc2ad1de90fbe21f88d287d71e2c179872f16a10eb631c8954872b1d04798420180ee26b43d3417b887e1c420bccddb08ad05de1bf8fb916ce256a0b7c4dd02de172c5cb416f89ba05bc0bc82f902ed05e60b78a2502f2278c5398a7502f62b444fd417b94e605e44f1869f0aa229d41f783eb1a4e17245388ae9148d05e60bb83c711fe0fbc1ca808282ef29cc53a8a550e9223fc508872902ee05e421e83ad13c61a7c0bd8a610b4e28dc567886b13f505ee5398a1102ee05e421e83ad13c61a7c3948a7514aa1d242e4817a835f1c2c3bd417994e62844644817913c606bc2e48828835f1a7c53a8a550e521d240bd417994ea29545398a11144a0bcc64487290e921e1c1f7817914c2003429089fb07d6476c52386bf091606bc5388b73232219843dd8a6e835f295410084cd14de448c4284179942228946448791035e05e424889fb024e2cd484241af94ea29545398a1119121ca43a48a370b921a740bdc9b7148d05de0bb817d02dd05de0b58a7314221ca45128c8905e605dc6af89e282ef29d452a8a73142228941798c8902ee05ac394874911fe05e44fd91db148e05ec5308521091619bc2ca417b82f6374a0bcca751b6a29520bbca73146e05dc0be85a714c105de5398a370d3a05ac508872911fe289464482f30b4e29840bb817b02f206bc4f1417994e628dc2d38a610f2238941f3908523ae087c28d417582f205d41fb8e4304ca146a62cc0d118b23d3228dc49d0936146c0124531887e14c26c2c2e11c920c3c11184db059132461f3875b192119be3c5866e967f1d4c1f3837f0ef61dfc5c287030cb22dd459f4c658c722ad2326c6c50eb6193463284731e1135ae36582e1213d113e21f844e9a4f0dfc6d68b8516ea1dfa685c51d1f092d9e1e3893295bb2d9c37443ef87de161a27fc161205910f61d683e115ba13fa1f7c3ef129a159c53985a5087a17245304cff8d960b7c8694b5796ae33766c28dca887b295453a8749148e3a6c46788691bfe10f43cc843f14dd2d4e074828b16a519f633e86850dc5331623a8588996b25341ca4c2b8f2219f4342849122112f760c98f6e979700ac768896e972308b411a8d24969f2a540658c52962f0ba48e045978b2e166a55cc245041102b60568cdd19fe067c65a49a59722337a357c6af04ae2692329c6550ca601da559c07d00fe3022558cdb30dbe1b6c31649498c962d0244ec7531ad61dea42bcab30516006c761476d99be314c0d08d0081571b6c05545fb83262f2a150cb611fee3c82056ccc51855020e05686ff0cf21e745cb80ad0dfe19e43ce85fd0bf6395c42b8ab905421db45f5842b0dfe19e43ce80bb1292020c644917490d71b0478d48298b4a2982407c849169d08061bf8200815b0a8405684dd929a049a19ec77f0ef61ccc7e940ad972e02b44d1879105420cf46b284dd0b9229cc52a89e3144a291c34f87490772393a26ec76d0bb2445c281880e867b02b473c833d0bb107fe1ba81ff16b902b615080ad09b91546539855113c5137626e81c7082a0dfc09344dd8bb2445c3b640ad815a2e5a041c083163e4464080889c815b0a8426e886b00d641c4056830b024d13fe5398a110776278a185c753061502b626e90f118c202b43c890950b32349c55844dd89ba071c41444dd85421db43c890950bb22f742ec85990f2203ac68584dd09fe39fc58b4bdd891a1b245ee84ed08b23eac6d74e898a72327a2b4c56914b53a1e1458da485433f6c1504e7f81e239fa741c2391f153a062b88cd89cff188463d8ec906c502ae36f82e901550a861508b96813f034c04f4dcb87aa372a732ca2d14320ed44f5430d861a370a71cc6fb1f6d243e544890f13d9137626e85d89a1703ac7b84d078ea60d7a602c0a31f01))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f0c4dd89f10d7e1d247ef8fcd06ca27524bfd0032009201e47c897f13fd05ee7fc89f71f8626ec4f883d724020dfc6dc817b13fd001e0a29069055a209c3f18807000e26021b6c1451f060db255ec3751a852ac61c2897495430a9c69b4a9d881e2612548c1cd0d99279634f87968e8b0cd452f8745150d13ce0518751070a3bac3bc858115c1096612e8258896713cc73244ad896612b431b400581a2132400249b5883631e41e749a985c239241f282230ced265685e83a293232d241b0429d860207cc050829c931b33fc4c3c7151b6639da379c3b50de525e68ec8e490a2e145473545318e9614c24bac2e916550b6e11a82db06e11b1e0728e9087470e8c20d400b80161b1a3c7c00b0f1d25c60058a9092d7002c558432580160c92055c00b015525a600589e49197002c6cb48c9801631ea452c00b1c79228e0058c04850b002c142418d8016063242ac00b1321212e005909c908f002c884480b80162b92141c00b05052026005880a821f002c087427f801609fa0acc00b02b112e600584b88c43002c31047db801620223ecc00b15991d36005874c8d57002c355470f80161c3a3e0c00b0fb50ebe00583ae8ddf002c377479d80162b8a3bbc00b15411db60058e428ed7002c6e9408f8016023a2e3c00b0b8d1d56005884a8e33002c895471580164212046c00b01191c4e0058754810f002c04344d58016135215bc00b056d0cb6005832c8683002c1a0470d80163252383c00b1dbd1bfe0058fa68df3002c82546e380163e92163c00b058d1a4e0058efa8d17002c7d6468980161daa340c00b1efd0d8e00583628cf3002c57346458016379a31bc00b0d2518b6005871887070e041c18aae87870b4c1e1443d9c6621541e8843c8c371a9c8064445883a11122fec2e9078e1be22fcc7a51cb61d2452c45f79caa0f0a276c00b0d9219fc348862d09d913ce73489d9076e275a255ca21076e2832211cbb1232d05ee28e817a87c7227c1bf83dd1caa1dfc132894886df371c00580e31b2107d60fa8224866b1d0454e433386ea328a198c00b21310c9e0059180835f1c0c0d7430d87a21db2175c6c107c505e66b3817881730b7c05c428f85d6108a134c14506dd07fe06c87c083130f1c0ff4137807213ca09ac199188902d606680b4817700ac3ec40558d3e18da024c2311649002e0058049164e0432005c00b00922fac21583350bde0152005c0490d0219e405d85ef00161b8a05dcb2700921a2416090f3026d002e00580490bde04d2024cbeb085609a419a818908fe0124005903f051e18e45f5842b04d20cd405d80eb031211fc024800b0e0e1c4c34587150e1a17dc33c86ff1db616440b3815b061a1e7419c8b970666395c45188ca861b09a4024828f0dfe0c347f18b96861b2fac21583350c7202ec07586811cae0c3490491c0851f2fac2158269066a062423f8049001640fc0058beb1db60a3c29c8b8684d30124193800b024e16a413443278312012400586ff0b0e422476d828f17560c9c5fb91fd0b823f8c58343278016178c093428f80162cda134cdd1001628f20c4c0490016399c0934049809206242f48beb0bee1bfc28782690b5e10bc7f189a8831301245f5842b066a0624147903109550a3e00585f70bf225e44ba863b12e109a6023800b1192380c4b580450bf225e44ba856b17890626020804717462fac2158335001623245fb8b71094a2fc44b44049964e06242f48048831338ac0058049026b1a0433c8b4b0dd1015609a8bea809317c42878c490be2143c02485b7058101262f88049026e2dfc02a85150a0e002c5f5842b0d021c542fb86790bf217f42ed8e57221a3dec8148071066e197455e8d74809317c402485b501e901262f880490b6e03d628782c0809317c407a8ba9001617dc2fc8137136a2dfc02a901b0a0e14542ed8e571ef640a403883310cba40545d38beb005e10ac5d68bd5180634ac0248b670c89024e078847f0311002e049899501260174009800b08160e1481088e5023a0a3a049c26900160c9c2f780930cf22294086432784d2002c38386ff0eee2ee43bd4269930e002c38386ff04d22d1c125877884d3002c2078b46826b14cc5ff4093801604d40b28067012617bc6f440938e0e1bfc13480930ef109a609a800b0d0219e412586e8826b2cb400540938816002e1bf899501261c1c37f837f0ef21b844c3848300160c9c30d8f5b026a05844d6413597d610ac19a8b7b04d22fe409a461b8e2a0ce419b816116510c9e04987070dfe0dfc3bc8987090616144d6428f97be2e2418c8bba84d32fac2fb8aef15d5024e579800b1622261a005c98717d610ac38386890e1a19e430d8bef02c2002c19a80bb1fca1b8414783271949002e4238bef0e0e1bfc73e898717de058438386ff0c36160c654826920b21a2c344809300161dd445148478cf2481c423898c97df2fac29c8b8884d3160c2c287070dfe0a3c13480112221186e4c38b4708fe2fbc03387070dfe186c4ad87788c37261c0338bef168e11fc2c4815b0c352fe62f18bf897df261c2f48b4680cf15ec0334bd180c2016c28c498d97d617dc8c5496b97d617dc4b5842f13192ea65f78bea974f2e9c5e88ba89d1b019c2c44e7d936a1de25d3c15302a22e9a4c3c7070dfe261a142c2851cf939fe009805d0235350e6a18b5d06b6) (ReplayFast.packedGroup 6 0x32f40a18c0b1ab2316c23f800b02ce022446c80cd18160e048db81d500ee27443fe80eb0b5a2afc8738c1c813f002c019809f01122f340af89bd014605640de8c8f0e1e0d020dec00b013e00cc0af8159068e32f404489c90642045c3ee87fd1a2e17a469e4159811226f40de907f191e05641a4885b1979057e019809f001602240af908d0bd232f469e81431a2e1ff43ee811720b2323a0dec1d3082d05660518bcd0a7e05620afcbcd142205bc051853f221a323c0acce07197a15342ab82f70c5900ce0198159197a34fc2f08151013e002c04481d3038e071462d80cd03ae1ff43ee8117191e41fc20b403382b232f469f85e102a2027c005808903a623644e485f11ab2316c06681d70ffa200455f87dd022e323c0af907f111e34547978d410ee603ac60e80331b39056604f800b01122f340de80a3038205620dec1c11379027e00583091bae323c0728bcd0736034c0668c1d18b61b8c0de809e87370e6c29f800b0612375c6478149011207543fd87e3115a423465e439b80160d2404fccbd00160c2404f4349868e0d2c1a48d371a4a316c143c2c9055a0d92107c00b013f375c6478089208e323c0a480890fc61fec68b8d3d0112356462d80cd03a9002e43083e703a60e8c0e980891a6621841f4841b07660c241e8814f02d62f344df8e3505e60e6c73188c711aa083c4e883cf1b123a547da89cb0d2a1a7457689c1013e273460e8e33050e002c4e9420f86123abc776820f1396259c4dc43e990c202240e983a308360f441f383e507d226f44df89bb13a60f1c1e486c1137201544e840c188d23502044c18f03a603046178c331ab234f446480890ede0c84605861b03b6307440084a9109213f24aecd3506120c646258ab91a2924e624f84a7197e34e230dc0c103a6186c61948cb8dc63072464c46b08be119469f8d3b1a7222ce27388938a9e19ea399cb7f0e19030606087330ac215645e680e5191e212e4518daa8ee30d4c4d74733818234fc0c790930e1b14d464744e588ce118469c8d3b083e3dca072c5351a7d03060c78321179a056c38687331a6e34cc84690670aa6042c6728021003e006408480ff06ae0d4c4518193191e34944d78c5b007a1dbc2728f650182425c60e80e51a7634f422f84a90e7d13960158bcd09d6137c27384e51a7a34ec22f891517961f7c69a906b1a2a0a0c104820f16be32323b7c0c901b6030426f8d3c8e671c341a38d368e1b06548468ce486432f340a8814f0286052469f8d33197a323c07f9093069a0d0c190854d0c59186e0c78bcd0dc5185e2f081da8b0b2f3407584b50f39160e0f281e300ed15fe28b8ee888a715ec3a8845311261c04700877f0afe15ec229877f04921d4444987011c020e2c55788ca8aff1bac28a8517133d114e2bd85b90afe196432d864b10323bbc2f88517155e267c099856502d2440c229457f80d215ec459894d05811236353848d0d92205c04388c9201d0b8e0218c2480d30b8c034865112610b8e2c182e30b062c14022801700861d4c03486510c72143c30d90070af642f481d836110860bc417f8b03123223cc485890311e21c942bf458380d2401c28785830cb625742f8857b217a01ac27d87530e1a1dbc07480a50ca225b4425841b061626d46f0832306c1160e40c858310f601a4328850f002e42fc88242e386fe0b8a2c1c75300d2196432d8583152e16142bd90bd080e2e122c2c7531fae160e034876f0ee22064171c043008a2272034c50f0d4e2a4c33e8661097601a4030801708720b8c3998e5c80d3206403442e380ba017c0308b5280d32a4c287867d0cc21a9c25d85f10b0a160c171805f002e40ec5a9806885c72a4c28785f10b0a160c171867d0cc21a9c25d80e9128a090c30b8439003a403a465c77f081e17c245bc4a91e6d05c61c78170807301ec01c80d3005204dc0ec419b83360aac05a48a78346366483b488782da122c45b484f9272212a402c0a3100a0ef46c646038a061c4c3538491201a232c30185c11b5d20e60338f24900f0ed400647f98f221d2e1f2898c87ef1d2c1fb46cf8be6221a337c6cf008e19ba3fbc1111c9236cc3b6452387ae0edc4bd8667117a23346c041ad89161b0c0598f1d04aa0f4c0b687f70e5620dc41c8b3b01b237ec42987f90a460acc8e38ed5035a08ac22f8a368cbb39c4287887b0e6e24c488286eb0d8a42fc23e801d0cba01b46e147bb87a60f645174657843a0b8472483e5061e3e8c1118d8504c60b24725865703ba0df459747778d4a1e347388e1510f61cdc3bb89308cc72abc4d686e887ef10fc2fa878b0a42122c45390791fba213c1fb86628aff17d43a58d0b11810d960bd89fb06ca16744fc436586ca20a42bf458183120ccc5bf8abc8aff43fc50289f1100e35c42bf8a0115fe25ec4fa85c9137515fe4038d7121fe28144f888e112f626ec59f837f07ce15fc4fb8e9b0b9227d22bfc57f00ce16043dd480793e2180450188b1100e27cc7e489ef05e61ac424890ff140a2534500874102f627ec6f286391fb60f2c55a8dff1f8e27d40b58ac315fd201e0bd85a913f518060bd8fec86cb05ec7ff89fa82f7400c4fc85b51f8626ec4f88a0507ae3fe44fb87491fbe23844bf89f50d7e4804468889506ca0ba4354817b140218044f78375078e081c4ba89fd03c6201a1b2cff913ee)) (q (ReplayFast.packedGroup 6 0x266c26c879c868706c409b8cbd028a01b40028001044e01d40c7802901960d0c69e8519098e42dc8508d390faa001c06087048687032c01481b1026e32f40a28001044e063c47a81bf88ca0c82061c0010362089c038818f000a3c3426d8c1d1a7a00a43be80c319ee04dc65e803b028a03ec4c087eb0fd220bc87087c306e234e4235875f22e634fa061c001000a136c69e8f0d183a089c0e58cbd11923ea2000c1b100da01d40c78005179a34ec06181bf19ca000467b8137197a03ec1a187e90fae0d2460e81b918b641bc69e899b0d921e721a4c1bf19ca00a40d88d3b000233dc09b8cbd01f60d0c3f48145018601b403a800506921df4065851909be316a1a4c03f044e2fb43e18d4108c2117469f8d390caa458a1a1c137197a063c4c040019a7600fc0d88227031e053c0008c1d0052034c1a18d3d08be39421a1c18f00ea017c0368071044e06c469d80c3037e33940008c1d0686316c00287ae8687034c014814f000a0d2469e85190686131c8678d408693117c01c4343807e001428c84c715c23d343ea87051246117469f91731a71072613c8cbc8003030c036800103923bb405741c9800a2c1a000c1b1029e06fc67280c31a7600fc1138075031e00142c985c9133634f4605845f01b6345c0ec87fb0fde00020dfc1bf018634ec0368f71039206d467b41c9983a32f400280d3069232f40c78430837f04dc0d88367037e218467b40c39a7606c41b380c3026e07246c78ce4839304dc67b81b1029e127c1b3822703920d0c2f08c0b1f7634fa1a1c13719ee063c79b81d7183a1fec4d083431a7207ac69e906f069b072c62d4343807e00bc22e81d8839304dc67b80cd0392316a061cd3b068606c41b38cbd028a33dc0058ce5069a316c03681cf04f22dac06d8c1d1a7a020426f897301850d3665e80cd069a47ac2ce8b38869b32f400283498a7e15045bc8d3e86870d0c0da8ce48687063c65e80fb036226043f5882f02d60514113807100ea00141b8810d0ebe1ac43cd85910e02049c69f8d951d0108a60dc8bc083d700145cf86c90b0906c61bd8d3283430714672414d89be1d32003c071000a394c038807501de09046928137197a063c0a680fb01ee339464781b10366046462d8d370612001a0a6c18f026e32f4038807501de090469282471a2a07ac0148145044e00ec09487eb0fca203441782291b3e0dac1528c8f06120c4c08c811d1a6a339400c840100fa34dc3d982ad083a316c1888d3a826f04dc69e80ef000a25f209ec067173104de002897d17b2323c0a6840b1a66052c2008d3706923394277802b02ae001403780e101ce077c09e8c5b156630740d08f6f1392270c24f84a709ee34e409b85090d9209c43088470829b0d246728bd9191e074c69a8343110a34cc4b787e1105e05321a1c34919ca34d469b838f08263cb41a1834d02ae2f3402c86ff0d550a1e1438d2486932f64647908d01c905360a583b306ce0c54209877106d504f62638bc121d6157c57840338532207461386ae800b04f40028d3f029a00cc6474005827a17ac67b814f1a66001465e8149191e2f340afc34d075d002e0058cf6827b057c67b8159069234fc2f4815f19ee02241a48d3f000a32f42ee8d3d01b622dc68b8553183a2004424839b098e04f40e58bc10cf634e4252846509f904f6263815b027a3d94010909717810e6e0af8cf7011234f468b87fb1342177445b8c1d01b6001465e8bcd1e9a316c0e586e282bf0d240af43819eb20d921a4c0050e6632f2107c4810481070611c8bec8067083c002c005006506f628981d6800b17b469e8bcd000a2edc3be81b9119500162ee85ed038217ac69f81bd191e0d242998d391a7a11ac6728005070228cc1cd8c1d00fa026c3e7885f09f90e6e0ae80e70242373c25883cd21e60ca21c0c49f095235bc60e43499a7a339429f85411a760d2460e877d00fa12a404d87c713420cb41a043498a8234ec672812321aa316c61a8349093e129419043498a8234ec29f846b18b2131c33d83418a6634e2196d0510cf6316c5db84c71e410c8685b8d3883833d5464781bd8a6a057e2f58d3e806733dc0de85e9038234fc69c803302bd07062f485331a7d06f667b815919ee34f406d85dd20bd001669f85331a722dfc65e81c11a7e14fc2dc85bd006634f42f8846b037a3d5469d8ce501f60abc3f287e9157e001462d8f691eca01e460e877d215d07060e0820f96fe32f20e0c08919ee3d540c78123186a16e46df8f68837b14d46478bcd02ba40ac2ae80a3065900ce2de85b90b6214fc2f68cf7006630740de870c806717b467b815101121774069803303ae33943fe8d59157e316c873849f15463abc8b341bd8bba2f340058f6519ca316c0668b39197a03fc0aa8d690216212a0afc47902be307425a800b013e34ec2a08a330b5e168c763842122ce166c7578b3282bf00cc0acc00b19c900ce0a880890bc2034c0eb85331a721fec3f180290a6a01f479b8c8f093e00cc65e80fb167240bc29f8d3b013f135c33d4033979a03fc0aa84e5006615642b088a3023900ce0aa80ff02a202240eb87fb13421ffc727813d1a6e072c0258c5b03b241dc692834b1a6631b41388cbf1a81002e019908d197a083c04f8c0b006642342ee800b02ce2f340518159038e0bdc3228fb90b1d0566019809f211a) (ReplayFast.packedGroup 6 0x50c0c7800501f612fc24f84db1a76085c81740b7800234fc0018cf7018232f400280b6801700b462d800b0a7e000469f80c1197a150469d90510681002e06187ed107e000469f800319ee030465e8143031e00140058ce50aee34f40f58d3908ce17846de40f98fca030e0018cf7018232f40168c5b031e00240d04001800633dc0168c5b000234f40e28ce501b603040e44001800633dc0608cbd005a316c000818f0c4a05840b38c8f1a6603dc82387eb0fca1f8c41787dd0ff6367c82482671a2a34d45988c1c818300b41a640bd8a2608ca005c003001500b60018cf7005a056205bc143031e1794235816f0a7e04bc4378dbc805b00140018cf7017a00b465e80c1028603340c783fb00120b443f284c7016d0306001802d197a33dc0a180cd031e14fc6f5402d96fe00b205ec02d02d602c40018b90805b323c0018cf7029200b42fd40399d1a1642016c00319ee323c066818f0466131c647802d197a03e403f80b1031e1fec3f781730b2600e45e08d3d1f76039201cc0050abe174433d8a91052a4812016c00319ee063c01687fb0fc60022016cc8f000633dc066818f046500260a18f4e800706e40dd8c5b1a6e0a1c0168003018234fa001c02d0012000c29f8137197a06d467280fb0372063c0a385411a76088c09484570fd21f5c01c402d80120a940018137197a06d467280fb0372316c0c7802d1a7e051c2a08d3b08e634f45db90c4805b06ec0dc80090da6000c29f81b519ca316c03f8137197a03ec0c7800508fe11d469e8d3b059e41bc2e887d30b261fc40b94009837634dc0dc8c5b036a339400080091a7e00b4112861d018211fc23d847501790306001853f000a2e62016c0091a7e000c29f8137197a06d467280fb0372316c01d818f000a008c0f481ef1a2a00b41108ac11a762e6403f847f08f634f469c906f083a3a8a05ecd3b1a7a34e420e8442801306d46728137197a03ec0c781470546000c29f8137197a150469d80071a82051c0da8ce501f606ec0dc8c5b0002063c00287d7007200242398d3d176e3cbc68a81ef0179002607d81bb031e002405ec63302521f9405bc7f10ba2164c5b0403998b6131c26b8f4d176e34f2004c02304421152003c47715aa18ac35d4003800206d4672818f026e32f407d80071a7e0abc3f487d70372316c0018d3d20de34ec0238bb7037634dc03f90771a4a41341528009167a11dc2248d4116923cbc68a4009836a33940c78137197a03ec0038d3f055e000c69e81b918b61fa43eb807f176e02dc26381bb1a6e41dc692906f1a760cb400484770dd500265e6845108ae109c31788a320564812001c1bb1a6e06e462d80390012011400140098012000459e40098072063c09b8cbd036a339407d80071a7e0abc3f488450372316c03f803b0002001422d848108f211cc69c8d3b005e10744b284450012131c30e8cdb03d2347c2e885930fe500e600380050b8a173c2e6803908f211cc29b85291f3630da01cc0ef037634dc0dc8c5b0002077459e8c131a4a0b2415688e0800f06d40dd8d370372316c000818f000a059401c800701de01dc6098d2505920ab44a1893f0b8a16744a04007831e06d40dc80390002001c0238b3c800f06e469e8bb7026e32f40da8ce501f6316c0c78005179a34ec59a822908be001c6f987e9191e26042938d32807311fc23d84751669001e3eb8845214241bc4b28c1d1a7a07ac69c40039a4a0b24156893e8003000467281b5000646ac0d84003800233940d9800a8003000c67b8137197a03ec01c818f026e32f40d881450a7e04ac3f5880d00020d9c113807100da01d40dc81bb0a9e316c69b80071cf6091c1208d151a4a0ab410a4039800633dc09b8cbd01f601c403681b106ce089c03a818f007206ec0038cd71cf500e60018cf7026e32f407d80050362089c03a818f1f1a1d7c003ccbd028a429a001c0070006000403a80bd096e00e42f08d3f09ae153c3d384568073001c00180bd096a34e4017803918b6033402581b1029e0004113818f000a05bc0ec853f08ce2ce469f8555197902f601c8c5b0002001405e8d3d000a179469f854f16f102f60b7853f019a2ce41a140398362053c0e98007000600041b3822700da063c5e68b0d0d6a00e469e80c1017a037c27488550835030606d8005096234e42f1802f08ca23f40ec40bd817a00040d8836700ea2f3434982c70da204ec22b4039810212bc38a8310800f000c24f81b1031e30740038cf7029e1f22003c1b9183a00040d88227031e316c01c8cf7026e32f40a280fb000e12f44694007826e32f40a280cb000e34f4232846b1a7234fc16884c71125001e00280071a721164757810c800f001c060403998b6012c60e8003093e00040d8822700e2063c0a78bdd1e6e1cfc26384f51a7a1a9c3d38df11a7211a42338d41124a34fa001c001036201b403a818f000a030c0258c5b0642000c26b8518800733dc066814f044e01c403680751a7a06fc01c80a9000600642638f4d0faa1c14015811b191d00e667b80391839000e67b80a9003a114429f80030687157c65e4003819a053c00186708643030c62d804b000206c4113806d00ea063c0028bcd026e32f40a280fb06863074054801d069234f45db838f08a214fc09587e921c20c821c7cd3d176e06c409b8cbd028a316c26382d08693))) (q (q (ReplayFast.packedGroup 6 0x268a02fc01109250096008802480bb004403b405b8022267a023c5e10bbe313a022ccd3196e17946684043875e0ce2020c7411519005e2908542802b0944385401387ae21fa008c01107a2005448c805d00b6017c03090ff129a247c48987410026236400b83c907960f0473088dd11d23f2c1f28e6306ca235478a4017802a3f6c48c401387ce004600a891900ba016c009801100be018400b90ff129a011448f891300821d045c28183031617241b383750b6e17144788e6111fe23cc57f87230ada264a020c041008625848d088d8808b016c030805d00be005c00a891921fe2e141ba8e61123e23a40228041081e102c1648db706ca240c1ea907b1dda237200bc0151c9a246200ac16f002e017402d85a511ee005447985c50b62079a00ac8e30b4a23dc00b90ff123e011c02080430b6e17b42d988d911e210fc58e8015199e18e40d186eb080e356a00bc01711b202a42db85a511ed02a600b88d911fe054c47880a9016d054e58285c911da167c47b40b791e623fc87f891f02a6242c72d88cf10d21d1c21f8da68153004c00885c5004e062c1f391a0802f01040218c25002e23fc87f818f002600440208183012202a447880b70fb21804059801481532c144804017831e43fc48f8013002201040ac8183120e16cc2d888f111e61d240a9890b002e3c5408888e0802f10fc87f891f0d7e016c0238011002e23444298173122601a405488ed090e132c2778bc7086a17c20b9c8cf10d20fba0b7c1531215056602082e282a7011c02286c517f9050e34f87830c0104ee2d58126826f20c42b4412f8d822aaa096c7d72099047612a83f681f320dc4688f5081cb0d5c404909281ab053c06c887281871b143bb40c19a0232bc676408b81161f6a05bcbd1034901f64278e5880d7181477584fb075d015e0b789c880a3183c48e8324802b015c629805d0026005402f806b023a30c4472805118c60c6462a8209124236dc48c83b71fd623a2028c05118be011462b8043187a0ff42048c6703fe0002035c05106ea317a02bc05118be0114207840500020b2415388e080a3011462b8043187a0514116805100ae39fc61884990259015e02e8013002a017c184805718aa0824035829318c60c541a8406b80be0c2400a805718aa082402880450086315c1168c3d028a011c637804b181200a40358c31025a0c543f48c630512000406a8b6517da117463b8c7d18d5015e184805680d70c248dd4051808630f40238c6f0a8231d429f8afd00a201f4184804306ce011400b875f0ea60d848dd870318621de418b806b18aa3dd4635407d80a2010c61e804718de150463a853f18e62bf40238c6f08be010c022836706b630f462b822d028a012c3af875304d20d8441682f711ae01f43e1406b98e6010c022836706b630f40238c6f18ae08b40a2804b005e01ac134882d21c201f648a8bb7080e314a035c02f008e31bc639845f008630f41b3804506c20bdc62b822d028a004400b804b00d60c4c62a8df518d230b45db828b181101ae0238c6f083a00bc22f87170e06011462b822d008630f40a2805f16ee012c631805718aa07cc61f83230bfe2edc60487bd094e3ad202bc05d0026156a028c04718de010c61e854118ea018402e853f0bd21622016c46b02a6015a005c16f1b75001619590108007137c0c283ed0742175a000c00319ee04dc65e8005001600b461a8ce5033e34dc2028d33028a038401d8001179a38fc20080511c1a1b8c0a68d35191e34fc60e8d3d0efa0c545b4802b125201f423587df1a822f2c3e68271208242c41358d39006b328c5c6402d800633dc7aa8c8f00020014086894d177a0392005c0050002000c67b800b191e00b469f815d1ca634f42ef89c88017000c67b800500023b4c0168d3f026e32f40358d35016e30744e4800b01820c2418a8d332372370420280c901c2316c03d88a71a4a07bc808895d103a0fd401a8bce8183044c4de8e071b2615b44e740b780d634d4000800319ee00140168d3f026e32f46328d33062a03dc418836c80d7000c67b8137197a03dc089802b005a34fc20584011a662b3c4c08b851a821fac3f4882f1b3e345405b806b01823724902801d1ee90306000800319ee00142058401026e00b469f8cbd01ee34cc5678d4113021fac4178d9f1a2a38fc7698bcd183a030469e80c3029a316a061c00319ee04dc65e80f71a6634dc4c087e90fae044c03d80cb114e254469282a503de2d2436b862915da0cec80440c18002000c67b840b026e10046998cbd01ee34dc4c087eb105e367c68a87e90fae1f9455f883d005a34fc5678d410056051c01d8bcd08d6035c3e189af03de030462d80c319ca225c4a786d5054a0b141ed838d030e125c38c82830c123782061c93916c5030603d905312a234ec1528ad4816f1f5c000800319ee001471f8ed3026e32f40168d3f028e00ec72981e709c234f406480e1183a11ac62d87c300f6414c4a889af1a760a940f78ad481131b3414a402d800633dc0b28001000a394c0f38d3d01c2039c62d8c1d09523dbc4e084c71782224c262400382b205ac0018d3f0002022400289c90b3a16a42d589c71382274429290070b0d002e14c8d128007022400080050bc22722000c00319ee05640168c5b016e34f40018cf70016307406980f9157e000469f80c1197a) (ReplayFast.packedGroup 6 0xd4435c8a591f46098c163421f94660e0c1b282df0d521b2c17383e523ae39dc8728219043e3c341e3820d06990e0e34e8a2115a2236c4ef8a0d0706296c55882090b5a29521c1c69d1442236c5068ad113be0f541738a570e4a0e5429d88d103f21f448f384a10c0d0b9e17386c10d720d948a58a5885cf1a7451082e70c7219443238a5b066a29641c1836515a2236c4ef820714190e0e34e83e506a2277c75291d7141a084c7da88670c450d4634e83b916e50b9e35182e710e20d92173cad111b6277c3098a0c844346dc5068a4307060d9436586a50f1a08843bb8a3307ca392414e8987010e277c1eb86f284431afc52a838f05ce23346c1835107060d9417986a509220e6c4b4822113be093c0b58ecc87371dac1b283831c4228821c7ca530b3a29521c3c6bf22990b9e57f85f905ce296a1c1d0ff129a46dc52f8745141a20a4006436d8b92290a1a8c5a914650d3616f82571c61030e061894d06a1030e1c18a2f14360d34061836d13d9030e2c9892f076a17fc2c983490b3a35cc09381e107ce030c2b1872c870739341a84377929a285a1b6c34d15920d462c9892e869b168c520434984a60bcc40f839f106e1f4429c8d7a808f011c63885e318a10d0e0138334859f33741674137826e049a1a0cb170902436a19dc37704062d72197c75d11450cb6434886a86470dd4739835b0eba424a190c0b30d7a10fc46084cf09a218e427786731dc61baa189c217165d0a0e01b86c5040201b414140378d8a145401b43118f321d3c32580a30a8e1de42a78b791b520e1c56f430184121bac2f882ef05da05ca10ecae904e20fca10dc7351e8a396a0dfc3bd07ba0a8c1ba83332126402a0d6c97b0e7103d610d80f5035905ee8a88a88824b2a0c5768a7c81eb086c2d880f50b620c442be85790e821c8410d81250ace06fc31c8763116235c41608741239a05ec78a8027010d086e7268124835b16ec54485b1228504960d6821d043605ec2be857900ee06b4362887b0b7601740d2857f001e04945208a1d13b62b4451f41258afa15e403b81ad15da1b1402e857f034a003c375863905061a5410d817b0b7616bc5168a8914f627ac3c582550d820f542f98ddf16da220c50c889b024a1f0424485b91489086e2be81ad043606944d4421b8d8a193c10d8ee4835b15f42bc857b00ee06b43658301034a352a180c3e50d9608641bd8677083217bc37441ad8b620c442be857900ee16ec29f817b060206fc27785070bde06942878517035a288c5328a6b148a28d41ea8743109a121c4ac8086835b05ec4268217010e106c1d981ac86030c4c190808706020ecc31c817b0b620c44390857d0af201dc2dd85670a7e06b453585b9115629120d6c323145e246c0d685a314a2205c52043238e821b042d18e9d00b2287473885a514590c862be857900ee2b62189c301076618e40bd85b1062216ec2b3853f06ce16e42de8721010e0c4c5178a6b123606b452843018afa15e403b83010826105c1268010860315e42be807707ce021c0bd83010bd6106a180c6390b620c4439085bb0af215ec2b38367065e36dc189914306010c4e3a08f151e8a1da2079cb1f01e50c462d8857b062228f42d18a66862315ec2be857900ee16c453385a5150a3bb432e430b8b4a299a180c5bb15110b4687f8a40827b1c8c3a08ac680cb0c2c44f837f07ba0c041688065083208f417186e10efd01960778157041e019423f85ef02790b46180889f06fe0f7420986e1047a0b42180c301061f08246e243018616227c1bf8753129a0f7420a8419047a0c04187806500ce2cbc177817315be1e641128c2b04ca05f45cb430f86fe0f7420c830105de0712180c37f07ba106420a830b0ea60bfc562815b02661dfc2f890ff07c61b741d2878e85c7056c0f542d180ca0dfc23f816f08290b161708e490dd62dbc33b4087858a021c4e842cf8d821eaa162d0ff13a60b141b291b7137a25344e787411dda26e44038e4d137d0b1687f89d3058a27244a689cf059e270c57f88cf10fa1d048e986391bc90b3e87f83e5058a274c35291d305c2313431c85090532141410b89cd165e396c0f3815711a2255c1ad42c7861e430422581b2858b253487f89d3139e1d043528eaf0f420ecc72689bf1dda26e48db89bd139607ec87f89d3001a0d948e991cd1faa3f4c58989c0810f346404385af1381021e04390ff13a60b1c4e68e5b119e21a416289cf0b5627242d985b113860fbc4e242c78c8e15cc4ce4087939643fc4e985ab13920b144e7839d0b4a16bc4e689c713821b143c886a70a1e24c443d808710f10b162d585af139201a44e042af80863baa008c0110b050a8e0088804853b00444bc42998022195a149c01109e5096600882588513004414e428780220e0a141c0110cc5024e008809284e300445dc425f80221252125c0111abd08ce0088b3c8403004410042298022194a111c0110b2d0886008825e810700440414217802239aa0c6c0110319085600886148413004440c41ff80222dd20f5c0111315076600890c28393004412541c580222b820dfc0110dd906ce00883008363004428841a580222aba0d1c01109c106860088aa68317004437a418380222a920b9c011128905be0088a8e82b3004445041538022269a05bc011149102a600889b280ef00444d640618022)) (q (ReplayFast.packedGroup 6 0xfc82f40b5816a33f406a8d54817702d46aa8cfd017603562f080568177001c05a85f11ab221d48868b83010d02d605a8cfd007e17740038cc320b2417c67440b580ae2f840b08cfd0bc6354c23f8311075d013629c8d4e807f036c01f8d528093034c1b68c20807f036406980cd007e34d46108c630a020a0201fcbe101b2034c0668d351842318c78680df095e12dc15b4007800e06dc0248d45009a33a405a85eb0aa62d648338c97029643446a8803f1f76354c06a80bb1842039c4be40d59a8a08b411a8239046209fc6948d351aae346c07f8d4e817702ec5ed8d4e816b35540038157036e042c5f083a305be424a026c0071eaa325c8468394809301246318007068e35341a58d29055a0d9420782c88093001c070897d16fe17ac1cd400799fa001c02485e11aa9012600385dd070633f41c78be102b64234674804d1646072c0848c9720ce042c6a8801f003200fc05a8d45010e06540248d4d1a360d4c198895f0dfa26bc6ab8463125a1d7c90940b5809a072c8468ce919fa0e74043404da11a33a467e8c6300fe01346a8815f192e052405a83471a9a066c69a80931aa613242fd40b599fa01346a8908d19d2318c0c9815b016a35340e68086809b056c00385dd07063312003c38319fa01346a8800715a60d1c6748d4d01aa042463181550292325c6d5837906b1055639882ad0609035667e8383000e2b4c674839d068e35341c78d5502a2075c3fd89a101aa318c03f9077060903560e58086800f01346a8838301aa001c0e59051212645d2003c04d1aa203546aa81c919fa35140a78383071e012c63183a102aa424c7279071031e353467481d70e621ffc15282ad105634a46d880071aad035667e8d45029e01346a88383071e056c8468ce901aa075c3fd89a10212318c7a684c7212e00844018414821311d40e590570042419a06ad08d19d211d41c18cfd031e064c833826318c5013667e8be1007e0e940ad908d19d2057c64b802b03e23514026818f03260654833810b18c6353400f801902120d5c316895f000203540fe84631d0a1bf46ab404d83e235141d2908d19d2057c64b8cfd029200ac0ad803f071e01340eb8e850ff61ffc4d08bb31f76355c6a98483048e117c837805d1956318c0718d3483e30e948468ce902be325c67e814900560e0c1c7839d03ae200485e8d57045e0c120afd08d19d2056c1c18be12126393c591818f1a9a318c0af80b580fe33f46a2814f0bf602d40cd84c9055a34d46a981f11a510e961c18cfd071e35540a8839b02aa424c7279071031e072c6a68ce903ae318c3fd87ff0e62268441582ab055a38bc69a8d291aa60d2c0d08d451b62355a1d1c535192d0e760ca839c874345d41d0827f9a8a08c413f43a19aaa325c0158c9d19f909fe13f8d1a873b0d1c6a643838aa60e0c1cdcc97072b14d46aa438f81b6034c0668d531842435c63143838ab22f8416fc32f1b5505360a68c62839311ac0e48f731aa50a4609f814500ba0dec6a242819e662f84140829109aa0b7c06f436d97c2036c06c80cd1aa634d46318f0d161a1ad4257828109aa0adc06f405f80be1ab213fcd4517c208b411a82391a5234d46ab90c904fd0d460dc814c866f17ac5cc4305869634a217ec2fd066d0ae614686090609072623084671aa2107c6a740ff86a207246aa80ed0c1a090c5f0815d01fe04040828af90342330c6748fc51aa2354c15d82b90a82318c65687b486a307242159174869b127c419416f848605ba181d02f1f260c0a188cb1b0b110c0e2a08e1c8493092423c80f100c5014623e8b5d00a2091c3078753218d0a7e11e816e83e308f40f541d988f6072463e8b8d048e008c0f881d9053e3eba131c02120ad0856032812680af4664093805700ca28920dfcee1077a0f740df8a9f06662d241914057824e015c1c687a304c6085452a426380ae098c2d2830314c1015e1a689c90b8a015a10aca75144a0f5c0c78263069a08545378e33119a360c1b68fcb06a10856362864b162e278c3a886c5042a29b43cc83110a9e208c508436d93c61fe41b28f1306a31f04508434d89ba2e5a181c749144a0f5c0c784fb04c614741bf8f3d14da17cc1818a6f1c661c4421f8a470c0643d2181ca2509ba192c688895506ca284464483ea85cf1d6c181862c858f3934515428594622a6c51d426389ba29ca01cc1650bd600e2110cc0f1812065c60a421f94fa030c53541ad828643fc52f41439442050c11081ad13be087c52d8335236e283417983b51ebe0d9417091d5071e0fe42e48086843f25340a141ad9dda050e52e821f0d4e050c17481ad237a36e45218a590d7e1d1c3d288cd0f6e098c2558e951e7a295a131c069021a2ac20d6c143043e1a9c52e8a2114b60cd438e81ad06ca0f541ca88d1119e23343e88667141a081c1e382f70a76295c0fc85f30d2e24f41f8860723c2296431c842b090a1b142b984c3071e1e4414241ad8ed647341c7414393be288452e83b90286087c35391cd035a296c38e838f13ca22f46b8897b15fe0db404341ad8772050c1708d6b14ae21c40d686590cb6021c119896c843f29745108a3305ce295c2f9872507060d9410f89df0772279446288bd112a35c417083e504c60dfc688841314b20f3c1d6843c84c70f9417082530772279446288891486230c43e8a5b066a) (ReplayFast.packedGroup 6 0x1aa46dc806506fe1d4c87f8a9900ce16240ad878f1fd204866ee825d03660d8208fc07d12da1aa487f894d172e114c6fe85da80e30dfc03a806d00e2196c0c580670306162208dc31f0ac904261bf807d061e106a070c4fb070a04243a980e08213028c42c8839054a192c082807d03fe25b2082c385014613ec3a982f700d6213c4c840ff8b3225c2070c2f7055d01ae3a9806a81bb14ac21440db81ee2bea028c051194503662018a9c81af0f3413a408989d6022206ac71f160100260c8800881a3104c0248414819708e425140bb9a4e455204ec6c90dc90226071880a80fb0bbc174808907fe0f9c03e8065013902d63a984fb1d2e047c1d78947003e252444e409d929a01fa03ecf3d0ea613ec051829300f902263a98f3d02ee0dfc024841500ca0ba44a683ce8093103c20680490112101c71c879f021902260db815700923c1a027d1b7205501262068fdb0092013c20682e900ff12cc001405b8df61e02027c40d1b1a19fc20382ff07560ea417081e303c2103c1768283009e46541ae404f9d661d6c81e404d862a463a024c2e103c2103420784071cf224cc19983230eb62d2201fc5af13b500be105811b003e23bc17e400b8576371a003c75100ce1dea001c0071aaa000c1d14007805e002c0248cfd007e17740038cc30006325c0a081bc805f002c0248cfd007e17740038cc30006325c0a0802b007621d40c8819919d235340e18001005e2c540248cfd000e330c0c88ce9009e354c43a845f08ca35444598d4e809317ac005402f845608d469483451a89002e0178cfd0016354c2f18056805f00bc0c78dc5177900be0018c97005e11ec026402f8016354c0038cc30006325c07b8141005e05945cc85910a7e1d7c09587eb0fd220bc02d8d45009209a4694829f000208d41b9405b800e330c0018c97028200ac01d81590eea00046ab80dd08da3902024c309000e330c0018c97028200ac01d8d451d0a05bc00080dd046a1f0c870846d1a9e07646ab402f8016354c67e80db005d002e0058ce900b633f40038cc3009209e202dc47f001633a40b280ef00fe02742c8805b011102760038cc317c206740a640899a8a11fc077816500ba001c6618003192e03dc2c8875f10b63a1485482471aad01fe0b2847f001633a42c8807f0376353203fc75f08fe03bc0b2805d00b6089c0038cc30006325c0a08d45214a30a2005ce19001614fc0018c9719fa013c03f8089184212d40264089800e330c0018c9701ee05046fc812a80ff002c29f80071986000c64b80f70282013c09587e30ff633f403f847f0112099c61040899baa266a03fcd8b001614fc6db847f0006325c0038cc30b223b6c0b28167009e381c7428309067e07cc642404f800e356443a402f800e330c00180bd192d002e6ac847f0006325c0038cc31c3233f443a8049010e071c6a685390b0e256c6a7875f1a8a09fc09a4003816a035405a800b1aa603bc0038cc302d600bc0c7819d033e318c6a685ed20ba000a017c007198603ec05a800b1aa603bc017804f08fe0a44094404f816a002c6a980ef017605740038cc31aaa40bc6a885ed08e6373426b85190d4e0802017c7eb105e00bc6aa80b50016354c077815d08fe0174113800719860a4405d8fe10ebe016c1b88d44805f00bc63181050016354c05a8be108f217b41a8402f800e330c07d80b50016354c077815d00fe00bc02780cb019e308469a81a10112353c23c84b51306017479d8d23003a184c21b40898016354c05a815d0342355c3f5882f0fca001c66180891a5202746a8847302b236c46a2409d8c3e0c0a044c0b50016354c077815d000e330c01d8be1187608f42398d51083a0c0c3d9861d03d2089415e82b506c61882017c07f000e330c0a387e90fae1f9407d80b50016354c077815d0076413415280891a6a06846ab8f2f1a36090c02e847908e6353c6a8802f083a0c0c11787b30c3a34a40f482248113001c66181470fae02d40058d5301de057401d82a91a52083c6ab846f046e3cbc82784bd1a36353c1028c20801702ec05a800719860364674800b019203b407080e70002318c610819d011235540a3846b01a2131c2648d510cf6353c06b87e50fd22afc3eb84bd013a0b5c82640d781b233a400580b501c2318c0448d55000e330c0a380d681a3001c5e18cc2811302d4005806f01760cda005c0ff18c6034406c8ce900fe002c05d80b5000e330c2f58b5b1a9e04240448c2121163d9c5b040898212002c05a85eb01fe318c06c8ce91b761c3c090808914e21ee2090c0d1000e0a8466141098176002c05a85eb16b6353c252846501fe318c06c8ce9000e330c0ce85930112167462c4089816a002c2f580ff18c602ec26384c90ba617446a881bb011103fe00580b502ba06e42f581e681af03ec0ce81288017002c6aa846b1842035c25484ef1c4a036467490ad0f9e217c27c84c7000e330c3e587e701f602ec07f818f205e354433d81058a66353a07fcce9016a001c6618f9b010e00640ce8f6918c5002e2778e2501b233a405d80b502ba001c6618be1001604846b78dcf0146470c35a80ff0dc6318c0ce808681ff036405a8f9b020a365405d8be10b7e06e46038c6309923544173817881b33d5405a40d59eaa33a205dc0b517c23e6c082832f205502d60038cc319fa02ec67480b50bba)))) (q (q (q (ReplayFast.packedGroup 6 0x32e462a8ce102e20aac067812d0fe900161398e8f181e404400283091c0e303203ac937202100ce641803315e9013e4f6803313d100e601c82330372100420581b7009207740ef80b50eb20d7a01cc1b90a7e00e40ef81dd0092100405a836500ea078420581b7031e000406e8241047604341e483cb003a40ac03b867505562d3c63a8c3d009e317a01cc075007102d6164860b041e20ea03bcd4719320c5c68e901105922a841b2406d8baa141c2ed404f828a032a019c75f00ee00cc02b8049081636dc1ba801d0d4a013c03680d7048a02d410840d78006085c2b88a991a420c6464f40bb8f1a1acc06b8ac917d2039c423407780ee01241bd80b5880a102c0008163043a1aa405d829b03460d0432686c90d962d241b280df054d01de05a804900020dec1d9840506ea007425980ed1b1a3cb403b8d7d176a253c1b2867505560c6462a40338f46003e0078375003a0dec0f08087080a0794205804902c62f9c07680eb01c22dfc7548119195a00643718033017d03861ba840b080a007407680030092058c1bd80eb17ce326418c8d1d0176079410b837b06ea078404384050092058c371829701c2061c71a90bb14e226240d88433097503ae001806b1b6e3a5c10880ea81db000c1bd83751fd6363403b8bb501d7326418c8d1c801f0dd40f08087081601240b18003001e3fac6be8e4d0a1a243a007c37506f6021c3dd8365034a0b34365800f00d50386656834b01bb0b245a0836481830c3406040c7862a328c00e40bb881620748e0827121b502d6205800280ef375c7548103075500be05a816100ee120c23d82e905da01247bd8f4116fe074405183ff0806357401740b582c201240438f7b16fe3092057c07d0831029618a801c8143040467c825a80e70824229838b071201cc0d290bd0be1027629a91f280e70e2c0d283008043396c532401d803a283c28f8023140e43fc50d80211416122c35f87870b4a47dc50c9007142e1d0457f872111a223347138595072e2b244eb8eaf0d9e284a037c01d141e019e2ce80568047019c7268a1880431b240108a090b52015c2838022804300843c68a19003a283c03785a100ad01be28186c90047436c364850700462864033c01d0b4a283a011cfe30d4a25343bb873700ce10ec4738a088043007450780210b462822010c48d222d007601080570b56007450c85b3003a125c3c886a50d9218dc02b8fdb1d5e1adc8fd40218b6600760108a1906ee00745048023006f16a402b40238042286400e8a090d4a3f8c37d871b0e6e284c011849b0b6210bc34c85f321fe286c3a08a0b090e1afc3c38a0d0a3a15ac2f38a15006e114478486391bbe220c4458d7110ba226c3df8865240245741c980fd03da0bd429e87e1022d008e00e8a09004228647f1873714261a642f98fdb07661a9450590ff143616c46ff8a0d0b6e14742b580870bce28543628b4312e2093c56d8a06803b008450c9007142e12443588a0b1fc600746ff4021813a01fc505879523f243fc50d8069142e2bfc2b588cf10d221ac8d18a14803b00740398a18803b124487f8a1b0e821cdc509875f0df62bfc46888cf112a01bc00e8021004602847ed8661224a0f14053865c814321f402b88311bca035431c8a151e1246fc2268a0c80e701cc50d85b500fd01ce37d8aff119e01cc50a91bf013b28342d8807e80e72bfc46788690b56015c2d883ef141901be39b8a130bfe1d7c37d873d017601bc2ff809d01761a9c24884bb08b242fc21c8f0900e6285447c863b141a17142d88e0917c6015a04ec0bb0d4e124481d806f097501fe2d5805680e3078c0f2804904521baa037ceed21e101b6037806d01de03b46ed40679bb2441c057918d0dd601bc0368dca80cb3f4c8b386ea808704bc46788bb10d206742a24007808601f4032837f129a001c1e7841b04120432003c067000e0d92021c06701463fc4021406789f63cf4032837f0ea625341f2806701a20f3c79283af05f501ae1e7807e808713ec1bf87531e4a0bdc0358043169220e449a810480cf13ec1f289531b5a07fc4c6405b818a1b2433c400782120dfc03e82a50d5236e40388067041210040038b3f153208ca003cd0702ae1d4c61581e7000e039c0fa805a80cf0384084807100fa1aa46dc826b00ca0dfc79e875309f61d7c152841912da047c033845300d237f404e83af02a605cc8b1829515d2387c37580c901ba0a24345868918320d84296822501e6006c063808718720b6c5ca409d8d5201f40338dfd00d2114c070810900e225b4152811f06fe10641e88db904d60ecc032875309f643fc4a6875f24221dfc29785f10e361b5c0c28517034a3fa43ce813f17ea027471881f9010e01640d6825523f20bcc4578837106a37ec410831b05b63b746da8a50813b1a44052812080cf0dfc033852f01c20424038807d12da0a9408f806521fe027405086911fd202962cd810704b102861bf80670212038415290ff00fa01c44b6809d1b561a3420c83530efe196429781af24220f4435480651e7a1d4c4a6875f0f1e04cc2af8139038a02d41068e3101d602940508e1f067a10a401240b581921c6c13583b3004607dc21c81f9051e01648fc82f3115e20d4410831b05b6000204ec77f0cb21aa46dc889d016a05a41128ddd013a046c3c74067821201c403e896d023e) (ReplayFast.packedGroup 6 0x1ca42d083b723ae084c36582570e923a6c2d689b711a2199444a85cb050a1dac532403f87a200148eb821300b20f5c04391db020246442278102802f001402c83d7010e1aa414e4005826e020c02c8007000a00fc8e68365002e2b442d289e0802f47341b2874907aa3cc4467887d0a1e045c2668016807f0464002c007026e01643c58069000a043408b80fd04a61a8401f81011d36121c46888cf2262468c081403f8b66020a002c083000a04dc02c803f15a20d947a488c5118622f444a887d1ae23a6c0428a4d07ca013c28382c514fd021687d836723b2021c1eb8f2880d31e4404181370e9201648e680690a1e455c2d9884306ca021400b84b907aa2b443628f3113d227742b589e7065a233a09bc08321fe016407789ed02921a7c1298007150e1c744f288c51186204c43e814b1afe450c28791570c7209ec375410580ae16ac086409f813e18c206ac71f0c76086a041c53f21fe001c02b858701aa0ecc061808281ab015c07380070a7e04dc87f874500b204142d5808707ce015c29f90ff000e1d1402c81170b3a045406a88cf1d36172408040d58e421474434887d2346162c87d810302460d9c2a880d51c720bcc06f885b0d464502082c0570a7e04dc2c383d70f52233c46680c3027621a46c1810d0b162444091816b22f5039e87f812a802f47341b283d50e92043408081172402234446788cd10d2389c6c18017022a1e448ab8843010a12e42b5886b0d8a040a00bc78b0916221c2ba808701be07847d585f10206159c21f80168187177406140a58f8204a202cc105028a015c02c8a230b4e02940734059828a015c02c9137020905162ee8144814b04148e4805980b216d451740598b66287c2d881ad22ae12443c8810500d228ac38e80591d36233c466886910fa1edc05289e51d2a2764513856b1afe21ac31c8a290d8a3db2052c5b1035a04140348a2b0e3a1d241d985a50ad614745118843085616cc50f8e9b119e218c43e853d02b202943b3415985ee041438e8843085615ac87d851d169a14f20abc87d0e460c2428e90fb17ca22a418a8f411701055633388cd076e3d4472f8d8082a727842d2810c823b0edc39482f30239039e89b80e6829b05840f5406b8906059c02e4005800a01aa0a5c00502f505260028b7c828f00142594145800a09b20a0c005180d04fe0028b06827300141944135800a320a096c0051c8904ae0028d64825300145cb4121800a24ba08fc0051405046e002911a823300141604117800a2a1208ac00514d1043600289ea8213001452e4105800a28b2081c005150104060028a4e81fb001451f40f3800a245a077c005151103b600283ce81d7001458540e7800a2bda070c0051559037e0028a7a816f001439e4025816e099411183b109361274183802480730f1c19980390d0e0f1c195897502ba36ec783919a80730f1c10183330bfa057486d8039162d03761a390931945035e5d78b9b032e2dda042cae9010a1cea067ce6f1e7217c2065cd59112e17c2061c00502190056350801481771a44342849d0936467c0d9851b0a5a18b205ac9851d4e32ca055c7871ae219a43df409d9a9214d46494095813a3a246b0407986ea034203bc0b71c3501d61ba8074809f0dd417b875b07ca449a01cc48101de017201bd093066500ce145906d01561c1c36f84b51c8d00c606f87131e65001601b80051f920072002c00506ca00cc01887411fb60ecc006804f006f00141b28037006600c43a091b7003a3bb44ed8e4d100e2872002c03700ee0f9400289db079623ea002c031006e01dc6c383e5143a00cc8db801d0e4600e402b83f9010e1a948e982e1053218e451d86b9043628cc002841906ce152a03bd1d3006600c401c80570e8218e46f288b11ae200cc01c803115fe1ac432082991cb6292a01cd1b7007101d61f280d0809f393402c8e708073007401b80310d4a47348e986391b0e28747578eed053a28e44ed808707ae2db201bc0370d4a3f8c72680590066028c00e80310e823f6c1d9800d06ca392428b91d3090217b41894031a36e43fc01c8eaf043e29f401b8039085e1a642f98e4d21fe28bc8db801d05e61e2c3528eed0f423f8c4f683b304a61ec401885b311060d9c5288da3090e21445658fcb15060e441b24039a1fe013c01c8b18809f00e48d48a7c807300e487f8e4d145d00e687f82d1236e030c352801d14d60bcc7ed849107660f2c6ff89ed02d6094c1cf88370fa2204c6bd827d085602544bb403380661ac43d08039006639344a68fc9142e0ecc1e590ff13d228ac5338a87168a1cbc28f82f304a6013c0b6808700ea015c738873714f217cc34d85bd0e8a16fc3e28387149901d601c894d19b1013e51589e91ce21cdc1a48a78807300cc726894d1f92285c3588e151ce212441d983cb0e021cdc6ca816b00b227a453c825305e60e7c41b87d1102635ec7e0827c806725341638033129a3bb44f44033a36e253487f8a8700661a84129826b071a285c17983b50e5e3abc53c87b1085e07ec4088883111a00c46d18815104a2d540d3831d07aa045456b4033929a28f2002c039000a0f9c0684005996a00e400185cf009210140dc8005126e037411f8027006636dc19f80ba800b06e42028cb50072000c02480010b9e14fc0db818f01ba013c13781b5000a42e403c80751a3a)) (q (ReplayFast.packedGroup 6 0xe401d83e5006201240378c4307fe000c06d8045152a013c1b581ab10561ffc0ea81970442008c014802f20ca31d4023846f0dc22fca027c3ff00060c241ee8146808b0bbc03c806f038601141b583091d86006c7114045904e20ac3f187ff001230445d28ded031e016a01cc3e5006201240378c4300f22ebc01c80e30386337c07d8045009e1a8c1f3805a809f038c0248df71bc223bc1848cf5003607a4620836a808b08b40408de119e900e60248c1500522ebc03c806f07fe100c54a80391a12011411c822d1a1e33d40f790111bc20d5456a862700a2328c2ff86811a0a3adc12f8d0300be107425388410b5603aa022c049182a00a454a80391a12314c03d803b00f201bc1ff800301b6321c0228d0f009e117c2328d051a06107c7ba404f80521ef48328abf061242c45c68d02808b01246848c15152a00a403784030c7211b46fa802f103500e601d806f07fe000c20180490dc2343c11c80db190e00bc686881b08de37d201ac45b08d611b4232805d19a62fcc6658161006900c61f28079009e0294018806f07fe000c01c8c3d173603340198fab169232ec116804503560c2418a8ec3196231fa022c049008a00bc63f8c61062a35b47ce404f839e027201cc079006201bc0528c61009230940538033182e09e401c80bd005e320201ccc1704f233bc0248039061233c44d28857093e013a019c6e10065029e5bb8cc7174900e660b8fab04f22d2467189a500710296074894b11dd00c6024806f188601e45d78cb707ca00c40528c5318c2337c61280fb13021fac41780a71bee3784184906919e9029e03789810fd201e420180490102429c40d860f0dc2340c2168d08814b01245d7807900de0ffc0018403006200bc6438e8701ee2bec040c239045a343c67a8647169100c604e803101020f842854091829e00ac18a90650ade06aa03cc2e907fe000c1ee8e79028d01be1f38087080601bc60f804919f6063c03c809d18be064c673908d0121027615f90448123100c0c7806f183e0f7467c809c80df100c024806f011201e4052804908060242052c553013f0f7400b40998aa6005a048ccfb0bc23522044c3e7010d01be201804907ce01bc0438079998233ec48681910386339a037c40307fe000c0248cfb01a60f9c03c81db0ffa2afc037826b07ba2dfc651814680f32f5c0a88d6319d603946a4406fa0820264673807b0386317a011ce11190d00360738023001a0162011c023031e10241ff804905aa0ecc1de83bf00fa0b8400e805706ca1b041ec8f1111a2204c6fd85ab022e04343a08251161e26c41588edd0426037c058810106b61a8c06086c9020e02444b8400d801a008c1d982d507fe01241eb8d0100f23ca446687b717ce063c03786f1013e35e43cb816b0d2a0304044836e813f0b8408f407987ae03e46fd82551b42064c5a8406f9e5223346c1874107660bac32f83990cda094c5b982e905c20382006c00d022e10241ff8049015d003609d802307ae05541c6800d00dd008e05280e705da0b84174807d0812012416a83b31e1e0854011808706ca1b041a187a511a2233c409887d0b56045c079810d0e4609444d880df004e04242b687350ece18e411c83691c76027c05381030c7a161c03c40a585d203b40438937002d027e35186470d8a1d6c7d58c91013e1862050c5c5025102164c2908d018101e622080791035020e5bf8c9e80f300a48f4406982fa0092027c15103ae203c40040438002171c060403f91d61db201cc22d0355005e00281ac801b00140d68eef0149001687f800d01de001c002805905d200e48f18a51002e0d94361804314d6013c541811d003a00fc10380870ac61522027d0ff000a0ba401c8043001a29ac07786c510f6169c52040438072010c2db80868087005c87f800505d200e429f818f009e00741e380370085013e00b836500b20f4c00690ff000a0ba429f80070e8a03bc1798f13106a14743c289970249005e00690ff000a0ba401c91e314a247344a98cff148218e427784870a62005a01cc00d01cd005e8c88a82801b001c00b8005001a0f1c2c0800505d243fc0028017007200341f3853f078e0374021c3c706660cec1ba818905ee14fc35491e3014225d40f18283034a089470f83610e12166c2ed400d80721d2402c801706ca0f543608e13119a360c468889510a637ec12a800521fe14fc00e800d1e263a2c1d9816b0d520ba48f18101001e0f9c043811b01660c84159810304261b143ad84250151003e068800f082d00e601c83e7002e001402183c70b01010e01c83e70e92016400b836507aa1b0470988cf0f160074179800d02ae04d201fc3e7078e01e201cc74900b2005c1b283d50d82384c4668005007e199c00e80390a7500fe04380570e92016400b836507aa1b0470988cd1b06233c43e8869000a045c2b6803f0a3a369c8d18d7f0086187c081403f810e095445a8e8b0766007401c8e78802f001416e8257002e00fc1f291910206475c10989991576040431c88a523c61d5c08a80570b3e03f201fc059000a005c1f282dd02aa2adc00e4017800a095c16e90ff0a7e01641e883d7010e476c00b86a90d9602e401f801d078e466c37785d0807f00fc00b8057000a01641eb808723b60f448c887290b420edc12b8749009e292c52286b912d23c6c34e8a30809f) (ReplayFast.packedGroup 6 0x4c02c87c107ae299c79485d711a223343e88aa90b5a278451a853b040e1d5c0fc91ef14c5010e87f804280231b1400586a900763fac86d91c106821e9c0098287002239b2021c121008616c40954043800e2a1c52f800b025616cc528814b0a3a15ac011887b0c721b145df8a8280830f84034812880670eec0824005800a17c407a8033005b0b5400286eb0be2265400b40198a2a00b2002c50f000a006201cc5150a2e00b610b802c800b009402385b1000900962db85b10b66010c01c802507be033c02080c4804b002c2db85b10b6610640128073008a032a021c111001616dc2d885b300720f740218418808f43fc0a54025804a005a022c58d1d21010e04380b5173a030201cc043007200942008060808717ac2f68f55001601c403280948083001c2c64037806e004a007c00b001d00ee1e3803a807f24dc009403b877e004a004c6a900160f1c103800905ca0a1c56e85f08067002c0004013801a021c02c801d05e6001c00990ff00661ca41db803f14ce00ec535403f8b4a00ce87f800d0026061c0038059003a0bcc043811b022e03bc00583d70e822d5c1b283e5174200cc02b800f0e9603b2019c0ef0e82021c08d82f3022a2d5c1b285dd0b3e0fe42eb80fd0eaa0432009c0170b86016400e800d0026005c04385b10a4604aa009c0170b62002c003811700b2005c04385c10b8603bc1fc875d021a004c1b283e50065004e07780870202004c468885300ae0bcc1678ed902d600f671b80fc80770f5c02040398b62005a006c00d002d00de3e08016806b18e4375403384ae1e4438a86cb1cea229435489870dce3d9449d80bb0dfa38c2018c00b0d9221ea017c175007d00b60058ad88057002c707402987b204ba011c00b152500160028142803f093403540098012106a00dc2f9037d00362de80a080130024068400b8012333403e80490036003412580a10015006e00585bf001616f400b85b7003e006c2b382e91c76403c01186a713561304247867d1f5618e40a0812d027214745df4023801616dc08c401f8bd2006e024800b0b7a005c787879300120b8417685f10b7e1b7c36d81a5011a0df40988b8f20520742005c00b010e0b8417780090092006c00b8793003e17c404280c518ba139c2768e1a803f012400482e10016021c00d80170f26333417682d50dbe1b6c0d2806d008603fc716401b81ea16c42f880198a1e0462005c0870012333417082ed05de0124006801b082a061406080d900162e7400c85d68017006c3c8896b001a002c0048049082a021c06080d9221a092404a401b803601f409380491641006e03e85870252154c004808705c201242e080b48033006422385c10d92141446f86830d1e36340c6401980c61052005c0090092024c20a40098112063c00582bf1b8e00244af81c306a601bc1ff80030092006400d8baf17922e94600822d009a35dc5c58bfb212617942dc80568037100c1ff80790012063c1a783570036037419c83250266042a00dc0790012063c005895f057e371c00d8ec3051a022a00cc01920cd002e00583dd01320022005c06f0092002c00483ff0006100c5bf80c7190d002e1ff800300de100c0058113018d002e004801f0016020a00fc06f00120d4c1168b7f1915002e00580cd0096007c037814f00f20ffc2018ca30c2e1ffc400882b209e36c464d8ca105d22e3200fcb7f0011002e0c7804900f2314c5bb82e9003e01bc004835318ae08b40a7804b04860ffc001802301ca0b8c0058c3118e631bc01583150ec9008e0248c5316ee007c116804b18ea02445bf8c30803f2a540198c16801715547d08037003e3b0a004c2e900f20f940048b9b005a063c011802d00de00240058cbb045a00f40248cb70062303c069802917360f946218079187a309401787bd162a2afc2ee90e7093e00e4370803519aa11fc2398cd317a61d843214039996e178c611403581e2146436f86db09a6023c38383a70a1500be016800900f20ffc2018049006a33443708cd5005e11bc669402f806a3344121814d005e328c5da4035973611b42328cd5199601445c6402f973603c4370802f19aa1b6c2568469199500be5cd8243006a334444c8706805b01bc004800b197608b401e8049196e00c460780d30052310c0ea91e90ffa1ffc55f8087039e30f403d8b0921ce13c424f8cd10dc233547418469199e3dac665402381c602fc02d801b188d002e03c8de108060f945a4864920220c241f3804907fe0ccc0048cb70062303c069802900de310c011823906d606ac41685dd0382333c005804b125213fc669400b89ce002a011cde10c8e3352004c3e500f201bc02480390012014c11c8023169237841aa83e707ba09e4044802d0386191c679402da022028c0f78bf3184a035c15c86270586043a011c06f001208b411c8053007200c403c80491a62306c3708d2f0046332462b8def00f61ff455f90b101360d34696402380de002411683e5047234c45e480e30dba1b6437c400980f201146fb8309007200c4024806f18860dac413882b0fc61ffc00480231bde37b454a81c31821008e024806f188601e40228df706120dac41788ef0036100c1ff8da5007200ec1f28031031e065c02380bf005e008c54a822118ea1b7c014802d1845011e02480c901c603c40d58c2520b2011a022c6a30047))) (q (q (ReplayFast.packedGroup 5 0x1c4c2d180fc801f000408a800f000243fc0778115001a1e4c001810d001600441b2826112561c4c08180fd0bea1ae471986a11725004600081090012021c87f80ef022a00a44668e271c52122407e80310ba900360048087000243fc0778003021a001c02c8017006e045c129811b022a1d040068101001f16e4033400d87ae474443b88cd0dee22e2004c00d0082002c00480390dd5002600080410b6e045400481010916001c08b81e11e1e007439190ff01de16f408483e100560d9c19a800b0c72003c28b8ae90be2386c2b3816b0ed221b4714400f808207841f0802b003e00642f840098b7e0102001c0011fd600dc08a803b002e01640038013126e021c00191e50012040403a81d30e560d92001cfeb000200dc0338114800301fc0138011008600843d1800f07660004104803f0d3e000c1b28d9b151600c42ed400380420004104803f0d3e003c1d98043239a2a2c5b986b9000629942d38a3a8003004400b800b004e021c01283650d960f7c13b8419069600040168cb2804b010c0138011002e003c1de801d0016008404386c107b2009420c8073007e04f418540258022027a007c0110086005c3d1800e8043004400b80430f4600841d9802500ae003e1ee800e804b004400b8feb004e00440108017037e1774019801c8047138c49340218086009c043802500ae008c34f85930022005c0038335008a06fc00e87271e8e382c0108f1b118a230c35186a70cda1ae4409887d14b229fc4848a77120a28ec39a898f04fa26c431f8369012e0b62022c0230016009c0438011002e010c0df892b0089000e01380870022005c0218003077a007470583c2804b008c01380870022005c0218025000647341de804586ca382c00e40238022005c02180450b66011c4ef89dd000e27a457f8025119e454c011404780223fac00b40458022005c7f58104804f01fc2db8027007f004400b8feb02a5009e008801707c2010c3d1800f07661a7c2db8f47117a35c40138a531d3618d2013c0430f46004400b83e1001e0ecc34f80071e8e22f46b88727066a378c01385bf1485009e6b88011002e010c290866b1c2e02ac0b586c105e20e02008c5a50022009c01f80118086021c02280570b62114c5338047002601642dc83d7148a3ca435f82f700aa278401d8011040e299449e8a62808f011402b85b108a63fac4f0804314ce1d0404382a307ba00746c488c5117a22546b88f151bc60d9452282d30a0e0b1453240458bba01141518feb003a011c35181050043021c0218d891c1622f41b28d71005e0b4c0104047808a001c2ee8129016e0c9a022c0070086021c2ee800b0f46) (ReplayFast.packedGroup 4 0x48c1ee80ac8023000487f80ef000e045c79488cf10fa00341ee800d001e05fc0c0800b0b66015c24b86c9000243fc077801b003a1c8c4c7873506ce18e4208866f12e2040c35180d501bd003e000800f000e045a007c001022a019c0008115001e040424590ff01de1d043af8009010e1e1c001810d002247444688853002a004c1b28ed50aea13bc06f80f500e217c200ac00921fe176a009c001022a003c080875f002243fc00080ef0e82122c8e888d10fa20034004800121fe03bc001810d00163b8408887f7003a02c435187ad01be13bc01a8f16802300340048087000243fc07783d107b20d9400581110fee1b2c13082cb1caa24ac74886c70dd61a8c10c8ca6801f00340048087000243fc0778003021a003c1e883d906ca002c770892b003a040c0088507058a1fdc44886eb0d46220431c8f1701bd0046000800d0f2643fc0778009010e003c1ec836504c20042007c001022a003c03340118e2604fa007c009001e05ac0008115001a021c87f80ef0006043428385b902120044009867f04c20d94360802911a237ec00b80df0032040c00a802301f9006600090ff01de0d9436086471c09005e0008003021a17cc34d8789006203f2009c00d0f261c4c08c401180020034001810d04a217da007c001022a00343c9800f049e)) (q (ReplayFast.packedGroup 3 0x22fc169802f003a084c08186a301be108c8ce4005801a0024043800121fe03bc00381170e8200440808013002a05ac00281d3112e06a40888364802b003c03b800c8027004c008800921fe1762009c009001e16c4009800721fe015c00080ef022e1d04043801102021afc70988d110a600541b28ed90079004e02b8013002b000487f80ef000e045c3a0801102021afc70988d110a6003c0068261022225a4058896301f9004e00980010012021c00881011d820d92009c3dd00190046000800f002217040844011800243fc0778009010e003c2d98057000e045c79488cf10d21d04006853f0ada161c061858b0022) (ReplayFast.packedGroup 1 0x10006043487f80ef0012021c006800f000a0f441ec800706ca045c00582611dc2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28452 : (runProg 6 (evenMask 217) (s28452,get4 s28452 0) p28452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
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
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h14 h42 h46 h64 h78 h91 h96 h106 h111 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28452 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3472,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R (R Z4781 u14 14) u78 78),Z897,Z897⟩,⟨(R u96 Z1635 96),(R (R Z6688 u64 64) u128 128),(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2576⟩,⟨⟨(R u65 Z202 65),Z3763,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1105,(R (R Z4896 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u68 Z1863 68),(R (R Z7067 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2742 117)⟩,⟨⟨(R u65 Z418 65),(R (R Z4026 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5563,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2058,(R (R Z7460 u64 64) u128 128),Z2058,Z2058⟩,(R u121 Z2933 121)⟩,⟨⟨Z645,Z4530,Z645,Z645⟩,⟨(R u96 Z1431 96),Z6133,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2278,(R Z3104 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z958 91),(R (R Z4817 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1692 65),(R (R Z6847 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2634⟩,⟨⟨Z257,Z3823,Z257,Z257⟩,⟨Z1127,Z5027,Z1127,Z1127⟩,⟨(R u46 Z1929 46),(R (R Z7172 u64 64) u128 128),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u53 Z2763 53)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4118,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1317,Z5722,Z1317,Z1317⟩,⟨(R u57 Z2095 57),(R (R Z7560 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 (R u42 Z2949 42) 57)⟩,⟨⟨Z719,Z4676,Z719,Z719⟩,⟨Z1473,Z6260,Z1473,Z1473⟩,(R u46 Z2351 46),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3620,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4848 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1787,Z6920,Z1787,Z1787⟩,Z2681⟩,⟨⟨Z329,Z3875,Z329,Z329⟩,⟨Z1165,Z5181,Z1165,Z1165⟩,⟨(R Z1974 u110 110),(R (R Z7247 u64 64) u128 128),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z548 4),Z4224,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1368 91),Z5830,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2198,(R (R Z7687 u64 64) u128 128),Z2198,Z2198⟩,(R u57 Z3000 57)⟩,⟨⟨(R u111 Z744 111),(R (R Z4739 u14 14) u78 78),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨(R u96 Z1530 96),Z6414,(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R u111 Z2438 111),Z3353⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3707,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),(R (R Z4876 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1827 4),Z6996,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2722 53)⟩,⟨⟨(R u68 Z365 68),(R (R Z3984 u14 14) u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z5296,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2013,(R (R Z7319 u64 64) u128 128),Z2013,Z2013⟩,(R u120 Z2904 120)⟩,⟨⟨(R u68 Z587 68),Z4398,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1391 91),Z5990,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u111 Z2234 111),(R (R Z7811 u64 64) u128 128),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3072⟩,⟨⟨(R u96 Z794 96),(R (R Z4760 u14 14) u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u96 Z1582 96),(R (R Z6568 u64 64) u128 128),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u46 Z2467 46),Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z911,(R (R Z4787 u14 14) u78 78),Z911,Z911⟩,⟨(R u96 Z1643 96),(R (R Z6730 u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2599⟩,⟨⟨(R u65 Z212 65),Z3780,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1113,(R (R Z4903 u14 14) u78 78),Z1113,Z1113⟩,⟨(R u53 Z1879 53),(R (R Z7094 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u65 Z427 65),(R (R Z4031 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z5586,Z1288,Z1288⟩,⟨(R u120 Z2066 120),(R (R Z7478 u64 64) u128 128),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z649 u78 78),Z4595,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u96 Z1438 96),(R (R Z6166 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,(R Z2290 u106 106),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3582,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4821 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1706,(R (R Z6873 u64 64) u128 128),Z1706,Z1706⟩,Z2648⟩,⟨⟨(R Z276 u78 78),Z3837,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1135,Z5049,Z1135,Z1135⟩,⟨(R u46 Z1939 46),Z7179,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨(R Z514 u27 27),Z4142,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1327,Z5730,Z1327,Z1327⟩,⟨(R u121 Z2125 121),(R (R Z7596 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z729 u47 47),Z4688,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1495,Z6330,Z1495,Z1495⟩,(R u46 (R u42 Z2359 42) 46),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3647,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1013 68),(R (R Z4853 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1799,Z6934,Z1799,Z1799⟩,Z2694⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨Z1176,Z5259,Z1176,Z1176⟩,⟨Z1984,Z7267,Z1984,Z1984⟩,(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨(R u4 Z557 4),Z4243,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1374 91),Z5841,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2215 u47 47),(R (R Z7726 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z3011 57)⟩,⟨⟨Z748,(R (R Z4744 u14 14) u78 78),Z748,Z748⟩,⟨(R u96 Z1539 96),(R (R Z6448 u64 64) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩,(R u111 Z2442 111),Z3373⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3719,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1070,(R (R Z4881 u14 14) u78 78),Z1070,Z1070⟩,⟨(R u4 Z1834 4),Z7011,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2726 53)⟩,⟨⟨(R u68 Z372 68),(R (R Z3996 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z5339,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2022,(R (R Z7361 u64 64) u128 128),Z2022,Z2022⟩,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z595,Z4472,Z595,Z595⟩,⟨Z1410,Z6010,Z1410,Z1410⟩,(R u42 Z2243 42),Z3076⟩,⟨⟨Z811,(R (R Z4765 u14 14) u78 78),Z811,Z811⟩,⟨(R u96 (R u91 Z1586 91) 96),Z6610,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,(R u111 Z2485 111),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z916,(R (R Z4792 u14 14) u78 78),Z916,Z916⟩,⟨(R u96 Z1653 96),(R (R Z6778 u64 64) u128 128),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2605⟩,⟨⟨(R u65 Z219 65),Z3786,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1118,Z4928,Z1118,Z1118⟩,⟨(R u117 Z1905 117),Z7123,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2751 117)⟩,⟨⟨Z436,(R (R Z4039 u14 14) u78 78),Z436,Z436⟩,⟨Z1296,Z5685,Z1296,Z1296⟩,⟨Z2071,(R (R Z7500 u64 64) u128 128),Z2071,Z2071⟩,(R u121 Z2941 121)⟩,⟨⟨Z706,Z4624,Z706,Z706⟩,⟨Z1453,Z6182,Z1453,Z1453⟩,(R Z2294 u106 106),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3589,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z4838 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,(R (R Z6900 u64 64) u128 128),Z1735,Z1735⟩,Z2660⟩,⟨⟨Z281,Z3858,Z281,Z281⟩,⟨Z1153,Z5087,Z1153,Z1153⟩,⟨Z1957,Z7191,Z1957,Z1957⟩,(R u117 Z2787 117)⟩,⟨⟨(R u91 Z525 91),Z4178,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1331,Z5752,Z1331,Z1331⟩,⟨(R u42 Z2145 42),(R (R Z7632 u64 64) u128 128),(R u42 Z2145 42),(R u42 Z2145 42)⟩,(R u121 Z2973 121)⟩,⟨⟨Z733,Z4706,Z733,Z733⟩,⟨Z1499,Z6358,Z1499,Z1499⟩,(R u111 Z2428 111),(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3683,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R (R Z4858 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1813,Z6941,Z1813,Z1813⟩,(R u120 Z2703 120)⟩,⟨⟨(R u4 Z341 4),Z3884,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,Z5266,Z1180,Z1180⟩,⟨(R Z2003 u47 47),(R (R Z7282 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u4 Z564 4),Z4290,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1381 91),Z5852,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u111 Z2221 111),(R (R Z7753 u64 64) u128 128),(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u121 Z3028 121)⟩,⟨⟨Z752,(R (R Z4749 u14 14) u78 78),Z752,Z752⟩,⟨Z1553,Z6514,Z1553,Z1553⟩,(R u111 Z2448 111),Z3382⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3727,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1088,(R (R Z4886 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u68 Z1848 68),Z7022,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2734 53)⟩,⟨⟨(R u68 Z379 68),(R (R Z4008 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,Z5406,Z1235,Z1235⟩,⟨Z2031,(R (R Z7391 u64 64) u128 128),Z2031,Z2031⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z620 u14 14),Z4492,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6094,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,(R u42 Z2254 42),Z3093⟩,⟨⟨(R u65 Z843 65),(R (R Z4770 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1590 91),Z6646,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R Z2506 u110 110) u128 128),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z948 91),(R (R Z4797 u14 14) u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z6805 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2609⟩,⟨⟨(R Z249 u14 14),Z3799,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1123,Z5000,Z1123,Z1123⟩,⟨(R u117 Z1913 117),(R (R Z7144 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2759 53)⟩,⟨⟨(R Z487 u78 78),(R (R Z4044 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1305,Z5697,Z1305,Z1305⟩,⟨Z2078,Z7524,Z2078,Z2078⟩,(R u121 Z2945 121)⟩,⟨⟨Z711,Z4644,Z711,Z711⟩,⟨Z1469,Z6226,Z1469,Z1469⟩,(R u111 Z2336 111),Z3202⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3595,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4843 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1762 u106 106),Z6906,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2666⟩,⟨⟨Z315,Z3866,Z315,Z315⟩,⟨Z1160,Z5159,Z1160,Z1160⟩,⟨Z1969,(R (R Z7214 u64 64) u128 128),Z1969,Z1969⟩,(R u53 Z2817 53)⟩,⟨⟨(R u91 Z535 91),Z4198,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1337,Z5817,Z1337,Z1337⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z7666 u64 64) u128 128),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u111 Z740 111),(R (R Z4733 u14 14) u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1509,Z6394,Z1509,Z1509⟩,(R u111 Z2432 111),Z3337⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3690,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1056 117),(R (R Z4871 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1817,Z6977,Z1817,Z1817⟩,(R u120 Z2709 120)⟩,⟨⟨(R u4 Z351 4),(R (R Z3976 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5286,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2009,Z7296,Z2009,Z2009⟩,(R u120 Z2892 120)⟩,⟨⟨(R u68 Z580 68),Z4303,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1387 91),Z5962,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 Z2228 111),Z7777,(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z783 u32 32),(R (R Z4754 u14 14) u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1573,Z6546,Z1573,Z1573⟩,(R u111 Z2452 111),Z3390⟩⟩,⟨⟨⟨Z175,Z3737,Z175,Z175⟩,⟨Z1098,(R (R Z4891 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u68 Z1857 68),Z7038,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u1 Z392 1),(R (R Z4021 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5539,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2052,Z7439,Z2052,Z2052⟩,(R u57 Z2929 57)⟩,⟨⟨Z639,Z4504,Z639,Z639⟩,⟨(R u91 Z1424 91),Z6110,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2273,(R Z3100 u128 128)⟩,⟨⟨Z864,(R (R Z4776 u14 14) u78 78),Z864,Z864⟩,⟨(R u91 Z1596 91),(R (R Z6670 u64 64) u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 (R u117 Z2544 117) 121),Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z901,(R (R Z4782 u14 14) u78 78),Z901,Z901⟩,⟨(R u96 Z1637 96),(R (R Z6710 u64 64) u128 128),(R u96 Z1637 96),(R u96 Z1637 96)⟩,Z2581⟩,⟨⟨(R u65 Z206 65),Z3775,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1107,(R (R Z4897 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u68 Z1864 68),Z7071,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u65 Z421 65),(R (R Z4028 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5564,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u120 Z2059 120),(R (R Z7467 u64 64) u128 128),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z646 u78 78),Z4532,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u96 Z1432 96),Z6146,(R u96 Z1432 96),(R u96 Z1432 96)⟩,Z2285,Z3105⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z961 91),(R (R Z4818 u14 14) u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1694 65),(R (R Z6855 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2635⟩,⟨⟨Z264,Z3830,Z264,Z264⟩,⟨Z1128,Z5034,Z1128,Z1128⟩,⟨Z1931,Z7173,Z1931,Z1931⟩,(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨Z493,Z4122,Z493,Z493⟩,⟨Z1319,Z5723,Z1319,Z1319⟩,⟨(R u57 Z2102 57),(R (R Z7566 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z2950 57)⟩,⟨⟨Z722,Z4682,Z722,Z722⟩,⟨Z1476,Z6270,Z1476,Z1476⟩,(R u46 (R u42 Z2353 42) 46),Z3211⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3633,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4850 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1788,Z6921,Z1788,Z1788⟩,(R Z2691 u56 56)⟩,⟨⟨Z330,Z3876,Z330,Z330⟩,⟨Z1166,Z5192,Z1166,Z1166⟩,⟨(R Z1975 u110 110),(R (R Z7256 u64 64) u128 128),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z551 4),Z4228,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1370 91),Z5831,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2210 u47 47),Z7692,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z3001 57)⟩,⟨⟨Z745,(R (R Z4740 u14 14) u78 78),Z745,Z745⟩,⟨Z1533,Z6426,Z1533,Z1533⟩,(R u111 Z2439 111),Z3355⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3710,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1065 117),(R (R Z4877 u14 14) u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1828 4),(R (R Z7000 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2723 53)⟩,⟨⟨(R u68 Z366 68),(R (R Z3986 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),Z5298,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u111 Z2014 111),(R (R Z7331 u64 64) u128 128),(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u68 Z589 68),Z4400,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1392 91),Z5994,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2235,Z7835,Z2235,Z2235⟩,(R Z3073 u64 64)⟩,⟨⟨(R u96 Z803 96),(R (R Z4761 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1583 96),Z6578,(R u96 Z1583 96),(R u96 Z1583 96)⟩,(R u46 Z2469 46),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3501,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z913,(R (R Z4788 u14 14) u78 78),Z913,Z913⟩,⟨(R u96 Z1644 96),Z6738,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2600⟩,⟨⟨(R u65 Z213 65),Z3782,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1114,Z4915,Z1114,Z1114⟩,⟨(R u53 Z1885 53),(R (R Z7106 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u65 Z428 65),(R (R Z4032 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1289,Z5661,Z1289,Z1289⟩,⟨Z2067,Z7481,Z2067,Z2067⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z650 u78 78),Z4598,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1439 96),(R (R Z6168 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,(R Z2291 u106 106),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3583,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4823 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1712,(R (R Z6877 u64 64) u128 128),Z1712,Z1712⟩,Z2649⟩,⟨⟨Z277,Z3839,Z277,Z277⟩,⟨Z1137,Z5067,Z1137,Z1137⟩,⟨(R u46 Z1942 46),Z7183,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u117 Z2784 117)⟩,⟨⟨Z515,Z4158,Z515,Z515⟩,⟨Z1328,Z5733,Z1328,Z1328⟩,⟨(R u121 Z2126 121),(R (R Z7604 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 (R u42 Z2954 42) 57)⟩,⟨⟨(R Z730 u47 47),Z4690,(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1496,Z6342,Z1496,Z1496⟩,(R u46 (R u42 Z2360 42) 46),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3651,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1015 68),(R (R Z4854 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1803,Z6935,Z1803,Z1803⟩,(R u120 Z2697 120)⟩,⟨⟨(R u4 Z335 4),Z3881,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1177,Z5261,Z1177,Z1177⟩,⟨(R Z1998 u47 47),(R (R Z7271 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨(R u4 Z560 4),Z4250,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1375 91),Z5844,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u111 Z2216 111),(R (R Z7732 u64 64) u128 128),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u111 Z749 111),(R (R Z4745 u14 14) u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R u96 Z1541 96),(R (R Z6490 u64 64) u128 128),(R u96 Z1541 96),(R u96 Z1541 96)⟩,(R u111 Z2443 111),Z3375⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3721,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1076,(R (R Z4882 u14 14) u78 78),Z1076,Z1076⟩,⟨(R u4 Z1836 4),(R (R Z7015 u64 64) u128 128),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2728 53)⟩,⟨⟨(R u68 Z373 68),(R (R Z4002 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u120 Z1224 120),Z5356,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u111 Z2023 111),Z7365,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z599,Z4480,Z599,Z599⟩,⟨(R (R Z1415 u27 27) u32 32),Z6022,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,(R u42 Z2245 42),Z3086⟩,⟨⟨(R u1 Z814 1),(R (R Z4766 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1587 96),(R (R Z6626 u64 64) u128 128),(R u96 Z1587 96),(R u96 Z1587 96)⟩,(R u111 Z2487 111),Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R (R Z4793 u14 14) u78 78),Z917,Z917⟩,⟨(R (R u96 Z1654 96) u128 128),Z6781,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2606⟩,⟨⟨Z225,Z3787,Z225,Z225⟩,⟨Z1119,Z4932,Z1119,Z1119⟩,⟨(R u117 Z1907 117),(R (R Z7127 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2752 117)⟩,⟨⟨Z440,(R (R Z4040 u14 14) u78 78),Z440,Z440⟩,⟨Z1299,Z5687,Z1299,Z1299⟩,⟨(R u120 Z2072 120),Z7504,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u121 Z2942 121)⟩,⟨⟨Z707,Z4626,Z707,Z707⟩,⟨Z1458,Z6206,Z1458,Z1458⟩,Z2295,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3591,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z4840 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1750,Z6901,Z1750,Z1750⟩,Z2661⟩,⟨⟨Z301,Z3860,Z301,Z301⟩,⟨Z1155,Z5109,Z1155,Z1155⟩,⟨Z1962,Z7193,Z1962,Z1962⟩,(R u117 Z2788 117)⟩,⟨⟨(R u91 Z529 91),Z4182,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1334,Z5794,Z1334,Z1334⟩,⟨(R u46 (R u42 Z2147 42) 46),(R (R Z7642 u64 64) u128 128),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u121 Z2974 121)⟩,⟨⟨Z734,Z4722,Z734,Z734⟩,⟨Z1500,Z6362,Z1500,Z1500⟩,(R u111 Z2429 111),Z3319⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3684,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R (R Z4868 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1814,(R (R Z6945 u64 64) u128 128),Z1814,Z1814⟩,(R u120 Z2704 120)⟩,⟨⟨(R u4 Z345 4),Z3885,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1181,Z5277,Z1181,Z1181⟩,⟨(R u111 Z2005 111),(R (R Z7286 u64 64) u128 128),(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u117 Z2847 117)⟩,⟨⟨(R u4 Z566 4),Z4291,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1384 91),Z5868,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 Z2222 111),(R (R Z7758 u64 64) u128 128),(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z758,(R (R Z4750 u14 14) u78 78),Z758,Z758⟩,⟨Z1567,Z6526,Z1567,Z1567⟩,(R u111 Z2449 111),Z3384⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3732,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1090,(R (R Z4887 u14 14) u78 78),Z1090,Z1090⟩,⟨(R u68 Z1851 68),(R (R Z7026 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2735 53)⟩,⟨⟨Z384,(R (R Z4016 u14 14) u78 78),Z384,Z384⟩,⟨(R u57 Z1242 57),Z5415,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2032,(R (R Z7397 u64 64) u128 128),Z2032,Z2032⟩,(R u57 Z2920 57)⟩,⟨⟨(R Z621 u14 14),Z4494,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1420 u32 32),(R (R Z6097 u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u42 Z2256 42),Z3094⟩,⟨⟨(R u65 Z845 65),(R (R Z4772 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1591 91),(R (R Z6652 u64 64) u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 (R u53 Z2512 53) 57),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3550,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z950,(R (R Z4798 u14 14) u78 78),Z950,Z950⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z6817 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,Z2611⟩,⟨⟨(R Z250 u14 14),Z3801,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1124,Z5007,Z1124,Z1124⟩,⟨(R u117 Z1914 117),(R (R Z7151 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2760 53)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4045 u14 14) u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1310,Z5700,Z1310,Z1310⟩,⟨Z2083,(R (R Z7530 u64 64) u128 128),Z2083,Z2083⟩,Z2946⟩,⟨⟨Z713,Z4663,Z713,Z713⟩,⟨Z1470,(R (R Z6232 u64 64) u128 128),Z1470,Z1470⟩,(R Z2346 u110 110),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3596,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4844 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1764 u106 106),Z6908,(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2668⟩,⟨⟨Z322,Z3868,Z322,Z322⟩,⟨Z1161,Z5170,Z1161,Z1161⟩,⟨(R Z1971 u110 110),(R (R Z7226 u64 64) u128 128),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u91 Z538 91),Z4206,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1338,Z5821,Z1338,Z1338⟩,⟨(R u46 (R u42 Z2155 42) 46),(R (R Z7672 u64 64) u128 128),(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u111 Z741 111),(R (R Z4734 u14 14) u78 78),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1518,(R (R Z6398 u64 64) u128 128),Z1518,Z1518⟩,(R u111 Z2433 111),Z3341⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3691,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R (R Z4873 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,(R (R Z6981 u64 64) u128 128),Z1818,Z1818⟩,(R u120 Z2710 120)⟩,⟨⟨(R u4 Z352 4),(R (R Z3978 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5289,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2010,Z7298,Z2010,Z2010⟩,(R u120 Z2895 120)⟩,⟨⟨(R u68 Z581 68),Z4306,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1388 91),Z5966,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2230,(R (R Z7781 u64 64) u128 128),Z2230,Z2230⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4756 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R Z1574 u27 27) u32 32),Z6562,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u111 Z2453 111),Z3412⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3741,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1100,(R (R Z4892 u14 14) u78 78),Z1100,Z1100⟩,⟨(R u68 Z1859 68),Z7042,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u1 Z398 1),(R (R Z4022 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5540,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2055 u56 56),(R (R Z7443 u64 64) u128 128),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2930 121)⟩,⟨⟨Z640,Z4506,Z640,Z640⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6114,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,Z2274,(R Z3101 u128 128)⟩,⟨⟨Z882,(R (R Z4777 u14 14) u78 78),Z882,Z882⟩,⟨(R u91 Z1598 91),(R (R Z6672 u64 64) u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 (R u117 Z2550 117) 121),Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3493,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z903,(R (R Z4783 u14 14) u78 78),Z903,Z903⟩,⟨(R u96 Z1638 96),Z6716,(R u96 Z1638 96),(R u96 Z1638 96)⟩,Z2582⟩,⟨⟨(R u65 Z207 65),Z3776,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1108,(R (R Z4901 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1871,Z7077,Z1871,Z1871⟩,(R u117 Z2744 117)⟩,⟨⟨(R u65 Z422 65),(R (R Z4029 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1279 121),Z5569,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2062 120),(R (R Z7473 u64 64) u128 128),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z647 u78 78),Z4534,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u96 Z1433 96),Z6150,(R u96 Z1433 96),(R u96 Z1433 96)⟩,Z2287,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z966,(R (R Z4819 u14 14) u78 78),Z966,Z966⟩,⟨(R u65 Z1698 65),Z6856,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2639⟩,⟨⟨Z270,Z3833,Z270,Z270⟩,⟨Z1129,Z5039,Z1129,Z1129⟩,⟨(R u46 Z1935 46),Z7176,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨Z500,Z4126,Z500,Z500⟩,⟨Z1322,Z5727,Z1322,Z1322⟩,⟨(R u121 Z2121 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z727 u47 47),Z4683,(R Z727 u47 47),(R Z727 u47 47)⟩,⟨Z1481,(R (R Z6292 u64 64) u128 128),Z1481,Z1481⟩,(R u46 (R u42 Z2354 42) 46),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3635,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4851 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1789,Z6923,Z1789,Z1789⟩,(R Z2692 u56 56)⟩,⟨⟨Z332,Z3877,Z332,Z332⟩,⟨Z1167,Z5224,Z1167,Z1167⟩,⟨(R Z1976 u110 110),Z7260,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨(R u4 Z554 4),Z4230,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1372 91),Z5836,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2212 u47 47),(R (R Z7696 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u111 Z746 111),(R (R Z4742 u14 14) u78 78),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1535,Z6430,Z1535,Z1535⟩,(R u111 Z2440 111),Z3357⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3713,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1067 117),(R (R Z4878 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),Z7004,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2724 53)⟩,⟨⟨(R u68 Z367 68),(R (R Z3988 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u120 Z1221 120),Z5302,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u111 Z2018 111),(R (R Z7342 u64 64) u128 128),(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u68 Z590 68),Z4414,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1393 91),Z6002,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2239,(R (R Z7836 u64 64) u128 128),Z2239,Z2239⟩,(R Z3074 u64 64)⟩,⟨⟨(R u96 Z804 96),(R (R Z4762 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z6581,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,Z2472,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z914,(R (R Z4790 u14 14) u78 78),Z914,Z914⟩,⟨(R u96 Z1646 96),(R (R Z6747 u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2601⟩,⟨⟨(R u65 Z214 65),Z3783,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1115,Z4919,Z1115,Z1115⟩,⟨(R u117 Z1900 117),Z7108,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u65 Z430 65),(R (R Z4037 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1291,Z5680,Z1291,Z1291⟩,⟨(R u120 Z2068 120),(R (R Z7482 u64 64) u128 128),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u121 Z2939 121)⟩,⟨⟨Z651,Z4600,Z651,Z651⟩,⟨Z1447,Z6170,Z1447,Z1447⟩,(R Z2292 u106 106),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3585,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z4824 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u42 Z1720 42),(R (R Z6883 u64 64) u128 128),(R u42 Z1720 42),(R u42 Z1720 42)⟩,Z2658⟩,⟨⟨(R Z279 u78 78),Z3841,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1146,Z5071,Z1146,Z1146⟩,⟨Z1951,(R (R Z7187 u64 64) u128 128),Z1951,Z1951⟩,(R u117 Z2785 117)⟩,⟨⟨(R Z517 u27 27),Z4166,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1329,Z5735,Z1329,Z1329⟩,⟨(R u121 Z2128 121),(R (R Z7611 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z731 u47 47),Z4698,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1497,(R (R Z6346 u64 64) u128 128),Z1497,Z1497⟩,(R u46 Z2362 46),(R Z3237 u47 47)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3680,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1016 68),(R (R Z4856 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1805,Z6937,Z1805,Z1805⟩,(R u120 Z2698 120)⟩,⟨⟨(R u4 Z339 4),Z3882,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,Z5262,Z1178,Z1178⟩,⟨(R Z2001 u47 47),Z7273,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u4 Z561 4),Z4258,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1377 91),Z5845,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2219,(R (R Z7740 u64 64) u128 128),Z2219,Z2219⟩,(R u121 Z3026 121)⟩,⟨⟨(R u111 Z750 111),(R (R Z4746 u14 14) u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1544,(R (R Z6492 u64 64) u128 128),Z1544,Z1544⟩,(R u111 Z2445 111),Z3376⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3722,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1079,(R (R Z4883 u14 14) u78 78),Z1079,Z1079⟩,⟨(R u4 Z1837 4),Z7017,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2729 53)⟩,⟨⟨(R u68 Z377 68),(R (R Z4004 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z5383,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2026,(R (R Z7369 u64 64) u128 128),Z2026,Z2026⟩,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z615,Z4482,Z615,Z615⟩,⟨(R (R Z1417 u27 27) u32 32),(R (R Z6028 u64 64) u128 128),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,Z2248,Z3088⟩,⟨⟨(R u1 Z828 1),(R (R Z4767 u14 14) u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u96 Z1588 96),(R (R Z6628 u64 64) u128 128),(R u96 Z1588 96),(R u96 Z1588 96)⟩,(R u111 Z2489 111),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u27 27),(R (R Z4794 u14 14) u78 78),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u96 Z1655 96) u128 128),(R (R Z6792 u64 64) u128 128),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2607⟩,⟨⟨Z228,Z3789,Z228,Z228⟩,⟨Z1120,Z4935,Z1120,Z1120⟩,⟨(R u117 Z1909 117),Z7132,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2753⟩,⟨⟨(R u42 Z456 42),(R (R Z4042 u14 14) u78 78),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1300,Z5691,Z1300,Z1300⟩,⟨(R u120 Z2073 120),(R (R Z7511 u64 64) u128 128),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u121 Z2943 121)⟩,⟨⟨Z708,Z4628,Z708,Z708⟩,⟨Z1459,Z6210,Z1459,Z1459⟩,(R Z2321 u47 47),Z3158⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3593,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4841 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1760 u106 106),Z6902,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2663⟩,⟨⟨Z302,Z3861,Z302,Z302⟩,⟨Z1156,Z5114,Z1156,Z1156⟩,⟨Z1963,Z7197,Z1963,Z1963⟩,(R u117 Z2789 117)⟩,⟨⟨(R u91 Z531 91),Z4186,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1335,Z5808,Z1335,Z1335⟩,⟨(R u46 (R u42 Z2149 42) 46),(R (R Z7651 u64 64) u128 128),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u111 Z735 111),Z4727,(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1505,Z6366,Z1505,Z1505⟩,(R u111 Z2430 111),Z3323⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3686,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R (R Z4869 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1815,(R (R Z6958 u64 64) u128 128),Z1815,Z1815⟩,(R u120 Z2705 120)⟩,⟨⟨(R u4 Z346 4),Z3886,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,Z5279,Z1182,Z1182⟩,⟨Z2007,(R (R Z7292 u64 64) u128 128),Z2007,Z2007⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z574 68),Z4292,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1385 91),Z5954,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2224,(R (R Z7762 u64 64) u128 128),Z2224,Z2224⟩,(R u121 Z3036 121)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4751 u14 14) u78 78),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1568,(R (R Z6530 u64 64) u128 128),Z1568,Z1568⟩,(R u111 Z2450 111),Z3385⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3733,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1092,(R (R Z4888 u14 14) u78 78),Z1092,Z1092⟩,⟨(R u68 Z1853 68),(R (R Z7030 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2736 53)⟩,⟨⟨Z387,(R (R Z4018 u14 14) u78 78),Z387,Z387⟩,⟨(R Z1256 u27 27),Z5417,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2035,(R (R Z7422 u64 64) u128 128),Z2035,Z2035⟩,(R u57 Z2922 57)⟩,⟨⟨Z637,Z4496,Z637,Z637⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R Z6098 u64 64) u128 128),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,(R u42 Z2258 42),Z3098⟩,⟨⟨(R u65 Z849 65),(R (R Z4773 u14 14) u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 Z1592 91),Z6654,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 (R u53 Z2518 53) 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3560,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z952 91),(R (R Z4814 u14 14) u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u1 Z1663 1),(R (R Z6828 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2613⟩,⟨⟨Z251,Z3805,Z251,Z251⟩,⟨Z1125,Z5009,Z1125,Z1125⟩,⟨(R u117 Z1917 117),(R (R Z7157 u64 64) u128 128),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2761 53)⟩,⟨⟨(R Z490 u106 106),(R (R Z4046 u14 14) u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1313,Z5701,Z1313,Z1313⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z7538 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z716,Z4668,Z716,Z716⟩,⟨Z1471,Z6238,Z1471,Z1471⟩,(R u46 (R u42 Z2349 42) 46),(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3611,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4846 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1765,(R (R Z6916 u64 64) u128 128),Z1765,Z1765⟩,Z2674⟩,⟨⟨Z327,Z3873,Z327,Z327⟩,⟨Z1162,Z5175,Z1162,Z1162⟩,⟨(R Z1972 u110 110),(R (R Z7237 u64 64) u128 128),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u53 Z2819 53)⟩,⟨⟨Z541,Z4210,Z541,Z541⟩,⟨Z1339,Z5823,Z1339,Z1339⟩,⟨(R u42 Z2160 42),(R (R Z7677 u64 64) u128 128),(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R Z2998 u106 106)⟩,⟨⟨Z742,(R (R Z4735 u14 14) u78 78),Z742,Z742⟩,⟨(R u96 Z1527 96),(R (R Z6400 u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u111 Z2434 111),Z3351⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3692,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),(R (R Z4874 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1822 4),Z6987,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2716⟩,⟨⟨(R u4 Z353 4),(R (R Z3980 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1210 96),Z5290,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u111 Z2011 111),Z7302,(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u120 Z2898 120)⟩,⟨⟨(R u68 Z583 68),Z4310,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1389 91),Z5974,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u111 Z2232 111),(R (R Z7790 u64 64) u128 128),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u96 Z790 96),(R (R Z4757 u14 14) u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z6565 u64 64) u128 128),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,Z2454,Z3413⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3756,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1101,(R (R Z4893 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u68 Z1860 68),Z7048,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u1 Z401 1),(R (R Z4023 u14 14) u78 78),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1271 121),Z5552,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2056 u56 56),(R (R Z7452 u64 64) u128 128),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u121 Z2931 121)⟩,⟨⟨Z641,Z4510,Z641,Z641⟩,⟨(R u96 (R u91 Z1426 91) 96),Z6126,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,Z2275,Z3102⟩,⟨⟨Z885,(R (R Z4778 u14 14) u78 78),Z885,Z885⟩,⟨(R u96 Z1633 96),Z6682,(R u96 Z1633 96),(R u96 Z1633 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,(R (R Z4785 u14 14) u78 78),Z908,Z908⟩,⟨(R u96 Z1640 96),Z6719,(R u96 Z1640 96),(R u96 Z1640 96)⟩,Z2585⟩,⟨⟨(R u65 Z208 65),Z3778,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1110,(R (R Z4902 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u53 Z1874 53),(R (R Z7081 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u65 Z424 65),(R (R Z4030 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1280 121),Z5570,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2064 120),Z7477,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z648 u78 78),Z4548,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1436,Z6162,Z1436,Z1436⟩,(R Z2289 u106 106),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨Z35,Z3581,Z35,Z35⟩,⟨Z970,(R (R Z4820 u14 14) u78 78),Z970,Z970⟩,⟨(R u65 Z1700 65),(R (R Z6862 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2646⟩,⟨⟨(R Z275 u78 78),Z3835,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1134,Z5042,Z1134,Z1134⟩,⟨Z1937,Z7177,Z1937,Z1937⟩,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨Z506,Z4134,Z506,Z506⟩,⟨Z1326,Z5729,Z1326,Z1326⟩,⟨(R u121 Z2123 121),(R (R Z7587 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u42 Z2952 42) 57)⟩,⟨⟨(R Z728 u47 47),Z4686,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1487,Z6306,Z1487,Z1487⟩,(R u46 Z2356 46),(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3642,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z4852 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1796,(R (R Z6931 u64 64) u128 128),Z1796,Z1796⟩,(R u120 Z2693 120)⟩,⟨⟨Z333,Z3879,Z333,Z333⟩,⟨Z1174,Z5233,Z1174,Z1174⟩,⟨Z1977,(R (R Z7264 u64 64) u128 128),Z1977,Z1977⟩,(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨(R u4 Z555 4),Z4242,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1373 91),Z5837,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2214 u47 47),(R (R Z7704 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u111 Z747 111),(R (R Z4743 u14 14) u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R u96 Z1537 96),Z6442,(R u96 Z1537 96),(R u96 Z1537 96)⟩,(R u111 Z2441 111),Z3372⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3716,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1069 117),(R (R Z4880 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),(R (R Z7008 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2725 53)⟩,⟨⟨(R u68 Z371 68),(R (R Z3994 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1222 96),Z5334,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u111 Z2021 111),(R (R Z7352 u64 64) u128 128),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u120 Z2908 120)⟩,⟨⟨(R u68 Z592 68),Z4418,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1394,Z6006,Z1394,Z1394⟩,Z2242,(R Z3075 u64 64)⟩,⟨⟨(R Z806 u78 78),(R (R Z4763 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u96 (R u91 Z1585 91) 96),(R (R Z6600 u64 64) u128 128),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,(R (R Z2479 u47 47) u64 64),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3527,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,(R (R Z4791 u14 14) u78 78),Z915,Z915⟩,⟨(R u96 Z1649 96),(R (R Z6763 u64 64) u128 128),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2602⟩,⟨⟨(R u65 Z218 65),Z3784,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1116,Z4926,Z1116,Z1116⟩,⟨(R u117 Z1903 117),(R (R Z7117 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u65 Z431 65),(R (R Z4038 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1294,Z5681,Z1294,Z1294⟩,⟨(R u120 Z2070 120),(R (R Z7488 u64 64) u128 128),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u121 Z2940 121)⟩,⟨⟨Z705,Z4616,Z705,Z705⟩,⟨Z1450,Z6178,Z1450,Z1450⟩,Z2293,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3586,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4825 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u42 Z1729 42),Z6896,(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2659⟩,⟨⟨(R Z280 u78 78),Z3854,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1151,Z5082,Z1151,Z1151⟩,⟨Z1954,Z7190,Z1954,Z1954⟩,(R u117 Z2786 117)⟩,⟨⟨(R Z518 u27 27),Z4170,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1330,Z5745,Z1330,Z1330⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z7622 u64 64) u128 128),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u57 (R u42 Z2956 42) 57)⟩,⟨⟨Z732,Z4704,Z732,Z732⟩,⟨Z1498,(R (R Z6348 u64 64) u128 128),Z1498,Z1498⟩,(R u46 (R u42 Z2365 42) 46),(R u111 Z3256 111)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3682,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1023,(R (R Z4857 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1808,Z6940,Z1808,Z1808⟩,(R u120 Z2699 120)⟩,⟨⟨(R u4 Z340 4),Z3883,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,Z5265,Z1179,Z1179⟩,⟨(R Z2002 u47 47),(R (R Z7277 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u4 Z563 4),Z4266,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1379 91),Z5846,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 Z2220 111),(R (R Z7747 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u111 Z751 111),(R (R Z4748 u14 14) u78 78),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨(R Z1551 u78 78),Z6494,(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R u111 Z2446 111),Z3380⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3725,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1087,(R (R Z4884 u14 14) u78 78),Z1087,Z1087⟩,⟨(R u4 Z1838 4),(R (R Z7021 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2732 53)⟩,⟨⟨(R u68 Z378 68),(R (R Z4006 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5397,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2030,(R (R Z7387 u64 64) u128 128),Z2030,Z2030⟩,(R u57 Z2914 57)⟩,⟨⟨Z619,Z4490,Z619,Z619⟩,⟨(R Z1418 u27 27),Z6078,(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R u42 Z2253 42),Z3092⟩,⟨⟨(R u65 Z840 65),(R (R Z4768 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1589 96),Z6634,(R u96 Z1589 96),(R u96 Z1589 96)⟩,Z2498,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R (R Z4796 u14 14) u78 78),Z940,Z940⟩,⟨(R (R u96 Z1656 96) u128 128),Z6798,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,Z2608⟩,⟨⟨Z244,Z3791,Z244,Z244⟩,⟨Z1121,Z4938,Z1121,Z1121⟩,⟨(R u117 Z1911 117),(R (R Z7136 u64 64) u128 128),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2758 53)⟩,⟨⟨(R Z461 u14 14),(R (R Z4043 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1302,Z5696,Z1302,Z1302⟩,⟨(R u120 Z2076 120),Z7522,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 Z2944 121)⟩,⟨⟨Z710,Z4642,Z710,Z710⟩,⟨Z1464,Z6213,Z1464,Z1464⟩,(R u111 Z2334 111),(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3594,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4842 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1761,Z6905,Z1761,Z1761⟩,Z2665⟩,⟨⟨Z303,Z3862,Z303,Z303⟩,⟨Z1158,Z5142,Z1158,Z1158⟩,⟨Z1966,(R (R Z7201 u64 64) u128 128),Z1966,Z1966⟩,Z2806⟩,⟨⟨Z532,Z4190,Z532,Z532⟩,⟨Z1336,Z5816,Z1336,Z1336⟩,⟨(R u42 Z2151 42),(R (R Z7659 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u111 Z738 111),Z4732,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1507,Z6378,Z1507,Z1507⟩,(R u111 Z2431 111),Z3331⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3689,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1053 117),(R (R Z4870 u14 14) u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1816,(R (R Z6970 u64 64) u128 128),Z1816,Z1816⟩,Z2706⟩,⟨⟨(R u4 Z347 4),Z3910,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1183,Z5282,Z1183,Z1183⟩,⟨(R u111 Z2008 111),Z7295,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u120 Z2891 120)⟩,⟨⟨(R u68 Z577 68),Z4302,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1386 91),Z5958,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2225,(R (R Z7768 u64 64) u128 128),Z2225,Z2225⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z780 u14 14),(R (R Z4752 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1569,(R (R Z6532 u64 64) u128 128),Z1569,Z1569⟩,(R u111 Z2451 111),Z3386⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3735,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1093,(R (R Z4889 u14 14) u78 78),Z1093,Z1093⟩,⟨(R u68 Z1854 68),(R (R Z7036 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2737 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4020 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5530,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2041,(R (R Z7433 u64 64) u128 128),Z2041,Z2041⟩,(R u57 Z2928 57)⟩,⟨⟨Z638,Z4502,Z638,Z638⟩,⟨(R u91 Z1422 91),(R (R Z6100 u64 64) u128 128),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2267,(R Z3099 u128 128)⟩,⟨⟨Z859,(R (R Z4775 u14 14) u78 78),Z859,Z859⟩,⟨Z1593,Z6666,Z1593,Z1593⟩,(R u121 (R u117 Z2538 117) 121),Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z954 91),(R (R Z4815 u14 14) u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1689 65),(R (R Z6838 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2623⟩,⟨⟨(R Z254 u14 14),Z3806,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1126,Z5010,Z1126,Z1126⟩,⟨Z1924,(R (R Z7166 u64 64) u128 128),Z1924,Z1924⟩,(R u53 Z2762 53)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4048 u14 14) u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1316,Z5707,Z1316,Z1316⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z7545 u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u57 Z2948 57)⟩,⟨⟨Z717,Z4674,Z717,Z717⟩,⟨Z1472,Z6242,Z1472,Z1472⟩,(R u46 Z2350 46),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4847 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1782,Z6917,Z1782,Z1782⟩,Z2680⟩,⟨⟨Z328,Z3874,Z328,Z328⟩,⟨Z1163,Z5176,Z1163,Z1163⟩,⟨Z1973,Z7243,Z1973,Z1973⟩,(R u53 Z2820 53)⟩,⟨⟨Z546,Z4220,Z546,Z546⟩,⟨Z1340,Z5826,Z1340,Z1340⟩,⟨Z2189,(R (R Z7681 u64 64) u128 128),Z2189,Z2189⟩,Z2999⟩,⟨⟨Z743,(R (R Z4737 u14 14) u78 78),Z743,Z743⟩,⟨(R u96 Z1528 96),Z6410,(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u111 Z2436 111),Z3352⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3696,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1062 117),(R (R Z4875 u14 14) u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1825 4),(R (R Z6991 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2721 53)⟩,⟨⟨(R u68 Z361 68),(R (R Z3982 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1212 120),Z5295,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u111 Z2012 111),(R (R Z7306 u64 64) u128 128),(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u120 Z2901 120)⟩,⟨⟨(R u68 Z586 68),Z4374,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1390 91),Z5978,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u111 Z2233 111),(R (R Z7807 u64 64) u128 128),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3052⟩,⟨⟨(R u96 Z792 96),(R (R Z4759 u14 14) u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u96 Z1581 96),(R (R Z6566 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u46 Z2465 46),Z3417⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3762,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1103,(R (R Z4895 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u68 Z1862 68),(R (R Z7052 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2741 117)⟩,⟨⟨(R u65 Z415 65),(R (R Z4024 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5557,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2057,Z7456,Z2057,Z2057⟩,(R u121 Z2932 121)⟩,⟨⟨Z644,Z4520,Z644,Z644⟩,⟨(R u96 (R u91 Z1427 91) 96),Z6130,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,Z2276,(R Z3103 u128 128)⟩,⟨⟨Z895,(R (R Z4779 u14 14) u78 78),Z895,Z895⟩,⟨(R u96 Z1634 96),(R (R Z6686 u64 64) u128 128),(R u96 Z1634 96),(R u96 Z1634 96)⟩,Z2560,Z3471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28452 ok28452)
