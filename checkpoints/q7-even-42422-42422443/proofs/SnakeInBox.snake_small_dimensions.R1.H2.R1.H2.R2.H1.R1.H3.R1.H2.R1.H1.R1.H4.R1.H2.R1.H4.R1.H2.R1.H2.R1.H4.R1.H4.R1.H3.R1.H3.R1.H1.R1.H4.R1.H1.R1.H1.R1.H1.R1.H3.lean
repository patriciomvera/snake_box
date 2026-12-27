import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s22962 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131950321729638) (lf 155653) (lf 155653)) (node (lf 8781505959783715651726) (lf 1135026961187029078) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107619411) (lf 122057602613296) (lf 6107619411) (lf 6107619411)) (lf 3293449)) (node (node (lf 11476787339) (lf 138552156323916) (lf 11476787339) (lf 11476787339)) (node (lf 104466222637226) (lf 7231862344203410636812) (lf 104466222637226) (lf 104466222637226)) (lf 69825364451415) (lf 3440973)) (node (node (lf 10268893331) (lf 1008908577555300396) (lf 10268893331) (lf 10268893331)) (node (lf 98531217821735768226848774) (lf 7969714097152671875092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131957033566408) (lf 3449251)) (node (node (lf 55528894341157) (lf 9298239976024551850036) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707800064226900869260) (lf 127553684439066) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507057856721) (lf 1089662))) (node (node (node (lf 1335435) (lf 16912449580) (lf 1335435) (lf 1335435)) (node (lf 3557187619) (lf 123153758863456) (lf 3557187619) (lf 3557187619)) (node (lf 1777753) (lf 107764756545596) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 81605370723237347941498886) (lf 835668) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685107381) (lf 7969876222341210996748) (lf 12685107381) (lf 12685107381)) (lf 1585320401457250336) (lf 3178841)) (node (node (lf 14563877015) (lf 119855223881772) (lf 14563877015) (lf 14563877015)) (node (lf 13490512069) (lf 990899680093700116) (lf 13490512069) (lf 13490512069)) (lf 1958125) (lf 3473791)) (node (node (lf 7046766631) (lf 8265123232001670463546) (lf 7046766631) (lf 7046766631)) (node (lf 122609439694991) (lf 7674728328156437577760) (lf 122609439694991) (lf 122609439694991)) (lf 8389599349) (lf 95666437783598))) (node (node (node (lf 319495) (lf 113261777895476) (lf 319495) (lf 319495)) (node (lf 103915996881045) (lf 5903597691702104670220) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159866572952) (lf 8560226106682844512324) (lf 123159866572952) (lf 123159866572952)) (lf 3522861)) (node (node (lf 5436088337) (lf 131956025983066) (lf 5436088337) (lf 5436088337)) (node (lf 12819243169) (lf 6493974567954688507918) (lf 12819243169) (lf 12819243169)) (lf 1013430876934635680) (lf 3490145)) (node (node (lf 119859250946194) (lf 95665968021550) (lf 119859250946194) (lf 119859250946194)) (node (lf 6107521035) (lf 96767089967126) (lf 6107521035) (lf 6107521035)) (lf 8389500973) (lf 13691314252)) (node (node (lf 1400875) (lf 1080976068271833164) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 990895283120865316) (lf 62128917192781) (lf 62128917192781)) (lf 1040507) (lf 918836587491065914))) (node (node (node (lf 1384581) (lf 123157785346106) (lf 1384581) (lf 1384581)) (node (lf 11511308765289616048152) (lf 5903651734897633214476) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 139103322218715) (lf 14765719640) (lf 139103322218715) (lf 139103322218715)) (lf 3506491)) (node (node (lf 10134659219) (lf 16912449638) (lf 10134659219) (lf 10134659219)) (node (lf 55531042054213) (lf 14765113358) (lf 55531042054213) (lf 55531042054213)) (lf 13208364209366475784230) (lf 3506539)) (node (node (lf 1279055281267048460) (lf 927840487741177908) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 12249124496039062568972) (lf 91269800181786) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8523735119) (lf 15301910628)) (node (node (lf 90673421238057828838834188) (lf 131948912230484) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132505178579145) (lf 107763280150566) (lf 132505178579145) (lf 132505178579145)) (lf 69826438225983) (lf 119855693643860)))) (node (node (node (node (lf 286731) (lf 12080021548) (lf 286731) (lf 286731)) (node (lf 26941189365801) (lf 123153758814294) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308436063486623812) (lf 7969930289725995352120) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3244303)) (node (node (lf 1155085) (lf 119860592590926) (lf 1155085) (lf 1155085)) (node (lf 104466155389082) (lf 90169349013516) (lf 104466155389082) (lf 104466155389082)) (lf 123710025195727) (lf 3178833)) (node (node (lf 2214797335) (lf 981896874993221676) (lf 2214797335) (lf 2214797335)) (node (lf 113263121064070) (lf 6936714443421567451156) (lf 113263121064070) (lf 113263121064070)) (lf 131957033337000) (lf 3219847)) (node (node (lf 1026913085091496068) (lf 8265060181606887161914) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 91270202834976) (lf 1695823) (lf 1695823)) (lf 1085498367919587504) (lf 98964972404780))) (node (node (node (lf 1597603) (lf 113261375242286) (lf 1597603) (lf 1597603)) (node (lf 31339638579237) (lf 125352782266468) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348809) (lf 8191327249606954909756) (lf 53332287348809) (lf 53332287348809)) (lf 3178785)) (node (node (lf 7600842263877932630150) (lf 1032276) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 138551150198964) (lf 7969930265536739541004) (lf 138551150198964) (lf 138551150198964)) (lf 123710025212065) (lf 3359067)) (node (node (lf 12416458905) (lf 138546787434540) (lf 12416458905) (lf 12416458905)) (node (lf 14027399365) (lf 118757188632596) (lf 14027399365) (lf 14027399365)) (lf 1958059) (lf 1105964)) (node (node (lf 3825606697) (lf 8412724206189379584058) (lf 3825606697) (lf 3825606697)) (node (lf 8191291231262545068174) (lf 7969930276531855818784) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8389566565) (lf 837768495663366196))) (node (node (node (lf 1368199) (lf 123157382692916) (lf 1368199) (lf 1368199)) (node (lf 101167217803412) (lf 5682263784414951669772) (lf 101167217803412) (lf 101167217803412)) (node (lf 12765696389844703002650) (lf 127556503011396) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3375413)) (node (node (lf 11879456911) (lf 125359358771296) (lf 11879456911) (lf 11879456911)) (node (lf 12416589985) (lf 990883187016384526) (lf 12416589985) (lf 12416589985)) (lf 107598678076773038304280644) (lf 3424613)) (node (node (lf 2214813709) (lf 981880384734838830) (lf 2214813709) (lf 2214813709)) (node (lf 13893198019) (lf 114359276273686) (lf 13893198019) (lf 13893198019)) (lf 16175177933) (lf 13825531982)) (node (node (lf 3959775267) (lf 1080976068271849548) (lf 3959775267) (lf 3959775267)) (node (lf 101553310987325458780586000) (lf 107763145932836) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1711436586065756268) (lf 1026922978548154426))) (node (node (node (lf 1646737) (lf 12483231802) (lf 1646737) (lf 1646737)) (node (lf 1515673) (lf 990876589812301836) (lf 1515673) (lf 1515673)) (node (lf 123160135155916) (lf 15571058792) (lf 123160135155916) (lf 123160135155916)) (lf 3350935)) (node (node (lf 5704458261) (lf 16107159664) (lf 5704458261) (lf 5704458261)) (node (lf 97926681115941660810297348) (lf 7305586274501646270484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 57731273498665) (lf 3408241)) (node (node (lf 1297089471455625232) (lf 98964502904884) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 114912724082829) (lf 101165404979226) (lf 114912724082829) (lf 114912724082829)) (lf 16175194287) (lf 16107044869)) (node (node (lf 26941189316623) (lf 1135026961187029076) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353737) (lf 8560118009296671146032) (lf 132506252353737) (lf 132506252353737)) (lf 14093884496544365527102) (lf 131950321729620)))) (node (node (node (node (lf 77978150488493595035746308) (lf 688172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11216124826914660876304) (lf 8855464095949909688410) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544308436063486509076) (lf 8191327247407931654200) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3195157)) (node (node (lf 5167751181) (lf 131955220676686) (lf 5167751181) (lf 5167751181)) (node (lf 68723570860085) (lf 96766418878476) (lf 68723570860085) (lf 68723570860085)) (lf 14967062734) (lf 3375445)) (node (node (lf 3825410069) (lf 5772050476) (lf 3825410069) (lf 3825410069)) (node (lf 5973286983) (lf 6936768486617095995412) (lf 5973286983) (lf 5973286983)) (lf 893003) (lf 3441021)) (node (node (lf 10846892702916925472774) (lf 927843786276061242) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 52232238784527) (lf 7674674284960909033504) (lf 52232238784527) (lf 52232238784527)) (lf 1085497268139327664) (lf 8926167084))) (node (node (node (lf 303109) (lf 123156980039726) (lf 303109) (lf 303109)) (node (lf 33538930286613) (lf 1135039055949430896) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426865689) (lf 127555966140476) (lf 66526426865689) (lf 66526426865689)) (lf 3227941)) (node (node (lf 1140973581) (lf 835670) (lf 1140973581) (lf 1140973581)) (node (lf 1564859) (lf 14765096972) (lf 1564859) (lf 1564859)) (lf 123709890961569) (lf 3490139)) (node (node (lf 1269787) (lf 138546787581996) (lf 1269787) (lf 1269787)) (node (lf 15638077641) (lf 127553281785876) (lf 15638077641) (lf 15638077641)) (lf 7584194661) (lf 12080685108)) (node (node (lf 11879653543) (lf 8855464078357723643962) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092016033906830) (lf 14765260832) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7852564533) (lf 981883683739484212))) (node (node (node (lf 598057) (lf 12080578612) (lf 598057) (lf 598057)) (node (lf 1564839) (lf 6789068428839538032652) (lf 1564839) (lf 1564839)) (node (lf 122610379350171) (lf 14765572166) (lf 122610379350171) (lf 122610379350171)) (lf 3211577)) (node (node (lf 14026940557) (lf 15033417824) (lf 14026940557) (lf 14026940557)) (node (lf 104466222547104) (lf 990888684574605326) (lf 104466222547104) (lf 104466222547104)) (lf 129757943210180) (lf 3359079)) (node (node (lf 4093861901) (lf 8264979113515059462196) (lf 4093861901) (lf 4093861901)) (node (lf 8043708269824413548682) (lf 6936696432321592819738) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1957999) (lf 1089622)) (node (node (lf 837765199679471754) (lf 1026932873280389196) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912858317001) (lf 6789194543922755797030) (lf 114912858317001) (lf 114912858317001)) (lf 14020088513050675347516) (lf 102263507845178))) (node (node (node (lf 7379454317793767374980) (lf 13690896460) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 94905178124558541550665770) (lf 6493974566855176880140) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 138553499295948) (lf 3227973)) (node (node (lf 810731505810817156) (lf 95665967710252) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1026932878448541828) (lf 6936669407425293664276) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 66527500754985) (lf 3359091)) (node (node (lf 2617548835) (lf 8855419039062914973748) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 104463939911706) (lf 114912724033677) (lf 114912724033677)) (lf 62129454063665) (lf 983045)) (node (node (lf 97318524510351) (lf 125352379449428) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855378520966094717072) (lf 103365904662576) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3416479) (lf 123151745466375)))) (node (node (node (node (lf 1597573) (lf 15301640236) (lf 1597573) (lf 1597573)) (node (lf 16174686377) (lf 1135026961187274842) (lf 16174686377) (lf 16174686377)) (node (lf 52232641372183) (lf 122058139484216) (lf 52232641372183) (lf 52232641372183)) (lf 3211543)) (node (node (lf 112159649513604) (lf 704596) (lf 112159649513604) (lf 112159649513604)) (node (lf 4094074925) (lf 7969840193544191967244) (lf 4094074925) (lf 4094074925)) (lf 53332689952801) (lf 3490133)) (node (node (lf 5973155865) (lf 123151745466412) (lf 5973155865) (lf 5973155865)) (node (lf 7047028805) (lf 7969840197942238478356) (lf 7047028805) (lf 7047028805)) (lf 811083) (lf 3359103)) (node (node (lf 1384489) (lf 102263037788218) (lf 1384489) (lf 1384489)) (node (lf 114912858267791) (lf 7969840204539308245024) (lf 114912858267791) (lf 114912858267791)) (lf 811091) (lf 138547391594540))) (node (node (node (lf 1351813) (lf 138550143057966) (lf 1351813) (lf 1351813)) (node (lf 93091568025196665124454420) (lf 972862188551864346) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15034163400) (lf 7969885260326791331908) (lf 15034163400) (lf 15034163400)) (lf 3375405)) (node (node (lf 2214731789) (lf 1032278) (lf 2214731789) (lf 2214731789)) (node (lf 12819341497) (lf 6124994650483552600078) (lf 12819341497) (lf 12819341497)) (lf 8302034753247350751392) (lf 3342687)) (node (node (lf 120409073868947) (lf 9297969756748374245422) (lf 120409073868947) (lf 120409073868947)) (node (lf 6107537483) (lf 7305631311597431685142) (lf 6107537483) (lf 6107537483)) (lf 8389501029) (lf 12483338298)) (node (node (lf 15637749925) (lf 1135009369001230394) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192783) (lf 990888686051000356) (lf 62128917192783) (lf 62128917192783)) (lf 1693419988130267192) (lf 1080962875541815348))) (node (node (node (lf 1384583) (lf 113262180548666) (lf 1384583) (lf 1384583)) (node (lf 1515577) (lf 8191020978444014092300) (lf 1515577) (lf 1515577)) (node (lf 999920078253801626) (lf 999920077514719312) (lf 999920078253801626) (lf 999920078253801626)) (lf 3359035)) (node (node (lf 1204243) (lf 138553766936676) (lf 1204243) (lf 1204243)) (node (lf 13356277955) (lf 107761669537806) (lf 13356277955) (lf 13356277955)) (lf 129757741613220) (lf 3309929)) (node (node (lf 4093812749) (lf 8265060178308352278580) (lf 4093812749) (lf 4093812749)) (node (lf 12249124497688531386436) (lf 87971265249306) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 7584210991) (lf 14630838362)) (node (node (lf 33538124849165) (lf 1135020364117229646) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353743) (lf 8560118003799113007142) (lf 132506252353743) (lf 132506252353743)) (lf 16980476092) (lf 112159112347724))) (node (node (node (lf 10403029131) (lf 125358016593996) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124557991190806554) (lf 990879888347234316) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 69825498701915) (lf 3227975)) (node (node (lf 98966248267908) (lf 1008905279020367916) (lf 98966248267908) (lf 98966248267908)) (node (lf 56630687948871) (lf 8559982885914686996500) (lf 56630687948871) (lf 56630687948871)) (lf 66528037642281) (lf 3252619)) (node (node (lf 11476983971) (lf 9298167918430513791028) (lf 11476983971) (lf 11476983971)) (node (lf 121509793800333) (lf 118757591285786) (lf 121509793800333) (lf 121509793800333)) (lf 13577312605488242360368) (lf 16912449541)) (node (node (lf 105015105904783) (lf 131949851967572) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839167571) (lf 114361021104176) (lf 5839167571) (lf 5839167571)) (lf 3178761) (lf 119855693889626))))) (node (node (node (node (node (lf 548869) (lf 8926462054) (lf 548869) (lf 548869)) (node (lf 8781505959783715618958) (lf 119855223881814) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972369477) (lf 127555160834096) (lf 48933972369477) (lf 48933972369477)) (lf 3326217)) (node (node (lf 13624270987) (lf 13691240524) (lf 13624270987) (lf 13624270987)) (node (lf 104466222637210) (lf 7969732107153134878732) (lf 104466222637210) (lf 104466222637210)) (lf 69825364451407) (lf 3457357)) (node (node (lf 83573018345606) (lf 1080966172666970156) (lf 83573018345606) (lf 83573018345606)) (node (lf 927851487757353094) (lf 990879888884105236) (lf 927851487757353094) (lf 927851487757353094)) (lf 131957033566376) (lf 3473785)) (node (node (lf 88253503491431971867082756) (lf 98964503199796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8707854109071898132620) (lf 6936714450018637217824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057660081) (lf 1032199))) (node (node (node (lf 1597579) (lf 1032236) (lf 1597579) (lf 1597579)) (node (lf 3959840803) (lf 1080987064327864416) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348821) (lf 108864268189756) (lf 53332287348821) (lf 53332287348821)) (lf 3375389)) (node (node (lf 9961593105863934074886) (lf 16107044948) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 16980091067) (lf 990899679556829196) (lf 16980091067) (lf 16980091067)) (lf 1585320401054597152) (lf 3227993)) (node (node (lf 10805780629) (lf 1080987063388209196) (lf 10805780629) (lf 10805780629)) (node (lf 14027399367) (lf 107762072190996) (lf 14027399367) (lf 14027399367)) (lf 1941707) (lf 3506559)) (node (node (lf 3288670245) (lf 8412697184591615311930) (lf 3288670245) (lf 3288670245)) (node (lf 122609439662223) (lf 7969876233336327274528) (lf 122609439662223) (lf 122609439662223)) (lf 8121131109) (lf 981880385204600878))) (node (node (node (lf 581639) (lf 12080283700) (lf 581639) (lf 581639)) (node (lf 846777897163456660) (lf 6493893502061884063756) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 123159866572952) (lf 8560262135479863541828) (lf 123159866572952) (lf 123159866572952)) (lf 3178801)) (node (node (lf 5436219409) (lf 14630715482) (lf 5436219409) (lf 5436219409)) (node (lf 12685090993) (lf 7674566188674247294990) (lf 12685090993) (lf 12685090993)) (lf 827491) (lf 3514795)) (node (node (lf 119859250946186) (lf 1008901980485763118) (lf 119859250946186) (lf 119859250946186)) (node (lf 13893214411) (lf 7969840199041750106134) (lf 13893214411) (lf 13893214411)) (lf 7315497005) (lf 13825064965)) (node (node (lf 3154485291) (lf 112158239785036) (lf 3154485291) (lf 3154485291)) (node (lf 53331750395921) (lf 8191201135623248773156) (lf 53331750395921) (lf 53331750395921)) (lf 1007707) (lf 102263507550266))) (node (node (node (lf 1646725) (lf 125356808634426) (lf 1646725) (lf 1646725)) (node (lf 1405189058262794264) (lf 6789095450437302304780) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 139103053766861) (lf 122060286967896) (lf 139103053766861) (lf 139103053766861)) (lf 3522875)) (node (node (lf 10403094675) (lf 1032294) (lf 10403094675) (lf 10403094675)) (node (lf 55531042086981) (lf 122055320911886) (lf 55531042086981) (lf 55531042086981)) (lf 1908841) (lf 3539307)) (node (node (lf 1279055281669701644) (lf 1026919677798547508) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 12249124497688531337228) (lf 7969786158045244817434) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 8523735087) (lf 1089638)) (node (node (lf 90673421238059478307602444) (lf 8456421460) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132506252353741) (lf 114360350015526) (lf 132506252353741) (lf 132506252353741)) (lf 1720444884832075870) (lf 123154228576340)))) (node (node (node (node (lf 548875) (lf 12482723884) (lf 548875) (lf 548875)) (node (lf 62125695688749) (lf 1080989262411497558) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544182333624451366932) (lf 8191291218610912624696) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3260687)) (node (node (lf 5167489035) (lf 123159127523406) (lf 5167489035) (lf 5167489035)) (node (lf 1548349) (lf 91268860657676) (lf 1548349) (lf 1548349)) (lf 123160269373646) (lf 3244369)) (node (node (lf 3825410071) (lf 1080976068271767596) (lf 3825410071) (lf 3825410071)) (node (lf 1646665) (lf 990882087907393556) (lf 1646665) (lf 1646665)) (lf 1080992018976014504) (lf 3375485)) (node (node (lf 1026919682161262724) (lf 8855355991966666555450) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535523139655) (lf 7674638256163890004000) (lf 44535523139655) (lf 44535523139655)) (lf 8892402629997261095088) (lf 102263507337260))) (node (node (node (lf 7158066364012550996100) (lf 11677630510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339638579221) (lf 131949851967590) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526963769431) (lf 118759872987196) (lf 66526963769431) (lf 66526963769431)) (lf 3244321)) (node (node (lf 927837190414786694) (lf 14630469718) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1564735) (lf 114358605185036) (lf 1564735) (lf 1564735)) (lf 123710025179297) (lf 3391835)) (node (node (lf 14563942553) (lf 8456552492) (lf 14563942553) (lf 14563942553)) (node (lf 14564270277) (lf 999920073488187412) (lf 14564270277) (lf 14564270277)) (lf 1663147) (lf 11678031918)) (node (node (lf 7046832169) (lf 8855446063959214129210) (lf 7046832169) (lf 7046832169)) (node (lf 8781587041621250719886) (lf 114359947362336) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8389566549) (lf 918833288956182580))) (node (node (node (lf 1630343) (lf 125356405981236) (lf 1630343) (lf 1630343)) (node (lf 103366241058964) (lf 5903624713299868942348) (lf 103366241058964) (lf 103366241058964)) (node (lf 12765696389844702937114) (lf 114362497499206) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3424565)) (node (node (lf 14026940559) (lf 131956428636256) (lf 14026940559) (lf 14026940559)) (node (lf 855787295642878112) (lf 91268994875406) (lf 855787295642878112) (lf 855787295642878112)) (lf 107598678076773038304280612) (lf 3457381)) (node (node (lf 4093911067) (lf 1080959575597563950) (lf 4093911067) (lf 4093911067)) (node (lf 14698537163) (lf 118757322850326) (lf 14698537163) (lf 14698537163)) (lf 16980484325) (lf 1089620)) (node (node (lf 12550791339) (lf 981896877409255500) (lf 12550791339) (lf 12550791339)) (node (lf 101553901283135817486237712) (lf 118758262374436) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 14020088513050675347516) (lf 1080966172666970117))) (node (node (node (lf 1384601) (lf 138550948364346) (lf 1384601) (lf 1384601)) (node (lf 12416622761) (lf 8191048000041778364428) (lf 12416622761) (lf 12416622761)) (node (lf 138553499295962) (lf 127558247841886) (lf 138553499295962) (lf 138553499295962)) (lf 3547567)) (node (node (lf 5704687637) (lf 16912449656) (lf 5704687637) (lf 5704687637)) (node (lf 918844288368394372) (lf 82473304375316) (lf 918844288368394372) (lf 918844288368394372)) (lf 66528037642343) (lf 3441009)) (node (node (lf 15100813465) (lf 1008905279020646452) (lf 15100813465) (lf 15100813465)) (node (lf 121509793849485) (lf 7969840201240773361690) (lf 121509793849485) (lf 121509793849485)) (lf 16040714415) (lf 16107217008)) (node (node (lf 34637904994319) (lf 119855223881812) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353681) (lf 101166881374256) (lf 132506252353681) (lf 132506252353681)) (lf 3162371) (lf 8926462036)))) (node (node (node (node (lf 1138821) (lf 704556) (lf 1138821) (lf 1138821)) (node (lf 11879702697) (lf 9298185953719744233562) (lf 11879702697) (lf 11879702697)) (node (lf 52232775721031) (lf 118759604551736) (lf 52232775721031) (lf 52232775721031)) (lf 3277077)) (node (node (lf 81000834017446539126980612) (lf 13825409102) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4094124077) (lf 6936804511016068513804) (lf 4094124077) (lf 4094124077)) (lf 1843297) (lf 3391829)) (node (node (lf 5972893717) (lf 8053751852) (lf 5972893717) (lf 5972893717)) (node (lf 7047028807) (lf 96766955749396) (lf 7047028807) (lf 7047028807)) (lf 892971) (lf 3473789)) (node (node (lf 11745435815) (lf 102260353433658) (lf 11745435815) (lf 11745435815)) (node (lf 52232104501263) (lf 7969822190140798730272) (lf 52232104501263) (lf 52232104501263)) (lf 958563) (lf 119855693643820))) (node (node (node (lf 565253) (lf 11677777966) (lf 565253) (lf 565253)) (node (lf 31339638464533) (lf 138546921832568) (lf 31339638464533) (lf 31339638464533)) (node (lf 103971162662587912732344344) (lf 118760007204926) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3227943)) (node (node (lf 2214731791) (lf 16107044950) (lf 2214731791) (lf 2214731791)) (node (lf 12819325103) (lf 122055186694156) (lf 12819325103) (lf 12819325103)) (lf 123709890896033) (lf 3539291)) (node (node (lf 6107127827) (lf 8456699948) (lf 6107127827) (lf 6107127827)) (node (lf 15638143177) (lf 7305604289999667413014) (lf 15638143177) (lf 15638143177)) (lf 8389533805) (lf 12080021511)) (node (node (lf 15637749927) (lf 1026922978078392378) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 122056528871456) (lf 1712209) (lf 1712209)) (lf 7852433461) (lf 1008905281503756340))) (node (node (node (lf 79791760605869320014184452) (lf 138550545711156) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1564823) (lf 6936642381429482881036) (lf 1564823) (lf 1564823)) (node (lf 121510733373595) (lf 122059079008326) (lf 121510733373595) (lf 121510733373595)) (lf 3227961)) (node (node (lf 11879587985) (lf 15301656676) (lf 11879587985) (lf 11879587985)) (node (lf 104465954111648) (lf 96766553096206) (lf 104465954111648) (lf 104465954111648)) (lf 129757943210148) (lf 3408231)) (node (node (lf 2214764557) (lf 8855274923874838855732) (lf 2214764557) (lf 2214764557)) (node (lf 1679437) (lf 7969714100451206758426) (lf 1679437) (lf 1679437)) (lf 7584211047) (lf 704519)) (node (node (lf 33538393350181) (lf 1026932873683042380) (lf 33538393350181) (lf 33538393350181)) (node (lf 123709085573325) (lf 990888686185218086) (lf 123709085573325) (lf 123709085573325)) (lf 1711436585663037500) (lf 1135009369605242938))) (node (node (node (lf 1006739467) (lf 13690912844) (lf 1006739467) (lf 1006739467)) (node (lf 94905178124558541550665754) (lf 6936696424625011425292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1826911) (lf 3260741)) (node (node (lf 83572884127876) (lf 918833285130780716) (lf 83572884127876) (lf 83572884127876)) (node (lf 1026932878649892996) (lf 7969687075554907602964) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 66528037642341) (lf 3424627)) (node (node (lf 3422855203) (lf 981883683269722164) (lf 3422855203) (lf 3422855203)) (node (lf 121510062301325) (lf 7969930273233320935450) (lf 121510062301325) (lf 121510062301325)) (lf 13577312605488510992464) (lf 1089656)) (node (node (lf 97318524477583) (lf 125352782102612) (lf 97318524477583) (lf 97318524477583)) (node (lf 8855446076609906966672) (lf 990896383437815856) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3449251) (lf 8926314582)))) (node (node (node (node (lf 1138823) (lf 835628) (lf 1138823) (lf 1138823)) (node (lf 16174686353) (lf 119855224127578) (lf 16174686353) (lf 16174686353)) (node (lf 12617996333166656897094) (lf 104466221613116) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3227927)) (node (node (lf 112159850864772) (lf 14630469716) (lf 112159850864772) (lf 112159850864772)) (node (lf 68723570810925) (lf 990895281510252556) (lf 68723570810925) (lf 68723570810925)) (lf 53332287299617) (lf 3359063)) (node (node (lf 10268893333) (lf 131948912230444) (lf 10268893333) (lf 10268893333)) (node (lf 5973352521) (lf 990895282047123476) (lf 5973352521) (lf 5973352521)) (lf 811051) (lf 3383707)) (node (node (lf 2751782949) (lf 1008908577555529786) (lf 2751782949) (lf 2751782949)) (node (lf 131406606508239) (lf 990895282852429856) (lf 131406606508239) (lf 131406606508239)) (lf 811059) (lf 810743599364210734))) (node (node (node (lf 1613957) (lf 11677974574) (lf 1613957) (lf 1613957)) (node (lf 93091568025198314593222676) (lf 846773493613166640) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123159866572952) (lf 8560181070686570725444) (lf 123159866572952) (lf 123159866572952)) (lf 3391789)) (node (node (lf 3288473613) (lf 123159932829786) (lf 3288473613) (lf 3288473613)) (node (lf 12819341489) (lf 6936651389728249266190) (lf 12819341489) (lf 12819341489)) (lf 1013431976714764448) (lf 3375457)) (node (node (lf 120409073868939) (lf 9297996778346138517550) (lf 120409073868939) (lf 120409073868939)) (node (lf 5167996939) (lf 7969714098252183502870) (lf 5167996939) (lf 5167996939)) (lf 7315693645) (lf 12483354682)) (node (node (lf 12416589993) (lf 102263038083130) (lf 12416589993) (lf 12416589993)) (node (lf 62127843434513) (lf 8560081973902582349860) (lf 62127843434513) (lf 62127843434513)) (lf 1693419988130136120) (lf 98964972961844))) (node (node (node (lf 1646727) (lf 12482936890) (lf 1646727) (lf 1646727)) (node (lf 66524279119913) (lf 8559955859918876213260) (lf 66524279119913) (lf 66524279119913)) (node (lf 120960977551514) (lf 14765654096) (lf 120960977551514) (lf 120960977551514)) (lf 3391803)) (node (node (lf 1543675923) (lf 15301853284) (lf 1543675923) (lf 1543675923)) (node (lf 13624713411) (lf 108861181181966) (lf 13624713411) (lf 13624713411)) (lf 57731273252903) (lf 3359083)) (node (node (lf 1279039888104259596) (lf 8855355988668131672116) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 12248998395249496195084) (lf 990882088310046746) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 8523735143) (lf 15033475168)) (node (node (lf 90671650296583557193433100) (lf 9298140911126400680014) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 123709085573265) (lf 101166210285606) (lf 123709085573265) (lf 123709085573265)) (lf 16980345020) (lf 112159112495180))) (node (node (node (lf 11476770955) (lf 13691043916) (lf 11476770955) (lf 11476770955)) (node (lf 105016045559963) (lf 8191075021639542636556) (lf 105016045559963) (lf 105016045559963)) (lf 69825498701911) (lf 3260743)) (node (node (lf 1252013892092182534) (lf 1080962874132037676) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 98530627489893313900199942) (lf 84672327663636) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 108807751488355205353373736) (lf 3375481)) (node (node (lf 1351717) (lf 1008905281033994292) (lf 1351717) (lf 1351717)) (node (lf 130306960629901) (lf 999920073890840602) (lf 130306960629901) (lf 130306960629901)) (lf 13577312604388730732592) (lf 16912523388)) (node (node (lf 7010555477762724118670) (lf 8456699988) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6107603027) (lf 8191327243009885143088) (lf 6107603027) (lf 6107603027)) (lf 3211529) (lf 125353251881060))))) (node (node (node (node (node (lf 548871) (lf 1135039056419192944) (lf 548871) (lf 548871)) (node (lf 8781505959233624260750) (lf 1026943867054456918) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 7969840217733447778360) (lf 46734814781461) (lf 46734814781461)) (lf 3195149)) (node (node (lf 11476885643) (lf 13825114190) (lf 11476885643) (lf 11476885643)) (node (lf 855787295844155546) (lf 990882087370522636) (lf 855787295844155546) (lf 855787295844155546)) (lf 69825364418639) (lf 3490125)) (node (node (lf 1253401) (lf 102262634922028) (lf 1253401) (lf 1253401)) (node (lf 927851487757353094) (lf 8191075026037589147668) (lf 927851487757353094) (lf 927851487757353094)) (lf 1080992018976014504) (lf 3506553)) (node (node (lf 125906229436579) (lf 1135006070600597556) (lf 125906229436579) (lf 125906229436579)) (node (lf 8707854107422429315212) (lf 90170691190816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132506789224625) (lf 1106046))) (node (node (node (lf 1335443) (lf 98967723868206) (lf 1335443) (lf 1335443)) (node (lf 3959840787) (lf 1135032458745266276) (lf 3959840787) (lf 3959840787)) (node (lf 66526426882133) (lf 114361826410556) (lf 66526426882133) (lf 66526426882133)) (lf 3490077)) (node (node (lf 783705509597364358) (lf 983124) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 139100906021045) (lf 8560172032700990390284) (lf 139100906021045) (lf 139100906021045)) (lf 123710025212121) (lf 3277145)) (node (node (lf 12416393365) (lf 1135030259721961516) (lf 12416393365) (lf 12416393365)) (node (lf 14564270279) (lf 108861583835156) (lf 14564270279) (lf 14564270279)) (lf 1941675) (lf 3539327)) (node (node (lf 3825541157) (lf 8855419042361449857082) (lf 3825541157) (lf 3825541157)) (node (lf 131406606491791) (lf 107762877497376) (lf 131406606491791) (lf 131406606491791)) (lf 8121131093) (lf 1026916381478387758))) (node (node (node (lf 1171591) (lf 12080300084) (lf 1171591) (lf 1171591)) (node (lf 103366442524836) (lf 7674485122781442850828) (lf 103366442524836) (lf 103366442524836)) (node (lf 1794139) (lf 118760409858116) (lf 1794139) (lf 1794139)) (lf 3244337)) (node (node (lf 9731956877) (lf 138553095848026) (lf 9731956877) (lf 9731956877)) (node (lf 12685090977) (lf 7969714093854136991758) (lf 12685090977) (lf 12685090977)) (lf 843875) (lf 3375461)) (node (node (lf 981886983751221386) (lf 8265123225404600696878) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13758980291) (lf 103364159832086) (lf 13758980291) (lf 13758980291)) (lf 16175177957) (lf 13825515598)) (node (node (lf 3959791659) (lf 112158642438220) (lf 3959791659) (lf 3959791659)) (node (lf 62128917192777) (lf 103365099356196) (lf 62128917192777) (lf 62128917192777)) (lf 1007675) (lf 1008908577555300357))) (node (node (node (lf 1253521) (lf 12483084346) (lf 1253521) (lf 1253521)) (node (lf 1515701) (lf 6936669403027247153164) (lf 1515701) (lf 1515701)) (node (lf 139103322218701) (lf 127557845188696) (lf 139103322218701) (lf 139103322218701)) (lf 3162431)) (node (node (lf 10403111059) (lf 16107110512) (lf 10403111059) (lf 10403111059)) (node (lf 97926090784102505085681668) (lf 5903633724897170210836) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129454243941) (lf 3285391)) (node (node (lf 1318945) (lf 98964100251700) (lf 1318945) (lf 1318945)) (node (lf 114912724082885) (lf 96767358402586) (lf 114912724082885) (lf 114912724082885)) (lf 7449731119) (lf 835591)) (node (node (lf 1433647) (lf 1080983764853276756) (lf 1433647) (lf 1433647)) (node (lf 123709085556881) (lf 14765309990) (lf 123709085556881) (lf 123709085556881)) (lf 1720444884832075838) (lf 125353251864660)))) (node (node (node (node (lf 286739) (lf 13690830892) (lf 286739) (lf 286739)) (node (lf 62125695688745) (lf 8412724223781565628506) (lf 62125695688745) (lf 62125695688745)) (node (lf 12544308436063486623764) (lf 114361557975096) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3326223)) (node (node (lf 3020038157) (lf 125358150811726) (lf 3020038157) (lf 3020038157)) (node (lf 33539064504365) (lf 7674638245168773726220) (lf 33539064504365) (lf 33539064504365)) (lf 15034212570) (lf 3260753)) (node (node (lf 5972893719) (lf 112158642372652) (lf 5972893719) (lf 5972893719)) (node (lf 4899528773) (lf 8560027921910960783380) (lf 4899528773) (lf 4899528773)) (lf 909421) (lf 3391869)) (node (node (lf 1026919682362613892) (lf 918836587021303866) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 52232238784583) (lf 7969786161343779700768) (lf 52232238784583) (lf 52232238784583)) (lf 1085498367919390896) (lf 112159112134700))) (node (node (node (lf 106501) (lf 11677646894) (lf 106501) (lf 106501)) (node (lf 29140480991253) (lf 138546787582054) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769429) (lf 14765490236) (lf 66526963769429) (lf 66526963769429)) (lf 3277089)) (node (node (lf 927837190347636870) (lf 15033172054) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 69823216705583) (lf 118756651761676) (lf 69823216705583) (lf 69823216705583)) (lf 123710025113761) (lf 3440987)) (node (node (lf 14564139161) (lf 1135039055815114796) (lf 14564139161) (lf 14564139161)) (node (lf 15638012101) (lf 14765162516) (lf 15638012101) (lf 15638012101)) (lf 130857723052202) (lf 11678048302)) (node (node (lf 7046897705) (lf 9298167921729048674362) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125297806) (lf 118757993938976) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8389566517) (lf 927840488210939956))) (node (node (node (lf 335889) (lf 12080431156) (lf 335889) (lf 335889)) (node (lf 1564857) (lf 6051198665889813790732) (lf 1564857) (lf 1564857)) (node (lf 12765696388194831515674) (lf 8560262136579375169606) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3473717)) (node (node (lf 10805715085) (lf 15033368672) (lf 10805715085) (lf 10805715085)) (node (lf 104466222612656) (lf 7674638246268285353998) (lf 104466222612656) (lf 104466222612656)) (lf 107598678076771388835266596) (lf 3506533)) (node (node (lf 1812111373) (lf 1135002772065714222) (lf 1812111373) (lf 1812111373)) (node (lf 13893197963) (lf 14765178902) (lf 13893197963) (lf 13893197963)) (lf 15906676941) (lf 1106004)) (node (node (lf 12550758563) (lf 8855446073854818779212) (lf 12550758563) (lf 12550758563)) (node (lf 101553901350691461298454544) (lf 1044956070835716132) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1711436586065756220) (lf 1080966174076698682))) (node (node (node (lf 1646745) (lf 12483280954) (lf 1646745) (lf 1646745)) (node (lf 1531963) (lf 8559982881516640485388) (lf 1531963) (lf 1531963)) (lf 1135030266232520908) (lf 3178821)) (node (node (lf 83418980840614172431630340) (lf 1032312) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8412634141899923931268) (lf 5903651739295679725588) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129454243913) (lf 3457393)) (node (node (lf 15100813457) (lf 1080962874132316212) (lf 15100813457) (lf 15100813457)) (node (lf 121510062301381) (lf 990895282449776666) (lf 121510062301381) (lf 121510062301381)) (lf 1974385) (lf 16107044871)) (node (node (lf 34637770711055) (lf 1080987063388209236) (lf 34637770711055) (lf 34637770711055)) (node (lf 8855446076609906966728) (lf 7231970450385677025328) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3195139) (lf 138547391594580)))) (node (node (node (node (lf 1204357) (lf 14630469676) (lf 1204357) (lf 1204357)) (node (lf 11879702673) (lf 1026940570264436826) (lf 11879702673) (lf 11879702673)) (node (lf 52232775720983) (lf 1044956072177893432) (lf 52232775720983) (lf 52232775720983)) (lf 3326229)) (node (node (lf 79174300680324) (lf 138552290541646) (lf 79174300680324) (lf 79174300680324)) (node (lf 68723570860077) (lf 7231952416195958210572) (lf 68723570860077) (lf 68723570860077)) (lf 53332690018385) (lf 3424597)) (node (node (lf 3825475609) (lf 8456405036) (lf 3825475609) (lf 3825475609)) (node (lf 5436416069) (lf 6936804515414115024916) (lf 5436416069) (lf 5436416069)) (lf 909387) (lf 3506557)) (node (node (lf 11745419427) (lf 1080966172667183162) (lf 11745419427) (lf 11745419427)) (node (lf 114912858300559) (lf 8191183119025716002848) (lf 114912858300559) (lf 114912858300559)) (lf 958547) (lf 125353251864620))) (node (node (node (lf 1155205) (lf 131953073193006) (lf 1155205) (lf 1155205)) (node (lf 33538661720085) (lf 882782501033508876) (lf 33538661720085) (lf 33538661720085)) (node (lf 103972048106303450790821912) (lf 14765506622) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3260711)) (node (node (lf 3288473615) (lf 983126) (lf 3288473615) (lf 3288473615)) (node (lf 1564847) (lf 127552744914956) (lf 1564847) (lf 1564847)) (lf 123709622460577) (lf 3162463)) (node (node (lf 6107127819) (lf 138546921832492) (lf 6107127819) (lf 6107127819)) (node (lf 1663051) (lf 84672461881366) (lf 1663051) (lf 1663051)) (lf 7584194637) (lf 12080701492)) (node (node (lf 11879653541) (lf 9298239979323086733370) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412365) (lf 127554087092256) (lf 53331750412365) (lf 53331750412365)) (lf 66527500640313) (lf 1026919680013271092))) (node (node (node (lf 1187975) (lf 12080627764) (lf 1187975) (lf 1187975)) (node (lf 1368215) (lf 7969660049559096819724) (lf 1368215) (lf 1368215)) (node (lf 122610245001371) (lf 8560262142076933308496) (lf 122610245001371) (lf 122610245001371)) (lf 3277113)) (node (node (lf 14027071633) (lf 131956697071716) (lf 14027071633) (lf 14027071633)) (node (lf 103366442483872) (lf 103363622961166) (lf 103366442483872) (lf 103366442483872)) (lf 1062977070777794724) (lf 3424615)) (node (node (lf 4093911061) (lf 837768495193604148) (lf 4093911061) (lf 4093911061)) (node (lf 42336231399437) (lf 990879889286758426) (lf 42336231399437) (lf 42336231399437)) (lf 8523751535) (lf 1106006)) (node (node (lf 26941055082509) (lf 112158239932492) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595533) (lf 8560081975002093977638) (lf 132505178595533) (lf 132505178595533)) (lf 139104127525053) (lf 112159112200268))) (node (node (node (lf 1812062219) (lf 119860458373196) (lf 1812062219) (lf 1812062219)) (node (lf 94905178124558541550600218) (lf 7674566187574735667212) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 53332690034775) (lf 3342661)) (node (node (lf 810731505810817156) (lf 927840484519739436) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1630279) (lf 990876590349172756) (lf 1630279) (lf 1630279)) (lf 66527500738601) (lf 3506547)) (node (node (lf 11208532131) (lf 1008905279423381556) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323533) (lf 114359544709146) (lf 130306155323533) (lf 130306155323533)) (lf 13577312605488510992432) (lf 983047)) (node (node (lf 131403519221927) (lf 8456552532) (lf 131403519221927) (lf 131403519221927)) (node (lf 8855446076609906933904) (lf 107763951239216) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3514795) (lf 1026940570734198874)))) (node (node (node (node (lf 1204359) (lf 16107044908) (lf 1204359) (lf 1204359)) (node (lf 1080961229026295952) (lf 1026943867188707424) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12617996333166656897046) (lf 7674728343549600366652) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3277079)) (node (node (lf 9961448974183116652550) (lf 15033172052) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8389107765) (lf 103363488743436) (lf 8389107765) (lf 8389107765)) (lf 1585320401457315920) (lf 3424599)) (node (node (lf 10805780631) (lf 8456421420) (lf 10805780631) (lf 10805780631)) (node (lf 7047094345) (lf 103364025614356) (lf 7047094345) (lf 7047094345)) (lf 614443) (lf 3408255)) (node (node (lf 3288670247) (lf 1080966172667199546) (lf 3288670247) (lf 3288670247)) (node (lf 122609573945487) (lf 103364830920736) (lf 122609573945487) (lf 122609573945487)) (lf 679987) (lf 918829990421299246))) (node (node (node (lf 122887) (lf 102266661453876) (lf 122887) (lf 122887)) (node (lf 103916265447573) (lf 14496325720) (lf 103916265447573) (lf 103916265447573)) (node (lf 15034163352) (lf 108864805060676) (lf 15034163352) (lf 15034163352)) (lf 3440941)) (node (node (lf 5435957261) (lf 125358956118106) (lf 5435957261) (lf 5435957261)) (node (lf 12819341473) (lf 82472901722126) (lf 12819341473) (lf 12819341473)) (lf 1013431976714698912) (lf 3408225)) (node (node (lf 102264984453258) (lf 837765196658720814) (lf 102264984453258) (lf 102264984453258)) (node (lf 6107553867) (lf 87970996813846) (lf 6107553867) (lf 6107553867)) (lf 7315693613) (lf 13690830853)) (node (node (lf 15637815465) (lf 1135009369135480890) (lf 15637815465) (lf 15637815465)) (node (lf 53331750395977) (lf 96768029491236) (lf 53331750395977) (lf 53331750395977)) (lf 13872496542763149099064) (lf 1135006071070359604))) (node (node (node (lf 1187973) (lf 12482953274) (lf 1187973) (lf 1187973)) (node (lf 66524279119897) (lf 81373255860236) (lf 66524279119897) (lf 66524279119897)) (node (lf 122060489179290) (lf 122059750096976) (lf 122060489179290) (lf 122060489179290)) (lf 3440955)) (node (node (lf 1812111379) (lf 16107044966) (lf 1812111379) (lf 1812111379)) (node (lf 111063963566275) (lf 114358739402766) (lf 111063963566275) (lf 111063963566275)) (lf 13208364209916567371846) (lf 3391851)) (node (node (lf 1279055281669750804) (lf 918833288486420532) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 100344827885064449117683724) (lf 8560027925209495666714) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7449927759) (lf 15033491552)) (node (node (lf 90673421238059478307651620) (lf 1135020364251758670) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178595473) (lf 103365233573926) (lf 132505178595473) (lf 132505178595473)) (lf 139104060407996) (lf 113258623975502))) (node (node (node (lf 13624254603) (lf 131955086458956) (lf 13624254603) (lf 13624254603)) (node (lf 103916399583387) (lf 87970325725196) (lf 103916399583387) (lf 103916399583387)) (lf 69825498701903) (lf 3342663)) (node (node (lf 10256777027746147745798) (lf 98964502642732) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 98531217785703672605851654) (lf 6789122476433113088020) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132506789388489) (lf 3408249)) (node (node (lf 55528894275619) (lf 1026919679140855860) (lf 55528894275619) (lf 55528894275619)) (node (lf 8707854109071898132676) (lf 14765211674) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507192074449) (lf 16912539772)) (node (node (lf 8781505959783715651750) (lf 138546921832532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704933443) (lf 118759067680816) (lf 5704933443) (lf 5704933443)) (lf 3227913) (lf 1080989263820882020))))) (node (node (node (node (node (lf 155659) (lf 11677319212) (lf 155659) (lf 155659)) (node (lf 1450033) (lf 123152148201558) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 103366441533496) (lf 48933972254741) (lf 48933972254741)) (lf 3162383)) (node (node (lf 13624369291) (lf 13825130574) (lf 13624369291) (lf 13624369291)) (node (lf 103366643761306) (lf 8191093036038052151308) (lf 103366643761306) (lf 103366643761306)) (lf 12913153249393756520526) (lf 3539277)) (node (node (lf 1677910037) (lf 102263037575212) (lf 1677910037) (lf 1677910037)) (node (lf 109964519030918) (lf 87970862596116) (lf 109964519030918) (lf 109964519030918)) (lf 128108407095464) (lf 3187075)) (node (node (lf 810740302977712260) (lf 8043699252721969889338) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8707854109071898083468) (lf 7969741125347505913888) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1085498367919587536) (lf 95666437472300))) (node (node (node (lf 1597587) (lf 112161863598126) (lf 1597587) (lf 1597587)) (node (lf 1482805) (lf 1135032458745413732) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 990910677894496316) (lf 48934106603545) (lf 48934106603545)) (lf 3522845)) (node (node (lf 927820697673220230) (lf 16912449620) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16980091061) (lf 107761535320076) (lf 16980091061) (lf 16980091061)) (lf 123710025212113) (lf 3342681)) (node (node (lf 14563877013) (lf 123153758814252) (lf 14563877013) (lf 14563877013)) (node (lf 15638012103) (lf 114359142055956) (lf 15638012103) (lf 15638012103)) (lf 1958091) (lf 1089580)) (node (node (lf 7046766629) (lf 981886981804605498) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092566125297862) (lf 7969885240535582031904) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121131061) (lf 1135002772535476270))) (node (node (node (lf 1237127) (lf 119858847760436) (lf 1237127) (lf 1237127)) (node (lf 103366442524820) (lf 78074720927756) (lf 103366442524820) (lf 103366442524820)) (node (lf 12765696389844703002698) (lf 14765555780) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3309873)) (node (node (lf 10805715087) (lf 14630764634) (lf 10805715087) (lf 10805715087)) (node (lf 12685025441) (lf 87970459942926) (lf 12685025441) (lf 12685025441)) (lf 1876069) (lf 3391845)) (node (node (lf 2214813717) (lf 8855419035764380090414) (lf 2214813717) (lf 2214813717)) (node (lf 14698520779) (lf 8560172038198548529174) (lf 14698520779) (lf 14698520779)) (lf 16980517101) (lf 13825064967)) (node (node (lf 3959808043) (lf 1008918473160179788) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192721) (lf 104464611000356) (lf 62128917192721) (lf 62128917192721)) (lf 2072701) (lf 1008908577555300359))) (node (node (node (lf 1384593) (lf 131953878499386) (lf 1384593) (lf 1384593)) (node (lf 1515689) (lf 7969687071156861091852) (lf 1515689) (lf 1515689)) (node (lf 1135030266232520908) (lf 14899970142) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3277119)) (node (node (lf 1220629) (lf 138554572243056) (lf 1220629) (lf 1220629)) (node (lf 97926681079912863791333380) (lf 6789077440436839301140) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66527500755045) (lf 3375473)) (node (node (lf 6509830169) (lf 1135006070466052148) (lf 6509830169) (lf 6509830169)) (node (lf 121510062301387) (lf 6936804518712649908250) (lf 121510062301387) (lf 121510062301387)) (lf 16175194319) (lf 1106022)) (node (node (lf 34637904994343) (lf 119854821228628) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178579089) (lf 990893084902883376) (lf 132505178579089) (lf 132505178579089)) (lf 1720444884831944766) (lf 8926314580)))) (node (node (node (node (lf 548883) (lf 13825065004) (lf 548883) (lf 548883)) (node (lf 11216124826914795094032) (lf 8855446081551400173658) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12544308434414017740820) (lf 990910677626060856) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3178773)) (node (node (lf 5167521805) (lf 13825261646) (lf 5167521805) (lf 5167521805)) (node (lf 4094124085) (lf 8560081960708442816524) (lf 4094124085) (lf 4094124085)) (lf 15034212558) (lf 3342673)) (node (node (lf 2214797333) (lf 1135020364117164076) (lf 2214797333) (lf 2214797333)) (node (lf 5436416071) (lf 90169885884436) (lf 5436416071) (lf 5436416071)) (lf 893027) (lf 3416479)) (node (node (lf 1368103) (lf 8265069188806141919290) (lf 1368103) (lf 1368103)) (node (lf 44535523106831) (lf 96767761055776) (lf 44535523106831) (lf 44535523106831)) (lf 1085498367650955440) (lf 113258623778860))) (node (node (node (lf 172037) (lf 119858445107246) (lf 172037) (lf 172037)) (node (lf 33538930286629) (lf 8456700006) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426865737) (lf 122058407919676) (lf 66526426865737) (lf 66526426865737)) (lf 3326241)) (node (node (lf 1187857) (lf 15301640278) (lf 1187857) (lf 1187857)) (node (lf 174826577149998) (lf 999920072951316492) (lf 174826577149998) (lf 174826577149998)) (lf 123709890961617) (lf 3473755)) (node (node (lf 7969822190145161576596) (lf 131949851967532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14564335817) (lf 122055723565076) (lf 14564335817) (lf 14564335817)) (lf 1941613) (lf 12080021509)) (node (node (lf 11342766245) (lf 1008908579568877626) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125265038) (lf 999920074293493792) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7852564565) (lf 98964972666932))) (node (node (node (lf 598041) (lf 131953475846196) (lf 598041) (lf 598041)) (node (lf 1515671) (lf 6493920523659648335884) (lf 1515671) (lf 1515671)) (node (lf 122610379350219) (lf 999920076843630662) (lf 122610379350219) (lf 122610379350219)) (lf 3178809)) (node (node (lf 11879456909) (lf 138553498501216) (lf 11879456909) (lf 11879456909)) (node (lf 104466222612640) (lf 7969786151448175050766) (lf 104466222612640) (lf 104466222612640)) (lf 128108474179749) (lf 3539301)) (node (node (lf 4093861909) (lf 8043618184630142189620) (lf 4093861909) (lf 4093861909)) (node (lf 14698504387) (lf 122055857782806) (lf 14698504387) (lf 14698504387)) (lf 16980484301) (lf 704517)) (node (node (lf 12550758539) (lf 1026932872072429644) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461164236816) (lf 14765293604) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1711436586065690684) (lf 1080966172666970119))) (node (node (node (lf 1646761) (lf 113263388508236) (lf 1646761) (lf 1646761)) (node (lf 34638576115755) (lf 84671790792716) (lf 34638576115755) (lf 34638576115755)) (lf 138553297944780) (lf 3195205)) (node (node (lf 99516071190675) (lf 16912466044) (lf 99516071190675) (lf 99516071190675)) (node (lf 1026930679425286276) (lf 6789095454835348815892) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 66527500755017) (lf 3482023)) (node (node (lf 123156108083344) (lf 8265123228703135580212) (lf 123156108083344) (lf 123156108083344)) (node (lf 130306155323589) (lf 103364428267546) (lf 130306155323589) (lf 130306155323589)) (lf 62129856716849) (lf 16107233392)) (node (node (lf 97318524510375) (lf 123153758814292) (lf 97318524510375) (lf 97318524510375)) (node (lf 8265082710607389065360) (lf 8560136023695180660784) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3326211) (lf 123151745466373)))) (node (node (node (node (lf 1335429) (lf 15033172012) (lf 1335429) (lf 1335429)) (node (lf 16174686383) (lf 9298239996915272777818) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 14765457464) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 918813498284261508) (lf 13825458254) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8389107771) (lf 101164465455116) (lf 8389107771) (lf 8389107771)) (lf 53332690018337) (lf 3473749)) (node (node (lf 5972959257) (lf 119852807929900) (lf 5972959257) (lf 5972959257)) (node (lf 5973286981) (lf 101165002326036) (lf 5973286981) (lf 5973286981)) (lf 909355) (lf 3539325)) (node (node (lf 783718705347707014) (lf 102262635135034) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 122609573945543) (lf 101165807632416) (lf 122609573945543) (lf 122609573945543)) (lf 958515) (lf 8926461996))) (node (node (node (lf 1220741) (lf 11677925422) (lf 1220741) (lf 1220741)) (node (lf 93091568025198314593337380) (lf 972858890016981012) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103972048137830297584074776) (lf 7674737355146901635140) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3309863)) (node (node (lf 5435957263) (lf 16912449622) (lf 5435957263) (lf 5435957263)) (node (lf 12819325103) (lf 81373390077966) (lf 12819325103) (lf 12819325103)) (lf 1013431976714764496) (lf 3318163)) (node (node (lf 6107389979) (lf 6862999539014284247086) (lf 6107389979) (lf 6107389979)) (node (lf 5302231115) (lf 6789122477532624715798) (lf 5302231115) (lf 5302231115)) (lf 7584194605) (lf 12482723845)) (node (node (lf 12416524453) (lf 1080966173606936634) (lf 12416524453) (lf 12416524453)) (node (lf 62127843434573) (lf 6936768495413189017636) (lf 62127843434573) (lf 62127843434573)) (lf 1693419988130267224) (lf 98964972814388))) (node (node (node (lf 1253511) (lf 112162668904506) (lf 1253511) (lf 1253511)) (node (lf 104465954029718) (lf 990873291277369356) (lf 104465954029718) (lf 104465954029718)) (node (lf 122060556427466) (lf 118761215164496) (lf 122060556427466) (lf 122060556427466)) (lf 3309881)) (node (node (lf 14027202705) (lf 15301804132) (lf 14027202705) (lf 14027202705)) (node (lf 4765294659) (lf 990896381156114446) (lf 4765294659) (lf 4765294659)) (lf 127558718357668) (lf 3457383)) (node (node (lf 4093911053) (lf 8043699249423435006004) (lf 4093911053) (lf 4093911053)) (node (lf 44535388872717) (lf 8191075029336124031002) (lf 44535388872717) (lf 44535388872717)) (lf 7584211023) (lf 14630821978)) (node (node (lf 33538393350157) (lf 113258154065998) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085573321) (lf 96768163708966) (lf 123709085573321) (lf 123709085573321)) (lf 16980476124) (lf 1026932874152804428))) (node (node (node (lf 9597722763) (lf 123158993305676) (lf 9597722763) (lf 9597722763)) (node (lf 94905178115550791936065562) (lf 7969714092754625363980) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 53332690034767) (lf 3162439)) (node (node (lf 98966046916740) (lf 981883680853491756) (lf 98966046916740) (lf 98966046916740)) (node (lf 56630151028807) (lf 8191048004439824875540) (lf 56630151028807) (lf 56630151028807)) (lf 66528037642313) (lf 3539315)) (node (node (lf 11476967587) (lf 8855446060660679245876) (lf 11476967587) (lf 11476967587)) (node (lf 130306960629957) (lf 8191327230915257237530) (lf 130306960629957) (lf 130306960629957)) (lf 13577312605488510795824) (lf 1106040)) (node (node (lf 131403519221903) (lf 131949449314388) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609772716176) (lf 108863462883376) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3383707) (lf 1080983766262743130)))) (node (node (node (node (lf 1204363) (lf 983084) (lf 1204363) (lf 1204363)) (node (lf 3959857203) (lf 8855464099248444571744) (lf 3959857203) (lf 3959857203)) (node (lf 12617969311018801217558) (lf 7969876248729490063420) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3293463)) (node (node (lf 9961593089371192508422) (lf 15301640276) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8389107757) (lf 104463000387596) (lf 8389107757) (lf 8389107757)) (lf 1585320401457315872) (lf 3473751)) (node (node (lf 12416393367) (lf 1080983764853276716) (lf 12416393367) (lf 12416393367)) (node (lf 7047159881) (lf 104463537258516) (lf 7047159881) (lf 7047159881)) (lf 109412288176133264657432618) (lf 3441023)) (node (node (lf 3825541159) (lf 102263037804602) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967695) (lf 104464342564896) (lf 131405666967695) (lf 131405666967695)) (lf 13651140117477859147826) (lf 927837189676056622))) (node (node (node (lf 188423) (lf 112162266251316) (lf 188423) (lf 188423)) (node (lf 101716973625493) (lf 5460875833932270125068) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564262040) (lf 7969930296323065118788) (lf 14564262040) (lf 14564262040)) (lf 3457325)) (node (node (lf 3288604689) (lf 14630568026) (lf 3288604689) (lf 3288604689)) (node (lf 12819308705) (lf 84671925010446) (lf 12819308705) (lf 12819308705)) (lf 1013431976446263456) (lf 3440993)) (node (node (lf 119857170497674) (lf 1080959575597416494) (lf 119857170497674) (lf 119857170497674)) (node (lf 6107521091) (lf 7305658333195195957270) (lf 6107521091) (lf 6107521091)) (lf 8389501005) (lf 13691297868)) (node (node (lf 15637881001) (lf 112155958083660) (lf 15637881001) (lf 15637881001)) (node (lf 62127843418185) (lf 990893084097576996) (lf 62127843418185) (lf 62127843418185)) (lf 1024123) (lf 98964973010996))) (node (node (node (lf 1253509) (lf 119859250413626) (lf 1253509) (lf 1253509)) (node (lf 1405154423310975000) (lf 82472767504396) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 123709890977997) (lf 999920078051590232) (lf 123709890977997) (lf 123709890977997)) (lf 3473723)) (node (node (lf 1812127763) (lf 983142) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 999920073085534222) (lf 1613893) (lf 1613893)) (lf 13208364209916567371814) (lf 3457387)) (node (node (lf 1279055281669750796) (lf 9298086853637220974644) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 12249124497688531386380) (lf 90170288537626) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 7449927727) (lf 15301640197)) (node (node (lf 90673421238059478307651596) (lf 6845808724) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 123709085556937) (lf 990896382766727206) (lf 123709085556937) (lf 123709085556937)) (lf 139104060407996) (lf 113258758389838))) (node (node (node (lf 10403045515) (lf 13691191372) (lf 10403045515) (lf 10403045515)) (node (lf 105015911211163) (lf 6936714439023520940044) (lf 105015911211163) (lf 105015911211163)) (lf 52232909938767) (lf 3375437)) (node (node (lf 1252047977019793414) (lf 981886979388424236) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 98531217821732469624815622) (lf 6936696429023057936404) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132506789388457) (lf 3424633)) (node (node (lf 29140078370853) (lf 1026919679543509044) (lf 29140078370853) (lf 29140078370853)) (node (lf 8117504253868195217548) (lf 122056126218266) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507191877809) (lf 1032197)) (node (node (lf 8781442908838841073806) (lf 1026940568519524438) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5704933395) (lf 14765391920) (lf 5704933395) (lf 5704933395)) (lf 3260681) (lf 125353252028516))))))
set_option maxRecDepth 524288 in
private def p22962 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1332659c543196535d60228d749a4701146914d6987aa35a26b2c5491ac936060678094860b012c1824ced8ac233b2662c1af198932fe01b8cbe81e300dc0784d7f80f202520cbc049032d0c1e02583068607012c181430980960c220c4c0390311322e2318c8a813300d404c40f7806e03da079c03701e502a602280a8815b01140564cab806e32aa081c047020502ae02280aa814b011405240a7808a029a04bc035012d026e01a809a81eb00dc07a40f9806e03e20c3c039030d063601c818c831700e40c542ed80760bb2175c03b05d50bc601d82f085df00ec17742f380760bca63fc5bf18fd0e56022839483a7075c0e98a888bd717ac0084083814a0204041852c9afb11440a04d7b98062ff42da8bea9af32e74612849b185535de2ad84de872b032c1ca8d758106029a6b9c1cb056e08026b8c895090a22da624c53d030207725f0cbe1189135be5b28149152135b658b814716d10b76192832b05b935ae0a3815314d135a62b383430759359e00d801d027d35962b383d50b19358e2b383dd0b1919662df86589ac3140c3624d359a6a1ea414d878a987b16fc61e4d5f8b5214e42e5c5bf0b951936326863f8dde18fa6aecbc5163a08cc6034d5b867a31b26acc56707b20eba2e6c5bf0b9931de0e38c769aaf2c1c0a68a7c9aab29f40a68b589aa7159c1ec858c999706045de4cb7880212042244c3d8b961c66665871896a312042f14a7394ca29cc0a68b5094cb051c0a98a648cb332dc32c4be197c2136c61e4237846e1b2e36586ef0c99354636487010c79353e294858c995b32b42cf4d4d8ace0f642c34d4b87aa161a6a4c569042e16226a3c6ef0d95027e01e809e9a8b156c26e45fd8df217f402946318c62014a6a1c6c90e021c426a0c6a10c2f1c1c30b49db93b6186a308c7090c2134fe14889009a7b23f414889068ca7036c07e46458ca6191269dc3eb00e134e62d886f38e021bcc2cf46078e0e181a4edc6f90c5527664ed89d91401276e240848513b5335e20d8cd709b9181638486049a6f04ac06980709a6b0a5414887889a6703540384d3185560b4a697c691081918c631885fc8d471a8c318c6f90d15050e37c86308283050c00f814093b3120c4ec4d2d8436086403845c998da16ac28885c88307068c0c1469d8e021a72695c0d700e132d62e28137196934a633586628daf1bbc36b47198e323382693c2a30bb533662628cd89a4b156c2f14d238192029a690c1cb19dd327617c84dc8bef17dc64e4d1f83960acc15182809a3b151c2ec4d1b81220b8c1b04d1987aa0eaa68bc34306f9345619680709a27344414345ff8bfe014a688c52b08b5194e37c86528caf1adc32b4d0f88021072686c5550bc5342e2b4858c8dbf1b7c28f434986960d22386c4610bb5173e2df85ce8be317c43864d0983960acc1424d05839614b2354c71b0d5132762e18c9c8d8314542f145e98b8217a2355c06900da05ba2fbc5bf0e321c742fb85f10e161aac68245f58bea1b02682c44b089214442ca85c8887b108c20e44398a8234142f1434d887201b421e43498ace14b2015c34d069200aa2f2c5c10ab61792270c4c509c1341e2d589648ba714fc2d585d29a0b336c2e74d03836606bc2694d0182d609a416746db8bee1b6c28f45d18ba2147c385871b0db51ac62fa86b099ff14fc67ec4830b8233ec2e4870b0bee1c646464cfb89060cf42b085c10b2a178c1f9844699f31c3c3554cf7810e04e41a7802a99eb178c1f9c3f30d5533ce013813e99e3139426f46d58daa1c7a677c2b1051133b624285e28d071bbc3414ceb88ca322a674c537076e0cdc048835e99cf15d4672c70d0e1e1ba2373c5030dcd338e2aa8ce18b82179266fc54d0a5933762a584d2973f2e7c58f8153153d336e66587188dab1c0436a46dd8dba147a66cc2f909c1335e36b86ef0d3d335628f86af0dde1b7a64dc1371935334e1fc841a99a314cc667c5bf0b91178e2e085e28cff111c1af86a90e3619fa666c6a919971c6c38545ff8dca17fa182c2d906093326256858c998f00dc0928070998b05d40c440f181c603c2661c1a904bd330609e813f04fe11542964cbf81c604940784cbd868e14b265dc04b064e01c265ccbb50ae22eaa04ac035012919de383867687bf0f7c0384cb78bee1c2c2e84cb584ee16742264cb383020a642f94cb18a961762657c33100e1143e28785d10e1617dc32c86f104e2146c2cf450f8a1e144c2cf8271195b1bcc380865c9957038407b4c81891232022f9c2e30b5e024426184cd0d9217cc31e8681195331e428e8360994f019421d4ca58ad60ec2651c71b0cb13286642849c87e717c438e43ed87da01a41f94c9f866e0d7a32dc5c10cb619842f885f50e3a1ac464ec5e30a2a112a63cc54318f1326e2e082ad0ac6071c2f48c7d04e931ce26185b10a7a31ca64cc3fb192f03ac2064c958a9e11a2649c6a907f60b8c2fb86910811324630d86f90c11323e1a3845a991b17042b085e29917153c2ef4c8985320604643c0eb1611321628186ba99070ac41404c818696115a63fc5ad0a820a6c2e54c7d8e3a31ee387865a98f302440f04c77843e09c263ac1cb050131ce0c084cc98e3170435486ab0bee17c4385871d0b9214342f14c6f8c0e1c1c34446dd8e1e1b72636c5c307f6111a281c71b0e311406280806f0a05) (q (ReplayFast.packedGroup 6 0xe1c291837e86d70dec1b5852c850f07341434e91824603ca747c02d017a17ba746c129018e34522c0c025004204f22bec5810afa14b2745c5450a0d3a2633e8620875f101c16b82e487530ea41d74e878936318a742c1770a593a0e06b83f69d030dcc1fb400d81f600340c84e7f864e0c2273ec5210a4e0e0a30ac6750c2939ee095844098d715c46354ce78a66339a73cc41701f939de730868a9ceb038c0794e7386da0baa738c079012d39be042813e814301cc05046b78d6e1822736c077018a029a735c50319c139a66708e6798fa09c2673cce7199d39960db81889cc7042472b80df0c12398630d80fc9a2b00ec68a400f8bfe014c30e867d01fa003c17d4e5f8d9216e26f2c4811bc925962d785b10b46259272ec5bb1cb7180c37d4e59816a02cc5c54e5780ea027a72ac0c1016e2b0235bc61b01f513ee05b85fb0d6e13ea729c5a50b4e25a26e3c5ad1b8d1c0619087009ca31b2438f4e4f85de0df2726c023012908460d48210894332142504e4b824e03e2505ca0b1966246a724ccdb0b9d391e04881629c8b108c0758e4387f21032720c0cd013538fe06380aa9c7b184430c4e3b80f204fa71cc0c5013538de2b185e89c6b0a942ec8525050d38ce1518e2e9c6316842e64e2f85620a0a716c29f1c5716ac6cc4e098a763822714c33906c1389e075840e9c4b17fc71246238d52188a712c6a5086927de215842313ed388e29f85ce9c430a2c0bd823a9c3f03ac0b04e1d80ca03ca70dc2a31c3314946414e17830216c42654e158562099415082ce9c2716ac2e64e1181a605ba707c2a70bb1383610381650595242e29f890a9c170fec2244e0985c61332015c02b0a59381e6678cdb0bcd38162068e038d261c72700c54d09a137fe2a08cce9297158c4a54dfb856637ea6dcc5ad1b7137f621284089217150448547098aca1c226fdc1cb1ba937e614e8df78b5a173221ec3f9087926066fb8981051e26d26fbc29d052e254a6fac06700d605ba6f9cdf3053a0a644964df393020a7c47d4df184fe14b26f7c06507ed372e14e8dca88370fe420d4ded8c2217e26f5c21f04ed37a60e282749bcf15ac296463187f210221e5c31d035a18c41e54de58b4231c26f1c71d1bc317c46674ddf8a7216a466740ad810202b26eec07b0129376e1fd86c0996b0d1c65a4dd987a6117c25e4dd78b56108c35e849e9bab0a841404dd3856631d2638cc71088e144428a8ccf19b6178a360c5ab0b9231c4223871d0d8119ae335868a8d7b1af435d85f10a063746667850d0bc5373e28186c1088d373635884489b9703ac0ae4dc999b6172a6e3c0eb053a103c2e58dc58d321c526e1c5a3080210946364d9588ca36526e0c0e5020536fe35887231a4936f667c84469b770bd41d34db9853a172a6dbc5ab1b15106e212841a9b6b152c2eb4db381060eaa6d8c5b70d361bea6d7c259048936b62a584d098db0b8c6364dab80fe02926d4c5f10df9174619b85d09b4f06fc2844da588361a743564da380fe02b26d0cbb5175a16d45cb4d9f89ce1c9629d872498db31b437b4d9d8e3a33e437b47078e0e31aa6cdcccd0b9536662a085ca8b9333e42f885c89b2f03f430b85ee9b2b153c2eb4d9380fe029a6c8c3d306860e9a10ac215042601c26c7c4c91b1b102434c86cc9b1714fc6674d898a9e118c2eb4d87854632c26c2c42518c5360e1a5846108ad35de2a785d89a8b10ac6314cd781aa05ba65bc339088d32d622f84568ba316fc0e382970ba108ae115840c98ef0cf42234c6d8812306634a86ac94cb169421685b68c8f0ce422542118bf6191c108472585c6132238dc42b0b6d1c3e06480aa8e13070c36f43a98a4e0ea2383cc190b6a318a380c2d9060d1bfe2f585ee8df310942db46f7867231b233fc5c30cfd10e62df84388a1f16fc2874083808a020a37ac4c519ad1bc619c8cb48b9316fc2e445f38a8617ca377c48319191bb62628d768dcb055453246e38b8a31da329c03f0ca51b462628d448d8f170465b41838062060a13ac5c504e9132626184c889bb131426e42e780660b9a172c03305c90ba601982e8812700b404940fd807e03f207fc03f01fd03ee01f80fa81db00bc076409d807a0272050c03d0141028e01e80a2832301040c842fd80860bf217fc04305fd0bee02182fa8603010c18045e78b82179a26fc4c509bd18ee387863a8d271c3c34946c38e1e1b1a301c71b0c051a6e38d86d08d1b1c6c34d46738dca19ca31ac6e50c69182e372860a8cf71b9434646798dca19ea338c6f90ce118ce37c86328c371be430d466b8df219e2320c66b0c81189e33586268d331b0c34c46858d861a12312c6c30c491b7e37786de8db31bbc37646c98e021bfa325c7010c951a5638086948d731c0436446698cd21ae233ac6690ce91a9e33486a68d1f19a4347467d8cd219f235bc6b70db1191e35b86468c6f1adc31b45ed8e1217b2337c7090cdd17ae38385ea8d6b1c1c35a46658e0e19922cfc6f70b3d1b8637a859e8c071bc42cf451f8dc6147a300c6e10a3d014e30180528bf7180402945f98bf6014a2f7c5f900a500462f780108bdb17b400846638cc619ac39285e899e3154c2628cf084e3171413842798b8a09e2139c5c504e509de2e282768897170c22544478b86111a224c5c3089111362e1844c8997130c26544cd8986) (ReplayFast.packedGroup 6 0x14ac6d94fcd87f61132193cf4909a20c9c76d4d2383fa348c1024fcb9f720a22269c50909a53b6e76d850909a13f2621f8121025a095a7e2cf0d00de0cb47e24d039a06065a7e3c19704ad3f160c384d29f873b541444f0d89b23b6c0c34ea78a92159c1a18d69074e3a6435283808a3f0ce428f86df1a521abc3784dbd96a210042408dbd0e3938d671a8fb90311399654e8b6f036f01e404c41898312038c1258e65048d0626753818900d606dc7864fc1840e163a7dfc5390b52132a1f2c34708b10f7e1f283de9f7b159c24483ac850f3ee41434fbb9cbe338a750c5550a62338c2798ea093cb265409b89e49f730084012813e9d6b3ad42ba4ec1813201ec7604fb79ca2338a7dac29b0386082c63f8c490e2f190438b4d3b87d234ea138c21f051a09c27d2c1bd1f4939860838e6080030c44000467f867219fa339c3110ce53e6618d8f988c6316ac3184c6d8b5e31b2699c0471a653c9e05b8f269a9b0c646a64e79821a39e2049c0b7012502a606480a89d1b06fc74643af86220eba74ac10d1d2937662448dd89f470cac21f4f5b83723d6a7bbc2a51eed3cde0958f369e530cb47944f2f86563cba752c5311d4932762ae8c9c814302c40504ef5836a062272cc0b71cb139560618e54921714cc4854d838912360a329c1070ca5190e05a820f1dea190a062c0c51f453ece0918e7484ab00f412a46a586421a92781c0c51e050c161908304998b00e46624fb19a521c5c2e64faf826e112a7d6c3f30bd13eae1b9858c9f5306f42854673821a0b5c20b82e90ce610d27d3c0d101353e9669685089eb70cb47ad4fa380ee39b478cc56b0149003e2b58daa8003010c20b800f1e3200047804fa189a20622051c39101453e7e065839d1b253e7629183ac9f3715ac1d54f99892a0e441e44f97819e35fa7cac0c91b5531be63783c89f2714a429583b09f2303441b98e709f1f0b6c1754caf837a32ba042c087010a14b27c6c3531e91161606b81bd0b0a08727c5c0d507ed3e262b383431f0f15242964f858a7e0ce41ac4d33823a34ca7c1c549068635a47c0c1f11eff03240414f7d866e0d627bdcce50aed2b2e45c889708fe231a35bc0b31595080e72b80df0d6d07ee101852903f53de62a585de9eef0a0429285de9eeb0dd47954f73818e364a7b8c11d1b82116a7b7c0cd1afd3db62d08dc89e7b0c5416b838d1e793dae1758f4905b60e9a7b4c54509a505c60b881909ecf00cc18a85fe9e4f01d47934a1f943e23727b2c3a31cd93c1e0688f069ec717fc7b0c61d01f53d7e11380ec9ebb00940cb4f5b899e141a7acc01f01293d5e228846a93b7276c0b44f55865a0bba7a9c0cd06f2025a7a8c12d1e9f0ccc21f4f4d819a025a7a5c0cd01293d2616c832105d53d1e0df80709e8b195c30f4f438a460ec27a0c0730162027a79fc32506053cf620c82fa9e7706e465d4f398f0a1e040384f37865e12d42204f3581c63c72799c015003a01c2798c30f071a0f22797c37905d53cb60df85069e5701ec03e852c9cc3036c7304f29899e0bb276fc1af1dbd3c9e1c7809e9a9b0b5c26d82fc812701cc1ab80928a2704846e041f78a8a35320f8c1f103ee14b20f1c0d106d201f404b41db83b6144c0f14f25895205ba791c12102053c862fd8f1f8cae097a78ec12701e5329e0348ca69e370e8c6c94f198cf217fc00182fa9dd302fc7744caf81ae32ba054c1f3032e00840544e73865239ca524c07501391b963728a490296294a731c0b31cc53c5e33b82fc9e2b041c06d80fa93ab13944ea4f13818a01dc0524f11803e03ca32ac5ff0b6a1952787c12708853c3607982469e170cac177411b8236038407946558caa0982784c2d70cd53c1e1b980969e0b006c02a80969e0701dc0544f018c3a03f277fc12301f109ce139815d1dfb18943304efb81fa3504219466b882619aa77cc0e301ed3bde05885fe9deb181c04e4a1f89ce13ac50f464999461922779c01f012d3bc608480fc9ddf0ccc2834d8f8a760b8c6c74eed826e11d420084489dd7049407c4e8181a23a02774c5fd15953b9e06883ee9dcb12144454abd890211e44cd4255807e095455e466b863612541c682fb0cd60f22100c5210a4a0802352c2d905dd19ce33986a49dc70c9421f4ee186960eb2565c62b02d10956020825515950c26191839706113b7e0ba81869dbb07341404edb89b206e42684ea58b463a9274fc42d1d3e127a76cc0c71b553b5e2c1857f0a593b56295845c8d830fec24186c09da70a942ec4ed18df616ea6e4cdc90bc51646696858f8b2214842c74ecf8a920f8c2c34c9d898a3272766c11d02053b2e6678da90b6d3ace75985729d930bd41d983a69d8f1a6c3854ec58e261b642b94ec389e616da6f1c5331bc53b0603c82849d7f0a8c6414ebd8e3e1b242db4ebb86960e9a75ccea309953ade75185b69c3338642ee4eb58b723ace36486ea9d63351c3574eaf8d0a1b32756c2f90de93aae2aa8535078215ca138c1c504e13aa62a78e0e9b5f1c8438f8d470d92132c2dc817b1b5d3a8675087209d4f092c122812501e51b0e36186e89cbf397c38f4ea589e61322751c6c30df93a8636c85749d3f32142f146e78dce178a74ec4db18d13a6e2d58cce9d3301dc06280948c1b19f43064e97827a37ec0524e95880e3a4e06d80ec870f1484293838086ff))) (q (ReplayFast.packedGroup 6 0xd34173897b135e249c50480eb053238cc15184251df22c620c4c2b1031117ce4a1834d0b8a2124075821f0be622b24a2c20704b20b4a4a1c92311911b4e20686930da5248e1738901854e32c2365c1811c2e1b2c11c45f3884a28f4807417f82fe22ec2f982e7128a24044d58923139a0ac40c48cb312ed24062a38e0f12860a8c48089509287151c70784c7128603ac4808ebf1c66073477c818b0d0e205a480c901196626224a2c5f311960b9c2318f7f10ef0a8c43046a58ace0f547f586a506f917ce17385a510ee248c14985f312ee03ac6598649139a04c41a3846308b517ce13282a7048a05ec2f98c8b139921de43b906505cd192610f81c5030209dc324823890ef251440b82e708c632cc43b494585ce250e2a38e0f10911fc604882e30a7a351c341863f0e4a0d8c7f384e307663f023f7c18b0d0f060414c8b0882ff41ac468894511960b9c151817f10c1167e10b8d0a82ff0b9c153828b12de118c0bf88c888073bf40b0417f85ce151c2e0834d02fe109442480eb043e403c51b80f7004e00947ea417f869a0b9c2a385c1138e1fc43f7896b123203ac10f81c5012241fc4a182170ad20ad42c69067140e0ecc262817f14aa3bac77f82d282ff024407585430b4a10bc218817f0d0e167c201836282ff0244313864102c631e47f3817f1dd125be1738db51191251646882e720d60a9c151828b1342283c506896f0a8e36d4234907f128a085c2b4858d06da0d9c26c8e851e1941fe10f8e68a0eb051c5944e69855a158c0e38e68a0d70b9c68e88caa02b021409e500f8b4a0fe421286031a5d08a626582290b7138161fd85a5084a38145a84c19881a30642234f7f8a8e17726a6ccc504ad32b613b8c3399461b12510c18f09be28824d4cd6508e120c634a900e8dc31c7463d82708ca33dfc1d545e1867a405220ec3fb0b4a087c09b828f0dc2113428e8519195a09da19dc21703f50b9e46782e705620b9c15585a511a20ad441888610ac61c647e242e78b4a0b9c0c488ad07f21094424906b20f637e217ec5410ac63db2173c5a5115a0fe421282e705fa25446fc80eb20f50bf62d28fc5084a0fe42d287110d2a41ac20642e7915a2344173907f044e10941fc85a50e261c4438586d70d2a1a743648503081210347e886f919da0b7c18c811109c606b412f864f0cee185c78a841f05ae353417e84df20ea26ac81189a885cf30cc45688d10b4a3f14113842507f216fc2d287130e221c2c36b86950d3a1b242818fd10df233b40d6900b0812103418c811104be193c32886770c2e19bc78a841d083e178402182d71a9a0bf483a84c5200a0b9c1378225044614fc2f5833b0dbd30ce4568425186541fe7168900a0fb15047b6507b8e221a542064189854209946fd8dd51dba0a0c0c48525048e340c83cc11b04ad30ce1a68c32a0ef1694218825d0b7541d627386eca0e71204456507189ce385a270c55b09c141be07b8b2ca0db0ab48134a1d89e62872370c21f0b4a146e35986b11a5209dc28d86e09f8b0a5c2e64fb185223ec2269c1871f8a134a054c1b1015141ae0758848a0d330ac61885b5180d419e7d382f10b1941962a385d6a0c70ca41d34b99920226240488a99013602640db8e4100ca007c5b58b9901e6051c58c5061807200dc125505f9b3a179a67accf50ded35866718d611ff941765968c61080e311a82dc4831ab541665be81471659415e2b383d50b1541562408ddaa04f158c6704feb87aa409c7f54ee59dca22b2829c5550a6630f2828c2071ac9413e1f98c76a09b03ac596504b8aaa3db27d8cfb10dc5222e46888bb0906222a682c5691a0941266158c21080e2c72823c32b08853e0e7c18d64a08b305c7758b2ca0872ec459681531561410613e852c9fd715241ea8feaa07f0f541a18380a07b0ca4179503b831e137a530c15914c140e636b84dea06f04dc2644e5b9cb61be281ac32b05e540ce2a584d89d6f16947fe84f31d6d3fce01d803909b136362d282e31b1a3ff2691c0c7010531b61fd8c6c99ef0fe47f941959a46065467b5031832a07f2817c45f205b0d1c1c1502b884a1be4814d0190811409e74c83aaa04b3cac04c50238a8a13427f4cfe904ed408609b844ca00b16ac2df83f92009407e04481dea03b0c742fe501b8ad60eb280cc4e305be134280bc47f1ab5174629f85650ba140562b286dea0270e3426e5011826e3fba807c147081940360c886350c393f762a98fdc82eb05d40cb44df8aa613ac26f500b805e00cc20750098d1619c4173500789d616e2334c54d09a918be334862ea00b131437944598696122422c500381ce1032757ceaf1c511be62d286f89fa316947e84dfd87f237f2800c51d04ed3ffe2b5834b0a593ff61718ea49ff704dc7ed4ff98ad60e9a7fbc06d00d6142a311cfdb0c460582361c6c30ae53fd609b88c69fe710942064ff186560baa7f7c3fb067a11327f6c023004e04f27f5c34307053fa62cd86de997b152465e4fe78122150c0ef4fe596362a6c0a98b9a9fc7150c36f4fe182b22e6a7efc1251ce93f762758574945b13cc5164fdb87f63f6619c844c85e3033c04d42db85b60bc2264c5af0a6213cc1fd82e306721324758844c9faf15642ba4fd59e1a3f141754cf3804633ca7e9cf2b1b011a3e029868f07913f4621285ba9f9f03446bf4db38a52) (q (ReplayFast.packedGroup 6 0x42b62738c9ca15705dc0e850a98a920f8c853c34708be0df27d5c5290a9201ec6c08faaa14b3cac04a50a389ce1b42850c86b055a20e2318c42505c636dc6e286309f6f3edc51e4eaf81223aba84fc89b0902226284ec2ad1d41426e0f080bb03b9426606180bd03bd3c7e78f861e9cbf13cc72f4dcf8d52373a84bc42d026536f619c8dbca12b0994167494392863492849c56110514246071813c9dfb0d2c77e508f9a1a394451e508d8ac6178a721c4231c851fc671687f10e25422e23784b6a113033c73847f1853e1fc236ec1c30db92a8e0488aa2a10f366c6ad50858a0e163a207c3fb05c6103a841c5c10ac20cdc36f87210bd1420627288dea0e30244553506b8aaa17a2833c7251a86172a809d0130ae532f62b48cbca09f04c481fc34b08b93e0e2998e9a8e33158c15687191f051386021804109c140ae13282d29b5336a46db502988be323a6d8cdb10dd940662b482170b153eb629984eb1d953b1e29984df1d8e333a363c4811f5a1b1a72fce5f1a19289e27584e5144d405e6868ff3878232827f4c325060d3f8e1cd852c9e8f0cc47a3467f8a86024433f4fe188f63432152c5a50a660a9437c46338df239445a8400d8c3618cc0064fd997fa2c4c2038bf4941b2e945d68407160d03c609180f081bb044c06e8a0c9f97008c0108fd49d5f1c941718eae9f8b007c03280f49bcf072c6f34fc1880211fc63b4fbf9f7e350c6ef4fbd862e0c6c7c24e5b8a92396a7ccc53d20e13e0e2d58fc49ef3054c7f04f4d839a3f2a77ec3d91f793bee05b8f98814702dc0514e098b5e3822769c549207d1c962d787249c2f14f470b4e8d808a3a32707c5471c1d36be2d18dae9d87019c28542378a7a385c0c082369923324404e4eb391b632cc42a4ea7851e0a4c47e4ea590ea22f465988149d4700940e84e8587c60e0c1bf8e7d068a3d547674e5b87c61632702c3d5074d37b614689349bc3024455645df8a9e177a6dfc2a70bb5367e48089729b3b0fec1fc8a029a1f343c6ef4d518a963fca6a5c06507dd352627381351d462992687c4e71a1d177e15385de998f154c2758cc69a1f36a45324d0b8a9610b42d286950d92327a67bc2df09c636b2678c8e109d6239a663ceb314c9327e8148a64992b0b641764b998ace0eaa5bbc3c10a6a15da0a1c561028500ae2b3802a9633043477d4abd8696122422e4a3d8b463b0a51bc47d0939288e6ce85e8935726ac241904e91f70a4c14788fa94430f642cf498f87c6263a507c0910a86327a506cded01d928262758c9c940f151c6a94a05826e3f624e6c5670a92352a4e3c47d077212724d7c5471a9126ae2b084830bd126862b084850bd1266e58e8b070296055c57d8e7114b924e61478938931f15242cf498982a229f24bbc3e30b1d25d61f184bc92df13ac36848778b4a21da4b5c2990386082c7f346a586861a924acc2a71c1e32542ed494399b6377a493c5671f052466291845a90c3169467b41bb8376331a3e3c06504391f160758b2a8dc304a40b7468d826e11222f9c6e119c517b6273853d0d950b9e6c58cdb19d909e63318278854b378437e425d86620fba110cef90505060e15282810a4a3b4a0a1c3371fc504d62d28d9e826717cc09982b110c104ce0a182e7030604cc7198189026208840759073026908864b58975090236fc363413585ce04cc719813103120a8c0a185f307f6169422486ad0d2a1034212891919622812099c183028617cc1fd85c305ce16943e287c713362af4212892712a203ac20686910d321aa4281868d0e0a405c36384470dee3434687898f026a04cc28c833f131226ac807854f07aa159c11085870bda138c30c85bd04ba03ea493c1430be60b9c13282a71a3a091c4d580e70aaa3812369c4eb09b91a4e1058b12830717cc0c189268ccb1b1c1f98b508be7050c09b834d0be609b42e184450cca10744b5842509021a4a34dc53d0c011a4e0a0848d16ed19962e1841d12f517ce0a182e7054e099412380e71a3a234446585551c0a22b2170c12302dd060e17382a704ca091c08d80e71a3a050c1fd85a51412288c4b784250da505fe1ea8ea682e70a4c0e285371fd1050e173817f0be625dc34d8943123215542e084f30a62130c2d283f9084a1be44d087030dfa1bec6a386d90d26140c7fe8ea5099615d42b98ce319da0b840b980c307921a2c34481430cca0abc1058183045a103248cc4c7133625ac75f8e33054603ac0e68ef90fde24624a1c69b02fe25dc2aa85c10be622ec17389af09e614c426186f913421c0c10f8d470db23ff4752857312b20b7c1d9854f068e250a4d7c5f302fe13cc34d85310b4a25ac10f80eb051e1b2c48c469b82fe25dc2f984f30a620b9c2d28265054e091c1228daf023605ec67184cb05561b146a382570d361c0c0c786f919e2281a4bbc977124e06244d7497792ee17140bf85f309e614c426185a512f603ac147821f0d9624644d0c5a507f2396a4bbc17f0be613cc29882e70b4a0994153824502f6132c6a387030df228224b7c2651442095a4a1c46306f9248e298820b1c2e23266a88c4890ef0fe4815484980f23d3240bc6c90d2a169420890190b6d17ce2f988c911760b9c491887705ce3de42318849102e03ac1a682e70532250c2128b9916323be471949439336271c1588e3301223b0477c8a52924f) (ReplayFast.packedGroup 6 0x170401a803b04861f943ff87d70a9e2a1c3da844305461f2420e87f50a0b0d1c2318384888704d41218d51150e1ed43eb8dd30f920a346758d510ffe1f9402f80630886425c61542438bda1f6c12190610f56322c675850484871e043db85ed0fb6090c3b18ceb20c21eaa3b1c05f0072018c221909720c21f445e542438b4600dc01c87d50f5e383c6c4824319d61fa43b182591cbd1f6e2f6805f00ba00dc01a803900c2018c0c08687053229fc0a98b83178200647928bc28bdb17b415387b71aa2017c02e806100c606043d580190fa211944c7850b1b1e31a23e8c1810f5e1e0402f803500c6110c84b908f0f72085c55681d517f917b615182a700be017400a80130072018403185ed0f5e1eac2a780190fc61f440a687f708c605145af47d1806e00e458745ed85461edc01b80390bda42fc3e145ed8516168c10f87d10faa03ac2f687d88fa30a8c14585a30a9e1f443ed87f7002a004c01c84630fc2051409b8b5e8fef00d400a8013007200ec1c28a85068e05340a28b5a8fb700dc01c8a5315061f823e8c21f0b461e0429e85c1006e00e4075841d0d96138c2798b0b135e118c3fb47b7806e00e43f587db0b5e2a1c3dd81810f6e0a8c3e880eb14a61fe4541c46316151ede54387bb05321fac01b8039190d04d63bd874b00c2017c02e806300322a0c5438aa31aa204d43d887f519661e4a09ac7811aa2170400a8013026a1ed420e91050f9104d6030805f00ba018c00c86f70d5a1a543578d470b4a04d420780eb0f6d2a8e6a887ff0f761fe42d782e307f61bdc35686951c4d2a0e541805f00c635442308443150e2a8c3ff87bb19661e5a551c037212e2ca46a8803b01d61ed41718c4495072a0c543c2a720c12a0e6a8803500762a0c3c48aa30f692a0e01b803b15060b8c0758b20950700dc01a8795149b02440758a568fc7017c01b8035007200ec0318a4d15022a1c2038a830fc62a126cbcc7f0b960a543d44d8f8f6a13cc3dc4d39807e365a669c1811f7d30ee23e8c8c96a711f42b08dc8968f151426c4b01898634e253bcb0114ee05345a94aff8a66173a529c299026e1922464c09105c62a9a3f1c4a508851f4e5298aff02922bc23dfc2f919a51ece0ec87888f5b1f246a887d28ee713ac53242018402167a36dc4c30db618e462447638fc211e43f1475b8b5e363a3a8c7ad09061ec2282c7bf0f6611e43d8408f9c2e0a344644019a1fe01c42398f3321fa3ce461d856b06961d2c081875108f61d6c047873f0ee61d8417187610ea2006401d8473060e1d8c1d383d90ed614145a347738ad61dcc3b14da99b521be23b9cd510ef600642ad8307074e0ecc1ec876b1ab61dca7d6d0971f5930ee3a284850ea12d1e2728c3b08322d1a047c0350076023a87ed0ff21fa01c2857c265215d441609f8d20a207336c70950ffa1fe3ce2102c049008a14ac2938204a1ff43fc880c755090a1d2287fc04b008a11cc652834b0eaa12043ac50fd9e721d5c2408750992b0c8464a4ef7805a00f477b4f67816e3d9a87dc1b10582095a87cc1231e4943de1e98e38a1eb0b5c17d500da01a03ea879c3130bfd1a8e18d83c90d4610ca321c0730c8543c61c4847d1115439e25690e6a1df124c0b750ed823a3702875c0d521d304ac0b750e78246335a872c0c102d13c467888094a1c70dcc7d350e1819a025486fc01f1d214376063816e9bdb042c1014d3d89ce13944724ce58aea339485b49bd9a7a26f46f68984a1b73ccc07950d9847a3baa833c5af20cd435e86b8935052e241a86bc293053e26f286ac461028130ce70b8c3304e134f669e829b052a2552833c53920cd432610b90c8a1a70ad410b82d293eb27d427389fa93df27bc46649238386248a868c98301d627ea4fec98501d627f2867c5250a521622866c9f913f613cc4f950cb89d6238a864c5691ae527be09989eea18f2c7c58981eb156d431609988cca1872ec462d849918cd43065d88c610936316a85fc0eb03022c3a7cec5211f392e1601b803500722c3c544815317093dae1968f6a9da311e42d290971b9e3b427a1d0970b7537962008de49ab714fc2d084eb1d8a362a62cc5211e85313e37784830e3a33e46ad4adf98b22b7c1c78c4ea17b0f4c1d450bb95ba0e4c62550b98b423eb2837cc5d18a60e3c5714d198ace012c02283431a313cee5558b75029a2c9a328c567069619442c546dd8a821b7276ac0391e7504e6433813911d2239c1ff8e6785461c3237fc0eb14b904e6474813907ff22cc23d88ca8273219c45983ff0312228c42780eb0272117c43e8db90e221a5443088e48273213c45180eb027241ba1ffc47302f90ff64598485112105f676a8cee811f117c1e9837e811703ac6dc87150c4a0584045808f02ba1c4434a87131a8e16ac29f82e320ce38246e38411034e0c7c0be83fd07fe045c37f4aa385c62a8a5a7c413082e2d3a6f4c2931bd1047e08f8dc09ccb158c2cb469b854e3992233c45108cd100e10f80eb080609da342c6850d3537ae10381fa8cb30a3c09b8dea8a1f196413b43638b32164c2cd850e86b70d8c288835a8b2f30f467085971ccd42de29985ca8d37130c2e281c50d351806261853b066e180285ac1cd051142ce13282a1048933662ae8cd898e310042408c709b7314fc6dc50b1830231e2857c039006e0922702c3431c09)))) (q (q (ReplayFast.packedGroup 6 0x16842d68d0688231214455440b805e00b4525426384c603fe7a280fe86ab07ac0f48bde866b2b4456481e715ad092e4f981810b6214f410f81c5051a092c70b86cb0d8a1b3c651864104ee05340f0424b93ea27ca11acb1d02a62a72118c10d0216303a117c10d01f907662088595081504d60e581fc80c7350432940618b56366c7e6405f85e20b4202ec63f0e26173a01dc52b070100e62d68cd08027004c02f805d00c2018c79c40378a6213cc75740358b86147a00bc5470b1900562b383d909123aea009c0170f2e172c00990af006e00e400a803503020cd41aa40398f72082c3c44037a15e005c3dd80170f2e172c0098015215e00d402e813500c2087401c8cca806b017409a8061043a354401b803500721ff43ca87b504162ef45898a9103b208cc5f88beb058a054c5c740178496005411882a300c2004c0318d510a1642bc2e58563026a017401c821d088608bc3ca87b5002e0a645db4017846200542e58563215e018400980631aa2142c151824b00ba04d410e8443045e1ed42d38795006e00ec0ec8b111476005c5f641d9806e00d40ec8235149d08be01a80390b4614c42798bbb1d6a2a3c5f7822f0f65110e009876a8497004c3b585cb04161c9a118c0610026018c00a8d510a1642bc2e5824b006e00e42f98443041617b43c587890b4613cc156907f1f7608bc1188b0c8be7004c2e587cd0d261ee2221d0af0026172c125813500ba018410e84430bda42743c5444380c2004c03180151aa2142c2e5824b08861eb43da82ad0be5110e01c84f31d422eec15681810f5100562218015002604d402e803900c208745de44438496004c40284430b9500561258013100a172c00a844384161e62116c14d16c900561258037006a00545898a910f3207645f890af0f7a08cc5f5822d0fd90056009813500ba018410e4013849600dc01a80150026110c85787bd0cd2075437f87ec8cd3110c12590af0f7a00dc01c8b0f01d61fb2221c013002a172c1258037006a383c19a844303aa2a7452e82a30e62060411987ad152e0ab415c8a9e8887005400983351c1e172c01c8bc505460d543d48b85055a0af45e3435580722f141518039006e2c3c2e58b85057a2f1c15680eb0f850cd601a803903a5004e00a80130532004c14590610e61004e12580130ef508b601b80eb05862c4a009c0131a39005e2e087b50ffe1f94119822d080e101472e40138b9642bc6a8824b0546004c3da907f0f59004e2e085cb0ac600540e190af054600d401c803b0a7a004c38b801703021b6c54483551791005e2e581c30ac61ea43348fe6802704d400b8013002a17042e58563038642bc2a382a303a200d401d84431da60cd43d487b10ea2326a19ac53d006a00e401d81810db62ef419a8ed707011c5e2e581c30ac61eac3e08c490cd30ab47358638802b092c38b878b0cd21e6483087891efe1e4400a805f00ba00dc221846102de03ac4cd4015802a004c09f8e328e2f19a42e590610f121a4e10f828f1cd119a612586690f31051622981448cd3383c14585cb0f120a8c83f878a8b97172c09a824b0f4e0a9c83085cb826a1e8409a879b026a1e1c09a824b0f4e35443b187a4849704d4395873904961a4c2e5873f0aaa1c9c1058ce709c61cc47da8761007200ec33445cb8b5616a42e587e48d271cfc39c87c90e2e15b409a805d006e01843d1879f0f1a08743c086928f47092c39c479f8e7e1ce43e487171b6e1c4c31f879f0f12070c105829f1fcd1e7e39f87390f921c5c6db87130c7e25ac393471780721f5485987af0f2231fc38b896a8e7304d4395873f0a661ce414b874a8f3b03ac430474b855a1d2a3c7c29b0a7e130c0c0879d18e631fc389863f0f1e1b7a3cec6b90e2231fa3c7c35503c11d5e23d8dc88e97071c7324597852a165a39fc73f0e951d1623d85e28e7f1dac39f803500761c742f88db70eae3b4c3a24757a15e1eac63f878c8e8b1c8c2fa871d0be242bc2d5803500761524709828b1a6a320c295838107660f8c6ff90c50f2e10b451b878e8e7f00d401d87d10f3a158c2f1873f1da61d14360847d0f6e1d5a3cec135006a00ec3ce8ed30f3e1b0461d87b70f451f4609a87d1204e1caa3e8cdb70e2618fc857813500ba00dc01a80130f921cc405280eb053a1c9c0e180911fce07ac51f47c9826a1caa3dbd0a92189092e01b80390542092a3c9cde31a191e0607587aa8ec700dc01c90be8bdb1e646a887948b9700e401d854d09b1090e2a18d1a826b04d43c0805f00ba018403180190b961c2c2818d250fcd04d62f68781026a090c02f805d006a00ec03080630032172c4a1870b0a06343464688010fba3b4c3ec86310fe517b63c0805f00ba018403180190b961c2c2818d2500c2017c02e80630032090c3c081350b961c2c2818c8d1a1a1c4436485a10ec617b427185b70ff615143f387dd1442425a2e5c1350e4e150412185a10b960a2c6e990611b2d1d8e030805f00ba018c00c87811a1a20022f6c039007620043fd854509a914162aa85331b91090e3cb805f00ba01840318019026a15043f585ab0f02090c2e5870b0a063494401424385160a6c83087ba826b090c3cb8505048604d43c685ed150e1e222f6c7910f02170468f84430f2610743c545058f32090e121877a8887153c01a803b0a09090e6a881350f02) (q (ReplayFast.packedGroup 6 0x6a45de41d383a61e9253fcb17156e2bec6f68aea845b08b4548455d8aba3ab2529c32907ed293e2008da51f810d6629a86d90d060d6467b8572947f16cc71346db8252035436d4a3b9c1633347154597838a165a51bc0e31c7528a60bb818694430c5480483c8899f133c66241af8b4a06ba4e3c9c7190a30ea3e3c06b0f8d27d6012801f03a127ce7f08e031c8527c621189ef9fc211ec7f949e796ea12645ac49d7826e219a4e9cff510d9271624d8b7493072c1c57d814914b91fde23a87f711a125f65cb8c13093630324bdc0470092095a4b2c6bb093d25760488537038a0ce47fd813702e71abc35986830c7e34a41af8fe70ade05ca4a5c049036601c245dcb2f028e2eca402cc21207a3092179cc9520c60bca3b1c1150ec5200e0758648900316bc6498fda8d03124c34047ff9aee11a23fec3db07ae01c23fdc5230a42011402583b08ff316bc2d9897e8fef41cc45d47f59d0e31723f9c06900de08723f7c41502751fb65b28b750ae22e0201ac2930069092e4b489150496266223ac7ed118e11d445c47ed88f611e445547e98932125c62b47dd806600c40168a808ebb04dc33242139dbe063410981fc8bb30a8c2ec46c59dca11f423d8886801304dc0044681a1e211e44444035838a150c01a41d985c61b3434c81d8888f111c19c88568b630ab4415459581d616c2288c5110b2a111a301c5671dc116f6229813e84eb071c156827489cb139470b41838312060c42a422b82aa29f20e6c2a308d23dfa0e0c5a51e85060e1518cb10306208c0e08a1513d603ac11382a31d7e0ac40e682210fdd07060e0840107f6278a0e0c22b13e608ac41181810b7a208c29e818109860a8c75f8e331ba60704098860312820a6434086c50d5e18fc2f081dd20a2275a362c44d08920cf4239817f13ad1a064fc90cd1245180e693818308d116f611382a30fba271475f82b1053202440e68ec1031629fa115c82305460ac47198ebf039a089c0c581310d02236c4f785b30b8608843ae909704561f6422486ad0d2a325a115c53d0302130c2d984e71f3216f436286cd0c061a641154681844e0a8c3ee82211912274c14c80eb0122188a0c1c2a31c32060c15184630d02271465889f30fd22452340c46311061a043f682a3196228a23f6c2a31a3a23a423081330a6a0f043f5ccc711c51a062318883030632cc41145d99c3617620c1c18310aa383c474418383060624733897a83071fac0c183c1054632c40c488fd12fe0244171835b0d021ae47fe89828307060c4b447eb8fd606244ae47eb8546322a3f4ccb311511f9e0368dee8fcb378c7f046ed89c6063c376443792ca25f42d989f08797156c2aa894a840b031c78d413b821a10dc6a0822e813b03042dd85b70e720f2a006c1cb1a420adc102813a8013179c23c8dcc800f06740068609013a001c004900c8fc70ab471b45e788f21c8c2f347e1892611aa3efc13710c91f761518cea8fb7046479047d988f2238a0d7c42d193d06160c28d0282eb06bc0ba45bd8b463ae42de405d8a7e0a7c02e8c788faf1034705849702b91f562a1863f0d06024465447d184163f5a3e6c7c906f238023e4c0990136007c70e47c3805a00cc5528a950b6a2a823e0c5331c923f823dcc5ab0f723714668407980f204f23dec5431c510d760168033066e14d41db835c8dab327436a8cec8f7700cc017909703b1060e15881828f730fec805464d847219340f044cd8a72357c6a184cc8b5300b4019853f1c51133601880330b5213323dbc4631efd164608587a11e8a330a009c0130b2100ae009802a87bf004c1ef47b5802634ea3d9c0131a651ec60098fa48f5f004c6574215802608523d6c0131a591eae0098cba80e3004c03847a9890a2b2a363c5630d8d1e9e158813c8f4b2a740ea8bc486a3021c1a847a380260cbc69547a1821603ea3cfc4931da11e2648087888d9f04ac36745b18b62294a3c7c5bf0f1d1b762df86dc8c671554319479b8b56421a3c0c5670f011e6601e8f66811f07140474797823a05ba3cac11d1e491e462d28dfc881f16bc207478d8b423b1a324c28d0c911e2e23d8dd683370c3487a4171833605c20b9c5c502e51e261538e348f0f021466047858a923a123c0c3431fd51a962a486a48b8314946d941438b82050a11bc5b1046d19262d886488ef716b47d8441d8b8610722f0c5c30bc1000608680008ed7004c19981bd1a6d1d8e0d48ee88ec3041c06d84190c823c023aec98321a224cc3438a28832b16cc722413b802604ec293834b03291cc6022804b0e620ea43c2848d009601141a583ab0ace15447cd873f00aa006c3ae87550e5a1dbc7f087210db21d843a0809507051d861e085350aee082c394473f8a42148c1d547318e621f7c022873f15c11d462a78e4e8e631d243ae847d091e1cc239fc04b18b60e3c6284739822e04542dd47318096011456f40c587a636441d480c51cf91cae37b8eb10e491c9e7c18cdb1fc10e861d283a10a591c5e38b9097119a108c45a4717913a226421588a48dff0e5405580a707ea0fbc04085691f0d11de1c490f1111611dc46346db80263d1a367c6ab08811b2e54b8ab50cd316d455646418c1619e404f800b05f50ba616b830d05d117ce01680b10bdd17b603c8451027d172e03480670a111286250906a8a3f16842d589e68887) (ReplayFast.packedGroup 6 0x2892567cbef11b902d605a80bf01662b3a05acb8d016a2b1264fc20b1281195608c8654992f0f2c2f44c878fe63a0a1eed0c1192e0f746898189190d327613282ca87bb43041ee8c9798920f5424743dd9892123c1ee834b08b50f76624848f07ba39c42b38a811fbe038c16a858320293256751852c99273be45404c898a5a3cac855426984d2099c038493b8b42381a49cc9391275321e77c81b7150132162aa866498e7216c43182e310ad31ae0368d4a98932ec4630849718cd303e071901496af148c293858c965f159c1ea8c0f1ac92bde74c80991f4e01f41d64a7b965e2acc0a98bb294d72dfc559814d165d23ce4798b0514f605345ab4a598ace005a479c8f315ee052452c48f382a6051c5354233846607544794c45982a421237fc0cb0dfd143e2a081c50a1d30ee2b383b09833049c8234c1586660cbc2c74b3f86562cfa0c9c19304ad259e2d385a512cd2fae2a48bea981f3e041d54c0d808a012c1d44bf387f630625f7cc511d3a2f922e7c867055a20d2288c5cf0a2217325f6c54920ad2fae1c3858c97d333ec2e6870b0a061bba35dcdcf0d75190e0f586428fc731f43f14be79c822ac25f1c47911810ed643e83b51121198e2b0866304e129fe53f8b1697bf35d40f84bdb8aaa2f52585cb0b09322cbc0a98ab297b33d5c8214bd58a663dec57f4bd3963e2a7c0a68b70845b08b458942ff85ae0c3417f4a7f82a62a5a003ca7f028e2cd455f800716c12f461a18d74979b05343f64b2399e223aa320c6530c821872553caa702a62c8a59ecb3d16251d963c184e10ec9227606690e891172334099889c88ef11dc4458681112d2f2e2d08ce68f530e243d44145810e05123e8c5370fa12f2603f9090978f047486e4411890610425e1c26721f52f060838e92971303345c447f18ace3812045c4cd011516be2d787f081bb00bc06e4bbf8b4a3eb25d7c5531ab52e6e13d82d296db05045a44b1b8b9e16ac83d4b0381aa0fd257ac39118b527465c78ac7016a2c92361cc5d18d630021a2cdb506560d1481a44cb8d86132a4e7c9cf13a11486290852503f91f4e58d87d31606052c57a47d3963605543e94b1b96362e6c0a38b6c96f72dec5958147175d2ef6299904a955f2abc5bd8149175d2eee6ee82888e7f0d0c39f837c97733e5c54046e78dce15da5dbc29705262082142cddd05092e2e0658daa93ab2ec4558814916f927464ea89d097133bcc7484b8595a22e3a541ca83217641ba5c1c0b701862b4a5afc0bb017a2fe211ac2351739290e406829310ad15ee521857a96b70ce40304b5582ae055452e4b4996fa2cb40a68ab0967f0cbc1bf4b3d82a62a42592cb8f158e2cf40038b8896433e5c1694b118f8e0b52587cbab16172aac0a98b26868b0dfc2a78db507060d141774adf828e05545b74aa590a6202414a883c866b2b343f68335028e2b7a521c0bf1549260e4c18a431aa92be60a6814f153929b657c815914d9290e4c1814702a629ba2f9ca430be52b765fc8be3181a2d245768adc95fb08cc5254aed816a2a6a53cca57013529a65348a7917352bae5488ab50ae22aaa573cb13166215c45934ae5a0b22ec256fcb130ae22cc2372cbab164e051c5ba43558dca2ec219ac7ed159a051c59341ed86aa0cd40f68bf295a32c4c0a38b64959b32e45c74a9b8216001a01dc525007529a65348a9b02922db2534c14b14d12b066ba845c94c305040f441ed83da2f4a3e9c14f16a901be03787d294af01a4032843e8fa701ac21f46e59ad62bd40a48a5683d31b940f487d314c22bb2534c15714d129e653c815116a90d561aa833495032b045408b0295833f940ab815514ad2a067bc8a78939f13cc27589ce83172b04540417782ee062a561c5310b463ae451e4a2d90160a444104a278a663b1453a4a25944e28b45124a758b5a42da522ca4514e92a065408ae502162bf2522c0bf148929d652280c3017629d239ec73d11ae13ac4694441864a1102546ca8d034a06b45e6473d89e642021aec73d06ba1d0a55cc03f1571010e01f8042948702fc52145f38be6290a560c10f159917ce0618ad0814317cc30380a08087010c0208b3e9573010401e8ab8951b2efc0d38c148feb01240d880708fd31fa43fa4655835a195250eca1d11992a06088810f020e2cda538cad31e4e2fda522ca45017203045464a4594e202f45c5457b8af62b040588a70948329145208a8087730f041dc886e948302f405b8a40950329d40588ac2948b02e406080b3148929fe5408a7e959b04540848ae69487396472a8acc943b13ac50e457b817202cc52145798af614342bc4ad78a6616846724ad1816a2b0a564c3711e510c86025832100e12a9605a80bb14812a8e02190f28cab0c7c32a459181be1642550c6171e2918361c78f270c1a066a54aca9517ce068c5df4a95834a06a45dc4a8f951e2a540d5819d17b12a565478bd103422fa2547c19f035a06a45ea4a8997b606745f54a73835a4072180c4171cf23a241804a4b820e3c7c78a479f87f61e7a4a2c091103d1b960f481570dc908de0488e28811f087c146808f128a08da3e9c14f02a2292a0f4ca730fa5001e0f480068ec305240a38a5c87270e4c3b049e793ce2dfa101c10d04052a1e62d8ab106ae311a542cad3071e2fda541d06f07220e3456d4a81956e0e3c59247a5834a))) (q (ReplayFast.packedGroup 6 0x319652c8d651f4d2a4e5148cdf031929465288a92983b0e6c47d4ba591d220d4427869310cd15c6612857117e12d6660e8c568ae315c46184aa78532188a537caa717492626537898916b129be0a5815714dd2e5e5cb8b6902922a5a53fcc431f2e29fa62ac0f105e529fe53f8b96988735b45cb4c419f2230fa56fcadf029e2d6261fc23516ab2d5453e8159160d30e60a98b28983f052c57d4c1d8ae231925d4cb2d16fa053c6164a77821634e252aca5514ed2e8e24d907516f12e862c785890ace0fba321cbff15c22ac43218c34966b11944ba4b3382923682577c97914152ba62928d4e94db159c7ce858c94c72ba40a38b3294bf2d345f28c1717fe2bb4570418b966a052452f40078be6062c5c280070dc92946528815102b22bba528ca51029e298a52dca6d029e054452d4af38c3608ba55dc0f901ee01947ac42638b6a098a08bcc1f157502d608b8167016927b624d8315061e30e2333c3911cad18d631a8666826704cc4f64a9b9536307462a8319187d29565d08a5502922bca5d0c153028e299a584cb0917520c5c5d04b0986360c545d14a9b86363102018c02f00622c2208bc1171535310618a831d188530de1888317186d307618b831f18812aee18b8c1c807b00fc01e8aba983f0c6c18a8c1e97af033c5eb4b17962e2da40a68a9694172dbc57c8b1c93932eb477f8cfa92cb373c4b2496d92da272450589e099f731846318b29155a114467bc14d16f133c60b38f209867060402e408f811e30ca64fc20b17a91e4e2d0879293f327e464f89149853373c697465b8532071410f81370cb609da49cc155185124de49c829d052e24da57bce4115ee2b92673c28f1935339657b85de9337266c490490f921e0a7c14e88fc99b73bfc5a444cb8a62132a66ac2f11305332e04c809b1f4e0bc4011802100d2019c2c78fd50a0d32a67ea8a24960303dc4c14af781323f1404d4ad780d20252561ce71159e295c25f49cb8ace3a646b48af6933702444e549858aae13ac809495f8b423342384c5410e110e0e1f18549070525762b48e5a921f261414c89348de3257c14c890e8c7302f4347444d8526082c0e28fe70c721aa465186f082e714dc0e2813719520ce40488172806b0ce401a82930899023e155808e84573be4738822a8dbf1c8c6464685996238845a341df8a6e082c0e181de8c6f13cc561451b851e087c2d9851a8c030a4c4ae45939df206dc821444d8b2611322fdcb9d153a05245b7422b933608ac11a42f3956230b40ac8b2c85b70b6c179459b8b4216da2ccc5ab0b42265a226c5990b36146c22644dd8d0a090a20dc2e30c021a643c843bb85f2106a1c5cb01191909d6156827486c7087c66542f79b8a1e420e4c29706c5064626285bf0a66168427590b715ae1c4c38886d70db21b2426f84dd0ae6401c2db819d05ee0eec1c581190bf61b7c31b81c703920642580c71d0be238c220fc17b21350b5e525825f083e193c16b8f1684531b242d3853109e608a45804ccd9b8a2182665c0eb201d1fc676987010fe12d9e1568b66998b0cf466a8fc098df02dc6378e56998313cc70b4cbb98562d1420a8c2e9973087c2d3851b8b8a146a657c55b0eb932a62008a04990f357c29c87130e22372436b86c909ce321c8514c9789d62b5a64ac5330b42155485b8dc90e261c4436b86c909d61b44643c4130b6d289e2aa8a2680fb01f41be436386c6174263ecf5d04ad2cfe0488a6e8883049c22047618ec2355a592cb3f1e1d08ae0ac822a8fc72c745ce814716dd1b8e15687e30dc5001e0038b24989b35bc5c7427584ea26825f7cd191e0922ee45d8b7e87cb118c1f24b67a04e09d663e82748bbf177c6164acd8fda2b340a48aea962b00f405045878a46149c2c34a9395262c540a68b66943f06b45254a1d919a287450f4bd786f642925e6cae7179a2baa5d5cb4d182e2ffc2c88b7c967310542098b38971b2eb4516ca2d16f12b160cf81a917ad0ee64cb842b13250ed61dc83b48fd31fa45c649c5938a2d623f4c7e915892e363f48bac89ff13fc27e8070970f0ca47c74b6b872a160c2bf8f80954b2d6424b8b7e92f325e4552400f874e003c1d44b6386320c346264b37842e3e522c5c5250a52162a562cbb3092a2eaa516c1491559075e5338b6b03ae2d8a4d6c567042e086c6d58ee092f328b4146829b10d525461c4848e81af035c445492584ca3534122436f86de3f8a47cc8f9124a0a6c69f48f992f2254414a88f8924b249414689ac9537043454d48fb81a223ec7d34a9b82322cda05ac0b5171a2b145c98b3b15362e1a4a9cc61169a105c62846419cde320a1f6c7e71ce9035e62480d709190f7620b864081af430406b83dd07da116a47dcf750129035e06b90c11f9e3f7c54047f3985a2ec40ab8ab08bbf2ec40aa8b2c8af3153c81642cb91f6240c14c895281af43042bc80d705960f745dc8e751df2177c3f3457981ae0f7415a82d51916321a06bd0c1059e0f741f682b1056a035c16a8c87189215345f78c9481af0ad415883dd18920b54239848f01ae08743f987c7072e06d4122857887db0d1c1a583ec992b1e1c0428c9497df0e6c2474acf81a239c2512c0691d851fd62e788e88af30b3c15580d7040e0ecc3d787f5042a30b4567857913790e162a782ef070915e61e58c970e421b642bc85770a66) (q (ReplayFast.packedGroup 6 0xa2c17781ed07090bbe17788cc870b329c86041fd800206dc7cb8fcf0a922ba413d418b989a2e5c0c580b513a1000600080311c5e0e146fa80010062078c85a82c503fa32ac14481cb1f8d07f61c28001058e07f401882a3045a0b141458df50d56078c85a84731a4233bc7e385250a521ecc6918f3b074a15bc403820b218e20240758810874b239447388e9103a0bf441a4385806200040f18349930632ac85a8d2113920b4c7e381b104ad0c36069821c83fb00c400081fd1c5d0bb60858119167509ee2468349091d07f6000803103c607f43558df5058e0b1485a8d2119de3f1c3d98ae883fb00044e4803103c6000485a82d30432085c4c18cab1f8d062e0c5875f15da2d840a48a8a810f021c22a813e800300040f6c45109190736378829d053e23d20c3c451039a061a0f1c2b10061073613f848a830f11440e6846681430a7414f88088003000462a8c93000300c41518f5703c60b1c018827b01423dcc1d28ed904fa07f476f8389018e43a45e382051f3e0b1460b8c610f4a2ac45a68c5b18a202f400040a1830e078c16282c71bea1aac078803104f630d460b86cf18c207b408c825515622ffc5708c5b035207ac18d8951014107b67c582ed0f662c0c1a18a930f4a2d345968afd179d061e018827d0546061c228848b08cd061e0f182c71bea1aac0c38f9f1ee60e941c241878ada078c16282c71bea00c413d81ed1f72061c18641ed806243242b681e3058a0b1c13d82a3051611cc2508551061a3b7c0f68806894311542b68df5006209ec8208545031a0c3654a864285df232c4678bbd11a108ce5468c4715622b84628830d0141078e0188ef905462f6208bc9c516f101ee19184a0807b04dc4344031806200f408b8abb00f6346c2fd411780f600c41638abb007a392c068c717171900f677c8031891a01ec0688df505920b1c069879721d205bc082823305de0bc404a8021030e3a646458979007a00c461681e318562b545e28d5d180e30941bc8117016e069479047e39bba0ed67c4848e85df08cc068807b058e12341778df50d562bbc6588c8b0a163e2c50e42ef80f603441638d1d00f603441638aef046701ec7cb8d7d00f6034416382f281a30344119824d8fc62b7c60f8b068467123406884510bbd04ce0f484511501034603d848d055203446c482f081a30bbc4c1407b846623e466f8eeb091a23e406881e31232093416882a912da0cd4472813315ca118c2ea809900f62e943728fff076925b657284630baa026404d8023004232a248cc8f9049a2462403c839100e20ec83e883692330b441548c65091d078e87181e308b51d4642b82ad104d0f465d1871717590936126823281a3123422885df046623e42468079003a034422884551fda1d42068c0d1159e09a41e8848e91f308cc48c898112da37d435586e1058a03547758aef196223e249bc9bd148e24da4e4ceeb1305260648c823312da1aac37082c501aa163c4c08eeb15dd26066588f2c92db08cc7758983123308cc2468cbf08a2246416282f2923308cc65f82ef85de123247cc50b1a311fb648c85d689a72aa40a48b7289430dcc77343858b1e3a2c2c642ef88a2410a119c2ef08e612344b684d304662b3425083848ae333746d6818700520baa250c6ab19163e2c3678df502ca32c42858e4114a22ad44e44385959a08cc26982ef0d5637d40b2896d08e60b3415584a115de03348748509070a2b9c3f6814f0ae112865d483b31d02282c4de88f909422602566c23309a60bbc4b6848d159a0aa45c08d891c812e0636786ab1bea11cc58b8cfb0a122ad65e688e50b6a2ad45c0814d16612b36355848d1f163624154423385de3dbc119438591ca260483442ed87362c0a119c48d08a225b417982ef1bea1604246896d070a061c2288fed0d560aa46da857905da305c5438ab1165a2ffc1198bce870b123422884551fda134c17786ab12da3e2c17982a91b6a0e12269c2ef09a639046b2848e89a7134c5668a59091d2b3624682ef12da11cc66b812b157f1c5c67d44d38552134c4b68aee948f0ab4850829d107927e66358cd689a7134c7b782ee89a7134c246845112da0bca269c48d08a2419415442ef85de12344fc845112da410a177c48d13f211447f6848f00f2009400e8a471afe3f3c0db806900ce329c06b82a90a9e345c26982ee948f01e400e84510ace35fc7e78ca7002e0aa406b4a2d869a035a4fcc96d1306123c60e8a2d091a25b416a82a913f22b92516c48f145a0f547d34a2d891e159c00b8d2c8ea335fc15481b700d236d43a849f98baa118c04c809b004600840348067194e3f54285833511ca04cc3728ba31b4127de4fc85b110b525b677c8eff1a662aec24682d5148e03dc07c8e4b004e0094036806b05d6061c55f87e7091e0d2c22d85d51faa3fdc56688e512da04cc6d089f714592afe032806b00da151c5d084d90a0d291e6998abb08e227523afcabf0292291a266c75f099a1de2699c48d1df2323c77f84631a5b0aa416a4d2ba182222a68fc0e300f1122e7c4848a943b2bbc6588a0b1e760b2c52d89cf07822872681cd0310d107d60d881f5032d346e06982e0976b2ad45da814917012cbe76983430e022cba2fdc9890bf534665e682cb141525164a2887e9a270a6414789049a0f05044c14d03826e230a66fc0cd0dc1) (ReplayFast.packedGroup 6 0x22143ce8886866b0d2c80d42ef897e1144177408b866a33b43a3888510de2104045888c866b211443987531132022c45742ef99aa0cd215cc2b905dd0e6e14b859886d712146748872857311bc25f848908a211cc3e484e306ee2624271836b0aaa178c38e82b9073617c4718887e87431f242fd439b857222021c0c62f02d1083e158820e86f7214c45b88eb0f3a229a1bbc8ed110623bc45c8da911510dbe4098485101d0dae47288b311ce228c6d4887c86cb220c1db8896841f0aac15a820f10aa23bc41d877b10d9083e1a3820f174a338c38e85f119a221ac41c869310a50d1e43488eb114a1c6441b42ef88de12fc22882ee8603099412342ef9306172c04d42ed912a0edc440427b910609ec45442b98e421c7434185f11c46239c44a8ce9104109ee46d906711dd09ae084816882e70a4c0b9424188f63512119c31716c5084e2318578841f16844b341fd86ca2e1a0fcc0e703d107d60bb821283df2ee43e941ed86220c020d8c47f149d062e2a08596830b016c02a83f6824b00c406b80010236093c123407981ca01e208ac01d00ae03ca06bc0d7022a00c471740cf819e2f5c04d4115822a00c468e812508e2061406787e2830b049408a803100023474238854908d6113c2478c9d0ace0ad464481ce824b049408a40d7822a061407180870bda3a64018848f17de3f3c0c580d6830b07b401885de824b00c42478bef145904560188001024a085c08a892504ca15144928245030a095a08ac031022a17ea092c0310002049464e418785260a7c4354125806206c453480011a3a11c42a4846b068e04941c08187039d079684b83b8830f0ad4380848f1eb61942092c001006206c468e818714d211c41f383e105aa049413590da839f099412241b18062000408a8c9c831711045cc848e822b045401887f2830f00c40f48a811a3a3d5a08ac1871af903765568cf7165100c608a8031058a0b1c00082270d9e037408d871716f22d2c609859117f903760188001054e0b1c1628115031612342478df50d56000412484711aca03741bc8f4b06f600842848fa081bb1b3c06e418b891a123c1a58001044e3dc45d5411580020a840188fb302821b3c7b780dd88e62afa05ace950c2a0eba021ce3d178100c606e811b0002073c1a6823d00860b4c0d880b5006203441b58d81004207d412b4043836202d400080dd048208f401882a705160aec0e78001069a089c239811b076a010c74c90e306f20dec2f984d905de0794266897d022a1e9412a82511e420f1456e40438002046c1a6822711162e5c08a8c4d03520944247818b07420e741d18377148a07bc02141cf83f2073c0d8800101ba0a9c1458e9908e6123c60e82ef21823064220873e83f302d44ea41cf839e06c20f7cb0913da30dc26941b1816a000406e82a708e206c20f2c2b50749010e3ee82511e42123c1d1804283631f244ea41179f4e275205ac0dd00020a845e482a7022e09540d880e3027a021c6be8d1f048208f4018828b08e6123c1c48b2503de0e6c1b78397010a153473a81051fee02d43e381e5046502d62bd80b505a507be86082ee816b2c94247825501c60004113839b0f0e153473a8ff70169073e01883b48363037400082a1022e35f41f68f351a5502d65588c1718c202d46344117891e000415080dd01c6021c6be8bc90062045c76b8b99088234aa08bc001054203745e4823d023635f4169825114bd037608b803100020a9c145847301ba3e5c1788ae521c606c437281cf05dd06c6572837b04f503760008265022e3a6400082a1054e06c48718d7d0be611c41bc8b85188606a408b8e9904aa0004113834d01ba222a0d8cae51afe3f3c6538d2a822f260c8218001054e3d5a05ac02d0ca900c6294852500020a840188fd31d3223ec6ee902500d2045c11e82410236347c0d883791e1e136400082a7044e11cc16983790be60a2c1288fab157228942458a9b05de13344be80b51e4106c6688848c822f00c400081170a5214947e9902a822f00c474c852911f637742929025036207bc65383791fa617cc00082a70516089c23982b91f562e14621825503520bbc06ec6e5022e2e8c5838a0d161203745d641ef95ca06c601885290a4a409447d8e990a5600041508d7d06fa14ac29487010756123a0bcc5290a4a303a040d0ab049100c6018800103fa08f404040838352083c322825e8103046c1698257036207bc0bc81968063000401881fd054e08f415085290a4a0a2c15d82ed010207e40e88083004a3872176c251069a046c6be847305da062c17742ed9352123a08ac11505d907f600082a1006235f44c140318062275207fc0ff198500c600082a10a521494042813d01c6410a000c03103fa38bc00082a3006100060008466894337d4283448b958a2a2222dcc2b1652053c5bc43d18532214a0e7c34d07a10006018800103fa073c06681e2839f07f40188001039e033c0f1cddd19dd073e0008abb03c6122c0e7828b000200c40fe845b06e60b4c2398d2119de377403483a51b4e0cd2245c45b0002073c0fe80311f5633ba233c1fd1c5e00c20e7c031000207f404c81cf19dd116e00081fd15ee123c1a1845b0919115655d8ae4870b15242b38fd31ac907f60008f6f000200c40fe82a305623e5c16841fd83fa0004018847305623e5c6bf8fcf05a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1c001801107b2231c099820f88222222099c3d9118e04cc46188890572217a099ce151156230c44488470f520ed2046c453208208aa001c0110926000c22f85bf011a231a001c133000e129c1d98003041e155410a837b074a0dac2f142158aaa14cc0c4826505aa094a107c8b311ca0ff46c288a2800704cc008800707660f5c1ed821504d2000c221820f09b20b3c16987110516081c34a8bdb00ff228c45988e50f3a213a001c00707b60f5c2538abd0312089c134834b07663fb4175830700fe0d1c5c583a30796168462c84d91db61c4c388870b0a021b5c36c86c90a061c1c67085cf175e000a16ac7130e161b6428185770882338a10ac3db07ae0ecc46188751182168429f855509b21c4c38586d90a0615dc6718207055609a416941338926001c1d98133020222a443680650f061dfc474847f11da225c17b8377052e2eb42ab80e9063213e47748bd4833b032c6c94133800e129c237834b08ba3e44032835d175a054c55641018312243c099407f84d20ad465282d303e601fc0808214819f2e6c16a4011800e06741e98011019e23ba17dc13710d5004617d8007033a0f8c2e184450926004217dc007033a0f4c25382fb07a611140a089d3088a2b2c5bf42fb86e611145658bb314f62acc0a4815716fe30bc1508ef8833b111423740418d9214cc2d585531fba1e3485c900709d60674020842f05f615ca067c0cf112a1ac424186de819f229c82d8894800716842aa853321721e344b784eb09c2033c7ee9007033a0c442b9800305f7030c3ed42b9852e0e2a067c4eb21720e6c7ee8573018619aa003c0cf000d077e37d809c811b004428f88c11186226c4558cd1084a1c4434a86c90f221be451e82df09c6380445e40118a4a14cc2848cfd213e12041fd85ab116a334438987110e16351c31f86d70db21a5436486a9002210242cd8a3d05be138c70088ae802322d43dc85ab07f61554218842f00223f3409b808d10b900463a988b50aaa146419f83410de6023442e82250446004433e88b105f60e6a046c88706861d4c1a98813011a20b46fd8de7108a153411488ae811b14cc14f87d10416077c27c8577011a1a3a067c45f097e0f8415c80cf11890bf62128d0d211e1c7c50986950d92153443b40cf897e0f8415c845f09220bf447385491aca159c0678b2e85fb11cc2aa88eb114e22dc2d28d0d084a0fec332871f10622eb215cc45f08e6142415c88c11186263c40a882f053e0bf2292c8e51bca22ca284cddb1132379445243e191de117c463845f092612fc24884730a1223b447488b9115235944c7820710460f8441d8e2d0a82070c51d87130e2204c431f8695203e017a284c50707120d4c3bf878300ca23b445c88a918ae2eb415285c9018213dc27c86fd0e721a3a283c5a10b5627ea26ec17b0fa913666688d8b10f90bde44188ed115222e417b8db6806b04dc01a44d3852e0a7c48243d181420f4441044cd81221ef21f0c3e111dd122e2d08c8688ff0d74477436586ca23a21a7c34f08b90fb607b80f9004e0fb2080c10104ad119e1a58ff887db01b41754221853e08821f3ce311c26388c4e1427b91d6229488182ec80bf109443080e714a9001e2378007097e122402f413388fe23b2032c46711d9017e237845108e6019402f82170b3e163c297854509c60f9c13d8133030e088614b880a826704cc7b6838b0a2e2214407886f0b5e2232099c87f114a419c46b405f88e60fb42458133051626243e4805e82670884266886b112a208485081330cc6214a266c38b110a20a438c8858891722a444b88ef110621b441d85ab0ba2131447143ed855608841f6813312f2122a099c48b051604ca245c48b10d62254410888111c207142a184c52105122e1c5893b101e150c43743ed9152225c477888310da20ec2d581c884430d1c476406588de114470a80650562088424582c307d9122e66a82d288ff22a445c88ef110621540758ccd0ba5019607c806501ee007c05390c9004a01ac775811b05623f1a233c8a9084a22e2099c9890f920c0202fc05f0265113e45b8481118911061038d3087ef26e4149893087db2ba467743e7914e23bc44a888111b2208443583370ac2137213dc27b07c30a7c411422184423b040f443c5910a22344078cb310810ae64618793118d0946346844681931c3c0648bde800f001c12888e9057212fa1dcc8e501ce239c451887d1b6e1c4434a886111650ae6073846f0912239447388a310fa22cc1778db684a3001c15c8251097d0e6e2a986d286bb220c47688b9115233346db407f80fe3a5a0c8c18904a61c2c28187130d0615541ae82ed05de21743a98887052e064445842ef8e16140c388869510c233b444242ed916a33b4449425395fe0e6c668425188de11cc228848904a6220c47688b9112e0944454425384a623ac45388b705da109462b42538aaa178c38e85f115fe33446ef89890b421f3446b4251884a0edc62b400785de11bc25f8451130638e413282f10132026c169802300d2094c1288307000d0bbe177846f11ca12fc239848911d2239c4278891076b0a741c543afa19623b21d5c851114a251470f437b8e3e1c7434a85f1074a0dea177c46f05720bba1d2c44319a10e8e43288a10e3220ca1b7c84d103621ec4b5883286d71c4434a87130d060dbc1b588931082) (q (ReplayFast.packedGroup 6 0x3fa41d4406f8b8e040c0738e4b06ba2af40c883b8801f171c52b84af094a11bc0378e151c96022c6798d7f001e29ec11981c6811738541588bbb069101be237835314ae12bc2528493028201bc0938f1d1dc610fc00f830b0116071c0538c5d15c62dfc5418c6e811742f478c8d9080df05042378a57094a260c45d8e99038e42f41928e4d060d00a60088a57095e1294055845f046e0484100817d0262090c10a90c90c06295c04d8e15056201bc2e38101187e2d5416183e704ae3f1c3858edf0052140c7f88b470115080611b8a5700d608ac0988ac30486180c1008f3f1506225c42c882916aa2d9a115c237020729e44c140ab802201bc52b85c708de263c08180ab05623d347e3812d045635fc5dd40ab8022171c2378273094a295c0558d69038e09d60a088ba84e7295c0938f110455094e0be82b114ae36ac12882dd04d23f240f980ce84a3295c6d58d931fd2119a119cfe92179003e5e8800f1b2504860908dc10465080610b82b50401090e6d58b3721a63d442c7410394ae04840818f59045502ae4c78f130fe202aa11bc1271cea08ce7a7858708b908ae2578fa3087e0e1c1998ece842b163c7a880ce841f16842718eca83f322cc24088c0801f3fa400741db834e2f120d8c2f90361071e565820f159610442408886833b15140fb8d5309fa1ec20bcc559193d05ce073898281ef07142014011800600440ed80f708c2119443a88150a86024442f81c50526226c0a085471c1e211c07585b3043e32cc32688bd02f640cc66583ed130503de232846101ee383c0b983fb02f2215c41f81c7148621fc09b8cb91c1505e6707817307f6067409b8ffb0d5e1a0c28d833910120244266824302f2212a0cec4930e6e202c41e8cb310c606742398483097e0f6442c419d8b6603ac14c809106720fec65b867f17e61abc35686b306361a0c31f86d70c96189c2668e4705be06720b9c85b108620440b9865a81ef22a44e988831fb60fec0fc80eb01ee146c48341f99c1e3f6c3578683067223f40488543048608dc0bc897e83b7000c00881c9854634720e3c473090612fc1ec886e833b40cc342817b0eca1d8c0ed41798a8e32c4082828b1996299c203862282e711cc24184bf07b22212082ccf31f723f5207bc091154d017e10f80eb04e500f675988228023000c2328461002204140a0803d00be21fa01ec03d1182239407b82a71146054e433841d109d03de0a08172807b05040a9855500be00f4461405f82e6175415390e313062e3402f80f901ee2e5c01380250b6a3f547fb8bb482e73e9c2fd403d807a3e9c0b9828b054e05e47ed86b30c4e0eaa0bcc997006a244a0b9ccb1007a05040fc88a51fb61ab434a840f11ad054e463853502820ecc4e9833911da3e9c2fd82a702a63f6c357868306be02440bc890682a72cfc48a4105802211843c48105054604ce620824c820b0a8c77c8eeb01f234245884011897e119423080111afa0414099817310ea067447289c1131610744ad82b502a506762398d0d07e607220b9c133097e05cc460847311863434390871f1a8e1a54364889b1ffa22f42a58877115505ce239817311ca08543588723033a04dc451841d103a213c14980910d35067623985e30ab621920b9c4730aaa34341f981c6826704cc4414153854e4252099c8e9097e04cc0a989eb134e3fd40ce415388e604cc4e9833908961ab434a8153099205cc3008819120205e620e88fc82e711cc0bc899e82a7266448a817313c504ce4728a1b13f626ec3008932820b12fc239813302a6041443e84731a1a1c7467c8875039311cc128840107f626fa082c1050ac607242e785e90e3a33e4460821586721bdc4f2844a8393158c68687210e3a351c67c81c710be226c3498ffd108e240445e41c7867233d42258197826e216a082c1050b9e24fc82f8946820b343438e8cf9020a20ba0a9c883026623a40a98197118d06762e28a031b3a10946c68a39142a0d8c6cf419788e6274c19c844b0d6634a4454886d0992071c46d8659120221520bccdc30f3a26cc480895482a725244a0893d0c0223c2099c8e511da21fc2aa8473106e230c4528869055a288a082c6f71055004615184651c660ac468081b7002102362298cf306a1020652a88f3082a104c5318b38802339d461f40038102000c0088007011a117c1e983e3140227a450c89d905fa285a046c003000e220445388b711d610948718de11041020600188ee80d73fb41a7405f930643642fd40038266001c00183e307b20fa41f584a704d2017c869806b02fa02047d385a11306262407385cd0e160bbc281882d20da2172040c87f1126229443488370b560ab40e4406b800e0fa41f5826921a60f8c1ec849302623e44229819d011a3fb418182eb02a6168412a806b187e2d542e6870b0a06020416982ab204e424c67040818afe160c76b82a9010a0202035c5811cea05e403581050afa3b5c0cb83a30f862a3c6d08d7b17c208cc7744153912622d44348837052e09d202fc3b302a605f443688a911da220c45c8897052e174c29f83370e261c44341869506be022402f41538a0e0ecc03288a9110622e444b853f07f20cdc0808fed10da0c0c14b85d30e261c4447186830d2a0be41af840d02a62e9a046c453019e08542bf85830119085606782a10afe160c6f882ce8267) (ReplayFast.packedGroup 6 0x222c7f0871f0d2a0c1c7bb8735032a1d320aac75500321dbc02b805900aa016c79c888b1fc21c7467c818502de007400d813d0e760bf47768c8f0eb1012602481790e5901261838045009207ec103815482f307243be83b302f1055602b805900aa016c79c81c90aaa1df42998155076615dc19d86e9220217c41e987411b6e1d320e4c0190edd055600c876f00aa016c0aa83070766015c024804500b21df479c873b0a66155414b874b17aa37ac396417982f21ca20aac05500b600641fa83b303920a2c00c805700aa011402c805b0ede1df479c87290aaa05e45ea872d040e05520e4c01900aa016c1fa81c902660c1c00c805700aa012c00e804500b203d46ea8dfb043a3e4c87382d0826704cc2ef4307803a0c1c00d87a6860f0cd402b805502de0cd425a84b3060d0bf600d8f0705f90cd602a801b012a0bf200cc35d00320cd425584a9060f0c1c3aa43358692012c1ae80451ab2440400c87550e920cd479b8a8286bb00640e4c05700aa05ba06bc2c512f5006600c8d6701ae072402580450ace0d2c1d841c9839244041a443518096011454140d7808a035c77e847303930d240e487490eee0e2c1a7c29f0e51035e02380d68693015c02a805900b63ce200cc0190516072402b80550096011402c805b1e721d9c3bb87290ab616842a087551eda1d5c23991011ab2222a00cce2f0392015c02a805900b63ce43b3873b0eee156c14b83490e5a006483e872886931c643a642fd822a260a0e4c2fd03921df217ec77d05fa383c39d872d0e6a015c02a805900b61a4c79c42fd856a0bf21a3c4610bad0cee2aa86e6824311ec7f0812086731aec24e43358096011c6318b4f18a50c8665085e28633015402d87fb0a9e0fc2183c04b008e254a181c489181901fe2b4807e85fb0124022833a8207040c68642f789de13b447242ef9d7a338a172c8c1118613cc45e4179853e05e216ec34b1dfa159c7c08d5285b712a4037422d86ae18e2107c379171105562b58d72823f06a40d68574821f410480a402b8a8e00aa067c421041d01e629f8b5a806308fc76f400b801600c438b8bfc8063002c01886cf171d00c603c8b6500622ff40878bff1e6a2c4c59e80cf1f223a646008bf915a612642898b410d6e186c78a407980622ff40b2800b026231345688f1d003e2b5c787403180f2002c08f8a9102ae00c208fc0790016033c5b2814b0061033e5ff800b08a228dc5898155006300c45f8407982ca300411684151682046c5c28b3d023e033c03c422d8016300424b88ac83db0e7437f400b80162ffa03bc1ad1545002e03b8bfd0962002c5a0811b0a262e1203bc00b1682011c210801109662fe418d84a91802124c03b80cd1d322b4c1c890ed16ca31bc1a9809a80ef002c5a080470842004403b90ed045901de17e800b80162ffc03b8bf9094e12bc6008bfd082a1d54008407783da01dc0058bff022a00420f6c1ed15a601dc0058b8f17fe129479a812718022d941c88e6308323b8c5fb41ed9d32011403b800b17fe313479a801080ef002c5c78b3d1626002c5c7807717fa051c5b28bff094a30040f6841917ee0c940db845f19e60c1a045cfed01163cfa0f6c00b171e0304084849313b6194a03bcb1300162e3c0608bff08420c6c74c801115a6012c5fb8a8507b9002e24982f717f2002c5b280df17fe12a42588c0117fa105418d8b19045e187430581ed16263f640a68a911ea60de403b8f4914e107b65ff84b117fa12a4600841500162d9406f822f0c3a182c24982f717f2048c08a90e115222d7c0f680c70cce2b4a0f6c31b021a00fc20a822f0c2e3a3c0cc861d0cf604ec16d835717ea0c8468a8bf718060e3427881ec85b7066479883cf17ee13e43d58c0280172ffc7d98b1300162fd417b8bf9092612a42588c0117fa105418d82db15a62e0c1c9865317ee18747a4867b06a63bea16dcc011f662c4c5fc8e991db23dcc548856b07122d7c16e83531e920b6c23381411b0e11ba16ec31b082a036c0838e770791002e16f8fb300163f642588bfe80173ecc589810705ee2fe4181849305de002c74c8a9116be2ffc25484b118020b745fe400b85ee2fe41778303062a124c5698b8307921a2c34486710c0e0b94005809e85df0e247b98ad307220bba181c35306ae212454842fd82362d02087c109021e2d0408d8b1285ef12cc5ff42ef980212a45ff42dd882a1a8a0dfc1bf0f550b5624d8c108573126424b8c0884f70d343f44279956629f424b8aac801304dc00485e70b3a1ac47d7851d0a2a09e2139cc5f0062309a129c16d02d601c2003c0070981008e0118f4a84a325844b9879b12d1090e6128c2f09322e7211bc0110975010e0218652846716fc384400389521294001422b9a4a1b442398dba842b154c64b42018b42414a0ffd0c90b3e0e5468241f9802212e20c8c3fb08f22592090cd2511b9040e7288a64820311ec21590168157134c1fb40a783f223a2050c5a11d9501fe57481fe80df129400840298ace0eb2007c011084212942578a570052003c22f806f1c2a05f404d8e4b0262114c12985c71c2a110c4858ccf0e2a189438886950e2618fc08080a114f601fc1d5836b21720cd41b7406f802200a4007845f0b8e12bc252842100d601bc79a8ac304a22c3c53d8b5501163cfc1b2827b15060ff485c888e8117))) (q (ReplayFast.packedGroup 6 0x30b48718c2d002235e444541f1804e30b4252834c804f2e7461780270926126424b8c2518560cbc787402783e230bc0938075168a2e740798f35004e007c06c8fe9184610642fd8ef1185a3c1c30e8f2f184a19e479e8c2083e30614445407580ea07c2059c0c10166309203ac0750a260bfa05fc0b904a22a72059c0b9016602fc54e90f715a907c603a81f1062606120f8c11b00ea2e741898c2f111612640998c24817f02fc05c80b317e22a7456a8e391e060da41ba81f082272be45b740e18732308a04fd0e315f101d60fe81f501c230ac08d8b1d022600bc76690ed16de0c4c6178c2506360c6412a8ad500ea02dc1c8809f0c1217f4127804a8633046c58e90ed16de3a6457c41fd81c230ac1898c2f03fa309424a888a83fb047466b41a5a09207f4194836d14a60fbc7a48c3a81c303842588c2c833f2104075888481c33b348768b6f01c22c7444e8af88097301c0cf81a9035a06940da8bdd17e230c45e2804b18410c4e1898c2d01ca11443208d7c86270c4c08d8b1d16de2ea457c80cd0f2906d660381a5036a2f12189c11b049a177c61f80e50bd90bfe08d824c85d332c423840a981be00fc0608f6280a7043420b8c2118620c4c016803f06322fc419d82e90ce619b433a867705fe066c26d84f107122f740548052867700fc6188c21082e043418c8bf108420c4c016833b0cee1a8421a906909ea17bc05c82c917390cee18c8bf1062600b417f819b09b6139c274838917ba3894054c0a901622b5218cc313005a02ec0d585f90bde3894337867705d2139c17f425181663a6456a41f3893230b47c88c24836b301c0cf81ad17ba133c618405986220c5c61182d91841012e02582510592301a025c0591856034c0da812301c2038c76a804b168a2dbc7ae8c23184a07cc20b860d15a9094612c82471dbd07d62598c2c83c712c4874417f81be1fba030c4b30021000e00181f504a1000e18c8d95000500ee0bf80190d49000e18c806107c60a9400189bd088a274c0a0803b05522bc201dc8a901d62152001c18300c20c64263844504a20f8c001816d02d6078c19d852915d200ec767832d008d0cee19d82c1058e0a0219dc3e302da078c2c78beb1eaa33cc67741e39ede078a001c0610632060c128898f07c6131c45483fb0ff2130c222800708420cec0078003126a25344fe89270a7a070c20689dd0bc21a5a19dc6a5092225d2152ce4b1dfe001a128c90f00c20c64263844508d60004352847704a23bfc77c8abb155d0946454844516561f144fe853904a1018647488a910aa01840fa88ed09e60a944a68cd311e10a9627982a5126a243c49142a58b860fec6ef87130e22351c11441f5869e05de0c1886c80c301842ec844513a60d3c4db831900c2153c42a84c7088a241c0c081f513220d0c2b5852d02ee26ec279850102822d720fac34f115221544db890703ea1abc7f741f59a8e33044dd4061869e21b445481f511de14e444b833d1a42374c098828b00c107d62b58855098e22a41a88d21056e140419d84f3054a24d40c081f513fa3be458642a589e60a94669891c867724cc519833b19a50d464978a3111ca334c2738a2a869f22a442a859510450d262328b7c868f1aa4651900106690cee69e8a2e86730fec51f433587f6408218cc855098e0cd41258319121a16544c64319898e0cd4125885519660c6449984e712550cd642a8183110614ec45483fb05c632cc6e38934863322a444183fb10aa0b8c39286cd0d3228fa183c7210bc50b4600082d08607228c42788d501d61a1c40e422d862a08b217ec5a50b4e168c4b142db9c963bfc008424188f2222a0efc34d048106462d183fb032231b46e781df06710b560758afa85a31fdc1a6871718c50ae6129888284d305045e94253907e215c3498826803b00745c98b91092a2e5211bc00f0981087613290788103020486941fb8a6213cc2d18555039e36bc0bd8d0d0c6e125426541f995d2045486741c988f61c6c7288d2483770f14437419d842e167c2c786ed0a41065614686e28033006416d406f803201ba0c2c019046d05e600c8252805700640154155803207e2001c019000504f600c819c801f006400740118032004208ac0190db5035e00c84fe812f00640dd4081803209a2038c0190ff9016e00c87a280b300643b540138032004a02bc01907bd015600c87b4809700643d7404980323452023c0190f59011600c8070803b0ae416a8c0a8037154c275839b1d9215ca00cc0450096007400c83a90e92006400e83508033006402b8055008e05bc00e801b0e6212342288463022a025c4c140198efa011c445875500321dbc02b805500b2016c79c834f0f81011e02b805500b2016c79c80470e921d343aa80190ede007418187590eee1d9c2758632808f1d5400c876f08e61ddc68687210dae28243b3401d80920c1c00c8155008e0074256831901ae177200ec0470092007400d808102f2349c09e4179808e0554024801900aa016c22c83f1027f153c1a3408180ae0074079805700b2015402d8f390eaa1d64240801b003a04fc023815506aa2dec78283d30921011e0aa87550092012c00e801b008e12cc78384af08c2129c09f81150101055602b80550032012400e801b030a05bc0aa8463027e0bf20aac01900aa016c02481550eaa1dbc02b80591e72) (q (ReplayFast.packedGroup 6 0x33ac03bce4105e501d6689885080e70b1c03780d303c6176a037c2c700da374c4bc406d858e00ba031c24701e6009477a824480b3016414b829312590166481829f1369014e1538aba80a30424054402d96fa00b44ea404d824e3e8a016c02d1692031c15a90df0149012e4eb88c08063202c09b8814805b2d244ea8ab102a200c40168227047a046c1638baa805b0544018802d0246031c65580f505c22d3400f80d9058e0b1401f80a50016305c0d480bb02161e8430e85ff0616064c0bc40498666252a021c2fb118900be0178033017e2e72019c02f00662b540588a9d016e30948718c2c80673a640178a9d01762fc405e8c25006630ac0188075168a2c740218cbb03ea0b24603804d020e1aac5b586ff072a3e2c1cf8f8104c622e4459854f1496289c45b4043873a12b435586fe805f012401980431af200bc60384930592002c61580510846012c56a8075168a00c458e80db19be0afc54e8c1b00e607ac648822e805f00c401980512092012461584230086309418d8075168a2c7406d802f04b206d453b4051806630ac0248043184a1254617849300ea2d140188b1d01b6041c0288075168a00c458e8aa10c1d014603b80ec8087012c56a8049092600cc6158075168a00c458e80db020e01640298c2300c630bc65d8497045e2e74616861d0c4203540d2807b0d4e010c54e8051086a3bdc12d86e1180d018e02983091845014e02c804b15aa01242498033185601d45a28031163a036c083803f06220e4c617806300da01bc06a8053184227e41a980b500ef089c000406f806204ca031c3b3006630ac0188b1d2092101c616836d05d2201202cc04b15aa00cc6158075168a00c458e838900b2018c1ee8c2280c70e240258ad5006630ac03a8b4500622c7406d8397197608bc616861d0c163d048718a9c80b301240198c2b08520142025c049092600cc615804b185e1254612805906160c4407086fe80b300cc6158049009630bc24a8c250196125c5ce807519762d140188b1d01b6041c017803f00b20e241cc8c2300de066c610805300c501be0198075009632ec6158b4500622c7406d867d0c4208ba02cc031163a3dcc736811280a70ca4037404b809200cc0258c2300a635e461680591db2374c6be405996de3a6402c8a9c80df06640da81290089014e0198c2b00ea2d142498031073a39b40f68a9d06520cc482480528097012c02440598062053458e404b8066012c6bc8031163a3d94102811280973e7c0254049806201d4024803319760164445801917523dbc17940598062177c037888a809300cc6158075168a00c458e80db00a22c64049805900a201dc3458033185601d45a28031163a036c8248c2d0276425c0088019096630bc612809f00922b5204fc033185600c458e8075168a0e4c77d8f8d184501267468048812701440198c2b00ea2d140188b1d01b6041c017803f00c717bc30b822e80b3014403a8b4500622c7406d802f180e29dc0198c2b00ea2d140188b1d020e06d48248063086501460198c2b00ea2d140188b1d01b6041c028831b062e0c7c02c8c25184230c40998115180e03f430f86190cae18440498d5d178210bc13040939e522b241b682f280ef01d45a280311cc22c72024cc3103560b245f8403380ee01440198049173a02cc2498075168a00c458e8107026608d42ef824d184a006461781690c5218b4303867b012638e48448ad500160e44051820d0799024e249835308be0f241c481c680ef00cc0248b9d0166124c03a8b4500622c74083802f007e04cc61280770bfa18ac1354077861e0c546118c2105b2012401882351e5e177a036c02f0bfe00043098f5e806700cc03a8b4500622c74049806900da0cac1928333184630b478a8c311842309403a8b4500622c74083802f0c3a19e479e8c2f013e2a8c03b81ab180e2fc4164824f0499027e0608f251739024e73d809316de2e7401882350bbe093c61781f31115024e5ce8031028e2c72025cb6f00622c7404f8ba8806700c487581328063009c0188c25024607c46164031804e01d45a2803316de00c405780d3018e03340058ad5153a037c615810d063603ec1c4838f18460c14610804b0c321874302860b1dee024c1048a48809700cc5b780df185601d45a2810d009503ee03a82031689037e013803100d2069c6164031804e00c4024cc2d09620d32018c075168a00cc5b780df004e00fc615810d063630b40188049153a3a3c30b90f9197608ba025c0df01f501260188027185a30ac03a8b45021a00cc5b780df041e308474c8ad50f323d82018cc2d1856009c0918199009a012454e820f1842012c1a9803118621eac6118f0921f230ba018c1ad0062301a025cb89004d01260cc80270246012c1a9835718420fb40da8049047e076c618404b809a30b4615831b00ea2d140198b6f01be009c025817f21f20f3c65d8af30d1505fe013812321dd012e013812321de01346168c2b063601d45a2803316de037c013812321f230bc65d817f045e13e430e8e91186219ec02581bf1e62308a0f8c4b319ad069e09184b1087500ce7d980268063069c0d08bc500622f72013c1f11856009c5ce8075168a00fc0fe8fdf180e0944249806f09821fcc5678371184200cc18b8f970ec6002a128c1fd004e30b4127cf5708a21ffa0fec1f10bf6) (ReplayFast.packedGroup 6 0xcc0f78127008e016c19583330b0e009c02c82f0804f00a40198007004e07ba014c0070432086c0198029024a13042c183e307d23e9c2bf80550086025c01580ef007608640198029024a001c26080550b060f8c7d3857f008600ac07782a1202a2752021c03303de0d54161812f01ca021c087403b859e1e1c534402b806600a4092800709820f8c7d38ef913a900a600380330976312444540279e6a29a2003c02700561f844458027005600cc10b8061001e11bc41c882111d623bc462800701b622dc01d81c30ac6032c46c853d00d9009e10b80d108a6010c0138033187e00a42c1857f2082035a014c217006604b401580d108a63e5406c888b004e010c61f8a7b05762e7c01482c314fe09544d68a410fd22c3c5858421081629f45638b0707223d040888893101e18242a08a73014100a67ca88ef214211f413e88951dae00a206cc0330022003c0308efd01b22252068c043004e00cc4c14043806604b487182f10086117c13d888a8087086c6ee8f9719de00cc09689cb1f2e00ac01382170246003c41c88ef118a010c45b90a10d8d00ae0138033025a00ac15d82c301a2038c59082f11396118c091c4771175038e068888b00560a8c2a38027006604b410b8d071306114c13d80d78afe04ec76b40d18056009c019812d166a04cc66a402b804e00cc01585d919d611841788a608057009c019802b1f2e30fa015c88b004e00cc09681e921c60bc44e5824313ce1edc23b814f02962c12013c02700563472046c0f908d240fc635402b804e0a8c1618217006604b40468e4b0022222c3f48585157600ac5c68bb501c62e5c55284630b6a340a013c08d0066392c008888b025a1fa4019812d011a392c00883d1111600ac10b90e30b0a009c0578279171a038c15d89cd154a3f0c23b8149176502360158033025a383c046888b069a035c87180d081c700cc0968279171a17ec4a28aa505862cca06bc033025a1fa2046c217043200cc00884af024e003c45b8047107220840038333038623642c3853d08ba035a015c0331e6a00444458fdf006604b479a87e90b0615fc071802b059e02142de810e805700cc09687e90b0615fc00882bb027a3b5c091836708a60a1c046802b08d904f613f9014827727d480a413385464352096c0190249048e3f48c49028a3b5a08ac3ff11d101f622788ee804702dc6df8eff10e2413408a8eff016e044c08e84b5004601f41bf883e80fb39047a5854f00f9008e6da834500463c2a08ec5d9017e12dc82e8db5207a0dc46c48b6c822b02fc42886cf212e3182089c001003212b405b8eff02263dbc17982a30282084c41f41138002006477f8b491b2a3902086cc670bb2118416d84650282390453541098212006423082db0bb209d2084cd95016e20fa083c493085a1b3c63140fd8066163a07dc011098103b600882791115038606180bb1555037e00784bc81b71314470406d80da231206cc2170436001c410883911d622dc0e1856501b23e5c814809a81b3036422f878481b323644538881206a106c17180911469035e46c84c3118a035c44a856500d9035e45383f911b2108447588e11dde139c4e6875b1101001e0198007116e108406b88e1118a06c444a813d024e036c00c80d9057607ba06dc4bd124e11ba06cc033000e035c477844f042e20e4470855f118a22dc45383f90842208410d8491003204f40fb812d024e138c03a86f505160bd464d85c10f0221ac6ea888105e2293442940d7914e23bc2a282dd112a2384262859f1072108441088b7038612143df869f0d3a1b5c0a1871f19b222044d0818f214e0aac1958fc881a705ac0b6803301ae163a065c8951c1e17644428841083a216205fc0b710e236242ec889b0282065c5be40b786a636fc0588165016e02c40b29043016205944ea8dbf1df102f66df80bd192629a205ecdbf19c902de0db8454816736fc72584c0816302c45d880b3011236fc66d40b58bb200c2059cbb1016202446df80f11022413440440b186a62f9c5d8406980d2019c06a80d3210902be15480728157076470440a9826e0d1a004c4790011028e17e843680c312bc0304075859a00cc167406f8d7208a2036c5c3198901662a4837c8007000c46d403381a6016417090e91bea1aac03782c700660b241608247014602a46588d771a3a01b417882cb00ea1b2c0ac873d166102a602c80d3059201bc16082c705c2091c6fa80a312f200ca051cedd1ba63f1a04fc83d055a2092037c11d00b23842036c2c719623ea2031c93700dd016602c806300d901be5b8814f163d018e02c8063058e0bc4675807280b301640b582c705820a0c037830d1b822f0a037c2c705820a0c76e805902d60b2410c806e80db018c163806d005e024e68e897880f70504386807392f200ba037cdc11f8d01b60318059058e0b0403685db05820b1c164805900c601b40b580f9096211840a08a51061a06f4017807514b616d422d406d82d603e40198937153e056458f406380b20b1c16081cf060205d410e4059858e018c1608c75042e081c03680590156435c03784eb00e60884494407385262192037c5551796061c410406380de05ac16382c91962018a037c21702d60b1c164806f196233ac720806d00e601ec23085d9028203e4528807501ba16d42808a5a80f705ac163806f01f2)))) (q (q (ReplayFast.packedGroup 6 0xc8474f871f09ee13e439e83c702ce1a54364854b0f76070440b80eb0e663c82038c073004a425c44589c70012000403885a5014e13ac6d882ef015614dc40a8c8b101902ae03987730e061b5c1cd82f50df6140c36c84eb004a331c1d98fdd03ce02ac3408875105e0d0c2b5822a8157322c15c846710dd029e45f8c8b10e501c60398025111627c4658807081470efc3ed4071a12e3adc45740099c1e0a9c01280731116073c132830102f6039c05180091b120d340389097012621cc05580b1115e009403983c10aaa0a9c2a580a7102e338c35f86eb0556128c7068b7681630c043e4891b01220a4c54c409390c21a44281812080e336241538073004a222c70788711146073c0bd810113be13ac4888eab038a0a4c374863b18f1002605182a70602046c1328073004a222c7078071113611e409b80090556095c0c780930aaa3214183903913bd024e4f08caf11b901c605182a70602046c012888b1c1e01cc84b8093118201cc01282a71116425c04985a50602039c0e7817b04ca089c0fd89f3069a27fc2a58817122e18f429b81c50526077460280711685028e4ac80251116383c0398d8903ca028c438899513de264a051cd8900e6009470782270162262c09c87cb0f9e26740518120816301cc2d282a70602039c01289f310b9029e2a583c1004a155403987210e3e1c74391868306b2342c40b8c7b0bea14742ce84050946051c13b815706b5028e84b871f0e461b242fa8a650382127424f831d035a0f0c67840938b4a11e41fd879f1b9e09641238691200500960518025012602dc230818310da231c41186011151028e0bb88e9004a024c05b846100c20d4c0c180731c1e151c010858d1d4e15444e980a31242226c4b9899b01ed028e01a88fd083a245201ec019016d0096445809306a6124c0518e0f000202dc01290e3069a39043f440258126028c2498e0f000200842a38183013e009401e809306a6060c03586ab05d637d42a38e0f1faa15c481985811452029c5ab845c814f03542be834b04b90096249800100d60d4c01e8fd5004a1604580403d807a092a051c82311d2024c03988a90782150c3f5409f86a611a405b4097851e00ba049c88302ee024c2228183012e04dc0a08348812f05dc049809700e63a9c72988a910aa0fec84b821f01d602a469740979152383c1538073212e0fec2d2888b088a3fd418080e7081a1a4434c86a90e0a11243ec877311d102564b88803123d024e6c488c6810f087c66081c5051a32b203dc47b116901ce0398d7700f601cc2ec8ea91a06021c23288cd103e21a40e288c30516214410f82770cc21894358865d0d2a22942d980eb07f61f5a043c0730bb201ec7548d0310a236d405f80eb103e21a432488d680f73624039c5d910d2207c43f8543012202dc0398901114a214410f8293038a09b407584030b661934681817b08c233748198001065a01ac175407390fe01cc42888a51966235a039c293054e00ba038c10b01fd01b609b886280d30a4c01740638532387a02dd0c3097a222a02cc059088a214402d81411a0621445be82db05aa229202dc5d900b5016642882410002016402dc8eb0b5a31c445a4059888a17640a08d0316fd015e2ec80010146011402b8851114a21a42ca881e80af015c39788430e66313c84b908f0321015e22280478282011c0cb8b7e808f0fec84b80eb18510116431884b11ae107444f40178252005a021c489196900ee388871f1ba100a634886950a061c446e84027857a0b1401982a70bb23bfc0a08e41169211a425884b30fea0504013883b118e220c436844d1045009e3fa809f04a6002c58b8f3b01ba0efc1db89f7035204640758a5d218e2c5455b401f8066005c0f880f908d212c42548e410baa167c08682bd0bb2050400f81c70a020c9c2b583a71ed614ac8188f0c803f00a45e680a6802f005c7b7801f006607e415f8017058a0a040a080af058a32c438680690dc1007e00b80f1058a007c000801905e5007e0138017058a01ec01d801f002e03c416285d919063e4c01781cd05e607c45414027802e03c416280330dc2335c013802f0086011a013c02700a900ee01d80d5002e03c41628033008a015c013c02f004e25e202bc045058a0156165802e808b0b14022802f008f17646f94045858a00ec06a801701e200cc017804387a2009e6588a25004d00ee1338017006601143d5832301e20b1401d80271be632c40c68302803f005c1628ed9018e3dcc0b78dd30282360c0574017802e033416282bf050a01cc00b8cdf058a005c6758e40802f0b1401782c51c5e024c77582c51c5e25e41338165002e335c0f880570085005e13382c51c5e25e4658818d0596005c0198165179a28940df816f19d6007c021c0b11485007e25483a90016074c541880e802f0b1471782670066031c0b7803b003e25e46588ceb01f2010c02a8569002d010e4bc803302ca0b2c2808bcd14b607c405889ce803f0afc063816f00760b147178033014a38fc00f80f50086281c4bc404384ce01c4717806319620b2c2808bcc80770b14017402b828232047b940298e0e1b0c472402795d605645734021842e0864014802705760b0c0108127023631f407940218042001c01990428043086c04a802705760864014801f00420b0c10b8f231f8d009e01480070432) (q (ReplayFast.packedGroup 6 0x39aa047ccf90be21442007c00f11c902260448da3051102360a089d316f9005e11e801681172d247208ae48113072c056407d82e218d41574007800e01f2043c0071ae1021600383d08103001c86b407f800e0a9203ac007176d01ce003897880e3001c850406d800e2c8a035c007211501a6003877880cf001c45b405f800e225202ec00711d5016600388c480af001c4534053800e23ba025c00710d5012600388e0808b001c473403d800e214a01bc00708e100d600388808063001c4104027800e2362012c7df117d008e003846e803f2bd4570401182560122004c839000f0024003801f088a004401280730bb2365401180270902011484f81530062107442e4031907e40dc41e402780463654008801f0bb201cc01280070062009c08481130219009e1fd841d088e1ab435886950e46343401389b08063365400f84450bb205044388197007a2dfa013c0eb083a103c4c540239b2a00440128073003e176401180070b8e151c2cf80210b1e354c27180270196011401883fb0e561d444d540319086216c673882a804f120c06540119b2a36fc01380111c82059400f8445000e176401280331c1e0a9c0a0804b006a11142ec804b00e600c402980b500da00dc4eb40539fb61abc35986830c4e014c04884cd080e056a029c81909922072018c0530062012a029c81900da075a025ca43005d00d6451885b1022155401a403187f620046c689d6804f36fc2588d95054e009c1d0824c804f06dc79a8c3e803f007c2ec885f003e001c45e8025003e012c003803105560ab440a882f00b2211c013808f131e0b92018c025003e012c0398023000e015c018805f0bb205041aa81e908ca0a9c01340318046007c039804b004a015c2ec814100d2014c033803100ba02dc6ca890880d333ac05e87c90061015e02b8fb680cf007c011805f006236fc05b8d9512ad00c600f85d90046001c232801101360bc444d8067188a00c4153830080bf02cc16d8e0f1181017629e8293038a168c0c0821f04e2197c32e863f0c96078411c808902e5012e02e82ab003e01cc00385d9004a0af40348ceb1136017c45e802710ea3584707804a80d30aac2ec82bd134623fc675889b130e358465989a51c1e253a02fc2ab057a33ac44d805f1c1e01a440c89091ac2247a02fc16500d223dc147805e80bb016400f80071b2a009a02cc2a704ca01d2013c89b1d4a211a011c023095a018400f85d90282009c6758ae500a62752018ca11134a012c04a40278282045a011c061003e17640a08dbf00622b9425a811c803f04fc230802308c236fc2c987ec800f32c415380070ada36d416d846108ca32c42a585d9020a3f2c04c898302d6007c0b682bd04d2029401340079b6a11846c3800700e6228c0a988c080af108407d40079b6a11842a58465020a0b6c030801901a6001c6a98fcb0132071c479403989d62132006c00d08ad003e40f88ed001e01cc46688eb053e1f0445a400f807221440c488ed0aaa00e4428805911d614cc4348297103e062c0e282ab04ca01c445a800f00ba015c449848500d6372202ec9451562390417882d2801f207c47685550072214402c88eb0ee21dd4030845f001e21fc4a280330962390402e8aab152e002c55680e10346028a038c86911da230c3ae88b480b336fc6ca881f08c221fc3c488c3006a21a201cc073044e02bc475822711da016401c88c30e16140c038848905d901c647580390e2a1894476822700b2230c14e85ad0a66155445a8c3d114a0aac1fc80eb1f862c6c098842102ba05940c2406b8b56229202bc3d308be11646ec84890056031404584b68027004c0d9807e80ab031c7b98ac0808f087c2d386f28063392c16d8eff097500262ec805700aa0024000804700d600c42b68073111636241a68c490fd217543f390e31ce603e44c180ed14de1d842c08fd518e601c44218811010e227a038d0971872283202bc05500120004023806b006215b4039888b006637d4355800b1b1239047c5834d05d63bfc01185d500ae425c5ac80dd0a1616047864057902221c41e080911555011e00482d080630094445803108f2011c5f186810042359404f8874808f222c012803108f611f444380090062015c08a8021008e00041f289cb14b20d3438b808d01b9015e012888b006211f4004805500e605047f68581008e17542318fd50376015c04988a280af01540a084530baa1604010856714b2358c2c480850a5a0cc40e884a10101011e0189065022900c602380090002222c01880571df2025c6c48070812f025c6c481b6812f025c03940578062011c004800100e6222c1f2805700e3009443888a31086204404885470d262acc4158fa70b3d00c64458073004a00240008047028201c45bf80310096211c0ca85a7105e26bc27188bf039222aa038c13716fd011e0048071008e20f2038c88b004a01c423d885c80e3002400080731116217c0388d89036e3be442d8097820e29ea038c009111601cc000885b00af425c0838c631c9622ea023c0730b4e002400080251116111423c804680ab32c402a888b004a11e4004805680ab0154004885b012e210a02ac0710012347402a409390fa23546a488dc80e300942aa856d00e6425c004888b000201c423d8093069a24e474f407180e6009484b888b0aaa00240388d0d0206) (ReplayFast.packedGroup 6 0x222c21580530092156c02d834b0a5a0c841d98021013d02b6029866500b102ae02e86c9012b1be402b400980921b6436b805d141201b429b805f0fa2002415b856b0129001e033805d00a6001c23d888b00ae02bc00f403d80a602ac02580ad00a6019c02e800708f6222c02b801f031200f43ce86990e0a02be03686f8815702ac02980ad9a4a0122055c05300ce1204003847b1116014c676805f0696017402b906d001215ac024801300da1be438186d719020184115402b8042016c03f401f8056007a005c00b003d0136026801e8027004c00f40a783fe007a010c021003d0296092801e8147406400f409f8b16007a04eccbd003d02665f6801e80db15b403640979ed2007a045d023003d02264e6801e80ff396c00f407d931e007a03cc927003d01de6a9801e80b7159c00f40558a8a007a022c3d5003d00fe1ec801e8023163c00f400f8022003a00fc01f114500ce2b08438805b1c4434a879c803f01143b68769005a219c14b88e511d2384c38987110e1618fc34a86c90a06007c42782651166237437c8fd10f2221842ad848b200a179427184f105ee0b7c07380e911aa09bc7908e0104922074485841e803f01144338297003e2392016c8e50312213c022829d003f37dc38886950f3a22ca00bc3f9012d0046016805c801716840058013002211cc241805b07b2017a008cc711bb62262005c0110066004c00585230a4e354c72d8cc900be319c24188828017002c1c1801110fe1684009888318e221ca005c00b0066004c222801707c62b3c3e4808a802f12dc7208d650921002e0088033182a12d4255858f16ae05e40dc8c6700163a64536801680172f3c0058383156207544064017803e017a008c013007e005c01984b50b1e3054095828b06a6002c222816d057a00440bc894b186a06e45f28bcf03ce01f409b8078807f004c1a9844500ee0d4c01f87c9156100fe017815116fa05040c480f0802f004c6308033001605942b6828b1c461c4c38a86830c4a16a47de805501ce046c5a680171c8e058c01f8231182e02ec10840558026388c389868318c22cb402a8473096e0ecc1ec8f8500be101c67f88a880ab388c38586a906a6191c098808a805b23b445a801320aa2292015c4450025005614a850e802701340168013002a017c03f8099002a00b4026853f002616846db87130e221c2c2818089115622e402f8683013a10846468473030a015404f82df204639fc409802b1505027e2398f7d07660e44541830515b1027636483370b6e138c81182df013902266db80890e21026604c801500be004c02685a1005a22bc17388da813300b400a805f066e013429f8013013236dc31882e30e261a0c04ec3610122204a04cc01500be00b4026801300ff22642d082e711510056009804d0b4200b41a983d900fe3bf416e8489002a3a642a280df1e92362c0b28a870e221c5425886c90c4a026404e881101220a7c827815e813b18c41719071102502664578819113e1be47e880910cd101fe44d88ab1b5218c427181f711790136016801300b201341a98efd05ba005474c854500ae3d2401888c9004d0136033804d00a500b6009802d00a600d402c854905ba019c026c05f010e33b438f869d00ae0eec024402d802600b443a88c707c61524009804d00fe017c248830501be2a0c064895d1c7d01fe00983e30b422734271807f013225d42608473084216dc37d85030137349445f40998066359203fc019124d013602683851da5013645588c707c6017c2488ced01be1c7c364804d09c603f2026c6f9113500b6016804d0a920b741f1902f1cda017c8538305150611cc45c806511520fe4010897709c61574471404d910600b601682dd002a14bc2a4854510e20bd474d88790e261b5c851887a805b00b402f804d0e16140c6768872809b00b42d0804d1b322032026c29f101900b602f856107c615248178e6d214e0c1454184730bc61c8436b82df005a01342b083e3150611cc2f1871f0d2a1e444588943115d013644c889f215a2282016c05f0ac20f8c2a4902f1cda429c1828a8308e6178c38e85f11c6215241f190a708be0a2c0698237009a177a009c56d00ba1dd43b888c3005a21fc2a483e3205e429c16e88ed002622d4736830500be0bb424287210e3e1c7436b869d0be2357c46f88a50daa33643df82f903420c7c2138adb09f6312a016c01311da00b402e853f10d21d2c41b8e230e261a0c36b82b5103e00ac0ce88de805b004c01788ed00ba0a8440f88511b720084389870b0d06140c015858f09c6334c46b85451aa60bb2015c3b307b2283c02f401380ba0a7c40f4011842e30542c7898f0b3e05ac0b68e4102f2078c00880130a4200b4159802a80bf026c04c807f1116017c44b87e5110d026e04c807f11161d1c3a1805f110e22142118897091e1b143c586bd007612743648893069a027462f8353006d026602f85ab110901fe442807f1122225c443809910b2017c14b8887111e3254449409980be01fc44885331d361c4434a818911261e74420407f910e017c44b8885013221bc1f1898f004201fa04cc893110a017c6db86310e222234044c6950d92151443b407f90521c6442c81890562067c03f8089218d01e6417882b00f2209a04bc5ab0052103204ac6d70db2137c7ee818f040e04d2049c2ad0ac6))) (q (ReplayFast.packedGroup 6 0x1400b801d004e005400388ab192a22fa00ac00714ea1c5431287110d921a542d0850508e60e240008493003605f4098801520ee1e740758dcb090e058405c8380802b001c00a889880370d2c0038a750e261b6436b85a10a0a11cc1008533003e216c2d8856b0036228200fc00714ea1c5431287110d92168428283890002124c83b801f090e1ad431480eb19022af403081311df22c9c8728dca803f001c0168a74803b002404280091086001c000800f0b4242dc38886c900721be44224017800e000400780090b42017c00b801d0a0a1214422401d8012021200bc001001e001c2aa8533002e0a747b64017800e0a7402f84850002003c003853314ea1c4c36b86d9130a22c2002c5550002003c00385330012001402f86c10906210c7b6829b1021001600385a118e2211400385a118e2257c44c87110c961a541c480050e7a138c22280070b420a7464c833901d616d416f823b02f613542a68023208900161fd80070b7e257c388806f0d9241dc3dc870b0a06343423987150c4a1a5438986d90aaa14cc2d0800109262f2c05085730b7210841d980c304b605540b2829d067203ac0b1822d06ae001451040098002003c00b8008803314bc067400b8002002c00340178002001c00b828b0032004c2228be900be00ac005c0230015006600385a1216e1c44364869d0d2a14141138019192a121445088610df210941fc87911fa203a427c84f705ad006600385a1216e1c4438986d90e9e226402088b0802f001c2d0830101ce006400b895f0e261c4438586d70d2a140c4308ce30556087481d88b0803306240008007002600bc638829710b9005e0c4885b000e22644088295002b32544504009800e000400788a9001211140098065117214cc0c483f910da005418080e701022c6a00ac3f9000e14cc3bf8783044e168414590b710461c4c38881c50c7e1a5436480a1081a1e442dd8a3d09c613e427b80e905be3c8446d841f09ad0026003818910da0a5c0c4886d04ca22a400388c707f61dfc3c182270002124c70987130e1605047fa808d104618fc36c86a9066a404450280a916d2006403080230a82071428a8341067e017c112822300f22dd42f5811f2132193c344825f009e0f22000c0011152001c00088230a823a6c38886c90d2a238c45c83f9001223b2006cc7f1045000644580070002003439388b1177e22d2006c00d000e0a5c445800111321f040034001801a222c0038001114a204444c85a10a820a543ab855b114100064458001001a1c5c003801505160a54180881301ce11ec00b40159116001c709870b0a06005428685410e8a204a00ac88b000e384c38886c90e2616ac0108b5300be005423d807b1026299427188b10132343c43988af00aa134404b82df09b9005644580071c261c542fa800d0e16024c0008227069a1c5c1328021093a127c1d980c102ca059c052801d01062fea006c001044e222c003800d10b616ac42e847b08460fe401d8029081a21a434e86c9087a070450f8a64801b0624000c88b0002001c00f85ad001a01cc2e6870b0a06349423e805f004a11cc2ad874510ba204c10f904f002900964458001000e007c2d6800d00e61734385850308ea3492000c88b000211ec45840019036001c00f85ad001a2194148821f004a22fc00a81310066017c000903e804b0034003801f0b5a111412080730b9a023c385871d0d52349401285f6804f0a74003400d804e001c00f8df90e16140c00687f70135009e003801f1bf21c2c28186a9048217dc0988d21004d0036003801f111637e438a86250e16140c14e803108e611ec23e805f001a22c42f282ab1f8604c44168813006a082c10a807a806b204c239807910e602440318898801b222c018847d00be0d2c6f3847b000e007c6fc87131a8e00d4006854d1162204c27288ae801b00c42398037001900d6003847b08fa017c0e5834b1bce00d423982b31f8604c42978df90e26351c04e8055102600f443d88791f3221fa01ec0071bf21c5431287130d060a74048815f09320d7c28e878f115d00d600385170aaa156c04e8055103621ec61988d28063001c00f8df90e16140c389863f053a349401881cb006a0274646805f1ffe01542f185171036234c858887a806b001c2d685048063001c00f8df90e16140c013cd25211a20ca00fc08510a22024003854111161684426855b0eae2112004c88b000e2efc68788db00aa06ba003c053000e156c02440078092007c222800900a6019c003805f19da1c8436b805d1412013200fc053000e021c02f806719da1c7467c8059080231da004c00700ce0174445848f03be014a003c00700ce014c02e8069001200d402b8425003e009c445847b0e8a0c8474f871f077a1a74364843d1fa21be40d68050804f001c0988abc803f002401a805300ce36f402c400980ce014c02e8057003e010c44580090e89007e033805d00ae014c02c8b5100131c7c36486f909c601b40444007807a1c7c364806700ba025401e80070092012c38e8c7b0e4218fc02e805309c601b4273802700aa022c04b803100ea05ec0e28de918f201c401a80a300fa01141b6834d0e2e021c1394007807a1c7c364800700a601242ad869d0e42019c02e8031001202ac27184e7004e0154056801f111610ac02d805f0f7e015a02dc06700ba) (q (ReplayFast.packedGroup 2 0x401080071bb61b04239805f005600fc03b8011003201aa001c001000a004c0108009001e001c2df88a910aa000c1fd805500ee238c02f84c5067a00343898711008e21b40538823046620ea006c00910aa00340034005800200240028855001e001c1d7802714ea1c4436480650b3500160048001001e) (ReplayFast.packedGroup 1 0x4003800f000a008400980030012002c03e802b00fe20ac02f85510dde0cf4450871d098a1b74408400b8002003c0028013000611140054009888a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22962 : (runProg 6 (evenMask 217) (s22962,get4 s22962 0) p22962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h46 h64 h78 h79 h86 h91 h96 h106 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have good : Claims4 f s22962 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4694 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1179,(R Z5794 u107 107),Z1179,Z1179⟩,⟨(R u57 Z2095 57),(R (R Z7686 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357⟩,⟨⟨(R u65 Z213 65),(R (R Z5000 u15 15) u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1495 u89 89) u125 125),Z6798,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2413,Z3674⟩,⟨⟨(R u91 Z522 91),(R Z5108 u86 86),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1790,Z7077,Z1790,Z1790⟩,(R (R Z2713 u115 115) u124 124),Z3861⟩,⟨⟨Z882,Z5413,Z882,Z882⟩,⟨Z1973,(R (R Z7397 u64 64) u128 128),Z1973,Z1973⟩,Z2897,(R (R (R Z4118 u15 15) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4919 u15 15) u79 79) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1244 57),(R (R Z5846 u115 115) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2242,(R (R Z7747 u64 64) u128 128),Z2242,Z2242⟩,Z3430⟩,⟨⟨Z304,(R (R (R (R Z5016 u15 15) u79 79) u106 106) u115 115),Z304,Z304⟩,⟨(R u96 Z1527 96),Z6858,(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R (R Z2478 u46 46) u64 64),Z3725⟩,⟨⟨(R u68 Z581 68),(R (R Z5171 u86 86) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u68 Z1848 68),(R Z7148 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2737 117),Z3884⟩,⟨⟨(R u4 Z980 4),Z5559,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2018,Z7462,Z2018,Z2018⟩,(R u57 Z2947 57),(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4941 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1331,Z6716,Z1331,Z1331⟩,⟨(R (R Z2293 u107 107) u124 124),Z7806,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,Z3534⟩,⟨⟨(R u4 Z352 4),(R (R Z5032 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1640 96),Z6934,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R Z2506 u128 128),Z3762⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z5276 u106 106) u127 127),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u53 Z1891 53),(R (R Z7237 u64 64) u128 128),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2762 53),(R (R Z4076 u15 15) u79 79)⟩,⟨⟨Z1023,(R Z5668 u106 106),Z1023,Z1023⟩,⟨Z2044,(R Z7527 u46 46),Z2044,Z2044⟩,(R u57 (R u53 Z3116 53) 57),Z4374⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4972 u15 15) u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1418 u27 27),Z6764,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2377,(R (R (R Z7845 u46 46) u64 64) u128 128),Z2377,Z2377⟩,Z3595⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5049 u15 15) u79 79) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1726,(R (R (R Z7033 u46 46) u64 64) u128 128),Z1726,Z1726⟩,(R Z2639 u59 59),Z3808⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z5372 u127 127),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R Z1949 u46 46),(R (R Z7331 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u53 Z2820 53),(R (R Z4098 u15 15) u79 79)⟩,⟨⟨Z1101,(R (R Z5757 u106 106) u107 107),Z1101,Z1101⟩,⟨Z2068,(R (R Z7611 u64 64) u128 128),Z2068,Z2068⟩,Z3231,(R Z4558 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4905 u15 15) u79 79) u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1183,(R (R Z5801 u107 107) u127 127),Z1183,Z1183⟩,⟨(R Z2157 u46 46),Z7718,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3385⟩,⟨⟨Z228,(R (R Z5004 u15 15) u79 79),Z228,Z228⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z6805 u64 64) u128 128),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2429,Z3689⟩,⟨⟨(R u4 Z551 4),(R Z5130 u86 86),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1816 u107 107) u115 115),Z7085,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,(R (R Z2717 u115 115) u124 124),Z3868⟩,⟨⟨(R Z913 u86 86),Z5525,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1977,(R (R Z7422 u64 64) u128 128),Z1977,Z1977⟩,(R Z2907 u128 128),(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4926 u15 15) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1290,(R (R Z5861 u124 124) u127 127),Z1290,Z1290⟩,⟨Z2247,Z7760,Z2247,Z2247⟩,Z3469⟩,⟨⟨Z330,(R (R (R (R Z5020 u15 15) u79 79) u106 106) u127 127),Z330,Z330⟩,⟨(R (R Z1551 u78 78) u86 86),Z6869,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,Z2484,Z3733⟩,⟨⟨(R u68 Z589 68),(R (R Z5185 u86 86) u115 115),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u68 Z1857 68),(R (R Z7166 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2745 117),(R (R (R Z4052 u15 15) u79 79) u86 86)⟩,⟨⟨(R u4 Z987 4),Z5566,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2025,Z7474,Z2025,Z2025⟩,(R u57 Z2951 57),Z4258⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4945 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1338 u89 89) u122 122),Z6732,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R Z2318 u46 46),(R (R Z7817 u64 64) u128 128),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3563⟩,⟨⟨(R u68 Z366 68),(R (R Z5036 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1649 96),(R Z6967 u46 46),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2581,Z3778⟩,⟨⟨(R u14 Z654 14),(R Z5291 u127 127),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u117 Z1909 117),(R (R Z7282 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2782 117),(R (R Z4080 u15 15) u79 79)⟩,⟨⟨(R u53 Z1041 53),(R Z5676 u107 107),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2052,(R (R Z7545 u64 64) u128 128),Z2052,Z2052⟩,(R (R Z3179 u46 46) u64 64),Z4398⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z6775 u46 46),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R (R Z7851 u46 46) u64 64) u128 128),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3613⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5053 u15 15) u79 79) u127 127),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1736,Z7046,Z1736,Z1736⟩,Z2670,Z3827⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5381 u106 106) u127 127),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1954,(R (R Z7352 u64 64) u128 128),Z1954,Z1954⟩,(R u117 Z2836 117),(R (R Z4105 u15 15) u79 79)⟩,⟨⟨Z1135,(R Z5766 u106 106),Z1135,Z1135⟩,⟨Z2073,Z7641,Z2073,Z2073⟩,(R Z3235 u64 64),(R Z4574 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4911 u15 15) u79 79) u86 86) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1208 u32 32),Z5824,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2162 u46 46),Z7724,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3413⟩,⟨⟨(R u14 Z248 14),(R (R Z5008 u15 15) u79 79),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1507,(R (R Z6828 u64 64) u128 128),Z1507,Z1507⟩,(R (R (R Z2453 u79 79) u107 107) u127 127),Z3707⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5148 u86 86) u106 106) u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u4 Z1827 4),Z7108,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2724 53),Z3876⟩,⟨⟨(R Z938 u27 27),(R Z5541 u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1986,Z7438,Z1986,Z1986⟩,(R Z2911 u128 128),(R (R Z4150 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4930 u15 15) u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1300,(R Z5871 u127 127),Z1300,Z1300⟩,⟨Z2258,(R (R Z7768 u64 64) u128 128),Z2258,Z2258⟩,Z3491⟩,⟨⟨(R u4 Z335 4),(R (R (R (R Z5024 u15 15) u79 79) u107 107) u115 115),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,Z2493,Z3739⟩,⟨⟨Z599,(R (R Z5190 u86 86) u124 124),Z599,Z599⟩,⟨(R u68 Z1863 68),(R (R Z7172 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2754 53),(R (R Z4058 u15 15) u79 79)⟩,⟨⟨(R u68 Z1002 68),Z5573,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2029,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2029,Z2029⟩,(R u57 Z2955 57),Z4282⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u123 (R u91 Z1385 91) 123),Z6737,(R u123 (R u91 Z1385 91) 123),(R u123 (R u91 Z1385 91) 123)⟩,⟨Z2325,(R (R (R Z7829 u46 46) u64 64) u128 128),Z2325,Z2325⟩,Z3582⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5041 u15 15) u79 79) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z6978 u46 46),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R (R Z2607 u113 113) u122 122),Z3784⟩,⟨⟨(R u14 Z660 14),Z5333,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1919,Z7297,Z1919,Z1919⟩,Z2806,(R (R (R Z4086 u15 15) u79 79) u107 107)⟩,⟨⟨(R Z1070 u86 86),(R Z5695 u124 124),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2057,Z7567,Z2057,Z2057⟩,(R Z3183 u46 46),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1469,Z6781,Z1469,Z1469⟩,(R (R Z2400 u78 78) u106 106),Z3635⟩,⟨⟨(R Z487 u78 78),(R (R Z5072 u86 86) u127 127),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1763 u106 106),Z7058,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2675,Z3833⟩,⟨⟨(R u1 Z814 1),Z5393,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,(R (R Z7369 u64 64) u128 128),Z1963,Z1963⟩,Z2878,(R (R (R Z4109 u15 15) u79 79) u124 124)⟩,⟨⟨Z1158,(R (R Z5776 u106 106) u124 124),Z1158,Z1158⟩,⟨Z2079,(R (R Z7651 u64 64) u128 128),Z2079,Z2079⟩,Z3331,(R Z4595 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4915 u15 15) u79 79) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1226 96),(R Z5835 u124 124),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2207,(R (R Z7731 u64 64) u128 128),Z2207,Z2207⟩,Z3424⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R (R (R Z5012 u15 15) u79 79) u106 106) u107 107),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u14 Z1517 14),Z6843,(R u14 Z1517 14),(R u14 Z1517 14)⟩,Z2463,Z3713⟩,⟨⟨(R u4 Z566 4),(R (R Z5158 u86 86) u107 107),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u4 Z1834 4),Z7132,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2731 53),Z3880⟩,⟨⟨Z970,(R (R Z5550 u106 106) u127 127),Z970,Z970⟩,⟨Z2010,Z7448,Z2010,Z2010⟩,(R u57 Z2926 57),(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4935 u15 15) u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1313,Z6273,Z1313,Z1313⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),Z7798,(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,Z3527⟩,⟨⟨(R u4 Z345 4),(R (R (R (R Z5028 u15 15) u79 79) u107 107) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1633 96),Z6904,(R u96 Z1633 96),(R u96 Z1633 96)⟩,Z2502,Z3757⟩,⟨⟨Z644,Z5206,Z644,Z644⟩,⟨(R u53 Z1879 53),Z7195,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2758 53),(R (R Z4066 u15 15) u79 79)⟩,⟨⟨(R u68 Z1012 68),(R Z5584 u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2038,(R Z7508 u46 46),Z2038,Z2038⟩,(R (R Z3074 u59 59) u64 64),Z4298⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4968 u15 15) u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1394,Z6745,Z1394,Z1394⟩,⟨(R Z2345 u125 125),(R Z7837 u46 46),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3589⟩,⟨⟨Z387,(R (R Z5045 u15 15) u79 79),Z387,Z387⟩,⟨(R u65 Z1689 65),(R (R Z7015 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2611 u113 113) u122 122),Z3799⟩,⟨⟨(R u14 Z669 14),Z5356,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R Z1945 u46 46),(R (R Z7306 u64 64) u128 128),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u53 Z2810 53),(R (R Z4092 u15 15) u79 79)⟩,⟨⟨Z1093,(R Z5723 u107 107),Z1093,Z1093⟩,⟨Z2064,Z7586,Z2064,Z2064⟩,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4494 u115 115)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4996 u15 15) u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1473,(R Z6789 u46 46),Z1473,Z1473⟩,Z2404,Z3645⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5081 u86 86),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1782,Z7066,Z1782,Z1782⟩,Z2684,Z3854⟩,⟨⟨(R u65 Z849 65),Z5401,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1968,(R (R Z7391 u64 64) u128 128),Z1968,Z1968⟩,(R Z2884 u64 64),(R (R Z4113 u15 15) u79 79)⟩,⟨⟨Z1169,(R (R Z5785 u106 106) u127 127),Z1169,Z1169⟩,⟨(R u57 Z2086 57),(R (R Z7677 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3351,(R Z4638 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4698 u115 115) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1180,(R (R Z5795 u107 107) u127 127),Z1180,Z1180⟩,⟨Z2138,(R (R Z7687 u64 64) u128 128),Z2138,Z2138⟩,Z3359⟩,⟨⟨(R u65 Z214 65),(R (R (R Z5001 u15 15) u79 79) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1496 u89 89) u125 125),Z6801,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2415,Z3675⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z5111 u86 86),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R Z1813 u107 107),(R Z7078 u46 46),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R Z2714 u115 115) u124 124),Z3862⟩,⟨⟨Z885,(R (R Z5416 u124 124) u127 127),Z885,Z885⟩,⟨Z1974,Z7401,Z1974,Z1974⟩,Z2901,(R (R (R Z4119 u15 15) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z4920 u15 15) u79 79) u86 86) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1253 57),(R Z5849 u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2243,(R (R Z7753 u64 64) u128 128),Z2243,Z2243⟩,Z3451⟩,⟨⟨(R Z306 u15 15),(R (R (R Z5017 u15 15) u79 79) u106 106),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u96 Z1530 96),(R Z6859 u46 46),(R u96 Z1530 96),(R u96 Z1530 96)⟩,(R (R Z2480 u46 46) u64 64),Z3727⟩,⟨⟨(R u68 Z583 68),(R Z5174 u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u68 Z1851 68),(R (R Z7151 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2740 117),Z3885⟩,⟨⟨(R u4 Z982 4),Z5560,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2021,Z7463,Z2021,Z2021⟩,(R u57 Z2948 57),Z4222⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1335 u89 89),Z6719,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7810,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3545⟩,⟨⟨(R u4 Z353 4),(R (R (R Z5033 u15 15) u79 79) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1643 96),Z6940,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u57 (R u53 Z2512 53) 57),Z3763⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5278 u107 107),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u117 Z1900 117),Z7252,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2763 53),(R (R Z4077 u15 15) u79 79)⟩,⟨⟨(R u53 Z1027 53),(R (R Z5669 u106 106) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2045,Z7528,Z2045,Z2045⟩,(R u57 (R u53 Z3122 53) 57),(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4973 u15 15) u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6768,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2382,(R (R Z7847 u64 64) u128 128),Z2382,Z2382⟩,Z3596⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5050 u15 15) u79 79) u115 115) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1729,(R (R Z7035 u64 64) u128 128),Z1729,Z1729⟩,Z2666,Z3809⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z5376 u106 106),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R Z1950 u46 46),Z7338,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u53 Z2821 53),(R (R (R Z4102 u15 15) u79 79) u115 115)⟩,⟨⟨Z1102,(R (R (R Z5760 u106 106) u107 107) u127 127),Z1102,Z1102⟩,⟨Z2070,(R (R Z7622 u64 64) u128 128),Z2070,Z2070⟩,(R (R Z3232 u59 59) u64 64),(R Z4562 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4907 u15 15) u79 79) u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1186,(R Z5803 u107 107),Z1186,Z1186⟩,⟨(R Z2158 u46 46),Z7720,(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3386⟩,⟨⟨(R u14 Z237 14),(R (R Z5005 u15 15) u79 79),(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1500,(R (R Z6817 u64 64) u128 128),Z1500,Z1500⟩,(R (R Z2449 u79 79) u107 107),Z3691⟩,⟨⟨(R u4 Z554 4),(R Z5134 u86 86),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1818,(R Z7091 u46 46),Z1818,Z1818⟩,(R Z2718 u124 124),Z3873⟩,⟨⟨(R Z915 u86 86),Z5528,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1978,Z7428,Z1978,Z1978⟩,Z2908,(R Z4134 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4927 u15 15) u79 79) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1291,(R (R Z5865 u115 115) u127 127),Z1291,Z1291⟩,⟨Z2248,(R (R Z7762 u64 64) u128 128),Z2248,Z2248⟩,Z3471⟩,⟨⟨(R Z332 u79 79),(R (R (R Z5021 u15 15) u79 79) u107 107),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1553,(R (R Z6873 u64 64) u128 128),Z1553,Z1553⟩,Z2487,Z3735⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5186 u86 86) u115 115) u127 127),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u68 Z1859 68),(R Z7167 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2751 117),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R u4 Z989 4),Z5568,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2026,(R (R Z7478 u64 64) u128 128),Z2026,Z2026⟩,(R u57 Z2952 57),Z4266⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4946 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1339 u89 89) u122 122),Z6733,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R Z2319 u46 46),(R (R Z7822 u64 64) u128 128),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3566⟩,⟨⟨(R u68 Z367 68),(R (R Z5038 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1653 96),(R (R Z6970 u64 64) u128 128),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2582,Z3780⟩,⟨⟨(R u14 Z655 14),(R Z5303 u115 115),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u117 Z1911 117),(R (R Z7286 u64 64) u128 128),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2784 117),(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨(R u117 Z1064 117),(R Z5686 u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2053,(R (R Z7560 u64 64) u128 128),Z2053,Z2053⟩,(R Z3180 u64 64),Z4405⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4977 u15 15) u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 Z1431 96),Z6776,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z7852 u64 64) u128 128),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3620⟩,⟨⟨(R u14 Z459 14),(R (R (R Z5054 u15 15) u79 79) u124 124),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R Z1760 u106 106),(R (R Z7052 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2671,Z3828⟩,⟨⟨(R u96 Z803 96),(R Z5383 u107 107),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1959,Z7357,Z1959,Z1959⟩,(R u117 Z2848 117),(R (R Z4106 u15 15) u79 79)⟩,⟨⟨Z1137,(R (R Z5767 u106 106) u127 127),Z1137,Z1137⟩,⟨Z2076,(R (R Z7642 u64 64) u128 128),Z2076,Z2076⟩,Z3317,(R (R Z4578 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z4912 u15 15) u79 79) u86 86) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1213 96),Z5826,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2194,(R (R Z7726 u64 64) u128 128),Z2194,Z2194⟩,Z3417⟩,⟨⟨Z251,(R (R (R Z5009 u15 15) u79 79) u124 124),Z251,Z251⟩,⟨(R u14 Z1508 14),Z6829,(R u14 Z1508 14),(R u14 Z1508 14)⟩,Z2454,Z3708⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5154 u86 86) u106 106) u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u4 Z1828 4),(R (R Z7117 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2725 53),Z3877⟩,⟨⟨(R u91 Z948 91),(R (R Z5542 u106 106) u107 107),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1995,Z7439,Z1995,Z1995⟩,(R u57 Z2916 57),(R Z4158 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4932 u15 15) u79 79) u115 115),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1302,(R (R Z5872 u124 124) u127 127),Z1302,Z1302⟩,⟨Z2264,(R (R Z7790 u64 64) u128 128),Z2264,Z2264⟩,Z3501⟩,⟨⟨(R u4 Z339 4),(R (R (R Z5025 u15 15) u79 79) u107 107),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u96 Z1581 96),(R (R Z6882 u64 64) u128 128),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2495,Z3741⟩,⟨⟨(R u14 Z606 14),(R (R (R Z5191 u86 86) u124 124) u127 127),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u68 Z1864 68),Z7181,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2755 53),(R (R Z4059 u15 15) u79 79)⟩,⟨⟨(R u68 Z1006 68),(R Z5576 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,(R (R Z7487 u64 64) u128 128),Z2030,Z2030⟩,(R u57 Z2956 57),Z4286⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4950 u15 15) u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u123 (R u91 Z1386 91) 123),Z6738,(R u123 (R u91 Z1386 91) 123),(R u123 (R u91 Z1386 91) 123)⟩,⟨Z2330,(R (R Z7831 u64 64) u128 128),Z2330,Z2330⟩,Z3583⟩,⟨⟨(R u68 Z377 68),(R (R (R Z5042 u15 15) u79 79) u115 115),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R u96 Z1657 96) u128 128),(R (R Z6981 u64 64) u128 128),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,(R (R Z2608 u113 113) u122 122),Z3786⟩,⟨⟨(R u14 Z663 14),Z5336,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1924,Z7302,Z1924,Z1924⟩,(R u53 Z2807 53),(R (R (R Z4087 u15 15) u79 79) u107 107)⟩,⟨⟨Z1087,(R Z5697 u127 127),Z1087,Z1087⟩,⟨Z2058,(R Z7574 u46 46),Z2058,Z2058⟩,(R (R Z3184 u46 46) u64 64),Z4414⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4993 u15 15) u79 79) u107 107),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1470,Z6783,Z1470,Z1470⟩,Z2401,Z3637⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5076 u86 86),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1764 u106 106),Z7063,(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2677,Z3837⟩,⟨⟨(R u1 Z819 1),(R Z5396 u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1965,Z7383,Z1965,Z1965⟩,(R Z2880 u64 64),(R (R (R Z4110 u15 15) u79 79) u124 124)⟩,⟨⟨Z1161,(R (R Z5778 u106 106) u127 127),Z1161,Z1161⟩,⟨Z2080,(R Z7656 u46 46),Z2080,Z2080⟩,Z3333,(R (R Z4602 u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4916 u15 15) u79 79) u86 86) u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1228 96),(R (R Z5836 u124 124) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2210 u59 59),(R (R Z7740 u64 64) u128 128),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3425⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R (R Z5013 u15 15) u79 79) u106 106),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1518,(R Z6844 u46 46),Z1518,Z1518⟩,Z2472,Z3716⟩,⟨⟨(R u68 Z574 68),(R (R Z5161 u86 86) u107 107),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u4 Z1836 4),(R Z7133 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2732 53),Z3881⟩,⟨⟨(R u4 Z973 4),(R Z5552 u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2011,(R Z7449 u46 46),Z2011,Z2011⟩,(R u57 Z2927 57),Z4190⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4936 u15 15) u79 79) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1314,Z6453,Z1314,Z1314⟩,⟨(R (R Z2290 u106 106) u107 107),Z7801,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,Z3528⟩,⟨⟨(R u4 Z346 4),(R (R Z5029 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1634 96),Z6907,(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R Z2503 u128 128),Z3758⟩,⟨⟨Z645,Z5233,Z645,Z645⟩,⟨(R u53 Z1881 53),Z7197,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u53 Z2759 53),(R (R Z4068 u15 15) u79 79)⟩,⟨⟨(R u68 Z1013 68),(R (R Z5585 u124 124) u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2040,Z7510,Z2040,Z2040⟩,(R (R Z3075 u59 59) u64 64),(R Z4302 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1409,Z6746,Z1409,Z1409⟩,⟨(R (R Z2346 u105 105) u125 125),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3591⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5046 u15 15) u79 79) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1692 65),(R (R Z7021 u64 64) u128 128),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2623,Z3801⟩,⟨⟨(R (R u14 Z674 14) u46 46),Z5359,(R (R u14 Z674 14) u46 46),(R (R u14 Z674 14) u46 46)⟩,⟨(R Z1946 u46 46),(R Z7316 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u53 Z2817 53),(R (R Z4094 u15 15) u79 79)⟩,⟨⟨Z1097,Z5730,Z1097,Z1097⟩,⟨Z2065,(R (R Z7587 u64 64) u128 128),Z2065,Z2065⟩,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4997 u15 15) u79 79) u115 115),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1476,Z6790,Z1476,Z1476⟩,Z2407,Z3647⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z5084 u86 86),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1787,(R (R Z7067 u64 64) u128 128),Z1787,Z1787⟩,Z2692,Z3858⟩,⟨⟨Z864,(R Z5402 u127 127),Z864,Z864⟩,⟨Z1970,(R Z7392 u46 46),Z1970,Z1970⟩,(R Z2885 u64 64),(R (R Z4114 u15 15) u79 79)⟩,⟨⟨Z1176,(R (R (R Z5787 u106 106) u124 124) u127 127),Z1176,Z1176⟩,⟨(R u57 Z2089 57),Z7679,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352,(R Z4674 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4714,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1181,(R Z5796 u107 107),Z1181,Z1181⟩,⟨Z2145,Z7692,Z2145,Z2145⟩,Z3373⟩,⟨⟨(R u65 Z218 65),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1497 u125 125),(R Z6802 u46 46),(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2418,Z3677⟩,⟨⟨Z546,(R (R Z5112 u86 86) u124 124),Z546,Z546⟩,⟨(R Z1814 u115 115),Z7079,(R Z1814 u115 115),(R Z1814 u115 115)⟩,(R Z2715 u115 115),Z3863⟩,⟨⟨Z899,(R Z5417 u127 127),Z899,Z899⟩,⟨Z1975,(R (R Z7410 u64 64) u128 128),Z1975,Z1975⟩,Z2904,(R (R (R Z4120 u15 15) u79 79) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4921 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1254 57),(R Z5855 u115 115),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2245,(R (R Z7758 u64 64) u128 128),Z2245,Z2245⟩,Z3456⟩,⟨⟨(R Z328 u79 79),(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1533,Z6861,Z1533,Z1533⟩,Z2481,Z3729⟩,⟨⟨(R u68 Z586 68),(R Z5176 u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u68 Z1853 68),(R (R Z7157 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2741 117),Z3886⟩,⟨⟨(R u4 Z984 4),Z5562,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2023,(R (R Z7467 u64 64) u128 128),Z2023,Z2023⟩,(R u57 Z2949 57),Z4230⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4943 u15 15) u79 79) u107 107),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1336 u89 89) u122 122),Z6725,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2295,(R (R Z7811 u64 64) u128 128),Z2295,Z2295⟩,Z3547⟩,⟨⟨(R u68 Z361 68),(R (R Z5034 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1644 96),Z6941,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u57 (R u53 Z2518 53) 57),Z3775⟩,⟨⟨(R Z650 u78 78),Z5285,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u117 Z1903 117),(R (R Z7256 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2780 117),(R (R Z4078 u15 15) u79 79)⟩,⟨⟨(R u53 Z1032 53),(R (R Z5671 u106 106) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2047,(R (R Z7530 u64 64) u128 128),Z2047,Z2047⟩,(R u57 (R u53 Z3123 53) 57),Z4393⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4974 u15 15) u79 79) u115 115),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z6769,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2388,(R (R Z7848 u64 64) u128 128),Z2388,Z2388⟩,Z3606⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5051 u15 15) u79 79) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1734,Z7038,Z1734,Z1734⟩,Z2667,Z3823⟩,⟨⟨Z758,(R (R Z5379 u106 106) u124 124),Z758,Z758⟩,⟨Z1951,(R (R Z7342 u64 64) u128 128),Z1951,Z1951⟩,(R u53 Z2822 53),(R (R (R Z4103 u15 15) u79 79) u115 115)⟩,⟨⟨Z1129,(R Z5764 u106 106),Z1129,Z1129⟩,⟨Z2071,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2071,Z2071⟩,(R (R Z3233 u59 59) u64 64),(R Z4566 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4909 u15 15) u79 79) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1189,Z5817,Z1189,Z1189⟩,⟨(R Z2159 u46 46),(R (R Z7722 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3390⟩,⟨⟨(R u14 Z242 14),(R (R Z5006 u15 15) u79 79),(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1505,Z6823,Z1505,Z1505⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z3692⟩,⟨⟨(R u4 Z555 4),(R (R Z5137 u86 86) u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u4 Z1822 4),Z7093,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2721 53),Z3874⟩,⟨⟨(R Z916 u86 86),(R Z5531 u127 127),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1982,Z7429,Z1982,Z1982⟩,(R Z2909 u128 128),(R Z4142 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4928 u15 15) u79 79) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1296,(R (R Z5866 u115 115) u124 124),Z1296,Z1296⟩,⟨Z2254,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2254,Z2254⟩,Z3472⟩,⟨⟨(R Z333 u79 79),(R (R (R Z5022 u15 15) u79 79) u107 107),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1568,(R (R Z6877 u64 64) u128 128),Z1568,Z1568⟩,Z2489,Z3737⟩,⟨⟨(R u68 Z592 68),(R Z5188 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R u4 Z990 4),Z5570,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2027,(R (R Z7482 u64 64) u128 128),Z2027,Z2027⟩,(R u57 Z2953 57),Z4270⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4947 u15 15) u79 79) u115 115),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u123 (R u91 Z1374 91) 123),Z6734,(R u123 (R u91 Z1374 91) 123),(R u123 (R u91 Z1374 91) 123)⟩,⟨(R Z2320 u46 46),Z7825,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3568⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5039 u15 15) u79 79) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6976,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,Z2585,Z3782⟩,⟨⟨(R u14 Z657 14),(R Z5312 u127 127),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u117 Z1913 117),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2785 117),(R (R (R Z4084 u15 15) u79 79) u106 106)⟩,⟨⟨(R u117 Z1067 117),Z5689,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2055,(R Z7562 u46 46),Z2055,Z2055⟩,(R (R Z3181 u46 46) u64 64),Z4406⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4978 u15 15) u79 79) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1447,Z6777,Z1447,Z1447⟩,(R Z2398 u78 78),Z3632⟩,⟨⟨Z464,(R (R (R (R Z5055 u15 15) u79 79) u124 124) u127 127),Z464,Z464⟩,⟨Z1761,Z7053,Z1761,Z1761⟩,Z2672,Z3829⟩,⟨⟨(R u96 Z804 96),(R Z5386 u107 107),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1961,(R Z7358 u46 46),Z1961,Z1961⟩,Z2859,(R (R Z4107 u15 15) u79 79)⟩,⟨⟨Z1146,(R Z5770 u106 106),Z1146,Z1146⟩,⟨Z2077,Z7644,Z2077,Z2077⟩,Z3319,(R Z4582 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4913 u15 15) u79 79) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1216 96),(R Z5827 u127 127),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2196,(R Z7728 u46 46),Z2196,Z2196⟩,Z3420⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R (R Z5010 u15 15) u79 79),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1509,Z6831,Z1509,Z1509⟩,Z2459,Z3710⟩,⟨⟨(R u4 Z563 4),(R (R (R Z5156 u86 86) u106 106) u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u4 Z1831 4),Z7118,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2728 53),Z3878⟩,⟨⟨(R u91 Z954 91),(R Z5547 u106 106),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2007,Z7441,Z2007,Z2007⟩,(R u57 Z2917 57),(R Z4166 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4933 u15 15) u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1305,Z5999,Z1305,Z1305⟩,⟨Z2266,(R (R (R Z7793 u46 46) u64 64) u128 128),Z2266,Z2266⟩,Z3503⟩,⟨⟨(R u4 Z340 4),(R (R (R (R Z5026 u15 15) u79 79) u107 107) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z6883 u64 64) u128 128),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,Z2498,Z3750⟩,⟨⟨(R u14 Z608 14),(R (R Z5192 u86 86) u127 127),(R u14 Z608 14),(R u14 Z608 14)⟩,⟨Z1871,(R (R Z7187 u64 64) u128 128),Z1871,Z1871⟩,(R u53 Z2756 53),(R (R Z4060 u15 15) u79 79)⟩,⟨⟨(R u68 Z1008 68),Z5582,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2032,(R (R Z7488 u64 64) u128 128),Z2032,Z2032⟩,Z3072,Z4290⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4951 u15 15) u79 79) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u123 (R u91 Z1387 91) 123),Z6743,(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩,⟨Z2336,Z7835,Z2336,Z2336⟩,Z3585⟩,⟨⟨(R u68 Z378 68),(R (R Z5043 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z7000 u64 64) u128 128),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R Z2609 u113 113),Z3787⟩,⟨⟨(R u14 Z664 14),(R Z5339 u127 127),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨Z1931,(R Z7303 u46 46),Z1931,Z1931⟩,(R u53 Z2808 53),(R (R (R Z4088 u15 15) u79 79) u107 107)⟩,⟨⟨Z1088,(R (R Z5699 u115 115) u124 124),Z1088,Z1088⟩,⟨Z2059,Z7576,Z2059,Z2059⟩,Z3204,(R Z4474 u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4994 u15 15) u79 79),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1471,Z6787,Z1471,Z1471⟩,Z2402,Z3641⟩,⟨⟨(R Z490 u106 106),(R Z5077 u86 86),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1765,(R Z7064 u46 46),Z1765,Z1765⟩,Z2681,Z3840⟩,⟨⟨(R u65 Z840 65),(R Z5398 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1966,(R (R Z7387 u64 64) u128 128),Z1966,Z1966⟩,(R Z2881 u64 64),(R (R (R Z4111 u15 15) u79 79) u124 124)⟩,⟨⟨Z1162,(R (R (R Z5782 u106 106) u115 115) u127 127),Z1162,Z1162⟩,⟨Z2081,(R (R Z7666 u64 64) u128 128),Z2081,Z2081⟩,Z3337,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4917 u15 15) u79 79) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1231 u86 86),(R Z5838 u115 115),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2212 u59 59),Z7742,(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3427⟩,⟨⟨(R Z302 u15 15),(R (R (R Z5014 u15 15) u79 79) u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u14 Z1519 14),(R (R Z6847 u64 64) u128 128),(R u14 Z1519 14),(R u14 Z1519 14)⟩,(R (R Z2475 u46 46) u64 64),Z3719⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5164 u86 86) u107 107) u127 127),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u4 Z1837 4),(R (R Z7136 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2735 53),Z3882⟩,⟨⟨(R u4 Z976 4),(R Z5555 u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2012,(R (R Z7452 u64 64) u128 128),Z2012,Z2012⟩,(R u57 Z2928 57),Z4206⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4938 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1326,(R (R Z6685 u64 64) u128 128),Z1326,Z1326⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R Z7802 u64 64) u128 128),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,Z3530⟩,⟨⟨(R u4 Z347 4),(R (R Z5030 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1635 96),(R (R Z6916 u64 64) u128 128),(R u96 Z1635 96),(R u96 Z1635 96)⟩,(R Z2504 u128 128),Z3759⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5234 u127 127),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u53 Z1885 53),(R (R Z7201 u64 64) u128 128),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2760 53),(R (R Z4073 u15 15) u79 79)⟩,⟨⟨(R u68 Z1015 68),(R Z5586 u127 127),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2041,(R (R Z7511 u64 64) u128 128),Z2041,Z2041⟩,(R Z3076 u59 59),Z4306⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4970 u15 15) u79 79) u107 107),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1410,(R (R Z6747 u64 64) u128 128),Z1410,Z1410⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R Z7841 u64 64) u128 128),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3593⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5047 u15 15) u79 79) u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z7026 u64 64) u128 128),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R Z2634 u59 59),Z3803⟩,⟨⟨(R (R u14 Z675 14) u46 46),(R Z5362 u127 127),(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨Z1947,Z7318,Z1947,Z1947⟩,(R u53 Z2818 53),(R (R Z4096 u15 15) u79 79)⟩,⟨⟨Z1098,(R Z5752 u127 127),Z1098,Z1098⟩,⟨Z2066,(R (R Z7596 u64 64) u128 128),Z2066,Z2066⟩,(R (R Z3208 u125 125) u128 128),(R Z4534 u115 115)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4998 u15 15) u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1481,(R (R Z6792 u64 64) u128 128),Z1481,Z1481⟩,Z2409,Z3651⟩,⟨⟨(R Z515 u15 15),(R (R Z5087 u86 86) u127 127),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1788,Z7071,Z1788,Z1788⟩,Z2704,Z3859⟩,⟨⟨Z873,(R Z5405 u124 124),Z873,Z873⟩,⟨Z1971,(R (R (R Z7394 u46 46) u64 64) u128 128),Z1971,Z1971⟩,Z2891,(R (R Z4116 u15 15) u79 79)⟩,⟨⟨Z1177,(R (R Z5788 u106 106) u127 127),Z1177,Z1177⟩,⟨(R u57 Z2091 57),(R (R Z7681 u64 64) u128 128),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3353,Z4678⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4904 u15 15) u79 79) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1182,(R (R Z5797 u107 107) u115 115),Z1182,Z1182⟩,⟨Z2151,(R (R Z7696 u64 64) u128 128),Z2151,Z2151⟩,Z3382⟩,⟨⟨(R u65 Z219 65),(R (R (R Z5003 u15 15) u79 79) u107 107),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1498 u89 89) u125 125),Z6803,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R Z2423 u15 15),Z3679⟩,⟨⟨(R u4 Z548 4),(R (R Z5114 u86 86) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R Z7081 u64 64) u128 128),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,(R (R Z2716 u115 115) u124 124),Z3866⟩,⟨⟨(R Z911 u86 86),Z5524,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1976,Z7418,Z1976,Z1976⟩,(R Z2906 u128 128),(R Z4122 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4925 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1288,(R Z5860 u124 124),Z1288,Z1288⟩,⟨Z2246,(R Z7759 u46 46),Z2246,Z2246⟩,Z3458⟩,⟨⟨(R Z329 u79 79),(R (R (R Z5019 u15 15) u79 79) u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u96 Z1539 96),(R (R Z6862 u64 64) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2482,Z3732⟩,⟨⟨(R u68 Z587 68),(R (R Z5177 u86 86) u127 127),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u68 Z1854 68),(R (R Z7162 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2744 117),(R (R (R Z4050 u15 15) u79 79) u86 86)⟩,⟨⟨(R u4 Z986 4),(R Z5565 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2024,Z7469,Z2024,Z2024⟩,(R u57 Z2950 57),Z4246⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4944 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R Z6730 u64 64) u128 128),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R Z2316 u46 46),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3550⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5035 u15 15) u79 79) u127 127),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1646 96),(R (R Z6945 u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2560,Z3776⟩,⟨⟨(R u14 Z653 14),Z5288,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u117 Z1905 117),Z7270,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2781 117),(R (R Z4079 u15 15) u79 79)⟩,⟨⟨(R u53 Z1038 53),(R Z5673 u107 107),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2050,(R (R Z7538 u64 64) u128 128),Z2050,Z2050⟩,Z3158,Z4395⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4975 u15 15) u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z6774,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2395 u106 106),(R (R (R Z7850 u46 46) u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3610⟩,⟨⟨Z440,(R (R Z5052 u15 15) u79 79),Z440,Z440⟩,⟨Z1735,Z7042,Z1735,Z1735⟩,Z2668,Z3826⟩,⟨⟨(R u14 Z771 14),(R Z5380 u106 106),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1952,Z7343,Z1952,Z1952⟩,(R u117 Z2835 117),(R (R (R Z4104 u15 15) u79 79) u115 115)⟩,⟨⟨Z1134,(R (R Z5765 u106 106) u124 124),Z1134,Z1134⟩,⟨Z2072,(R Z7639 u46 46),Z2072,Z2072⟩,(R (R Z3234 u59 59) u64 64),(R (R Z4570 u106 106) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4910 u15 15) u79 79) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1207 u32 32),Z5819,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2161 u46 46),(R Z7723 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3412⟩,⟨⟨(R u14 Z243 14),(R (R (R Z5007 u15 15) u79 79) u115 115),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u14 Z1506 14),Z6827,(R u14 Z1506 14),(R u14 Z1506 14)⟩,(R (R (R Z2452 u79 79) u107 107) u127 127),Z3696⟩,⟨⟨(R u4 Z557 4),(R Z5146 u86 86),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u4 Z1825 4),(R (R Z7094 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2722 53),Z3875⟩,⟨⟨Z917,Z5535,Z917,Z917⟩,⟨Z1984,(R (R Z7433 u64 64) u128 128),Z1984,Z1984⟩,(R Z2910 u128 128),(R Z4146 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4929 u15 15) u79 79),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1299,(R (R (R Z5867 u115 115) u124 124) u127 127),Z1299,Z1299⟩,⟨Z2256,(R (R Z7767 u64 64) u128 128),Z2256,Z2256⟩,Z3475⟩,⟨⟨Z334,(R (R (R Z5023 u15 15) u79 79) u107 107),Z334,Z334⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z6878 u46 46),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,Z2491,Z3738⟩,⟨⟨Z595,(R (R Z5189 u86 86) u127 127),Z595,Z595⟩,⟨(R u68 Z1862 68),(R (R Z7171 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2753,(R (R Z4057 u15 15) u79 79)⟩,⟨⟨(R u68 Z999 68),(R Z5571 u127 127),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2028,(R Z7483 u46 46),Z2028,Z2028⟩,(R u57 Z2954 57),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4948 u15 15) u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u123 (R u91 Z1377 91) 123),Z6736,(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩,⟨Z2323,(R Z7827 u46 46),Z2323,Z2323⟩,Z3581⟩,⟨⟨(R u68 Z372 68),(R (R Z5040 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R u96 Z1655 96) u128 128),Z6977,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,Z2602,Z3783⟩,⟨⟨(R u14 Z658 14),Z5332,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u117 Z1914 117),(R (R Z7291 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2787 117),(R (R (R Z4085 u15 15) u79 79) u107 107)⟩,⟨⟨(R u117 Z1069 117),(R Z5693 u115 115),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2056,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2056,Z2056⟩,(R (R Z3182 u46 46) u64 64),Z4407⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4991 u15 15) u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1458,(R (R Z6778 u64 64) u128 128),Z1458,Z1458⟩,(R (R Z2399 u78 78) u106 106),Z3633⟩,⟨⟨Z469,(R (R (R Z5056 u15 15) u79 79) u127 127),Z469,Z469⟩,⟨(R Z1762 u106 106),Z7057,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2674,Z3830⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z5390,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1962,(R (R Z7361 u64 64) u128 128),Z1962,Z1962⟩,Z2869,(R (R Z4108 u15 15) u79 79)⟩,⟨⟨Z1156,(R (R Z5773 u106 106) u127 127),Z1156,Z1156⟩,⟨Z2078,Z7650,Z2078,Z2078⟩,Z3327,(R Z4593 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4914 u15 15) u79 79) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 Z1217 96),Z5833,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2198,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2198,Z2198⟩,Z3422⟩,⟨⟨(R Z277 u86 86),(R (R (R Z5011 u15 15) u79 79) u127 127),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u14 Z1510 14),(R (R Z6838 u64 64) u128 128),(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2461,Z3712⟩,⟨⟨(R u4 Z564 4),(R (R Z5157 u86 86) u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u4 Z1833 4),(R (R Z7127 u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2729 53),Z3879⟩,⟨⟨(R Z966 u115 115),(R (R Z5548 u106 106) u124 124),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z2008,(R (R Z7443 u64 64) u128 128),Z2008,Z2008⟩,(R u57 Z2918 57),(R (R Z4178 u86 86) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4934 u15 15) u79 79) u124 124),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1310,Z6149,Z1310,Z1310⟩,⟨Z2267,Z7797,Z2267,Z2267⟩,Z3505⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5027 u15 15) u79 79) u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u91 Z1590 91),(R (R Z6900 u64 64) u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2501 u128 128),Z3756⟩,⟨⟨(R u14 Z609 14),Z5194,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u53 Z1874 53),Z7191,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2757 53),(R (R Z4065 u15 15) u79 79)⟩,⟨⟨(R u68 Z1010 68),(R Z5583 u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2033,Z7502,Z2033,Z2033⟩,(R (R Z3073 u59 59) u64 64),(R Z4294 u115 115)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4967 u15 15) u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z6744 u46 46),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R (R Z2342 u105 105) u125 125),(R (R Z7836 u64 64) u128 128),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3586⟩,⟨⟨(R u68 Z379 68),(R (R (R Z5044 u15 15) u79 79) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u1 Z1663 1),(R Z7005 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2610 u113 113) u122 122),Z3789⟩,⟨⟨(R u14 Z666 14),Z5355,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1937,Z7304,Z1937,Z1937⟩,(R u53 Z2809 53),(R (R Z4090 u15 15) u79 79)⟩,⟨⟨Z1090,(R (R Z5716 u106 106) u127 127),Z1090,Z1090⟩,⟨Z2061,(R (R Z7577 u64 64) u128 128),Z2061,Z2061⟩,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4490⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4995 u15 15) u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1472,Z6788,Z1472,Z1472⟩,Z2403,Z3642⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5080 u86 86),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1771,Z7065,Z1771,Z1771⟩,Z2683,Z3841⟩,⟨⟨(R u65 Z843 65),Z5399,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1967,Z7389,Z1967,Z1967⟩,(R Z2883 u64 64),(R (R (R Z4112 u15 15) u79 79) u124 124)⟩,⟨⟨Z1165,(R (R Z5783 u106 106) u124 124),Z1165,Z1165⟩,⟨Z2082,(R (R Z7672 u64 64) u128 128),Z2082,Z2082⟩,Z3341,Z4634⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4918 u15 15) u79 79) u86 86) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1242 57),Z5839,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2213 u59 59),Z7743,(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3428⟩,⟨⟨(R Z303 u15 15),(R (R (R Z5015 u15 15) u79 79) u106 106),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u14 Z1520 14),(R (R Z6855 u64 64) u128 128),(R u14 Z1520 14),(R u14 Z1520 14)⟩,(R (R Z2477 u46 46) u64 64),Z3721⟩,⟨⟨(R u68 Z580 68),(R Z5168 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1838 4),(R (R Z7144 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2736 53),Z3883⟩,⟨⟨(R u4 Z978 4),(R (R Z5558 u107 107) u127 127),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2013,(R (R Z7460 u64 64) u128 128),Z2013,Z2013⟩,(R (R u57 Z2929 57) u59 59),Z4210⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4940 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1328,Z6713,Z1328,Z1328⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z7803,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,Z3531⟩,⟨⟨(R u4 Z351 4),(R (R (R Z5031 u15 15) u79 79) u115 115),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1638 96),(R (R Z6931 u64 64) u128 128),(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R Z2505 u128 128),Z3760⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5273 u106 106),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u53 Z1888 53),Z7220,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2761 53),(R (R Z4074 u15 15) u79 79)⟩,⟨⟨(R u68 Z1016 68),(R (R Z5663 u106 106) u107 107),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2042,(R Z7518 u46 46),Z2042,Z2042⟩,(R u57 (R u53 Z3110 53) 57),(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4971 u15 15) u79 79),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R Z6763 u64 64) u128 128),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2376,(R Z7843 u46 46),Z2376,Z2376⟩,Z3594⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5048 u15 15) u79 79) u115 115) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,(R Z7031 u46 46),Z1712,Z1712⟩,(R Z2635 u59 59),Z3806⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z5371,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R Z1948 u46 46),(R (R Z7319 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u53 Z2819 53),(R (R Z4097 u15 15) u79 79)⟩,⟨⟨Z1100,(R (R (R Z5756 u106 106) u107 107) u115 115),Z1100,Z1100⟩,⟨Z2067,(R Z7601 u46 46),Z2067,Z2067⟩,(R (R Z3209 u122 122) u125 125),(R Z4552 u127 127)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1487,Z6796,Z1487,Z1487⟩,Z2412,Z3671⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z5107 u86 86),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨Z1789,Z7072,Z1789,Z1789⟩,Z2705,Z3860⟩,⟨⟨Z875,(R Z5407 u127 127),Z875,Z875⟩,⟨Z1972,(R (R Z7396 u64 64) u128 128),Z1972,Z1972⟩,Z2895,(R (R (R Z4117 u15 15) u79 79) u127 127)⟩,⟨⟨Z1178,(R Z5790 u107 107),Z1178,Z1178⟩,⟨(R u57 Z2093 57),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3355,(R Z4682 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22962 ok22962)
