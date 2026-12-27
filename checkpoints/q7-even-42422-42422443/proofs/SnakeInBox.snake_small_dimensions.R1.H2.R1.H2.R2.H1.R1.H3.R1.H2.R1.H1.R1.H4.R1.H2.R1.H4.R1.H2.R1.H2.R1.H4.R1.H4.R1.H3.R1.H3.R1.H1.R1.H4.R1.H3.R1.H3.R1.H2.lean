import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s27374 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 810742494416699399) (lf 90119) (lf 90119)) (node (lf 130303739076749) (lf 1080976068271767582) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804653068487) (lf 1135032458879664228) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130777) (lf 675621311724306452) (lf 16712130777) (lf 16712130777))) (node (node (lf 1812045835) (lf 1117010364392734806) (lf 1812045835) (lf 1812045835)) (node (lf 68723570810909) (lf 963864886713696300) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892579) (lf 124804636540950) (lf 1892579) (lf 1892579)) (node (lf 3490077) (lf 990910675344359446) (lf 3490077) (lf 3490077))) (node (node (lf 1220629) (lf 1080958476085461020) (lf 1220629) (lf 1220629)) (node (lf 6107521091) (lf 8855464075059188760628) (lf 6107521091) (lf 6107521091)) (node (lf 1958125) (lf 15234203696) (lf 1958125) (lf 1958125)) (node (lf 3342681) (lf 936838887815741476) (lf 3342681) (lf 3342681))) (node (node (lf 53328528777241) (lf 131948912263196) (lf 53328528777241) (lf 53328528777241)) (node (lf 62128917192777) (lf 112158642487372) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175145169) (lf 666609714691473420) (lf 16175145169) (lf 16175145169)) (lf 126452897726469))) (node (node (node (lf 1335435) (lf 8926216238) (lf 1335435) (lf 1335435)) (node (lf 91882494582086001678942224) (lf 117656200593438) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691900407449987383320) (lf 124803965386764) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 16980549853) (lf 120956211429396) (lf 16980549853) (lf 16980549853))) (node (node (lf 81000834017446539126980612) (lf 1135032459349426276) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 13758931139) (lf 98959939239982) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 124804905009178) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 972862187813339162) (lf 3211569) (lf 3211569))) (node (node (lf 14429659287) (lf 927840484519739420) (lf 14429659287) (lf 14429659287)) (node (lf 121510062301387) (lf 1035940071326974010) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584194661) (lf 16846143544) (lf 7584194661) (lf 7584194661)) (node (lf 3457381) (lf 122060286918712) (lf 3457381) (lf 3457381))) (node (node (lf 55528894341157) (lf 1117019159478976540) (lf 55528894341157) (lf 55528894341157)) (node (lf 132505178579089) (lf 1117004866230616140) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007219) (lf 76969572302860) (lf 2007219) (lf 2007219)) (lf 8926216220))) (node (node (node (lf 122887) (lf 1135006071204577332) (lf 122887) (lf 122887)) (node (lf 93091568025198314593337380) (lf 1117019159478976542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12765696388194831515674) (lf 137998239006734) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 138555110064352) (lf 990900779605344276) (lf 138555110064352) (lf 138555110064352))) (node (node (lf 927820697673220230) (lf 136347898544133) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 127008023044291) (lf 1080990361923141678) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 15234203680) (lf 66527500754985) (lf 66527500754985)) (node (lf 3195197) (lf 122060555894810) (lf 3195197) (lf 3195197))) (node (node (lf 14563877013) (lf 126450682773532) (lf 14563877013) (lf 14563877013)) (node (lf 1695823) (lf 136347495645242) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 1022435875822960708) (lf 15906676909) (lf 15906676909)) (node (lf 3457393) (lf 990910679236673616) (lf 3457393) (lf 3457393))) (node (node (lf 1035920284480454790) (lf 94566456066078) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564352149) (lf 1135024762298269782) (lf 14564352149) (lf 14564352149)) (node (lf 8389566565) (lf 990906276626694156) (lf 8389566565) (lf 8389566565)) (lf 138546786828293))) (node (node (node (lf 1253511) (lf 1026932874152804428) (lf 1253511) (lf 1253511)) (node (lf 11511308765289616048152) (lf 9150395803058917769260) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 193520556703776) (lf 1022407285298987028) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162383) (lf 120956345647126) (lf 3162383) (lf 3162383))) (node (node (lf 14026940557) (lf 125351036698652) (lf 14026940557) (lf 14026940557)) (node (lf 7047094345) (lf 8265060178308352278580) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 1022425978070679588) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359055) (lf 14764441632) (lf 3359055) (lf 3359055))) (node (node (lf 33537051025429) (lf 1026933971449659420) (lf 33537051025429) (lf 33537051025429)) (node (lf 131406606491847) (lf 1117024657037197370) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175194319) (lf 124809335472216) (lf 16175194319) (lf 16175194319)) (lf 3416479)) (node (node (lf 1400875) (lf 1135006070465789982) (lf 1400875) (lf 1400875)) (node (lf 1098999269451923604) (lf 138546921832538) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8523800679) (lf 8559982882616152113166) (lf 8523800679) (lf 8523800679)) (lf 117656804573214)))) (node (node (node (node (lf 155659) (lf 1026915281966759980) (lf 155659) (lf 155659)) (node (lf 129753983303820) (lf 963883575726948382) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798002144061571222) (lf 1117019159881777254) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521933528) (lf 693635710502256660) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11476770955) (lf 136348368306266) (lf 11476770955) (lf 11476770955)) (node (lf 5033746499) (lf 8855446056262632734764) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 1022425977131155478) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277089) (lf 84665616826394) (lf 3277089) (lf 3277089))) (node (node (lf 10182836929063844724740) (lf 98959536537628) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13758980235) (lf 9150620987438333214772) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 124809065988144) (lf 1941675) (lf 1941675)) (node (lf 3473755) (lf 1044926379994841126) (lf 3473755) (lf 3473755))) (node (node (lf 10625756950164884619280) (lf 1026943867054456860) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 101553901283135817486237712) (lf 8486529206778466173004) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 958547) (lf 999881590043754508) (lf 958547) (lf 958547)) (lf 94560953008135))) (node (node (node (lf 1597603) (lf 138547391594542) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 131948912263198) (lf 3959857203) (lf 3959857203)) (node (lf 14564384921) (lf 1022424876948422668) (lf 14564384921) (lf 14564384921)) (node (lf 1720444884832141422) (lf 738671706776043540) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 112711552835723) (lf 125352782102535) (lf 112711552835723) (lf 112711552835723)) (node (lf 125907840344261) (lf 112155286781998) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608413863) (lf 1022431474957811738) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424565) (lf 882790193923850266) (lf 3424565) (lf 3424565))) (node (node (lf 1677910037) (lf 1026919677798285340) (lf 1677910037) (lf 1677910037)) (node (lf 114912724033677) (lf 112158642372666) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 124807857881148) (lf 8389501029) (lf 8389501029)) (node (lf 3424615) (lf 122059749982268) (lf 3424615) (lf 3424615))) (node (node (lf 125905692565667) (lf 1135039055815114780) (lf 125905692565667) (lf 125905692565667)) (node (lf 8855446076609906966672) (lf 1080977168723214414) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2023603) (lf 120955674558476) (lf 2023603) (lf 2023603)) (lf 123151744991239))) (node (node (node (lf 1171591) (lf 117656670355514) (lf 1171591) (lf 1171591)) (node (lf 134152566751396) (lf 131949851967518) (lf 134152566751396) (lf 134152566751396)) (node (lf 138553499295948) (lf 124804099702798) (lf 138553499295948) (lf 138553499295948)) (node (lf 3383707) (lf 1044956069761974292) (lf 3383707) (lf 3383707))) (node (node (lf 1140973581) (lf 138547391611004) (lf 1140973581) (lf 1140973581)) (node (lf 8486466154191170060422) (lf 131949851967534) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 124808529051680) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195205) (lf 90163980304416) (lf 3195205) (lf 3195205))) (node (node (lf 50031738724379) (lf 8456192028) (lf 50031738724379) (lf 50031738724379)) (node (lf 12322785372643846045710) (lf 1035951066443415610) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 1957999) (lf 1044959921273897028) (lf 1957999) (lf 1957999)) (node (lf 3195253) (lf 122060556402776) (lf 3195253) (lf 3195253))) (node (node (lf 3825541159) (lf 131948911902750) (lf 3825541159) (lf 3825541159)) (node (lf 14832836805) (lf 1117015860944044122) (lf 14832836805) (lf 14832836805)) (node (lf 16712114405) (lf 6124994650483552600078) (lf 16712114405) (lf 16712114405)) (lf 8455946245))) (node (node (node (lf 1253509) (lf 1135019264605519879) (lf 1253509) (lf 1253509)) (node (lf 11585104750433446281242) (lf 1008900880973905964) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 15101321437) (lf 1022425976996937748) (lf 15101321437) (lf 15101321437)) (node (lf 3326223) (lf 738672806287671318) (lf 3326223) (lf 3326223))) (node (node (lf 1812111379) (lf 138546786844700) (lf 1812111379) (lf 1812111379)) (node (lf 14564270279) (lf 8855401024664405458996) (lf 14564270279) (lf 14564270279)) (node (lf 9150634525732254580904) (lf 124809469263908) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178833) (lf 1044942872669356064) (lf 3178833) (lf 3178833))) (node (node (lf 33537319477261) (lf 1135020364117164060) (lf 33537319477261) (lf 33537319477261)) (node (lf 8191291231262545068174) (lf 136347898544186) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913457) (lf 15235530972) (lf 62129856913457) (lf 62129856913457)) (lf 3539325)) (node (node (lf 11611234467) (lf 117653516009502) (lf 11611234467) (lf 11611234467)) (node (lf 48934106488855) (lf 1026943868799320160) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 936826793187606542) (lf 16712130775) (lf 16712130775)) (lf 126452897726494)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135001673158066220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 1135020364117164062) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777753) (lf 1135039055949430896) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 8559982885914686996500) (lf 1007675) (lf 1007675))) (node (node (lf 13624270987) (lf 8926511194) (lf 13624270987) (lf 13624270987)) (node (lf 13624729795) (lf 1026915281496997932) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 124809469149206) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 936833390257373210) (lf 3227943) (lf 3227943))) (node (node (lf 12147925139) (lf 125351036829724) (lf 12147925139) (lf 12147925139)) (node (lf 42336231399437) (lf 9298239976024551850036) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958059) (lf 16844816440) (lf 1958059) (lf 1958059)) (node (lf 3375457) (lf 999917875672842278) (lf 3375457) (lf 3375457))) (node (node (lf 3422871587) (lf 1135030259721961500) (lf 3422871587) (lf 3422871587)) (node (lf 123709085573325) (lf 8855473095452583051340) (lf 123709085573325) (lf 123709085573325)) (node (lf 974899) (lf 693631312187310092) (lf 974899) (lf 974899)) (lf 98959536390151))) (node (node (node (lf 172037) (lf 918833288956182580) (lf 172037) (lf 172037)) (node (lf 12148170899) (lf 1080987063388209182) (lf 12148170899) (lf 12148170899)) (node (lf 15101272217) (lf 124809334849548) (lf 15101272217) (lf 15101272217)) (node (lf 16980582641) (lf 882786895388868628) (lf 16980582641) (lf 16980582641))) (node (node (lf 918828891447050372) (lf 1135033558995271782) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1630279) (lf 8456192046) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 122056126259226) (lf 1908841) (lf 1908841)) (node (lf 3227961) (lf 120956614311962) (lf 3227961) (lf 3227961))) (node (node (lf 2214797333) (lf 1135006070465789980) (lf 2214797333) (lf 2214797333)) (node (lf 121509793800333) (lf 117653784674362) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 138003205521468) (lf 8389500973) (lf 8389500973)) (node (lf 3359083) (lf 14899970108) (lf 3359083) (lf 3359083))) (node (node (lf 125906229502117) (lf 138546921832476) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107619411) (lf 1080981565830021206) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7674584201973245181964) (lf 1859795) (lf 1859795)) (lf 125353386082332))) (node (node (node (lf 57349) (lf 136348368306234) (lf 57349) (lf 57349)) (node (lf 134152566636692) (lf 94561892679724) (lf 134152566636692) (lf 134152566636692)) (node (lf 15034212566) (lf 1022435872199081998) (lf 15034212566) (lf 15034212566)) (node (lf 3260681) (lf 7231817313704694988822) (lf 3260681) (lf 3260681))) (node (node (lf 2214731789) (lf 3087253532) (lf 2214731789) (lf 2214731789)) (node (lf 4899528773) (lf 927840484519788596) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404901) (lf 15235530784) (lf 132506789404901) (lf 132506789404901)) (node (lf 3162439) (lf 4026925088) (lf 3162439) (lf 3162439))) (node (node (lf 1269906) (lf 1008918473160097820) (lf 1269906) (lf 1269906)) (node (lf 122609573945543) (lf 123153758814266) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584210991) (lf 124809469542470) (lf 7584210991) (lf 7584210991)) (lf 3408249)) (node (node (lf 7046766629) (lf 98959939239966) (lf 7046766629) (lf 7046766629)) (node (lf 16443482309) (lf 125352782102618) (lf 16443482309) (lf 16443482309)) (node (lf 2072821) (lf 7305586271203111387150) (lf 2072821) (lf 2072821)) (lf 94567060045854))) (node (node (node (lf 1384593) (lf 1135020364855738446) (lf 1384593) (lf 1384593)) (node (lf 33539064504365) (lf 94566456180780) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305049) (lf 138003608666132) (lf 15101305049) (lf 15101305049)) (node (lf 3277077) (lf 122055857471510) (lf 3277077) (lf 3277077))) (node (node (lf 12013707411) (lf 94561892663324) (lf 12013707411) (lf 12013707411)) (node (lf 15638012101) (lf 1116991671688183860) (lf 15638012101) (lf 15638012101)) (node (lf 893003) (lf 137999849848870) (lf 893003) (lf 893003)) (node (lf 3342673) (lf 120960775290912) (lf 3342673) (lf 3342673))) (node (node (lf 10478020867438799912972) (lf 1026938369496236060) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8781650092016033906830) (lf 8855401037858544992332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510795824) (lf 138004280361064) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3441023)) (node (node (lf 33538393350181) (lf 126450682773534) (lf 33538393350181) (lf 33538393350181)) (node (lf 122610110882003) (lf 9150666047623862812768) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023639) (lf 936826793187737614) (lf 2023639) (lf 2023639)) (lf 138546786844679)))) (node (node (node (node (lf 1138823) (lf 9060171822) (lf 1138823) (lf 1138823)) (node (lf 62125695688749) (lf 1026938369496236062) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769417) (lf 1022399588180606988) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020088513050675347516) (lf 81367887249428) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1155085) (lf 1080989263820882020) (lf 1155085) (lf 1155085)) (node (lf 1613893) (lf 9298239971626505338924) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 137999044313114) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3440941) (lf 1044919782924877850) (lf 3440941) (lf 3440941))) (node (node (lf 10256524826167014998022) (lf 138546786975772) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 100344827885064449117683724) (lf 1135006070600597556) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 2056363) (lf 124809065988152) (lf 2056363) (lf 2056363)) (node (lf 3514795) (lf 122059749982256) (lf 3514795) (lf 3514795))) (node (node (lf 12013887651) (lf 1117018059967332380) (lf 12013887651) (lf 12013887651)) (node (lf 132505178595473) (lf 9150666036628746534988) (lf 132505178595473) (lf 132505178595473)) (node (lf 111830139851395718072385586) (lf 990876589812301836) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 117656670355484))) (node (node (node (lf 1220741) (lf 1026919680013271092) (lf 1220741) (lf 1220741)) (node (lf 33538930286629) (lf 1080989262411497502) (lf 33538930286629) (lf 33538930286629)) (node (lf 1558312547387064394) (lf 1130485979371716622) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 16712081633) (lf 972858889278554132) (lf 16712081633) (lf 16712081633))) (node (node (lf 81604190059559036492267526) (lf 131950321844336) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 98530627489893313900199942) (lf 117656200593454) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 124805710135328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3391803) (lf 990906277566218266) (lf 3391803) (lf 3391803))) (node (node (lf 5972959257) (lf 117653516009500) (lf 5972959257) (lf 5972959257)) (node (lf 8707800064226900869260) (lf 117656200593466) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177933) (lf 16846143548) (lf 16175177933) (lf 16175177933)) (node (lf 3285391) (lf 8560262135479863541828) (lf 3285391) (lf 3285391))) (node (node (lf 8412526040113556504708) (lf 94564040146974) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1728707) (lf 1026938371241181270) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 972854491232043020) (lf 2007157) (lf 2007157)) (lf 131948911755271))) (node (node (node (lf 598041) (lf 8926511162) (lf 598041) (lf 598041)) (node (lf 2023575) (lf 7896017206044386557996) (lf 2023575) (lf 2023575)) (node (lf 1843297) (lf 1044959917650018318) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 82466593570838) (lf 3195149) (lf 3195149))) (node (node (lf 5436088337) (lf 113254932398108) (lf 5436088337) (lf 5436088337)) (node (lf 5436416069) (lf 1116991671687921716) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404873) (lf 124805575999524) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375437) (lf 118753161838624) (lf 3375437) (lf 3375437))) (node (node (lf 18143888236565) (lf 112158642372636) (lf 18143888236565) (lf 18143888236565)) (node (lf 122609573945487) (lf 1080990361923141690) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735119) (lf 124809335406672) (lf 8523735119) (lf 8523735119)) (lf 3187075)) (node (node (lf 11342766245) (lf 1008905279020367902) (lf 11342766245) (lf 11342766245)) (node (lf 1098999269854691524) (lf 1135039055815114842) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2007221) (lf 693632411967373326) (lf 2007221) (lf 2007221)) (lf 8925954078))) (node (node (node (lf 1646761) (lf 1026938371845161046) (lf 1646761) (lf 1646761)) (node (lf 68723570860077) (lf 8855364991469339918380) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859683) (lf 124804636344342) (lf 1859683) (lf 1859683)) (node (lf 3211543) (lf 1044917583901851670) (lf 3211543) (lf 3211543))) (node (node (lf 14161207443) (lf 94564040146972) (lf 14161207443) (lf 14161207443)) (node (lf 8560262142083443769540) (lf 9150593965840568942644) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811083) (lf 1022435873809694758) (lf 811083) (lf 811083)) (node (lf 3178841) (lf 90163980402724) (lf 3178841) (lf 3178841))) (node (node (lf 17044242358287) (lf 117656200593436) (lf 17044242358287) (lf 17044242358287)) (node (lf 62128917192783) (lf 1008918473160212556) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194321) (lf 7674485122781442850828) (lf 16175194321) (lf 16175194321)) (lf 9059942405)) (node (node (lf 90673421238059478307651620) (lf 8456192030) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122610110881943) (lf 1135030259856408672) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543863466164312) (lf 999913476015652878) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 8455962631))))) (node (node (node (node (node (lf 155655) (lf 94566925942828) (lf 155655) (lf 155655)) (node (lf 95119165653132) (lf 1117004865827602462) (lf 95119165653132) (lf 95119165653132)) (node (lf 122609976533143) (lf 9150666050922397696102) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775456473) (lf 693635708623208468) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1812062219) (lf 1135024762768031830) (lf 1812062219) (lf 1812062219)) (node (lf 68723570745373) (lf 1026915279752085548) (lf 68723570745373) (lf 68723570745373)) (node (lf 1859779) (lf 124804636573718) (lf 1859779) (lf 1859779)) (node (lf 3178785) (lf 999917874599100438) (lf 3178785) (lf 3178785))) (node (node (lf 29139004497941) (lf 1116987273641295900) (lf 29139004497941) (lf 29139004497941)) (node (lf 6107521035) (lf 9150611980239078457396) (lf 6107521035) (lf 6107521035)) (node (lf 1941731) (lf 124807723647024) (lf 1941731) (lf 1941731)) (node (lf 3359067) (lf 990906278237306916) (lf 3359067) (lf 3359067))) (node (node (lf 53328528777233) (lf 136347495645212) (lf 53328528777233) (lf 53328528777233)) (node (lf 62128917192721) (lf 8855446073854818779212) (lf 62128917192721) (lf 62128917192721)) (node (lf 1085498367919587536) (lf 999880490532110348) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 131950455947269))) (node (node (node (lf 1597579) (lf 125353251864622) (lf 1597579) (lf 1597579)) (node (lf 11216124826914795094032) (lf 123151745499166) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 15101272279) (lf 124803965452300) (lf 15101272279) (lf 15101272279)) (node (lf 16980484317) (lf 122055723057172) (lf 16980484317) (lf 16980484317))) (node (node (lf 81000834017453136398098436) (lf 1135032459483644004) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 125907840311491) (lf 1008905279020367918) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 137999044542490) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244337) (lf 122056125841434) (lf 3244337) (lf 3244337))) (node (node (lf 14429642899) (lf 963869282075574300) (lf 14429642899) (lf 14429642899)) (node (lf 114912724082829) (lf 1080976068271767610) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389533805) (lf 127558583386168) (lf 8389533805) (lf 8389533805)) (node (lf 3506533) (lf 14899970104) (lf 3506533) (lf 3506533))) (node (node (lf 88253503491431971867082756) (lf 1135033558256893980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 132506252353737) (lf 1135019264740130892) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056439) (lf 76969840738316) (lf 2056439) (lf 2056439)) (lf 6040027143))) (node (node (node (lf 188423) (lf 98964973010996) (lf 188423) (lf 188423)) (node (lf 93091568025196665124454420) (lf 1135033558256893982) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101305037) (lf 1022407284896333838) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 990906277163565076) (lf 3227907) (lf 3227907))) (node (node (lf 113259362508934) (lf 136348368355448) (lf 113259362508934) (lf 113259362508934)) (node (lf 127008023109831) (lf 1135033558256893998) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642341) (lf 16844816416) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244349) (lf 1044957169676255258) (lf 3244349) (lf 3244349))) (node (node (lf 1269787) (lf 131948912001052) (lf 1269787) (lf 1269787)) (node (lf 44535523139655) (lf 138546787336250) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484301) (lf 124809335308356) (lf 16980484301) (lf 16980484301)) (node (lf 3482023) (lf 999917878491414608) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 112155286683678) (lf 1384489) (lf 1384489)) (node (lf 14832787653) (lf 1026943867054456922) (lf 14832787653) (lf 14832787653)) (node (lf 8389566517) (lf 122060555780108) (lf 8389566517) (lf 8389566517)) (lf 138547391594524))) (node (node (node (lf 1384583) (lf 1080976069681348684) (lf 1384583) (lf 1384583)) (node (lf 1405189058262794264) (lf 9297969755648862617644) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1585320401054597152) (lf 124804502323220) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211535) (lf 122055857274902) (lf 3211535) (lf 3211535))) (node (node (lf 114358941237388) (lf 126450682544156) (lf 114358941237388) (lf 114358941237388)) (node (lf 7047159881) (lf 9150503893848021368884) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052579048063176) (lf 1022431475628900388) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408207) (lf 14898659360) (lf 3408207) (lf 3408207))) (node (node (lf 33537051025421) (lf 1035941170838618140) (lf 33537051025421) (lf 33537051025421)) (node (lf 122609439662223) (lf 1135039055815114810) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040911055) (lf 124809469689944) (lf 16040911055) (lf 16040911055)) (lf 3441021)) (node (node (lf 3154485291) (lf 98964502642718) (lf 3154485291) (lf 3154485291)) (node (lf 1098999269854576788) (lf 8486529217773582450784) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 8523800663) (lf 78068547059726) (lf 8523800663) (lf 8523800663)) (lf 9060433950)))) (node (node (node (node (lf 286731) (lf 1116987274514333740) (lf 286731) (lf 286731)) (node (lf 1062944631225090188) (lf 113255738097694) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076770979996205891734) (lf 1135033558391292006) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 7674539170375017906196) (lf 1024123) (lf 1024123))) (node (node (lf 13624254603) (lf 138547391594586) (lf 13624254603) (lf 13624254603)) (node (lf 5570617411) (lf 9150593961442522431532) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076773038304280644) (lf 1022431474689376278) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195173) (lf 84666153697306) (lf 3195173) (lf 3195173))) (node (node (lf 10182836931263069331460) (lf 3892690972) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 13893198019) (lf 9298194940028278063156) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 15235514416) (lf 1958115) (lf 1958115)) (node (lf 3490139) (lf 120957419618342) (lf 3490139) (lf 3490139))) (node (node (lf 10625756950164750401552) (lf 1035951066443415580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 101553901350691461298487312) (lf 8855464088253328293964) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 958515) (lf 693631310576697356) (lf 958515) (lf 958515)) (lf 8925855772))) (node (node (node (lf 7158066364012550996100) (lf 138547525812270) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959840787) (lf 136347495645214) (lf 3959840787) (lf 3959840787)) (node (lf 136903762043081) (lf 1022425976460066828) (lf 136903762043081) (lf 136903762043081)) (node (lf 210015244730486) (lf 7231862348601457147924) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 112711552868493) (lf 125353386295396) (lf 112711552868493) (lf 112711552868493)) (node (lf 15369576645) (lf 6040272942) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394310) (lf 1022435873004388378) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473717) (lf 891797393312808986) (lf 3473717) (lf 3473717))) (node (node (lf 2214797335) (lf 1035926877187244060) (lf 2214797335) (lf 2214797335)) (node (lf 130306960662733) (lf 113255738097722) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315693645) (lf 124808529051708) (lf 7315693645) (lf 7315693645)) (node (lf 3457383) (lf 1044949469739221052) (lf 3457383) (lf 3457383))) (node (node (lf 125906229436579) (lf 131949851967516) (lf 125906229436579) (lf 125906229436579)) (node (lf 8855446076609906933904) (lf 1117005965742243918) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056419) (lf 122055186186252) (lf 2056419) (lf 2056419)) (lf 125351036682245))) (node (node (node (lf 1237127) (lf 8926216250) (lf 1237127) (lf 1237127)) (node (lf 134152566751380) (lf 1135043453861691422) (lf 134152566751380) (lf 134152566751380)) (node (lf 123710025162959) (lf 1022424877082640398) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178761) (lf 693636808134836246) (lf 3178761) (lf 3178761))) (node (node (lf 2214731791) (lf 138546921832455) (lf 2214731791) (lf 2214731791)) (node (lf 8486466157489772093574) (lf 1135043453861691438) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642281) (lf 124809065988128) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227973) (lf 91263223513120) (lf 3227973) (lf 3227973))) (node (node (lf 50031738740763) (lf 927853678659469340) (lf 50031738740763) (lf 50031738740763)) (node (lf 12322920481182758551566) (lf 1080987063388209210) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211047) (lf 1022431477910601798) (lf 7584211047) (lf 7584211047)) (node (lf 3277173) (lf 1044957173837004888) (lf 3277173) (lf 3277173))) (node (node (lf 7046766631) (lf 136347495284766) (lf 7046766631) (lf 7046766631)) (node (lf 14832836757) (lf 1135030259721961562) (lf 14832836757) (lf 14832836757)) (node (lf 2040053) (lf 675618012652552206) (lf 2040053) (lf 2040053)) (lf 8926511132))) (node (node (node (lf 1384581) (lf 1135019265344110668) (lf 1384581) (lf 1384581)) (node (lf 11585104750433446215706) (lf 1026915279751823404) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101321433) (lf 1022431474555158548) (lf 15101321433) (lf 15101321433)) (node (lf 3178773) (lf 122055857405974) (lf 3178773) (lf 3178773))) (node (node (lf 1812127763) (lf 8455962652) (lf 1812127763) (lf 1812127763)) (node (lf 15638012103) (lf 9298122882434240004148) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579047833768) (lf 1044959919126413348) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244369) (lf 120959567183904) (lf 3244369) (lf 3244369))) (node (node (lf 33537050976269) (lf 113258154016796) (lf 33537050976269) (lf 33537050976269)) (node (lf 8781587041621250719886) (lf 138546921832506) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129454063665) (lf 16846143708) (lf 62129454063665) (lf 62129454063665)) (lf 3359103)) (node (node (lf 11611234443) (lf 6040272926) (lf 11611234443) (lf 11611234443)) (node (lf 12618104419557713788998) (lf 8855473106447699329120) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2040055) (lf 120955808776206) (lf 2040055) (lf 2040055)) (lf 131950455947294)))) (node (node (node (node (lf 1138821) (lf 94566926499884) (lf 1138821) (lf 1138821)) (node (lf 11142328842871013457958) (lf 113258154016798) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 53332287348809) (lf 1135043453995942008) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072827) (lf 738671705165398036) (lf 2072827) (lf 2072827))) (node (node (lf 11476885643) (lf 8456454151) (lf 11476885643) (lf 11476885643)) (node (lf 14161600707) (lf 8855473077860397006892) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 138003608682518) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260711) (lf 972862187813208090) (lf 3260711) (lf 3260711))) (node (node (lf 12147957909) (lf 126450682675228) (lf 12147957909) (lf 12147957909)) (node (lf 44535388872717) (lf 1080962875072053300) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 124807723647032) (lf 1859787) (lf 1859787)) (node (lf 3408225) (lf 127550328602672) (lf 3408225) (lf 3408225))) (node (node (lf 11208532131) (lf 123153758814236) (lf 11208532131) (lf 11208532131)) (node (lf 132505178595533) (lf 9150621000632472748108) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 693631312455745548) (lf 811091) (lf 811091)) (lf 9060171804))) (node (node (node (lf 303109) (lf 927840488210939956) (lf 303109) (lf 303109)) (node (lf 1466531) (lf 1135030259721961502) (lf 1466531) (lf 1466531)) (node (lf 16711885001) (lf 124809469067276) (lf 16711885001) (lf 16711885001)) (node (lf 2072825) (lf 81367887446036) (lf 2072825) (lf 2072825))) (node (node (lf 918828891648401540) (lf 126452293746693) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 47834058006599) (lf 963882476215304238) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 138003608715290) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277113) (lf 122056125939738) (lf 3277113) (lf 3277113))) (node (node (lf 3825410069) (lf 98964502642716) (lf 3825410069) (lf 3825410069)) (node (lf 130306960629901) (lf 1008923970718318650) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 15235514428) (lf 7315497005) (lf 7315497005)) (node (lf 3391851) (lf 8560181070686570725444) (lf 3391851) (lf 3391851))) (node (node (lf 6641602578041397330052) (lf 810742494416699422) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107586627) (lf 1117010363385856086) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 76969840869388) (lf 1859763) (lf 1859763)) (lf 126450682527751))) (node (node (node (lf 139271) (lf 138547391594554) (lf 139271) (lf 139271)) (node (lf 1466535) (lf 1026915279751725100) (lf 1466535) (lf 1466535)) (node (lf 15034212558) (lf 124809334865934) (lf 15034212558) (lf 15034212558)) (node (lf 3293449) (lf 990876590483390486) (lf 3293449) (lf 3293449))) (node (node (lf 3288473613) (lf 98959536406556) (lf 3288473613) (lf 3288473613)) (node (lf 5436416071) (lf 98962086772788) (lf 5436416071) (lf 5436416071)) (node (lf 136904835916005) (lf 16846143520) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211591) (lf 114354578391072) (lf 3211591) (lf 3211591))) (node (node (lf 1269898) (lf 1080976068271767580) (lf 1269898) (lf 1269898)) (node (lf 131405666967751) (lf 1035953265466703930) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735143) (lf 138003609075782) (lf 8523735143) (lf 8523735143)) (lf 3424633)) (node (node (lf 3825606697) (lf 918833285130780702) (lf 3825606697) (lf 3825606697)) (node (lf 14832672917) (lf 1080990361923141722) (lf 14832672917) (lf 14832672917)) (node (lf 16980549813) (lf 990874390923231246) (lf 16980549813) (lf 16980549813)) (lf 8925855774))) (node (node (node (lf 1646737) (lf 117656670388310) (lf 1646737) (lf 1646737)) (node (lf 33539064504349) (lf 8412634126500250615852) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101305041) (lf 1044959918052671508) (lf 15101305041) (lf 15101305041)) (node (lf 3293461) (lf 1044917583901818902) (lf 3293461) (lf 3293461))) (node (node (lf 14161191059) (lf 918828887084204060) (lf 14161191059) (lf 14161191059)) (node (lf 14564335817) (lf 1135006070466101300) (lf 14564335817) (lf 14564335817)) (node (lf 892971) (lf 1022424878693253158) (lf 892971) (lf 892971)) (node (lf 3408215) (lf 14899970080) (lf 3408215) (lf 3408215))) (node (node (lf 18144022454295) (lf 1080981565829988380) (lf 18144022454295) (lf 18144022454295)) (node (lf 1712209) (lf 9150548943038434689100) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 5682236762817187397644) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3473791)) (node (node (lf 26941055082509) (lf 131948912001054) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441748167) (lf 1080987064327864416) (lf 119311441748167) (lf 119311441748167)) (node (lf 2039929) (lf 120955809005582) (lf 2039929) (lf 2039929)) (lf 138547525812254)))) (node (node (node (node (lf 1204359) (lf 112159112134702) (lf 1204359) (lf 1204359)) (node (lf 62125695688745) (lf 1080981565829988382) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526963769369) (lf 1022401787203895308) (lf 66526963769369) (lf 66526963769369)) (node (lf 1711436586065756220) (lf 882786895388737556) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 42334217805837) (lf 1117018059967332357) (lf 42334217805837) (lf 42334217805837)) (node (lf 55530505183301) (lf 1080958477025542188) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074083391570215076) (lf 1022407285701640218) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 738675005310926874) (lf 3457325) (lf 3457325))) (node (node (lf 84023517438318590189256710) (lf 8456093724) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12249124497688531386380) (lf 963882476215304250) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1663147) (lf 15235514424) (lf 1663147) (lf 1663147)) (node (lf 3375461) (lf 122060286918704) (lf 3375461) (lf 3375461))) (node (node (lf 1351717) (lf 1135032458745249820) (lf 1351717) (lf 1351717)) (node (lf 123709085556937) (lf 9298239989218691383372) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023669) (lf 999883789067042828) (lf 2023669) (lf 2023669)) (lf 117653515763719))) (node (node (node (lf 1351813) (lf 1080962875541815348) (lf 1351813) (lf 1351813)) (node (lf 33538930286613) (lf 1117018059967332382) (lf 33538930286613) (lf 33538930286613)) (node (lf 1558312547387064346) (lf 1022401787338113038) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2040049) (lf 120956211658772) (lf 2040049) (lf 2040049))) (node (node (lf 81605370651179753903570950) (lf 131949851967495) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 98531217821732469624815622) (lf 8456454190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 15234105376) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473723) (lf 999913476820959258) (lf 3473723) (lf 3473723))) (node (node (lf 5973155865) (lf 6040272924) (lf 5973155865) (lf 5973155865)) (node (lf 8707854109071898132620) (lf 123151745499194) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177901) (lf 127558583386172) (lf 16175177901) (lf 16175177901)) (node (lf 3375473) (lf 999913479773749318) (lf 3375473) (lf 3375473))) (node (node (lf 1368103) (lf 1026915279751708702) (lf 1368103) (lf 1368103)) (node (lf 1728659) (lf 1080981566769725526) (lf 1728659) (lf 1728659)) (node (lf 8389599349) (lf 120955674787852) (lf 8389599349) (lf 8389599349)) (lf 136348368306204))) (node (node (node (lf 598057) (lf 8456192007) (lf 598057) (lf 598057)) (node (lf 135251876954262) (lf 8264952087519248678956) (lf 135251876954262) (lf 135251876954262)) (node (lf 53332287299617) (lf 1022399588717477908) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 82467130441750) (lf 3244301) (lf 3244301))) (node (node (lf 5436219409) (lf 117653515780124) (lf 5436219409) (lf 5436219409)) (node (lf 5973286981) (lf 1135006070465839156) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803301) (lf 124805576065060) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391821) (lf 14898626592) (lf 3391821) (lf 3391821))) (node (node (lf 18143888236557) (lf 963883575726948380) (lf 18143888236557) (lf 18143888236557)) (node (lf 131405666967695) (lf 1117019159478976570) (lf 131405666967695) (lf 131405666967695)) (node (lf 8523735087) (lf 124809469624400) (lf 8523735087) (lf 8523735087)) (lf 3219847)) (node (node (lf 15637749927) (lf 1026919677798285342) (lf 15637749927) (lf 15637749927)) (node (lf 990910679371776148) (lf 131949851967578) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8523817079) (lf 7231817309306648477710) (lf 8523817079) (lf 8523817079)) (lf 9060171806))) (node (node (node (lf 7379454317793767374980) (lf 1035945570965700694) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 68723570860061) (lf 963864884297777196) (lf 68723570860061) (lf 68723570860061)) (node (lf 827491) (lf 137998775877654) (lf 827491) (lf 827491)) (node (lf 3227927) (lf 999907978994302998) (lf 3227927) (lf 3227927))) (node (node (lf 12013756563) (lf 1008900880973791260) (lf 12013756563) (lf 12013756563)) (node (lf 5302231115) (lf 9298167918430513791028) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 124809335062566) (lf 811051) (lf 811051)) (node (lf 3227993) (lf 936838887815643172) (lf 3227993) (lf 3227993))) (node (node (lf 53328528793629) (lf 123151745499164) (lf 53328528793629) (lf 53328528793629)) (node (lf 62127843434513) (lf 1026932871938129996) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177961) (lf 5682263784414951669772) (lf 16175177961) (lf 16175177961)) (lf 8925855751)) (node (node (lf 90673421238059478307651596) (lf 963882476215304222) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 135804250415303) (lf 1035953267077333092) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872496543863466164280) (lf 999917874062229518) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 9060728862))))) (node (node (node (node (node (lf 286727) (lf 918828890909671468) (lf 286727) (lf 286727)) (node (lf 129753983303844) (lf 1135019264605519902) (lf 129753983303844) (lf 129753983303844)) (node (lf 9076798002144061571270) (lf 9298240003512342544486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114409) (lf 693635709696950292) (lf 16712114409) (lf 16712114409))) (node (node (lf 9597722763) (lf 123154228576346) (lf 9597722763) (lf 9597722763)) (node (lf 11658900734476825231388) (lf 1135001672419590188) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1859747) (lf 137998776107030) (lf 1859747) (lf 1859747)) (node (lf 3211553) (lf 122060555862038) (lf 3211553) (lf 3211553))) (node (node (lf 83417800140907063963435012) (lf 1135001672419213340) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 13893214411) (lf 1026919679543509044) (lf 13893214411) (lf 13893214411)) (node (lf 2056429) (lf 124807857881136) (lf 2056429) (lf 2056429)) (node (lf 3391835) (lf 91263223595046) (lf 3391835) (lf 3391835))) (node (node (lf 10625473221738958618640) (lf 138546787336220) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 101553901350691461298487368) (lf 9150593979034708475980) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 974965) (lf 5682272791614206427148) (lf 974965) (lf 974965)) (lf 9059942428))) (node (node (node (lf 1335443) (lf 131950321729582) (lf 1335443) (lf 1335443)) (node (lf 11216124826914660876304) (lf 125351037190174) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14564384969) (lf 124803965485068) (lf 14564384969) (lf 14564384969)) (node (lf 1139548161054703836) (lf 1044916484389994516) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 95117487743115) (lf 125352782102533) (lf 95117487743115) (lf 95117487743115)) (node (lf 15369543875) (lf 1116991671687872558) (lf 15369543875) (lf 15369543875)) (node (lf 135805726957799) (lf 1022424877887946778) (lf 135805726957799) (lf 135805726957799)) (node (lf 3260721) (lf 1044919782925008922) (lf 3260721) (lf 3260721))) (node (node (lf 963853893275631750) (lf 98962086723612) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 121509793849485) (lf 1117004865827602490) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194637) (lf 124807723647036) (lf 7584194637) (lf 7584194637)) (node (lf 3359079) (lf 122059078811708) (lf 3359079) (lf 3359079))) (node (node (lf 88255274414894044227608580) (lf 126452293746716) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8855446076609906966728) (lf 1026933973194670158) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023651) (lf 936825693675978764) (lf 2023651) (lf 2023651)) (lf 9060433948))) (node (node (node (lf 319495) (lf 112159112134714) (lf 319495) (lf 319495)) (node (lf 99517816152213) (lf 126452293746718) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980386013) (lf 1022408384407977998) (lf 16980386013) (lf 16980386013)) (node (lf 3416479) (lf 990910675210141716) (lf 3416479) (lf 3416479))) (node (node (lf 113259295359110) (lf 136347898544135) (lf 113259295359110) (lf 113259295359110)) (node (lf 7896134315035445444742) (lf 1117024657037197358) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227529) (lf 124807723647008) (lf 62129454227529) (lf 62129454227529)) (node (lf 3350935) (lf 90163174998048) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 136347495383068) (lf 32437673631771) (lf 32437673631771)) (node (lf 44535523106831) (lf 8456454202) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484269) (lf 124809469526084) (lf 16980484269) (lf 16980484269)) (node (lf 3506545) (lf 8560262142076933308496) (lf 3506545) (lf 3506545))) (node (node (lf 2751782949) (lf 6040174622) (lf 2751782949) (lf 2751782949)) (node (lf 14832787605) (lf 1035951066443415642) (lf 14832787605) (lf 14832787605)) (node (lf 7852564533) (lf 666610814203101198) (lf 7852564533) (lf 7852564533)) (lf 138546786828295))) (node (node (node (lf 1646727) (lf 1117004866700378188) (lf 1646727) (lf 1646727)) (node (lf 11511308765289616048152) (lf 810742499382820908) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123710025212121) (lf 124804502355988) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244303) (lf 1044917583901622294) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 131948911771676) (lf 1204243) (lf 1204243)) (node (lf 13490512069) (lf 9298077846437966217268) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579048063144) (lf 1022435873675477028) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457359) (lf 127550328635424) (lf 3457359) (lf 3457359))) (node (node (lf 18143888187405) (lf 1080977167783411740) (lf 18143888187405) (lf 18143888187405)) (node (lf 131406606491791) (lf 131949851967546) (lf 131406606491791) (lf 131406606491791)) (node (lf 131957436235982) (lf 138003609223256) (lf 131957436235982) (lf 131957436235982)) (lf 3473789)) (node (node (lf 3959791659) (lf 112155286781982) (lf 3959791659) (lf 3959791659)) (node (lf 1761367) (lf 8855464099248444571744) (lf 1761367) (lf 1761367)) (node (lf 7986798679) (lf 78069352366094) (lf 7986798679) (lf 7986798679)) (lf 125353251864606)))) (node (node (node (node (lf 548875) (lf 1116987273641295879) (lf 548875) (lf 548875)) (node (lf 129753983254668) (lf 1080977167783411742) (lf 129753983254668) (lf 129753983254668)) (node (lf 9076798002144061472918) (lf 9298276037806919712880) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 990876590349172756) (lf 1040507) (lf 1040507))) (node (node (lf 10403045515) (lf 138547525812314) (lf 10403045515) (lf 10403045515)) (node (lf 13356277955) (lf 9298167914032467279916) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280612) (lf 1022435872735952918) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227941) (lf 84666422132762) (lf 3227941) (lf 3227941))) (node (node (lf 99516071190675) (lf 112155286683676) (lf 99516071190675) (lf 99516071190675)) (node (lf 13893197963) (lf 1035926878798266420) (lf 13893197963) (lf 13893197963)) (node (lf 2056431) (lf 127558583386160) (lf 2056431) (lf 2056431)) (node (lf 3539291) (lf 122056931246118) (lf 3539291) (lf 3539291))) (node (node (lf 2617548835) (lf 1080987063388209180) (lf 2617548835) (lf 2617548835)) (node (lf 101553901350691461298454544) (lf 9150611993433217990732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 6125012663782550487052) (lf 974947) (lf 974947)) (lf 9060073500))) (node (node (node (lf 1089541) (lf 8926511150) (lf 1089541) (lf 1089541)) (node (lf 1482931) (lf 138546787336222) (lf 1482931) (lf 1482931)) (node (lf 136903762043033) (lf 1022431474018287628) (lf 136903762043033) (lf 136903762043033)) (node (lf 210015244730478) (lf 8560027921910960783380) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 774698310208405636) (lf 1117019159478976517) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15369609413) (lf 125351036928046) (lf 15369609413) (lf 15369609413)) (node (lf 9076870068535266394278) (lf 124809334964250) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522869) (lf 936833390257602586) (lf 3522869) (lf 3522869))) (node (node (lf 3825410071) (lf 1080962874132037660) (lf 3825410071) (lf 3825410071)) (node (lf 121510062301325) (lf 1080977167783411770) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 138002668585020) (lf 7315693613) (lf 7315693613)) (node (lf 3211625) (lf 120960775290940) (lf 3211625) (lf 3211625))) (node (node (lf 99517413531813) (lf 1135043453861691420) (lf 99517413531813) (lf 99517413531813)) (node (lf 8855446076609772716176) (lf 1135020364251758670) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2056403) (lf 738667308729532428) (lf 2056403) (lf 2056403)) (lf 125353251864604))) (node (node (node (lf 1368199) (lf 125353251864634) (lf 1368199) (lf 1368199)) (node (lf 1098977826827436180) (lf 136347898544158) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123160269340878) (lf 1022425976594284558) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211529) (lf 693636809208578070) (lf 3211529) (lf 3211529))) (node (node (lf 3288473615) (lf 138547525828732) (lf 3288473615) (lf 3288473615)) (node (lf 8486466157489704943750) (lf 138546921832494) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751456828358694338600) (lf 15235514400) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260741) (lf 122056931065888) (lf 3260741) (lf 3260741))) (node (node (lf 10403070090) (lf 963882476215304220) (lf 10403070090) (lf 10403070090)) (node (lf 122609573945547) (lf 1117015860944044090) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523751535) (lf 1022435875957178438) (lf 8523751535) (lf 8523751535)) (lf 3252619)) (node (node (lf 3288670245) (lf 138546786975774) (lf 3288670245) (lf 3288670245)) (node (lf 14564237461) (lf 123153758814298) (lf 14564237461) (lf 14564237461)) (node (lf 16712114357) (lf 675618013457858574) (lf 16712114357) (lf 16712114357)) (lf 8455946247))) (node (node (node (lf 1646725) (lf 963883579015348302) (lf 1646725) (lf 1646725)) (node (lf 94905178115550791936065562) (lf 1080958476085575724) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101321425) (lf 1022435872601735188) (lf 15101321425) (lf 15101321425)) (node (lf 3195157) (lf 1044917583901753366) (lf 3195157) (lf 3195157))) (node (node (lf 10134659219) (lf 94561087356956) (lf 10134659219) (lf 10134659219)) (node (lf 14027399365) (lf 1008905279020679220) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052578913616040) (lf 124805710217254) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260753) (lf 1044943972181000224) (lf 3260753) (lf 3260753))) (node (node (lf 10478020867438799962132) (lf 117653784674332) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 8781650092566125297806) (lf 9298086866831360507980) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510992464) (lf 127558584336488) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3383707)) (node (node (lf 1417261) (lf 123151745237022) (lf 1417261) (lf 1417261)) (node (lf 12618104419557713788950) (lf 9150621011627589025888) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16577781975) (lf 122055320403982) (lf 16577781975) (lf 16577781975)) (lf 136348502523934)))) (node (node (node (node (lf 1204357) (lf 98964972404782) (lf 1204357) (lf 1204357)) (node (lf 11142328842871013457934) (lf 117653784674334) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 66526963769431) (lf 1022395190134030348) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 81367081943060) (lf 2072701) (lf 2072701))) (node (node (lf 13624369291) (lf 123153758814215) (lf 13624369291) (lf 13624369291)) (node (lf 14161633475) (lf 9150620983040286703660) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229124) (lf 1044959918186889238) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375405) (lf 120956614082586) (lf 3375405) (lf 3375405))) (node (node (lf 810731505810817156) (lf 131948911902748) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12249124497688531386436) (lf 9298276004821570879540) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859755) (lf 124807857881144) (lf 1859755) (lf 1859755)) (node (lf 3473761) (lf 14764441648) (lf 3473761) (lf 3473761))) (node (node (lf 11476967587) (lf 1035953265466703900) (lf 11476967587) (lf 11476967587)) (node (lf 114912858316945) (lf 9298194953222417596492) (lf 114912858316945) (lf 114912858316945)) (node (lf 811059) (lf 7674539165976971395084) (lf 811059) (lf 811059)) (lf 112159112134684))) (node (node (node (lf 565253) (lf 963869285229969460) (lf 565253) (lf 565253)) (node (lf 1466515) (lf 123153758814238) (lf 1466515) (lf 1466515)) (node (lf 16711884953) (lf 1044959917515800588) (lf 16711884953) (lf 16711884953)) (node (lf 2072817) (lf 972858889278521364) (lf 2072817) (lf 2072817))) (node (node (lf 1171471) (lf 1135039056419192944) (lf 1171471) (lf 1171471)) (node (lf 47834057990211) (lf 1135020364117164078) (lf 47834057990211) (lf 47834057990211)) (node (lf 66527500755045) (lf 1044959918455324698) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309881) (lf 1044919782925107226) (lf 3309881) (lf 3309881))) (node (node (lf 5972893717) (lf 112155286781980) (lf 5972893717) (lf 5972893717)) (node (lf 8707854109071898132676) (lf 1080981565829988410) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177957) (lf 16846127164) (lf 16175177957) (lf 16175177957)) (node (lf 3457387) (lf 7969930296323065118788) (lf 3457387) (lf 3457387))) (node (node (lf 8412490009117514285188) (lf 94561892663326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107586579) (lf 117656200626262) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 76969840934924) (lf 1728691) (lf 1728691)) (lf 126452897726492))) (node (node (node (lf 204807) (lf 138547525812282) (lf 204807) (lf 204807)) (node (lf 1466519) (lf 94566456082476) (lf 1466519) (lf 1466519)) (node (lf 123160269340878) (lf 124809469083662) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326217) (lf 999883789738131478) (lf 3326217) (lf 3326217))) (node (node (lf 5435957261) (lf 3892559900) (lf 5435957261) (lf 5435957261)) (node (lf 5973286983) (lf 1008905279020417076) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659657) (lf 127558583386144) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260743) (lf 14898561056) (lf 3260743) (lf 3260743))) (node (node (lf 10403070090) (lf 1117004865827602460) (lf 10403070090) (lf 10403070090)) (node (lf 114912858267791) (lf 1080989262411497530) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449927759) (lf 1044959921408114758) (lf 7449927759) (lf 7449927759)) (lf 3449251)) (node (node (lf 7046832169) (lf 963869282075574302) (lf 7046832169) (lf 7046832169)) (node (lf 16443482261) (lf 126452293746778) (lf 16443482261) (lf 16443482261)) (node (lf 2007269) (lf 999881590177972238) (lf 2007269) (lf 2007269)) (lf 9060073502))) (node (node (node (lf 1384601) (lf 1008923973201428566) (lf 1384601) (lf 1384601)) (node (lf 68723570860085) (lf 8855355984270085161004) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272273) (lf 1022401787874983958) (lf 15101272273) (lf 15101272273)) (node (lf 3326229) (lf 120956345876502) (lf 3326229) (lf 3326229))) (node (node (lf 10403111059) (lf 927836086473162780) (lf 10403111059) (lf 10403111059)) (node (lf 15638077641) (lf 98964502954036) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 1022425978204897318) (lf 909387) (lf 909387)) (node (lf 3424599) (lf 127558247841824) (lf 3424599) (lf 3424599))) (node (node (lf 18144022454287) (lf 1117010363385823260) (lf 18144022454287) (lf 18144022454287)) (node (lf 53331750412365) (lf 9298122895628379537484) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194345) (lf 639588115048153100) (lf 16175194345) (lf 16175194345)) (lf 3506559)) (node (node (lf 33538393350157) (lf 136347495383070) (lf 33538393350157) (lf 33538393350157)) (node (lf 122610110881991) (lf 9298276029010826690656) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528440295481) (lf 122055320633358) (lf 66528440295481) (lf 66528440295481)) (lf 8455962629)))) (node (node (node (node (lf 1335431) (lf 113258623778862) (lf 1335431) (lf 1335431)) (node (lf 62125695688721) (lf 1117010363385823262) (lf 62125695688721) (lf 62125695688721)) (node (lf 12691792317210438467608) (lf 124803965255692) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1711436586065690684) (lf 936830091722489876) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 80999653353768227677749252) (lf 1117018060839911524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11953832472922519257092) (lf 1116987274044571692) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 124804904910874) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 8560036932408750424090) (lf 3522861) (lf 3522861))) (node (node (lf 10256777027746147745798) (lf 98959939239964) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12249124496039062568972) (lf 112156226453562) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9224444023323630321834) (lf 16846127160) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391845) (lf 14899970096) (lf 3391845) (lf 3391845))) (node (node (lf 29139809902627) (lf 125352782102556) (lf 29139809902627) (lf 29139809902627)) (node (lf 132505178579145) (lf 1080976069211586636) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007267) (lf 8559982881516640485388) (lf 2007267) (lf 2007267)) (lf 117656804573212))) (node (node (node (lf 1613957) (lf 1116991672560844852) (lf 1613957) (lf 1613957)) (node (lf 31339638464533) (lf 125352782102558) (lf 31339638464533) (lf 31339638464533)) (node (lf 1558312547386998810) (lf 1130488178395004942) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 2040033) (lf 122055723286548) (lf 2040033) (lf 2040033))) (node (node (lf 81605370723237347941498886) (lf 1135043454465704056) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 118211393167559) (lf 1080987063388209198) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454243881) (lf 16844718112) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506491) (lf 990910675612794906) (lf 3506491) (lf 3506491))) (node (node (lf 10268893333) (lf 123151745237020) (lf 10268893333) (lf 10268893333)) (node (lf 8707854107422429315212) (lf 126450683035706) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 1022425980218163268) (lf 16980484325) (lf 16980484325)) (node (lf 3408241) (lf 999917877820325958) (lf 3408241) (lf 3408241))) (node (node (lf 10846892702916925472774) (lf 1080958476085461022) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14430134467) (lf 9298276023513268551766) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 122055186415628) (lf 8121131109) (lf 8121131109)) (lf 136347495137287))) (node (node (node (lf 79791760605869320014184452) (lf 963882479369502796) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1405154423310975000) (lf 8412526040109193527340) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 193520556769360) (lf 1022401787740766228) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260685) (lf 82467398877206) (lf 3260685) (lf 3260685))) (node (node (lf 9731956877) (lf 6040043548) (lf 9731956877) (lf 9731956877)) (node (lf 7047028805) (lf 98964502691892) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 124805576097828) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457357) (lf 114354578489376) (lf 3457357) (lf 3457357))) (node (node (lf 33537319477275) (lf 113255738097692) (lf 33537319477275) (lf 33537319477275)) (node (lf 122609439695047) (lf 1135033558256894010) (lf 122609439695047) (lf 122609439695047)) (node (lf 7449731119) (lf 138003609157712) (lf 7449731119) (lf 7449731119)) (lf 3375485)) (node (node (lf 15637749925) (lf 1080962874132037662) (lf 15637749925) (lf 15637749925)) (node (lf 1098999269854691476) (lf 1135043453861691482) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121147495) (lf 990876589946519566) (lf 8121147495) (lf 8121147495)) (lf 112159246352414))) (node (node (node (lf 1138699) (lf 1035945571099918422) (lf 1138699) (lf 1138699)) (node (lf 33538661785629) (lf 8855401020266358947884) (lf 33538661785629) (lf 33538661785629)) (node (lf 843875) (lf 1022407285433204758) (lf 843875) (lf 843875)) (node (lf 3277079) (lf 990906277297782806) (lf 3277079) (lf 3277079))) (node (node (lf 14161240211) (lf 1026915279751708700) (lf 14161240211) (lf 14161240211)) (node (lf 6107537483) (lf 1008905281033994292) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 1044959919260631078) (lf 614443) (lf 614443)) (node (lf 3277145) (lf 1044925280483147812) (lf 3277145) (lf 3277145))) (node (node (lf 53328528793625) (lf 125351037190172) (lf 53328528793625) (lf 53328528793625)) (node (lf 62128917192781) (lf 1080976068271882316) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856721) (lf 666609712812425228) (lf 132507057856721) (lf 132507057856721)) (lf 113258757996549)) (node (node (lf 90673421238057828838834188) (lf 112156226453534) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311441649815) (lf 1080989263351119972) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466033208) (lf 122060555796494) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 94566925844524))))) (node (node (node (node (node (lf 548871) (lf 94566926204972) (lf 548871) (lf 548871)) (node (lf 1062944631225090188) (lf 112158642372638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191327264458147414166) (lf 1080990362862747750) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712016089) (lf 693635710233821204) (lf 16712016089) (lf 16712016089))) (node (node (lf 10403029131) (lf 125353251864666) (lf 10403029131) (lf 10403029131)) (node (lf 4765294659) (lf 94566456442924) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 1022424877619511318) (lf 1876069) (lf 1876069)) (node (lf 3244321) (lf 1044957169407819798) (lf 3244321) (lf 3244321))) (node (node (lf 10182728842672787832836) (lf 94566456066076) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13758980291) (lf 8855473082258443518004) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 124808529051696) (lf 1941707) (lf 1941707)) (node (lf 3440987) (lf 1044926379994775590) (lf 3440987) (lf 3440987))) (node (node (lf 87046200935750735069642768) (lf 8456454172) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101553310987325458780586000) (lf 1008918475173527628) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958563) (lf 675616912067182604) (lf 958563) (lf 958563)) (lf 94560953008133))) (node (node (node (lf 1597587) (lf 136348368306222) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 126450683035678) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 137998105018380) (lf 16711885015) (lf 16711885015)) (node (lf 1720444884832141422) (lf 738671705970737172) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 112709673787531) (lf 125353252077668) (lf 112709673787531) (lf 112709673787531)) (node (lf 13758963909) (lf 98964502642734) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777095) (lf 1022425977399590938) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309873) (lf 84666422329370) (lf 3309873) (lf 3309873))) (node (node (lf 1253401) (lf 1008905279020367900) (lf 1253401) (lf 1253401)) (node (lf 121510062301381) (lf 1135019264605519930) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194605) (lf 138001863180348) (lf 7584194605) (lf 7584194605)) (node (lf 3408231) (lf 120960238354492) (lf 3408231) (lf 3408231))) (node (node (lf 99517413499043) (lf 1117024657037197340) (lf 99517413499043) (lf 99517413499043)) (node (lf 8265082710607389065360) (lf 1035941172449427534) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023635) (lf 972854491231813644) (lf 2023635) (lf 2023635)) (lf 123151744991237))) (node (node (node (lf 581639) (lf 113254932627461) (lf 581639) (lf 581639)) (node (lf 99517749035156) (lf 1135039055815114782) (lf 99517749035156) (lf 99517749035156)) (node (lf 16980353229) (lf 124804099604494) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 122060555845652) (lf 3514795) (lf 3514795))) (node (node (lf 1187857) (lf 138546921832453) (lf 1187857) (lf 1187857)) (node (lf 8486430125394151096454) (lf 1135039055815114798) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227497) (lf 124807857881120) (lf 62129454227497) (lf 62129454227497)) (node (lf 3547567) (lf 90163711868960) (lf 3547567) (lf 3547567))) (node (node (lf 50029859676187) (lf 138546787074076) (lf 50029859676187) (lf 50029859676187)) (node (lf 12322920481182758551622) (lf 1026943867054456890) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 15906480301) (lf 138003609059396) (lf 15906480301) (lf 15906480301)) (node (lf 3424627) (lf 122060556337232) (lf 3424627) (lf 3424627))) (node (node (lf 3288670247) (lf 123151745138718) (lf 3288670247) (lf 3288670247)) (node (lf 14161584277) (lf 1080987063388209242) (lf 14161584277) (lf 14161584277)) (node (lf 13724936103172250566708) (lf 990873291411587086) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 138547525812252))) (node (node (node (lf 1187973) (lf 1135019264605519877) (lf 1187973) (lf 1187973)) (node (lf 11585104750433446281258) (lf 918828887084318764) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 123710025212113) (lf 1022424877485293588) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260687) (lf 738672806019235862) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 136347495153692) (lf 1543675923) (lf 1543675923)) (node (lf 14027399367) (lf 8855364995867386429492) (lf 14027399367) (lf 14027399367)) (node (lf 8855486620552901755048) (lf 124809335046180) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490127) (lf 891820483057057824) (lf 3490127) (lf 3490127))) (node (node (lf 33537319477269) (lf 1117005965339246620) (lf 33537319477269) (lf 33537319477269)) (node (lf 8781650092566125297862) (lf 1135043453861691450) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 1044959922616074328) (lf 1974385) (lf 1974385)) (lf 3506557)) (node (node (lf 3959808043) (lf 113254932627486) (lf 3959808043) (lf 3959808043)) (node (lf 48934106587207) (lf 9150612004428334268512) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130791) (lf 882783596853854222) (lf 16712130791) (lf 16712130791)) (lf 125353386082334)))) (node (node (node (node (lf 286739) (lf 1135001673023848492) (lf 286739) (lf 286739)) (node (lf 26941189349391) (lf 1117005965339246622) (lf 26941189349391) (lf 26941189349391)) (node (lf 9076798001593970114710) (lf 1117024657439916144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 999883789603913748) (lf 1007707) (lf 1007707))) (node (node (lf 11476787339) (lf 8456454149) (lf 11476787339) (lf 11476787339)) (node (lf 13624713411) (lf 9298185928430976794668) (lf 13624713411) (lf 13624713411)) (node (lf 107598678058756990325784612) (lf 124809334931478) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309861) (lf 882790193923620890) (lf 3309861) (lf 3309861))) (node (node (lf 10268876947) (lf 6040174620) (lf 10268876947) (lf 10268876947)) (node (lf 1679437) (lf 9150666023434607001652) (lf 1679437) (lf 1679437)) (node (lf 1958091) (lf 15234203704) (lf 1958091) (lf 1958091)) (node (lf 3318163) (lf 999913477626265638) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 1117015860944044060) (lf 2886000675) (lf 2886000675)) (node (lf 101553901350691461164236816) (lf 1026932873683042380) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 974931) (lf 693631311650439180) (lf 974931) (lf 974931)) (lf 98959536390149))) (node (node (node (lf 106501) (lf 98964972453940) (lf 106501) (lf 106501)) (node (lf 12148170915) (lf 8456454174) (lf 12148170915) (lf 12148170915)) (node (lf 16711950553) (lf 1022435872064864268) (lf 16711950553) (lf 16711950553)) (node (lf 1720444884832141422) (lf 81367887380500) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 918813498284261508) (lf 1117019159478976519) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8412634141899923931268) (lf 136347495383086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 138003474497562) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211577) (lf 972862187813437466) (lf 3211577) (lf 3211577))) (node (node (lf 5972893719) (lf 1116991671687872540) (lf 5972893719) (lf 5972893719)) (node (lf 130306155323533) (lf 113258154016826) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 124809065988156) (lf 8389501005) (lf 8389501005)) (node (lf 3309929) (lf 122060286918716) (lf 3309929) (lf 3309929))) (node (node (lf 125906229469349) (lf 136347898544156) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728595) (lf 1026938369496268886) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7231862344203410636812) (lf 2056371) (lf 2056371)) (lf 125351036682247))) (node (node (node (lf 1630343) (lf 131950321729594) (lf 1630343) (lf 1630343)) (node (lf 1098977826827436180) (lf 138546921832478) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123160269340878) (lf 1022431474152505358) (lf 123160269340878) (lf 123160269340878)) (node (lf 3227913) (lf 693636810013884438) (lf 3227913) (lf 3227913))) (node (node (lf 5435957263) (lf 94560953024540) (lf 5435957263) (lf 5435957263)) (node (lf 1646665) (lf 918833285130829876) (lf 1646665) (lf 1646665)) (node (lf 108807751488355205353373736) (lf 16846127136) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3342661) (lf 3758489632) (lf 3342661) (lf 3342661))) (node (node (lf 10403070090) (lf 112156226453532) (lf 10403070090) (lf 10403070090)) (node (lf 114912858300559) (lf 1135030259721961530) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211023) (lf 124809335324742) (lf 7584211023) (lf 7584211023)) (lf 3375481)) (node (node (lf 3825541157) (lf 8456093726) (lf 3825541157) (lf 3825541157)) (node (lf 16443449493) (lf 1135032458745249882) (lf 16443449493) (lf 16443449493)) (node (lf 16980549861) (lf 7231799294908138962958) (lf 16980549861) (lf 16980549861)) (lf 9060728860))) (node (node (node (lf 1253521) (lf 1117005966212005966) (lf 1253521) (lf 1253521)) (node (lf 11585104749883086422042) (lf 1135001672419328044) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123709890961617) (lf 124809334915092) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227925) (lf 82467399073814) (lf 3227925) (lf 3227925))) (node (node (lf 10403094675) (lf 810742494416699420) (lf 10403094675) (lf 10403094675)) (node (lf 14564270277) (lf 1080962874132348980) (lf 14564270277) (lf 14564270277)) (node (lf 909421) (lf 124805710315558) (lf 909421) (lf 909421)) (node (lf 3293521) (lf 120960238354464) (lf 3293521) (lf 3293521))) (node (node (lf 10478020867438799962124) (lf 1008923970718318620) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 8781650092566125265038) (lf 963882476483821644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992432) (lf 127558584352872) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3408255)) (node (node (lf 26941055131661) (lf 125351036928030) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104419007622332438) (lf 1035951068054077536) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023655) (lf 1044913185855111182) (lf 2023655) (lf 2023655)) (lf 138546786844677)))) (node (node (node (node (lf 1597573) (lf 8925954094) (lf 1597573) (lf 1597573)) (node (lf 11142328842320922066958) (lf 1008923970718318622) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53332287348761) (lf 1022398488668962828) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436586065756268) (lf 81367618813972) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7453250302387237781643) (lf 1035953267681312868) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8338874188302428700867) (lf 1035922480751755308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074085041039229092) (lf 124804904779802) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391789) (lf 122056125710362) (lf 3391789) (lf 3391789))) (node (node (lf 1237015) (lf 136347495284764) (lf 1237015) (lf 1237015)) (node (lf 12248998395249496195084) (lf 1116991672091082804) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056395) (lf 124808529051704) (lf 2056395) (lf 2056395)) (node (lf 3490145) (lf 14898659376) (lf 3490145) (lf 3490145))) (node (node (lf 12013838499) (lf 1080989262411497500) (lf 12013838499) (lf 12013838499)) (node (lf 132505178595529) (lf 1035940072937799756) (lf 132505178595529) (lf 132505178595529)) (node (lf 679987) (lf 7969687071156861091852) (lf 679987) (lf 679987)) (lf 117653515763717))) (node (node (node (lf 1155205) (lf 98964972716084) (lf 1155205) (lf 1155205)) (node (lf 1482805) (lf 1035953265466703902) (lf 1482805) (lf 1482805)) (node (lf 9150593986187843141784) (lf 1022399588314824718) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2072801) (lf 936830091722719252) (lf 2072801) (lf 2072801))) (node (node (lf 43433863667727) (lf 131949851967493) (lf 43433863667727) (lf 43433863667727)) (node (lf 56630687948871) (lf 1135024762163740718) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498697) (lf 124805575901216) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359035) (lf 990900780007997466) (lf 3359035) (lf 3359035))) (node (node (lf 3825475609) (lf 113254932627484) (lf 3825475609) (lf 3825475609)) (node (lf 8117504253868195217548) (lf 1117010363385823290) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517101) (lf 15235530812) (lf 16980517101) (lf 16980517101)) (node (lf 3539307) (lf 8560226106682844512324) (lf 3539307) (lf 3539307))) (node (node (lf 8412526037914533249156) (lf 963864884028997662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1761491) (lf 8855464093750886432854) (lf 1761491) (lf 1761491)) (node (lf 9224480056518695862450) (lf 936825693676208140) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 131950321729564))) (node (node (node (lf 598033) (lf 8456192005) (lf 598033) (lf 598033)) (node (lf 1368215) (lf 810742494819418156) (lf 1368215) (lf 1368215)) (node (lf 14967029966) (lf 138003608616974) (lf 14967029966) (lf 14967029966)) (node (lf 3178765) (lf 8559982887014198624278) (lf 3178765) (lf 3178765))) (node (node (lf 3288604689) (lf 112155286552604) (lf 3288604689) (lf 3288604689)) (node (lf 7047028807) (lf 1080962874132086836) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803303) (lf 1022408385884373028) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342663) (lf 4026990624) (lf 3342663) (lf 3342663))) (node (node (lf 10403070090) (lf 1135019264605519900) (lf 10403070090) (lf 10403070090)) (node (lf 131406606508239) (lf 125352782102586) (lf 131406606508239) (lf 131406606508239)) (node (lf 7449927727) (lf 1022435876628267088) (lf 7449927727) (lf 7449927727)) (lf 3473785)) (node (node (lf 7046897705) (lf 98962086723614) (lf 7046897705) (lf 7046897705)) (node (lf 16443285653) (lf 1117024657037197402) (lf 16443285653) (lf 16443285653)) (node (lf 16443547829) (lf 693632411162066958) (lf 16443547829) (lf 16443547829)) (lf 98965106622494))) (node (node (node (lf 1646745) (lf 1008923973335646294) (lf 1646745) (lf 1646745)) (node (lf 33539064438813) (lf 918828890439909420) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013431976714764496) (lf 1130488178931875862) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162391) (lf 122055857504278) (lf 3162391) (lf 3162391))) (node (node (lf 12013723795) (lf 963864884028997660) (lf 12013723795) (lf 12013723795)) (node (lf 15638143177) (lf 8855446060660679245876) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 1022431475763118118) (lf 909355) (lf 909355)) (node (lf 3490135) (lf 90163711967268) (lf 3490135) (lf 3490135))) (node (node (lf 18144022421519) (lf 1135024762163740700) (lf 18144022421519) (lf 18144022421519)) (node (lf 62127843434573) (lf 963882478899740748) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192074449) (lf 639588116121894924) (lf 132507192074449) (lf 132507192074449)) (lf 3539327)) (node (node (lf 33538124849165) (lf 138546787074078) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804653084887) (lf 1117015861346893920) (lf 135804653084887) (lf 135804653084887)) (node (lf 66527500640313) (lf 990906276760911886) (lf 66527500640313) (lf 66527500640313)) (lf 8926511134)))) (node (node (node (node (lf 1204363) (lf 117656670355502) (lf 1204363) (lf 1204363)) (node (lf 11215841098488869093392) (lf 1135024762163740702) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900403601495359512) (lf 1022407284762116108) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020088513050675347516) (lf 972858889278324756) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 81000833945388945089052676) (lf 1117018059967332359) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11953940559313576148996) (lf 1135001672554086444) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 124804904976410) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457327) (lf 84666422263834) (lf 3457327) (lf 3457327))) (node (node (lf 10256777031044749778950) (lf 918833285130780700) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12249124497688531337228) (lf 1008918473160097850) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1941613) (lf 15235530808) (lf 1941613) (lf 1941613)) (node (lf 3424613) (lf 14764441656) (lf 3424613) (lf 3424613))) (node (node (lf 55528894308389) (lf 1080990361923141660) (lf 55528894308389) (lf 55528894308389)) (node (lf 123709085556881) (lf 9298276018015710412876) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007251) (lf 76969035431948) (lf 2007251) (lf 2007251)) (lf 6040027141))) (node (node (node (lf 1105927) (lf 1135006071070359604) (lf 1105927) (lf 1105927)) (node (lf 33538661720085) (lf 1080990361923141662) (lf 33538661720085) (lf 33538661720085)) (node (lf 12765696388194831515674) (lf 124804099473422) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1974497) (lf 1044916484390223892) (lf 1974497) (lf 1974497))) (node (node (lf 79174434898054) (lf 1135043454599921784) (lf 79174434898054) (lf 79174434898054)) (node (lf 118211393151171) (lf 1117015860944044078) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500755017) (lf 15234170912) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522875) (lf 8560262112390119358490) (lf 3522875) (lf 3522875))) (node (node (lf 14563877015) (lf 125351036928028) (lf 14563877015) (lf 14563877015)) (node (lf 8707854109071898083468) (lf 131948912263226) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 1022431477776384068) (lf 15906676941) (lf 15906676941)) (node (lf 3441009) (lf 122060556255302) (lf 3441009) (lf 3441009))) (node (node (lf 15503515811) (lf 1135001672419213342) (lf 15503515811) (lf 15503515811)) (node (lf 14430134419) (lf 1117010363788755030) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 1044912086343712780) (lf 8121131061) (lf 8121131061)) (lf 136348502523932))) (node (node (node (lf 1187975) (lf 112159112249420) (lf 1187975) (lf 1187975)) (node (lf 1405189058262892584) (lf 8855247897879028072492) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 193520556769312) (lf 124804502126612) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293453) (lf 882787994900365334) (lf 3293453) (lf 3293453))) (node (node (lf 14026940559) (lf 123151745007644) (lf 14026940559) (lf 14026940559)) (node (lf 5973352521) (lf 918833286070501428) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388457) (lf 1022424878559035428) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490125) (lf 118753161871392) (lf 3490125) (lf 3490125))) (node (node (lf 15944730714125) (lf 1008919572671741980) (lf 15944730714125) (lf 15944730714125)) (node (lf 122609439694991) (lf 126452293746746) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194343) (lf 1044959922079203408) (lf 16175194343) (lf 16175194343)) (lf 3391869)) (node (node (lf 127554691580068) (lf 1116991671687872542) (lf 127554691580068) (lf 127554691580068)) (node (lf 1098997070428668052) (lf 136347898544218) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121147479) (lf 999883789201260558) (lf 8121147479) (lf 8121147479)) (lf 113258757996574))) (node (node (node (lf 1006739467) (lf 1117010364258517078) (lf 1006739467) (lf 1006739467)) (node (lf 68723570810925) (lf 9298122878036193493036) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876195) (lf 1130494776001740822) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 999913476552523798) (lf 3293463) (lf 3293463))) (node (node (lf 7748434236364146507923) (lf 1035922479140667420) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6107553867) (lf 8486529193584326639668) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 15234170928) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3293529) (lf 1044925280483213348) (lf 3293529) (lf 3293529))) (node (node (lf 53328528793617) (lf 126450683035676) (lf 53328528793617) (lf 53328528793617)) (node (lf 62127843418129) (lf 1135019264605634636) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177937) (lf 666609713886167052) (lf 16175177937) (lf 16175177937)) (lf 125353386082309)) (node (node (lf 95119232770189) (lf 1026932871938015262) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976631495) (lf 1117018060370149476) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130793) (lf 675621310113693716) (lf 16712130793) (lf 16712130793)) (lf 810742499852582956))))))
set_option maxRecDepth 524288 in
private def p27374 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10b42054e5f8ac20c141b6401d80c600740db4de79bce397c0bc8e8ea07b3a5473081791bd540ee00c801b029d1c8635f86c70e411ade30586b6a0733d3c38d4ff983ce40da3afcff90ebd40de2ad869f8c161a7a819c039007a40ca81ac5c10a52186630586188d371d0c34d5033885e0f6a7adc15f192d186e305861a8ed7079c7ad469f8c321a7c3b546e58e861b92818cfe51b46057c7464fe582b205946c946b79fca1ada1f9c3f30b6d1c863bb8fd48d571c843a186aa8d331c7c3aa8698a05f1734816c039007608b4126502b83423372814c1c519f94086810805c8147017481080a2892b11fc2e484db0929409e3a18720a04b10bc1ef50158aa61282376c38d03121bb439c86888c9f1d34327805ca0170e3463dd00b00b931de02e9015034530f638f87550ec530e663b8c57187a100c0b98c3898ef05dc0ba8c77080632ca620ccd319323104201817918f51d6637c86778eb219da811c1872037406c33d466d8eb619b2810c6590c99407e343818a8e8f0b241b845998eaa1d1c2cc46fb8e9a1bea80ec6830cc31d64330501b8e9a1a1a32cc75b0cb14066025804d04b5405e13c82750ffd4056345864ca0271cac35550118842194602e86510df9402e805864ea01f0b7c09c845b08420e3c806c6fb20171d34375468d8cca1d3434648ab914e22ac03d415381be01ea0a8c153003e05427d9c1e504f209aa220c12d02760fb21f1c26b1f6611021edc3db0b3e0f8a804c17b08c10a4e149828d07b13ece35f86c70e193de623087039ef21c0a37ac7550de91cc627f856d1f661cc2373c7190dcd3dfe30881491efd401e36386be8e571d0c3955005858612aa3b5c76b0d6e18a630686290b22099a801cf7d0eb9400613d892e9fff0ec421d4ffd876210e27fdc611029610f27fcc7610e251b863b686e09fef0adc2504fc18e2e3f027fac39306d53fce18283349fe30bc403d4fef8d123fb6328805c8d631d343584feb83ba13aa37fc6ff0d6b1c3c35a4fe987620fb27f0c4231fc13f9e2a68fce8c93192431347358e6a13fa322c6450ebd3e8e1bb85708c93183c3b5876f0c9219143ae87051f4613c430e4faf8c1e0bf42978fae9fcb19243ae86189fc70ab419a4fcf8c1e1c5c7e78fc09fc30edc2044fcf8e06189c32485851f9d3f7e3b687029f83183c21e843b09ea3f02316c60d0c593f7638984609fb7156431647178c161dac3b786490c8a1d743828fda8c8f191c38b4f9980ba3e641324fdb887a10ec27885890c2d10361dc83bb0055101e20685a7080d3f66186830b00553f5e30686171f4e3f5630685e10aa618a27e9c4810ac60b0c2f684ae9fa3120424281c08e17191c3854fcf8eba185a7e6c52f1f9718347e486171ecf1d7432487030ed63d9a7e4c2ff0ab218342c285890c4e0ea421c4fc78ec21c127e2c309060e00aa1d4c3a90e09009e013814e9f871ca43b84fc18b1e189a7dfc483090a00aa7dec5e30c4d3eee3b286dd8e861b727dcc56f1f6f1d7c3b0873c9f6b3d3c39d4fb38eda1cea7d8c2fd0c1a3ebe3b786450e0a1dac324875d0c2e162421c4fad8a9a189a7d5c47f0b9e14f424b4fa98eba19243b586269f4f1a7c3b547298eaa1ca27d2c1e30432084a399c73309fd3e8e30784390b12186a107c4f309fa15c4107834a8c4f18343134fa186f211727cfc7030d3f1db43ae462f8e861a7a10bc60d03ce085c317869f0e861dca7cec5eb0c113e6e131805d1f331acc328c7390ca13e5e14682c684a300ec0ec8193036d091e12385a104a103ce336875b0d0903c607980f10b6d3e5601c822d046a04521f8c3f107ee16da7c9c19303693e462ec824a9f1f11fc24182ae9ddb07641024ee98a7e14e42734ee79dce3bb41688ee89dcf0b5c16e8ee69f1b158c182851c9f1703bc08a4f8983a609721ffc40107fe16da7c3c2e706a20eaa7c2c58107593e0e02782eb00f53e0605680af0a8e0812056c03701591a2e3ad868a8da31d64368439b873601ea30fc60b0d6e1af432486470eba1c2c21d843d0b1213c430f4f7f84da165c21f4f7d8eda1ada7bdcc0308b93de63b68710875319143b743a5874a01cc1d44f7786ea11825e9cbd3147d3d762998f5c9eeb15141044f5988f617142968f589ee711fc24a4f718be216da7b3c60d0ab20bfc313858f08713d5e306814504ee07941354c05829609ba601cf4f0e212f4e5e98c03180e3d5c3198c049eaf2d647ab8f669edf06b403d4f6d83623dae23f82ad09353da62e1853104fe18627b3cf63133d3d963068f649ebf18347af4f658c5618b42c284ef0c313d8e30681451ebf3d7c324875d0c3616142c5862b04d23d863b786b98ec21ae27afc60d0d6e1dac13485910c553d7604d81fc9eb708a41334bd397a62d627acc1a109212f4e5e98c070bb61834315876f0c8a1ae47ac826b03ce2b025e9cbd31eb305144cf4f5186ea11725e9cc070bb618343158f59180a2f4c7ad8b0704e6267a5e9c76f0c8a1c142238b911ea22f4a7adc5d30c2618942a28a9304ee267a7accc070bb618347ac875d0c921dac3154f598b76301c306861b16b23d5e13d899e9eab183438187050c9219143ae876f0c2e13bc3134f538296079c21d859704dd1ba633087590dd13d4617e843c8e671d843994f4f8eda1daa7a6c5d10c49139617d82b7068d138e271807909c9) (q (ReplayFast.packedGroup 6 0x44a62ed862aa24f1bf420f51258bc618aa891c52f0c39448607a8124a23f163c27a8438a23b1dd43b3862d0c5613bc88dc5850c2d44662ec85b6a21f1c3438590070eea443a88bc5630bda0b0c255511583421714246511389fa09ba888c76f0d721392887c62d0c5613dc2c8826ea21b08b47c8510b84ea1d22884c55b0c59441e2ee8598a20b079c272510389e609b2880c1e70e1a401c27250ff845a092287ec14b04d929d62978a74a1f70bf47fd50f9875210f287bcfd90a3941ce2eb9072a1eb09ec4d550ad8ac642b2879c5d71ee543c6042802aa1df14c430b4ac18ab62b02876c61f20a143ae298828303f143a62979070a1cf3d547e050e58362125a53ac53114e9438e38b862aa1c313f421e4fb18aba3ec286fc4b1095943760a5826f09fa3fea7b6c5d51ed9436e0d8849aa1b30a0486bc5c30c35085605b855d04293fbe7f78184a1ab16ec83050d38b9a092a868c51b04112c468688b1104e62d8a868c28104f62b5a867c073055d43361db83dca1973e7c21e50c985420f62863c06f075943160a28268a18706c4860c541093542fe2788616a17b08a413650bb98f60e2285cc70b0eea18aa85bc5db0b7642aa85ac5290b82185a859c08f018942c604480aca15f069c10250ad85860d9a82ec4d320b942ae7aa843909e213d47d48616a153105422f50a78c2e13bc31350a59e9e10e427a8626a1471c2c21d50a1882217e284fcfa70c3142760cb81b2a1370a341625099a0c20dd4823d0470ecd425e0b983eca12b18648018268a0a705148295093876e0f62848c7670c2d423e7e38438a11b0a74845c6c500b94226747836a855314fc1548f72a0db14f48365087811a02fa842c6450ea1420e3878706a1031a9c326507fa0e210f283ec6bf20a141ee1148268a0f314047b9505d8a7e417283bc47f055a0f7c83ac0f10229088e32686a7044541ce0d88248a0e33e7c30c475383ae07243a9470382f6051c381506f8cee190a836c5cf1ee541ae22182ad076e108c2ea83d89fc70e44182853f08863f8a834c53f1fc5419e04680c0a0cb0e441828366a0c708a4137470388761c0c22f50618a5e185a82fc53f0baa41761568f72a0b73e7c30d434d86ea0d32829c1e720a541662dd90578a5e410c82acf9f0c2d414e13d8619209b400c135504b81be030a823c64708b9410e1d8904185fa10e280ac1d31f35403e17f84389fff0bf421e4ffd8c9a1a9c1124ff78a5e3f5a7f2c4150bf13ece0f3826e9f63078c39743698a1e0da27d2c28d05913e0639987269eff12d42fc4f63808e4132051c02f01450f8e30883e2841f15741074e8f8092412a620c47f20851d1e00c8746987330e46204c0585fa3dfa3b6c0371f011dae06c900e8ec317947fb475b8a463ec210bc55b042d1d5613d8f6289cb1844602434d8aaa1392190c32106991d4e23e90468e9b17a4820474b82ce3f923a4c6110ed51d0e23e90148e8314ec10647398c1a3ffa39bc5e91d1d1cd63088fb28e4b183c7fe471d8aa23e92135c61104d5122e23d848a820b00c408244a188fa12820d1c03303450a7601a829c853f00d414f40a1805e028204ec02f0139027e017809e823b010c08e411b8086046a08fc043023d04660218118821300c408440b9808202e205ec041017902ee02080ba837b01140de410b8062042a0d2c0330349041e01881068577011c15d42b9808e0ae2315c60d0c55128e23e84a28d2f1d8434b46db8ec21b6a38cc7610e391b563b687248d9b1ce436646938e721a4a32ec7390cb91a9639c86a48ccf1ce433346cb8e721b52008c74d00211b1e3a686ca8d231d34348467b8e9a19ea337c74d0cdd1ab636386ac8d3b1b1c34e46f78e321bda36fc7190dbd1a0638c86808e5f1d0c39a471f8e861d02387c7550ea51aa63aa86a88d9f1d5438f46c58d8a1b3a380c6c50e011bc636286f08daf1b1436b46c98e1e1cba353c70f0d4d1a3e387868e8ca71d6c32946c18eb61b2232ac75b0d81171e3a585c68ca71d242e344ff8e6e13fa02ec65500b91936329805c8c97193402e46438c960172008c64300211afe35f86c70eee189a828c14b04d2165c306826b09fa164427b86270e0b1dbc3b08705087d3f6e3068fda84cf1844133426f8c2209ba134c61104d109b6308826c8c2f182c30b461d8c16187221ec60f087910e630784388877183c21d443f8c1e10fa246c47b0919123e23d848e892311ec2484e5f8726397a7a6c6131e993e5e0278f96a09f15647de4f9383b23e4a7c5c0391f15070602681c08593013c16442cd809e0b32163c04f058d0b1602782c48597013c16541b5807606d2058c037016102be01b80ae852f120c14b411580720452062c049018912be24084ae824b012c09240c38092030a05fc049017d030602480c0816700dc059449788fe125a24cc47f093112b624084ac8957120425541b3807606ca0dbc03b036d06e601d81b8855f00f41574f698c163da224dc47f093518963098624803b00ec00e44958a6a12527e8c04d1fa13e3e01e8f8ea09b0b4c805504b817e023c048851c877f0ef41df802aa093145428980971f7d0d361a68467074d411e2a984a2a08b14b40d081f8a00b17a42b0848109ae4012821c4850a2a06dc10350418242096a561c55b0aa62b0a3a3c023061a1d1a81fc3b707bd40962e590249d1f) (ReplayFast.packedGroup 6 0x594632524982ce4922928c01900be02ba927d209196949366af845b1acd492e0228041188949260b48c16844315ac1104ced99da34340e38cfc99db07540e58ceca4230ba4908524799a249166ad845b1ac531ae636845b18d5490e6628159194949066648159195148fe1088c58a47b356490ec56b1a15468e29091a2a41311fc24092088eb3046c3ac841ca413482490e89958976130c4ca4b0f89662c3a91dcf8b00c247d291cc4891605478e09e91e2a46f1a0c33b8118a46b11fc2428251036e01d48f19158a46711fc240898b096a2622918cd1b0bee35825f5cbe517c6130c5f54be5896a12ec5f2522f803e02ba916c92b096a24a2915c489198948a6095811aa44f035c7fe5225808e010c6445223815e007c08a52218b4a16c42408483081610241a882c6a43f0bdc274521d88fe12044cf84b5132d486e03d80a51f7d48666ac845b1ac1485e23f848503ba06da90ac14924270ec421d4c4180ce01c40708c40a423120424183f5059108861088220a41f1e2c3c6807aa41b0c9c17682aea03316942d99018a3eb00e48fa520b99d631cc11e8d22a41311fc24089a19332269c25989a0a40f11fc240892d125612cc494520585da038419483aca4071dbc35c8268a40311fc240806500c6139a390c7210e9147fe618816518dd47766668c3102ca056c63791dd195945fe070917ea103420410f51fd81c20e9a8fdc5a50b66120424280750382096a8fcccbf196e08f462f51f79aa2358c1f48c90a3eb03bc8f9c0871f7d47c623f848100ee01d427351ef8e1a401c13451ed85fe10f28f5c5cf0c4943962eb90e48ca3194420e51e98c9a1ad47c451e784a247848f2c5411ee5478e0768114a3c3064c0d943eb87620faa8efc49b03ba3dca74dce9b1b5a057c71451dd82823e2a550c5bd1541476e1ef833107b944661db9118a157178c1d890aaa1d343a4821509fa13e189a8ecc3b123a91d8623e8760a3af3e7c21f51d58c2e3e7c80751d38bbe10548e8c617210b42142fc51cf894217e4158841108091b5636a875ca39b1d9438f856ca3970b0c2f68404a03f193c80f51c98ede191430b51c7898617e28e2c23909193e362408f8ca3871dc438785f89ed717547b548ed91da12328e0c65b013946fe39d91bd9e9e469a8ddc4471e9946e631384f704cd46de387873ea36b451431347238dbe1c8a8d9c4d30c1146c615b904f235f1dcc37283469033206448d51a98e161d9c30e4819903246a28d6c54d0a4a0df42b64819903218cc48c491783ca099a40cc5bb122e46b43b78645103218ec48a51ad8b0a18aa8d4d1a9122d12561568494a35712c482f51a9921e16ec48c85bd122214f42c285890b7218ac3b78fc70c4a10e422382fd1219469e2a691a58bb6189a8d1c54d0bb6130c8c6d18d0c4d46861c88ff29edb151c7b6519f85420a5a8cec7732333409c246819b04912abe291861c94a346643b948198a4620645288a530c2e16ec55747198e321cf28a9d1530ee12ab6261848d11da17ea550c4c30915294640c85230c2e16ec48b48ed8e321d4240cc8ed20c216143ad85230c3a170c2e085b9121e294c141881710322a845568a5103621504123849b04920444152822f005607ac10250db89623e723adc54d0eb6189a555c3d3048d23b629188ed121e294c5554aa9841a08240d381eb0055294e13d861c91db172c291854d1f9e187430b85c10b8623b45548149121923b686d8a53055a23b413d828314a1294e556827914a5436e8ce90db055a467a86dc54721b6467e55681491221467655081491211466e259848aa3331c7c2b751978a46185a8cac5c304ea18628c9cfb50c4d464629185c30c2d23b6484891111da14fc86d48ed921609e4476518f855a0f82872c54121c946367da856c81f3032c0ba818481ef03e407b85b6a317021406e80be867f14042878338866f0cfc283833686670ccc192851ca313041412e86b50ce5461e06c86eb070e0d04060518581a200bc02180e70c9619b48c1457d8a12146c19d45778afa15dc28e518382ca041a1b7c0e902b2041a1b4c36906dd088632686a7044146060378436a2ff0cb41d6517d81c20eaa8bdc323075945e608c800f037945de17582caa2eb166c2d383dca2e71404287833a9f73148c7dc517185ae193a8b7c5070a3608122e9c545065f174c312432386460cbc28e516d88ea0eb28b5c67b023945a623a8436a2cf03ec2db468f81ce041a02dc22d0b6d016624984ec80af016402b805b03461a3c339865f22cb0414004809ca2c7016402b800b001e02748958106a2c303a40af8106a2bf021c057515d846a00aa8adc07f0179030604280dd018118a67a78f7d0c5145662d985a504b5455e31391559ec2099a7dccfb90c2d3fc601e8ff098ff01140218c7ea2a71c3c2fd43eb8bbe10541f551518bb210341ef514f987a122a8a6c59104cd3b4e06680cb1da5452e04180ba9c5703640678de2871700c401a80331c550e161c28057071545262f784ae8d930b7c6af44cf8c9a1b2426751478bc23f547e187429f4b0b947d251458e1e1dc28a1cc73047e33aa8a0c5c11fad44fe3168c0308c144f6141913b8a62187289ccfa70c3944de2b181bf095d44d63368678a267021c0a7513181ba02ca897c55b0c4d44b62dd861aa2571974338431d85fa0c72893cfed224d))) (q (q (ReplayFast.packedGroup 6 0x460e098918287af07741eb52a786b2412a7a1c1dd25dd0c261848f42a2a304448a85295827a4a9a02cc1dd00b131062818c409543148455051fb827e47ea3b0c5550ec144de2f79136a2b703248ad4ed3819e3b4a715c0db1c551d4e2f0875294eb148c53a505d8b9241723a1c5e10e85430e04292948baf175c86151bb8a8646ea84dc2e521353e5e1728f969f2700ec7c9422f846208ba97ed0070ed2186a97dcf7d04cd4be626e82a8a5ef052421e52f589de13cc8ab52f3845a41ca978c0e101654ace2ea84988e5b1b0439643d785e24aca1e3c3c707ae16da879c1b321e606d2833c0df06b2419a977c493036d4bb60eb92eb8276193a974c53b0b054b9e09d85f708411b1e01a86c70c9e4b96003829c8dd31ba41c35163a2c6015a971c23d02154b86070832d22bd35ee0ba8d7a812b1404288820481270254049851ca5bf029c015422f845e00aa96ec3a5088e190296dc561060a14e428e52d98a5e0bf418a52d785f60c5296ac2e7058d46060399180a3d714f48f552d38eee18b2968c5f108154b3e13c893ca59b1d948138490a33714848cd52cb810e02b2964c52323294b1e2dd909e9e8702a404bc1eb012d3cf66fd8f43068a3cf2962c55f0955096607382588d1f04a434752c3880604928b3c1ed037103f607e9166a58301fc9604f6b8a7e3daa960c0c9013d4afe0ff851ca57b00d416c8feca5770ba403d529981064a625f2cbe517a5498e023901e841b038493142038406142410652b9808e195295bc3e50239454600f801b002a00948a852b58bde13a2959c49309d14ac680d8188a55f0bac16452ad866202ba079c10501e6061289ac081013d408e16982b899af04ac0b9902302350966094913519ad095612a82590b6d4aae342818aa553021406e80aea54f03b409247fb83ba3e0a3fbc7fb0fee01ea952c0870ed945c60239170a547005400d807aa543004c00c807aa2cb19648b2529f808605cc7f7428f851e0aba94ec047050e42327c2c2f508e63e121b7c13106dd4a6e044808b0a394a5e1fc9296820f00c40c586850d0e19b43278003020d1bfe21086ff04c947860ec91e0a5330d1405d46558062195294bc13f22414a5606e80ac869f0d3c1ad851ca2db0bcc8b646d385a20a1c15c829d0d821b4a949c0e9047a041202cc2f100b1193632692918d6a0972947c3b7084e172c1ef5135a26a041a1d3c3ab074e14e419e528d806a0b6c7f64d7b810602e23a5c74b1af605746c0525ba4b605a40ae8c1aa517145423f848524f202bc03881b704094a261f48c94a50f30b422d8c2ea50b49ec0ae9264a50702347df527b9956116c65452779a76057465a51f3a4a247ca632cc6519b6343c11f8c62a4e7032c62742858c660a12933c56b1991497e2d8859d05320f7a90dc23b02660412814c12919af039c08c4b938e3e1c22580c4b317252bfe23f848115fe2c0c25d8b009907497c6a482d91abd2c3e66b902919d51b0e09c813118d919567f68671020d0a160f68615161e48b43618c8324f6486c939813724ee499c6868cb501ae49f464a927f050a195434280f923163162940c085017d49fe11b823b23c631ca93ec13701d605cc91bd237030949de9338d3aa437151428a820524ba49dc0d685450a2a3e3c8dd81130222494490d527788fe12142a281b700e201d493b525b9942056c6124c838a2a15141048545190601c42ce925b0c49320e2a2859d0c4a320c02f925b24f7151493cc5150411320e2a28c48982b05a461a8c29185e305417181d7190548e6687816918453e3e01d803704151b0e2a2806500f231243614c83806a17dc02080cb1f31312628a85b308fe12142ce8209040a47d491c46c3859e01e4039922d161e15142ce86250a2a11fc24281ed0d86497493a8137041208147c781b7046e31240ae8cb5193a32940eb80d7006a111c057808518760f2c02082611955312609b82cf00e601b40328d3b1a0234940eb80d7006a31240578fbf065a03b46958c830ad6010c7fe4c4983ae0b3c0428c490796010469782619fda17dc1305277822a007c8dd80aea4eb343c0ae8c9e8d87145403c922d161e151423f848503da185410281b7046e49cc09b8635241234ec68682850d861ac47c452739a46499e31a9208a45b11fc24092669a5334a40ae8ca6961f11fc2a2859d0c4a2c3c1e585b3049614542428209040a485c0db80712376457c2d9859d049632fc6608cd5192e317c0b0823b245949c606d80cd189d2c3e2a2859d0c4a3e3c587526f888e0aba91cc24b036d3e3e28a85b308fe12142ce8209040a0cc41e98f8f049601e40db4b0f890211fc2a2859d0c6a138c66a8cc5197e332c2fb92390076075c16d8035027616c48dd83df246a32ec28a820924a208dc08882651f7e1acc0428c3f008203347f64b09961e2c22632d26f18ca08e4630526f847608f466e42618d66098291cccc1197e16cc23f859d196e092411c9238a4db3ff40238cc6a4d732fc660823b18bd49a6239917ea4cf18d427152659a56116c6975263865a02ba916c47f090248b44974cd783a2072c66b5261806a00cc66f525f85c20b7469f4c77831a31da92ed25d02ce057462e525d98ca0564650525b888e457a929d2530c95496606880d91859495e919898ea4ab193c325865b22cb19b48b252538cda042a924d249184a) (ReplayFast.packedGroup 6 0x2d4c2c2863b1f5a2d62848c7171f82438c316870b0b0a13bc848541b928218dc5ae863f16b218f45ad8b5f234e1dbc7e389f126122cf2a0cc1471d2d505e9848940a82b1754156833723be0e6aa09c2ff0ab2423a5a9d0b50c2e2d4c291849516b1125e2ea8496a82314941be86270ee61dbc3ba86dd1f8e191c18d843d08c2056c4a04ebb86ee3aea8bcc5890c2d31de8a28fbc838b071463b467b8cf61a448bc540f860a0e4c19a540d803e01bc08a540b8762403a61ed30b187a42d2a04c1491ffd501e0a491eca80b0a6408083e0a8070bf439753938b664e4a014c53f005103e60ae80f8a78b112c9e253858a6a4e129c0c539270144562969114982b04dc60a519d8b7a4672a00c07109d94ffe17e831a9e9b15147a653fd89a2417a9fdc1310ca91c36139827714c913ee383870d0b32401c27d826ca7f3149c25893f08a87150c19753f79f8e1c929fac53d26ed4fce5d29099171d46de26191c7236e4fc62a783790ad94fbe2a5856ca7db130c4ce53eb853212c483653e9948612ec523536f88964dba9f3c1e704cd3e8e2928fa2a697153c1bc934aa77f17b49df53e5987a185a9f1c4b126150a3614682aea2271ae47e39112a3cb17548f253e18cde1a3a9efc56106d54f762c99040a7b70df42928570a79b15342b653858abe4e12850c5d520be0ab425890a107b143de2b090f68eb304bc3ac42a78bb20f641ee82a72799444e889843ea7b3143c19e53d78c22156c0f3872e955706c455585d6a7ab18440f285270e5d4f4e0a28a28a7a305ec1be8460a79f2a848e3829908220f628e3c5bd238d4ebe2de93aea79b044c03d452b8b7a14ac24653cba796297c1398900a79709c413b892ca0a3105422e43e3a0a23d841f153c9a00e1ddc35e870b0762189c27a843ea78f10242f68f96a78b0edc21191caa7870df48d153c182924cda27cc14909f14efe161840e9b6b36d476b815b1d4d0efe4f3911713e10a8e1df8fc5054600aa9dec4bb0e854eee0f1821903f54ee697a909ea76f06c42eb833104054ed60a48a22a76709dc0fd53b19f4e42d29d7c4c3261d3d0e0f48f42a75b0afc14b539ba736469a9d5c6bf04dd4ea60668ffc8e7312ec25043a98e720ea47de53a78a9a3ef29d2cf9304b51aae0d091150d56090a8abc55b03ce455a9d1c0930299480e0a292030c4d4e8610c856ea73f05d47f7539d9efa1c6a9cdc76f0d72245a9b1c2ff26c5406e80d811ea733144410453278a6a3dca151d32705460a5a8dcc75d1e9e3df48dc53978ab2189a9cac53b041140de13c81e50a6240da983c22925ea4c1c8ca504da09a186a5f1c4c317c547a60e991e88e9309d43a4531d8a421cba98cc1b326324c729c9c59d08fe3e4c124421583ca086410a515d8466457271cc1591c71093e01d8039049d4e462689116a71f052c887843aa71b15841c98582a7170e4c9b99382a71307640e0538793224bf685a89888e934bf43a4531587264c529c2c4d10b054e0e29c839302ad4e061c9937f860a0ce207ec09301f9362e0b58d8aa6fb1c7c38a537b8b9e4de629e849aa6ef00f401d849aa6eb1b7418a510788fa441a5cbc4b5172d1ab63568768a6e7430c1b55371a53602c29b7c39108ed4db620885cca6d7052c0a289868b9b17ac2e68608a6d314fc19c53678b924c5a810d02125814d962f384aaa6c715743975361809a013c2574693837a1a4c33e533b8a964cea0c9c19303814d7e2a584bb0bba128a9aed01d030d4d6e25d85dd0bf54d662a7856ea6af0ddc96b53558b9a43fa9a9c72b0ec100a601482a3262d4d462a78ba4a69f153c9a4534d81b2335a9a5c521098615b29a4c3770ad91c6638c856c89f310fc27c8598a68f052451742138c5e1c7c109856f21bf06ec86f534582a23a329a1c6110e0e1c342cc900709f609ba99cc30526714d0601d803704054cfe0a2814b1309055e182833a81fb03f40ab41fb813614cc0fd533d82c23a2a7d1c54f1f454cee25d856ea6730e441b64aad8a422ab299bc2fd087d4cd694d80aea66714042878334a66315442b7532f8bce12b2995d32b1da1009e0118026a65b3a240b18d9ea65736cc0ad8e9ea65301743788386a64f013c160802aa64b038496553238966302a844c5110a2a146c844532189762fea98fc2eb26354c762758496a637477c2758f72a6334c5c03c82f10366125a98bc49b23be06ca83cd07909554c5618285391cbe430c19d44ff85fa13fc39790070e123012847cfbd0762423c3b753138e1610f2988c087016142be0f490aea61f409c38f848d03e215ba986c4b10add4c2e29485c10919432e17e90cb21690e6e1cf839aa613051c7e05153a2a6469a528c54d0a42469c2618a50a60f427c97dc75d09ee4bea1f1c14b0c5a18ac27b84f50b1e0f8a982c2eb05894c0e0108025029d41fe17e907ea603165c21f4dad813609f46d6504584fe078c10c8f69208a1a7634e8768a5ff4654801910aa18b08a413990c4922f08a41388916820f04c4083529f82564a7a37fc13b0dfd45ee070917aa0ef175483b52dd88e64b72977c1cf25214a76168929c9893140c6245189826646227a9c6111ea54bb617192ec99af03ac66b52c78bb64b1a945c50325154616095918481f304dc07c51b18ab246c2973c2e325cd4b8e09992e2a52704cc9495299819e4a628f9c03723e5)) (q (ReplayFast.packedGroup 6 0x3e742d990d320a6092c49994611a75434e2ce8f9d19aa34ec0b38c7320a70f2c6b64aa782e21854352847f0902138c99086411ace4c842388d6c82e31044352852308fe167486981711f3a485ca3991e318ca2c144998aa715ba278c2e0905282e3434c0b88299082251bc30a86a50b6211fc240848509061674271864128f20f74a3b8443233206daa3cc3d31ad951de291847f24162c142e093e5a7ca122a869c1710822434ca36d0190b3a3e748f894651fe207749aa50d38b661674869824aa33301e415750d382e20f4c208946f090211fc2718d6c82e31044a3786a50a4616cc2ce946d02e2170430b91990ec93bb628a8503090212148ac93931dda07020b8d46d082251bc35285230a2616cc23f850309022fec4ce854b28ea51dc5ff863d17d218743b287670e3e1a042b6837306fa116c5c78339013205c408090d2a8ef11fc24085f309c634eaa3ac47f04f62d5aa38c4110b6216741ef546d882251bc30a85b10b3a51b43208f9d28e251cea339158a8e3478c1ef546f8d4a16742588f9d264151b623f84810c7a138c20885b10b3a0f642348d6ea6cb4d9439e546b81ba01eaa34c22904ea090290ed21d1ad9519e0ed8fd0a8cb11fc240807300e2139aa1cc481090650e2990c4812642130c2598c08a64311fc240932117fd48f691e8d6ca4cf33549338cbaa8c708240da50f59f2645627c4cce70912350a589c2ef07b91aae00491828d4b2d94355847f17fa22dc45d8481180e1a946878cc11a0234ec0eb813701ae12d425b8f9a8d4b1a94589827104ea2a6c1428c108d4b11fc5fe8481180e1a9425a89a70c6643d2352c23719aa348c686813703a6035c7c486b30d4a089413b89aa8d57120423f84e317fa14545b286ab050a304429484b10a062b2452481e7040a066c9859027169a26aa941c0f525051aae258847f17fa121454d94490a5a4d5458985c518ca08a413881010d5543d687a8c10a47f48fc67e546184ea2522a2fc2f5157d2c3658b8b05096a2c32a2ec9af133a12d44d2545b89762912a2cc9a5135e12ec4d55457876e102a0a9c2f302a551562918fcaa88b1f0c13e883e9ee345747b85443876242da8e6c52f0b7612ec8e69060a3a316ec8e84ff58ac2013c02483051fe946c617d91b09eff17747bf54378ab246929b2c6452169135e26b9364a7930a04a27531d8502436495dc6ad04851fee01d87faa2ab012c027840e981f1d0c4a042338be208cc2db4301860210fa606c0af016614ec94d4bd7809e4aea5ccc30505424eb25b0c5450c492b160e99226934f2f5c4d38c0f16c22b147e08b9918192b16607870b0eea2b125ccc9a716c2052421e82fd23762e62876c27b21d944de31b898ea2270c141c8836aa17b09e40f28f5f8ab61a7a5facfdf0b26403a5f3c27b1ebd2b16316855b15892f261d893c9222609bc3b78b8589ee189a4c7c98f17912d3613d86bb0eca512ca1b498f95162fd48dd8b85131e0bf45a6814917cd2fde139814921792fc610c8fa297db11ec98e46b78d6e09b25f3d31328892be60f3826a863f03847c24317863e13c418b4abf890211fc2744a8ba26e14bc5c2852917ce14c45458f6d15f22afc5a68275045244dc2948be70a5e2e14a2a8bf117ee455c2f093fd17d944de5a6913717ee510c5fb8b4d0d3e079c55f469f8d3e515c2c59154a8af189c2c2869ea8ab1854a29c5670c8151462c28faca88b2fdc3ba9444a89f148c30c544d84f214c40f286bd0ece052430c858b04d9512e2c58618852312bc2568291260951260ee81b4a88f06d412454458c5a510e2ad8abea883153484f543f8bc6427a9dccf4f1f594bee043802aa17342e421e51418a52450235fc5970b1e1afc7d952f5a5ea4ee497d8618a87b176412754179f2612bca0b84aca1bf154429186170eca18bc10c871d21be3ee202ac66f0022015408253018c224c0287ec14b21fa50ee2cb843aa00742d40cd8765204e4c2a39ac2790e6a400c81a530182960bfc9b186bb0e124c048824fe58bbe3f929a4c54f269150e617582c6a86f051413651cf8bba473aa1ac63f135542a60bd90a896bb2d742b75433896a1d0a9a4c4c3269150c60fe80d303f14a460e7930a8cff4a4433f50a59fbe4292376c13901b21bb2a17d16f0a8e0cd2a16c5db234e45148e34fc182923f02a15c5e312e950a67d3862ca26f09ec4c750ad85864efc856913702463f628a6c62d0c5613dc8a6536383ce4d8a9a1d343087d509e3b99108a12b09ec0a2909f0b224252a12c4b31481508e1bf831f01a615c2a10c54d0c59507e2598760a6a74d4c38440f3826203caa0ec59704dd506e7ef8f7d1ea5505e17581dd09d9504639584a0a3a3177429184bb23a147a6291935f0daa185a8c6c6b304b92d7e2ed915296bb036c8f44b5ba34e0df47bd4b3d85d20b224a0c94116792d662f48608969315348c649f185320f624a0c9f116be50745ad85db12822d742dd8f55282d2c8611181d303aa17ea4a0cb5f283a2d6c2ed941b1692250459082fd0c6a2d642a69410a83b2d7c4a08b210c662d7482a875b0c762d6282ac52f0b1e161482a9040a23b3ebc88e862b0e16163c82050e38e261c447e38f4f2082163c3154b53884e113a4a0c9f11282051c5a98b5b16be176c8dd8b5d0b76439a5a9c9f11282051c3198b5d0e2e2d7c7e0870b0ece) (ReplayFast.packedGroup 6 0x5c613c8277136104860b886350241230695080ac88c7118c459c16502b63172455ccbb03e23302454c5150a060812452d1db055d1fe66128d25062634aa39acc1d197607cc65b4713842232e2386cc75187605dc64b44bf83b6070225cd1150d9e1d8c7b444b7996e32fc11c8cc088c73d6c62f439985ee2afa1a6c07300e22afa12fcd0b19ce07cc618417f839e074c66c41218a2a167409085b3049211fc2818205069a05fc58c8b0515ba278c39a8145126505fe23f839916d605fc12f439988fe3da413f875d19ba3df40d0891716ad0d365488a9f14ca2954538852925fd048609081710ace16942d9847f090a0d340db81b904a2485c0e181ed04b6348c6868d3b19aa0e5c09b86a30d6249fc12e434d8b66167412587f90076406409081710ace142c28a850308c6348c2c18d0d1a7618fc58681d3027a03b47df84b72006231c4658bf9182612e40f68209069a0e6404282cf1ace316420d93a88973048423f8f93153e07d461a8acd010a48fa25bc47f11663002231c5150b66167412587f9007640640b885b108fe140c240848507ae51240ee947304122afc07682f71f7e0f6431f80a908910e8e2d2859d0b0218221ccc2f30b661674125814106990e5e0e980d7044904860b8863b02410d3601d85150a0608240d680e100f50ca619482ae864f120424183fd0591048638684b102e2142c23f8503096e2ffc2dd8583064e048420882f308ea2fa41a691fb11550d361d0839927e50486258850302e2142c2c1870d08fe12dc5ff85bb09022fec2d285b102420e8c1738397073a2fa45d28b8f20c21d94372834d177205f6229840482430c9c258850302e2142c2c1847f096e2ffc386863f17d205f42fb84151772488409088ab0732114c68f417d82e212c4281850b08fe160c684846302fa22aa231c47f09022fec26084bf115222940b88567024e332c25c922682fb34641b9848108fe2fec26084bf115222940b88567018e03841d08ccb185e2e3c09b922702fa026c7f74327896e0c9c386417d88fe05c431f8be90b7612045fd84c1097e22a4452856702fa489c82390ee864f11fc0b884b10a06142c31f8be90b060dcc5ff85bb064e104451e84630e26191430d88b3a8ea2672231c46302f62672193c47f02e212c4281850b00f2160c24188b3055e0c9c91848b388fe16c42ce83df116612e454848b38a2a140c10281ad246912e623f8b5704f234bc2fb8d0e896f120438684b102e2142c23f85030b060dcc31f84b7082242d43b38647116612d45458a4d0972118a459c47f09022fbc2318a45097305eca2e44b782e212c4281850b0b0611fc24188b305da0abc19383292462120460488c1118a12e425b8d1b18623584685813b01a63e6a459c1710962140c285863f0b0612042418a97061e0e4c1ce82c711662eac85a875d1fbe11fc240945d17be501c5b448b386e6120425a88b317de132485a87670c8e117423085f7083633fc6898d1501ae4a7254bc1710962140c285858306e614a480c85b108fe120424284830b3a2e5c1ef8aa7152e00e491a8079072e42d48a881b50eca2aa436e809906360bec5d584b5174d2e5e5cb8ba0952f12c428181710a16160c2e08529203216c423f8481090a16741ef8039216a1d948138aa70336124401a82dd161a03b409e923528ba3bb40da8a971f264bc40e1828319de343c6128d011a5e0114069813b0bee3e6a776cfbf0a06120c55480a51edd2c3623f91591dda0942553c5030a2a08142ce85b308fe120454b8249161a09fc8154a97953a12d454b489588860aba3fcc63b02e11c360b8847f1802120460584b50c76304a352d22b196d06069328cc082e311fc24086a502e206049908633264630020c0c47f090a060411b870d1a461fe414281b919d608e469d47f982e22dac0b8870d030234ec13989b08e1b060411b9473242e478c632425f84e233720c0c18104be16cca1e9473090211fc271901902e21a9428a8503090a1674125824901da51240ee8fbf0c7a0a141048c4909ce02a45fc8b6b149e26c417a8ba302f605141be8e9084bf120423f84e302e218cc58c418182e216cc2ce81811632092c124825f035a05c428a88c9203216942d9850309021214686820903822b3412d923f01da02147df425f82e21a9454f8d0d04322b320c0cd3b1a4616cc23f8503090a120c2ce82850c4a06041258249272606d467e80790386011493783cb1a1a33546a48d6701ae04dc946918c83030a1456e870d126505fe60081a1153d05c6352848102e22a9c82984b128e6434c0bf863d0c0e22545f7854b0302478c11b946d1a8234642f9852326ca15bc2b681d301b6097c35992bd026e332a0c0cd190b6616741258c6d242e2bf411e8ce482ff414c55386070d4a434c82984b1154e17cc0b88523090234646658137030226943e687c911d6152c0bf93650ada15bc0c1c3812029060666585c10a4612040bd90b5148a1d942a590270e3e3ee424581d30902332c0c0817b0306098c3fc8a450d66152c95e856ca1a7414c553817108fe26748698be9147a05ec3038ccaa1a718f455350538d4a2a9c82990d30c7a05c4291847f28de51d45f4861d0ece191c8cc8a3ca8df1a94553905321a618f40b8848109662fbc85a87670c8e29148ccc17b08bd434e23f8481134a12cc4ce50538b3a)))) (q (q (ReplayFast.packedGroup 6 0x3e5c05a850b0a260db42018c791a060cc46664d03861e144c2818c1d06764b041e9865b27c2317a66fccc709023e5c1a88cd080ff32940078cdf00fd02f616a92ea80ff11fc2418cc905da0ca41578c1d061e00bc03f80c9013e196c32b8661017a340ca338cb9042232ea681c04119aa0b5c6798ccb079a317c65f813303ae193a679c04125da32fa66fc2b1194a02d4285851306e60dac0078ccd079211fc241896119be12c4178926f189625a266fc48112c611fc4b085a50b3a335425a860912cd331613c8618962716c423f84830b3a2c4c1574ca5801e054464b8ccd07a6317c0b08cc0990f2a7c01e850b0a2616c42d98481009e3e5c7d2904906da0f4c20180fe865311fc24182ed0651319e6ad83451aa1312e2e0852927c9021e23f8483010e0cc486792ac9883012c07a891498532a7c6664bef8c0e138a452c5b108fe120c2ce82f111492fae62f8c1d02d63302423c3d31999003e007884708d635125e5c2e9064d2f0e1f48cd6908f088400784691a891e9e2d285b10096013c20546ef81d6046a345c04921e10d660a0824b85e610da02bc47f09022faa007c0570be6003c125848108fe138c6a4868b2411092e2f98640801f18d46a18d45001e319c1e584491a82092c69f83590dde344a3a9c0ed1f7d1bbe0078c671a860f2c6a08d450892092c69f82df0a26140c19c830f0ea6159c2858481090604ec68180db03a60e3c37586ef0df61a9c20e822507ca07b422692af26e51d4e6a1800f18ce0f2c6a480571a8217dc689405780ae18ec02b8635131e35140078c671a860f2c2248d41049634fc1acc45b1989092e1c9845280af11fc240805709c63524904868b0c81015e02b812106b2092c66246b58b3a3e72125c4810c0e3504689813b049634fc16f80d908b61ea43d3901f13161d4c7e18fd480af015c1acc5a50b3a18240078c670796350a02bd1f128ca48043038d411a2604ec1258d3f05be340c69f80571a8a120424181d301b60d6462586b51f36011c0218d3d1ede321a35ac00f18ce00e401792611852485c04281111f7d0d6669f80db03a6003c633850b0a2602d40208f9b005e498461487fb23ea34f41b58ca5068a0524423424b827651946a2847f09020bd47c3824b0756139c69e8d0306b2077402382d5189649840668f9a80af003c6338d4300ae11241e58d4117de33145e1845b1a7e0cb435a8c28978b16042714bc380ae11fc2408bc3178a0b245e54bef80ae261423f897d090225fc164d0b50eba3d3c7ea812080af350c2d9847f090a1674142868b12f623e41648cc51a4a015c6148bef00e2511a5f7c00f18ce02cc1968d3f0796116c6a0468b998a0a140078c670d6a30a45b4868a94ab0cb497846b582d23492345cca502ba3492164c8f908fe25f424289250372068466f425d8c6a2612110c5b10b3a0f620d1c04917dd04160cd8a5480af07d4681400f9a8a015c0079243020a30a46628d4325c2340c06b8d13208e04cc1108d41252e321c07381a3021108860809470820b015c00781651989015e1258d12801f015c69f8d130266003c64380e7208e04147dc81a381ce010c69f8d13026600c424084830cd619c433b8fed059e0b4c69e92b70591003e02b8d3f1a2604cc018804b0d6a09743388fb91882312c020864b0d16088466f823d2526041465280e5001e068c48a8c2903e6340a48ac485090600dc97d422180ae34fc7dc80310d6a344c0998c4118960104325865904ba19c4025850b08fe140c24284830076340c1108237020a039400480e9005632940438c29013a07b4a248f931a92160c679856b04222452110cd030082344c099803108fe12141289217037233cc6a481ed0441310612e86710096344c0998d2b19be00ec9418ca501d231040824d2b84ba19c468180571a7e3ee435a804b1a2604cc018823d252604146528003001e4a0c32580370d1630a40f981a284bb015c69f8fb90062015c69f86b51a2604cc7f6804519e6000c689847f04ba094466f823d0f211ad616782df05a634ac6a0425d846e462202bc057194a03a46898133208e041433986b504960972829c08101a60272823cc411a25015e66280570196411a02bcd130496015c620c23b1a49092e0e98d0280af414c32d86a3049604042d9859d049a337c68981331a06310402b93251851015e01881f3013a4594400800b00ae192a620c5b10a2a140c2ce820725c20f82125c47f090a340c12581b904a207b46208cf3043e08448438c4a849704042d9859d0495414e68986b102660972823cd4520ce312a815c1d522e1400e336836e9f73036c6814f6f86c6100c1664f5b808a072c3254d2b864e34f268fc0cb01ae311a677c1db28bd30de25a84b3134d3006600817302ea30da62ec56f1f6e513a61dc47f090218f431f84e2980331e40bc8c3e97df00e42428483011a03bc0154be9a6d64d1c4754bab8d0606125d3cba516322b7413d8932974b2e94140827316d52e96a3089b0972f343c65f8167247247d46314b69a3ea017c965417182e2241a586d1e31fc12a5e54b8d4a94cb29946634b0586823e5a364c6c905c60b846ab46c98d92359a553c2d705aa359a54fc47f0906483254bcd5f093e33da532ccb9093e335252ac5290b824b3485a46a58d4a3352462c171153e241c13d8a7082e305c45b582831291) (q (ReplayFast.packedGroup 6 0x61c1cb847f0906003c17682af01020634618924b19da035c09c830f18a600bc24092c10422196c32b864f0cc22a9c582915a831b01fc0078397030e34f437d818f18620634685418f8df616c42ce83dd0b4a16cc2408cd104b64a549538404831b33ec00782ed096211fc24182af061e01fc0e38c532582084432d86571222242c40c86910cc206f46bd818d031e0644137939d091d020623f8483001e0e5c17682af061e16c42ce83dd030e01fc61780d10102196c32f86b10d4e108468486ff18a2098c026878d042233e237fc397001e0bb421085b10b3a0f7423f8483055e0c3c0c38c2f00fe0344040865f0d4e196c358804904c70e5c00782ed1a121bec67c81c700fe061c61785b10b3a0f7401e85a50b6611fc2428ce104b6098c8f180ed027a3bb4a2446fb85da11fc2408cef03b61a261d184e6884316c42ce800f072e0bb41ee847f09060abc1878187185e01fc06880810cb210840178d670d122a9c67c8ce11eb5020604f92c1010231440d18caa8d130e5c0c38c2f08422a9c6b38d4d008e01fc068802f08fe120c00782ed055e0c3c2d8859d07ba00f402686fb18a2037c0d18cab1a1202040ea809f1a56196c8f18689054d1bee068802f09021214960865b03821a260e18ce122e1108600784811f2e0d446b143979ac201fc6ac800f08fe120c28181870a260cec15782cf243204e41cb841d0df61a1c21084c9986205a4699442181b2062a1cbc07f1ab2003c23f84830a06061c289833b055e0b9417882cf00f201dc6b6839703ae346a1cbc421243211fc2428397005e1a240db8c23046e17dc37f4421808e353a1cbc3e50272036490c8fed0dfa10841cb8d4f24b617cc06c92192466482423b85671ec613061a08456872f353c1f283e92242323a0c3c07f001e0ca40c380d91ab1061e2d8859d030e0f721c3ccad02b231ba0c3c397001e0ca403f850b0a26061c0d18c4123ea013c3d3925106d60c3c1c38c5914ba337c4364387809e310469286c924320e1c3a984c10de21c041c78d571a96322c1f4841c898300fc23f84c9096a13043bf805c899300fc23f8481112e1e04264805c8ea711fc24084c30976225a1c3c04f1882349436492190ea61bc438084211aae31446a68345070d1d4e289850b009e0dac026803f1882349436485030902160c676805d0efa1e0c3c08d13152d0f5e0258752830f003c19483970d9201fc90c803d0b4a120424284830b3a18246708877114a0f5c904804b01da32d4015808518b230a40c38d0d271248fa452c8a5001d1be637c8cac90ef21dc65643d787ae493a452c3290a16140c2c148778df201fa1ebd20900fe003c2408c9515fe335c1f28fa4872f003c178839700ea47c431d8abe872f11fc241800f05e20abc187807f065248642408d6102720e5c7cb8fa506820f946ac82df070e403420e43979a9e358423f8483001e0bc4157830f114a01fc19492190b4a16c4240839718ea2afc27383d7195231048fa840b19160fa431c887698eb0b54023813900c6070c0ee91f5193600cc32883e507d24a5463a43979ac201fc00788a5065248641cb86f982ba34ca1ebc47f09022afc27385f30ace1daa1cbc14305aa011c03f813908fe120c00782f1055e0c3c194803d090212141eb86f9157e139c2f98567072e012c07692df1fe11be60e181dd1a7e338a1ebc2d5008e01fc09c847f0906003c17882af061e120437c8567071e1dac37585f30df613a41eb841d03860f941f4864f252a00cc63e46f985aa011c09c847f0902139c27181c303ba17cc21086f90dfa1bec3308fed230e2f0c0198c429a7f00cc80f4bc382ea4a621cbc76b1952352c5e18c8a84c711fc2408ce503e634641cb82630ace17cc2714d3d81ae03446104d2b9a4a192c32c809f18612a9e5538d4d05c63552692c13902563232689c56b188e0d146824cf3808e011467a4ce182722c3e09b8d188d1300cc0178c1e830f010403f800f090205d40c386830d1219848a583411f2e2c3c7f6803319c64a646704b0f83863f445874c2982ea4d746bd4b0981b249ca57fccb51abe32549a68a5d9ace4a246aa484783a646223accc9505ae3222339c48115fe2c2461b84c3160d0716075875881432afc31d84e680ff003c614800f00fe30fc4238c5f197e04cc664803108fe120c68982f1055e0c3c25884811976036c0e981c5157e139c30386311996229416f8c1d19e619cc65b9217046e519c65c80450c96196433680a100120422339c5150b6611fc281859d033608f4126820714c6312c52e41c5997e332462f8133090611fc17882af009200f42898503090a076c0ee8cb9196e47e40e28ccb07920cec042802b01ca04249778672838b011465d80db18be00c420882df114a33cc0e24d13999a335465f8c290b4a16741e48ccb0c1217dc285850324ce160c4d34d0386624aa2679c47f090a07b4a248734912b11fc24182f1112933461aa8f96961312045848afe80af015c4c74ca585ca225203fc00f194a334403f4cdf9abe0d146aa4cd189020d047cb847f0906331c1a28cc919a20bb454f8329055e307418792c10cb619bc66f83cd19963074064802f008233cc66a9467197632e40e380bd197d337e2d8859d18be0f743478c79252e325c8b08133197d01fe652800f00fe331c66f847f09060b9415784811f4a) (ReplayFast.packedGroup 6 0xca48ff8d3d014204c41c3838f25550e5e2c08bee871f01fc0078081079a0f248ff8d3d014204c4589830f0cda0e140858c23046e08f490b8c1e870f01fc0078081079a0f24083832923fe34f4050813116260c3c61a92ab070b19643368396820f0e14264838705da041a1c3c2e1070d041e1c7848f0142041c03f438f870a123c281800f01020f241e68b130a260cec03f80a1026200c418780871ab231041708d0b243a323c0ea838f008631ea264c00f01020f246b64385810211fc2408bef091e01fc05081310062003c04083c905de11fc24085670c0e13a403180710386076c1c28f9719e61324327865705a6356232bc00f01020f246a744c9891e003c04083c9079a2c4c18786eb070e0e3c1698d4e891f01fc06c80d71a0d0e16007808107920f34589830f0682123c37583851ab1123e281800f01020f241e68b130a260cec285848f25020daa247c503001e02041e483cd1626144c19d82ef007a142c2408fa524220c9c1f2836d010a3efc0728c8f00fe0284098916a884302040078481091e33442108ca6891f31349088c548843120466890671aa1107e65a8c5920ce35ba0c6c0d106de44ac0c64387801e02041e48d588143003c04083cd079231ba043c00f01020f241e6838700fd0206050807f001e020454f847f0906021c17882af0662496418783d324de225425884810842355c6368c2f1a3233e4684803102ca074c022848f248a107c1698d4d1f2e0d8c0a88c86891f262462589908843003c040808705e201fc23f8483055e0cc41e99249001e020454f8087112a12c403f847f0842312c4c4848f09911086241847f001e020404382f124de225454f807f13221084264c45b1a0d123e03f800f01022a7c23f8483010e0bc4157833124b20c3c44a84810f5e26243d5924508b6345c61681d3083e0b542098d4b12e23e5c1b18403189e322c0bb88e0884301fc0078081153e11fc241808705e20abc1989259061e49bc44a84810f8a1f044c8924508b6345c61681d3083e0b542098d4b12ee3e5c1b18403189e322c0bb88e88143003c23f808705e212040ed80a0883f003c0408a9f00fe0f4c3618c6b0c96059432c809f001219521cbc6ab013d098e3258659031b056c89a418782b21322043c00f01022a7c364807f08fe120c6708263030e021c6b38d5f186a493406c83d3066231cc157803105ca355402386510c9629743368c4106de32d2043c00f0102098c0c3807f19c22a7c364847f09060f4c0438d191a2e308c631845b01b20cc401882af05ca345402386510c960fa43368c8106de310464f4087801e020454f83d3031a098c0c385a50b3a182403f8ce10d92021c0208421083e116c6168d03189d021e040800f07a62a7c03f848f1aae31b461780d9010e0e5c325900324f5123e040800f07a62a7c03f85f7091e116c6358c2d0662021c954924124f62c24264c0e90ca9123e040800f07a62a7c03f8397131e03645848443255230b20c6c5a50b3a1824285847f0a0612040188c6d0bee160c0c64421801e020413181870b4a1674304847f0902010420f85f7131e227c457863f186d107e6178d0318a10e5e040807f001e192c02e866d0e024b9c6368c2f06de021c655426384c60bb60ea81d719fd098e69181d31a19061e0c3807f01a2003c0408a9f0d92098c17683d3020e31ca176c07f001e05941e98c7284c7020403f800f05da098c0b283d318c5098e0078081153e0bb40c3807f01a200bc2d2859d0c123384364826324c63452176c18700fe16942ce860919c2003c0408a9f0d920bb41cb83d318d90e5e03f80d1005e003c23f84830bee263c65283d32022011c63442ed830e01fc068802f0b4a16743048ce1001e020454f86c902ca098c17685f70f7a407a176c2ed1a99098e23f848305ca0abc2219256830f01fc670800f01022a7c3648481248a49340c38c6b04c634640eb82ed1a9a3e94201918519190bb60eb807f02ca0344017847f090a011c8b8864b0cb619b48c1810b25c6002411b8ce522ce0272131c07f001e020454f924d030e31ac0b2924508b203440178ce10d9200f422d8d170bee075c13182ed1a96011c325805d0cda1c0428585130d1e107c64583e500964a0c1b5844e85db01fc00784811f4a100c8c28c8a84c701fc0b2800f01022a7c92280d10132120493d82631a963e5c1b18c8684c703a495c4187801e0f4c040c07f030e132404041918bee075c808418f88fe12045e2418d915a30dc44d40bf88fe12043448abe8103342c0c6807f010204e423f8483001e0e5c17682af061e061c24080d7037a063c06f8cd1154e06446798c31005e193c32d809f00fa02fa0c8c18d0902003c1cb818f19a22a9c2d8859d05da0f740d181bd00fe035c040813908fe120c157830f030e1ad46188191008e1ebc3d987bd096a35520c8c02f08fe028c32781ed03e6196c7c991351935063e007839705da06340de807f01ae020409c847f09060abc1878187031e1084618819104c5108623f848305da0abc240804700821ebc3d98c4d18b212cc7cb83930f71098e017847f0c9e028c32d81ed03e64b047c98c42837b07540e98d228323003c2408aa705c63e5c1a88d6e831f01fc06b818d010204e423f8483001e0e5c17682af061e061c676924b186200bc0c78cfd188a0b8c810418f80fe))) (q (q (ReplayFast.packedGroup 6 0x170c8cb875d1efa1bea188c37d0a4600ec01e87730ede1c7c322856d0ae21ef425892b32682208c10c880885cb00b400b854d007200f41728a8b251e21d43bf888485cb005c14dc5bb051b465c127d1bd0eb900b601c8037007a093c1ed86ff007200f412783db082200b481980170a9a00ec43285bb051a50b425892b310c1093e01680170a461534221879510be3f3c0a48844805b005c016824f0b72465a127c02d002e148c2a6824f0efe465c2dd85c11112221c34887a1100e0a0c30e424f8f1a00e401e90610b76170c43f88350536093a016c02d06221e343bd82e5002e15343bf8051106d1dee3ae8f4f234e005a188c75d1e9e005c2ec85cb234e20f2016c311005a1dec3ae8f4f002e1ece8d387ba8ef71d747ef93090fa61d747ef93091efa442c3ec46fba2162122188c75d1efa2084885884a805b1d747a78017007200f49479025075e00b49d38872805b1d747ef9040802f00b4188883b0b86209400b90610eba3df4885884e862300b481789a70b76176c412855b002e3ea4830429b8b6a4092016c535104e014437d80170a5e00b4188880305362132188d0171ff10a6e23d855b0a5e18340f187b3206e1d9441790270d361cbc13f81a11eb20c440fe402d802e14bc016877b102a1ff44118817058a09fc7b481a103ca08a43b28763204e1a6c354870f1eb244540fc943128d2090c14d81d702662c847cd4827806e00ec3a0481da51e214237dc5c10b862292162c039007a176c2f18827251e207a00bc05110c6005c418853510c214a440d92ff1089005e00b84ef0a52229429a88230c5a1dbc35c910b1099005e01b803d2702005c4198fcb106d005e2e180172392207200bc037007a4e0401c85db0bc6178437d928f002e01b4162887b09af157c26b486380a2218c41d803b1ed62264294889e915f079c7af48ad84f21a7a37dc037007a21949c086fa914b14d441c481d806e00f48978627103615649c0881c913f209497f884e91373eb444bcfa7232d22567be8f4f229921de3b9871f279921be4078053101120662a6856e8d2300ec01e86908f7b170483047b984fa1eea3d9cf690c3209e4417478d807200f41db842307bd1e0e45084c311691e062a6877f85fa423a146c5db007200f41ed828d0822217463b85f88efb50dc7d390d48eb33d4460194368ea7163c7d64701a37e15b237dc6fb117a00ec7b5889d0a5221bc7e588888dff11d419b46fb80d200e401b803d00da174422383db07c20cdc1db91688a6b00ec01e85d50a6a126a364cffb09fa43f2361c52f20fd1ac60bc8e628d573b1c11f8ed68d4f166c2d383e08d2747bc21d46918b924302345cd811c32056c7044689826e38d233ec84d00a6214a33cc5bb23a50b9643f902f10690a3601c803d08460f6a02ac5231fad014e2e793f480a31764816400585ca0a32001c051000e0014001800100a608fc0b580552381087e108821e8cbf05cc095923687830f041e785b68843108432f89490b9619b64a286638bb6189c2ad890a8cbf1dbc32285d50caf42d449f44c9a15624ea247d117128110862e88946883f130c2a685290bb63eb43b992c716be409c8e24397865a1122050c0a1001d0e3e9388c47019e341a1c3c07f064e0e1c03f818b003e0834666438780fe062c1778c3f019a32ea19dc00f25c2028614c859d01410ca61a88086864f332406d8cba85df00dc24284830d150b5e2d285b105ae102a0c5c18b01a601fc65d4221801e0a6411042d785ce48820c6d25f001d062e03f8c1c820f0d5404340a18b620f82043c48109064b52040c693023101fe06b80d91a3e34f46838085041a342a007c00f00fe020469e8329091d020603f800f01020f341e4808723fe140c589851306760284098847f090a062c08381c305da0e1c32d866f021608dc0db83852415062e04380a1001e02041e483cd16260c3c03f818b031a30cc9088c2a831701fc0078081079a0f2404391ff031619e42818b130a260cec050830f0902108416b80e70d1e05dc33892290cba0f949608fa518550b5e007808105de0b5c6a8832719210b5e9088c89252e329a083c07f001e02041e683c9010e47fc0c585031626144c19d80a1026200c418780470562192c16b8107031a0e1c32d866f0d1e0e1465a8d6f252e1d621c3c07f001e02041e483cd16260c3c05085030a260cec083818d23fe4b0420f838588fe12041cb410788fe12041cb8c34810f003c04080a100fe0ca40838c41070e0dbc33880870316198c1e482ef064e353c023813f009604c4018803d1ab20b4c5e18fed18a6070ca354107801e0ca403f80a1026200c404083c9020e19c46ac8d0b191e010c6b492111a9e0b4c7f681d31a35041e083807f014204c4018800f01020f246ac8d0b191e010c073868f1ad204240bd9211046e353c16983851fda19f4814438588fe12140e181cd036e339a0c5c00f0102028403f866d06de0f241e68b13061e0e14347818b070e31046474387801e02041e48cac8317020460d8c19252e30ca083c07f014204c4018800f01020f241e68b13061e041c1948d3d23fe0e1c1c7818b0d0a1a1c1c28c21205630aa0c5c07f001e02041e683c9020e0ca48ff8d3d014204c40c5438f870e041c007808107920f3458984811f2e3e941c98391084e015a1c3c07f001e02041e683c9020e) (ReplayFast.packedGroup 6 0x24005808084d7052413545918b2218cc349426b8eea1af4134859704d51a4e2c88775284244a431a89a68b231dd489485910ece18ac316858509de156c30b8aca8b231dd4a1087670b2220fc7ed862b0c5a1614277855b0c2e1a4a41fc77522491a4e5638ab5200a2ada2c8c7750c5a1dd43b384ef1586446c315426b8d2609ac2c88b84907b04ec326478d82921e3240fc2fd23ae41820dfc3b70245054e0ec81928247445c7e981db037e0b0c2f7856326c2207c20293bf024604fc409815306e100562978283002a3d7241dc45d26fa15b241cc219266120de3079402906b045401281b2852f103414b48338a4644e49d344918a521242418c1a90f060f6218cc02f006a0bec2928377063120be3b08fc3209d20b62e190e8905309ec3bd48278b8608a498e44918b8212421ebc0d70cbd004e00983d682a7004c0a9482580264a0a411c01317ad20860098f70903f004c856481d80265052153c013054d206e00990f68547004c1514817802645721cdc013073508be009822e902b004c554481380263f62407c0131f891036009840c9017004c7df480980263e0a015c013005501ee009807a900f07d47fe480583ea07c46d84803a0b610ea376c2df0dd91ffe29693ae843f033410f465f81d6197a05ec04701791ff62f18bc88fcb14849a447d98c1e4d8a3d0c5610f411e6628c879880a70ddc02940bf85ea02fa3e9c53119890a4628782908467121411947cb8b864f2235fc55b0d7d14d62dd91e8876703a429a400383ee000a180c3b306010ef61de93ac8f870ef45cc47bb8bb243fa124c5d904911a461db86908f7301fc93e47b78bb246723d9c521261d1eb62f190968f430c149c547998a1242223a4c5c30e911e562de8aac813f00d494e40178a4a4d5a006c3130d8e196c04f8001001a005a3c6c27b20991e2e32286b90452465427982668f07004c15683bb081a3f14054833c8ef7051457c47699f2a0f023a0c1751ba51bfe0a586fba21e3fea27fc14b271e443c87084fe8dcf469c81c8aa08d971404283836a8d23013c02584270bd2102a33ec3e91e79199e73d83451cfd15166fe8e8502ee3bca1b2c39120ca0da48c5917286bf0d941af851c8a6b058490d424d8bb2093228fc6e70e8913fe2c78597222218aa24cc22d093113b60fa816320a512662f8911884c700bc131411b82e6046a15cc6670d9602ec00682b886230a1c168829e82fb17c40be406d80e601c4275406b85b20b8479940698a42177c20a91b680cf177c20a91c680a70bec2a7834680a312ec9af935b0bf215bc9e681c705be04ec06d865080770df48218fdf0e22414201bc15b006d00e635e90070e161da421f84f10c3900de01780d1253d005e01a831305b24232009c0510025005634d87650c39004e00b882d10b2079c02988c900ce09d411480131172148c3e591950eba3df413681491121004e0338017006e00ec3a0881300a6232413f8039002a004c3e58535114e06840aa8e9a80cf005c421405380a6005c4538633118618d445c84c3105a01ac03684ed00a2210c03393411025019e01d821903423bf2016c60f09fd005e9a08017005a12640338069062200b400b82190c66269a188c02d00a2005c188863310790c4600b802d06221266319880a862300b400b83110076068431987b91df10c4602986331139005e035806900da00b402985f309da176c0288067002e00e401d8499062208649a0886f10061ffc2de84c3058a454c11c823b1c5912662ed806900ce213c41d82c504e61eda188c02d00a6176c0288067002e294433e8839058a09cc3d6402d80a2005c016883e807b401c3bb9420805b00f401680390076389c77c823b1ded00f600b8069116a1a44033402d802e01a445a80670d22005c03488b5005a22f48df8311002e01a445a80670ab615bc01e87828623005c03488b50a4e151201ec5d5007900b60168310807b00ec01e93770932147c986402d802e01a445a80670ab600e401e928f0b96220c9d387730e3e1bec450802d0f86222c0af83a88df700ec01e92b326ee12c428f88188623005c3e1801700d222d4033801706221a4610c8545a682203a188c017006e00ec1018db3101e09dc42940698c76005c31a806700d2014441f88bd0bb60b144294069802e18d40348545002e0c422a2c051107d0c4611b9444858b08a48ab4069802e18d401b803b0e82203a033c051002e20a403386351049019e40a80171052014c411860d00d2019c035806d0a9a148416281a10ffa483c188806700da01ac034920f0a8a2084029882308f646ec7c7881b03c213fc40b431184e6205a162c01710520b149a087fc858b00dc01d91bb103636b43c5402d8a4200e401e856f091238c200bc017007200f401683110eba3d3c16293a710ba4a3c8d38864858b1a442e083110eba3d3c00b8523058a1bec37f884b04f63fe237fc3110eba3d3c00b93a71fbe00e401e8fc1234e207442446fba74e00e401e8799251e1eca162c3110eba3d3c00b82c51f591a4601d8f6b06221d747ef88870f5a4c243f24311805a005c291854d0076465c85a85c306221dcc38f86911ed61eb4529884c8d2300ec01e881b10c220c495985d709624e844024311802e0b96a289196805b00b400b85670c2a190417280170a9a0c449d38039007a4a3c40f902f106a)) (q (ReplayFast.packedGroup 6 0x337e66f8dbb02b63ac266fc15d19c931be0a8868a8523478414843358a06144c19a4c6d8a06144c19e4b8997123b9255ac80f156a0a5a634c1611d2908be1178f9098b345bc1b646af80861aba60dc1171ca5305e73581731d452b066368c6f1dee0744789474b99be3162345c74b0d162b046c58e029167003c6348c63026e027a32acee7197e195462f446388c630744598c1702b2306a662ccc518f533960b48d9899c736a40b18e9499c3249c4c88275127924be4d6894504ea24ba66cd2111221335e46b837d11bd334609b8f988417140c28a820a994b36940b18e9097df140c93c4bc59c6e05647564b899da215ac76e45078a0e43424d0c5012731265626184bb17110ba62b382e892973bbc6528eb8913f2fbc5e248998ace226444f837912950ba64ca89a085970ba41654cc582f62f5a654c14120e932960ac8e4291db14842de88ed238d080610092be852f0a5c015423d8c0e326a11cc23d1c26385c11c8e188cab04cc32a4c9f8b86513a64dc2f71fd5324e83682f718851abe02386ae978b2f146ff812d1c2d2a562618a9498db31bc6364c918ace12042719266990f3b0c0b98e868e6b1a9439a88629843003c1018c211a0234340fb8cd898f731ec51d84bb146d31f6182836a80d70b4c0354c7b8986509232cc0830cb131de0e981c71d951a3e8f091e504a1042e347810a8d57010c3554c759bb605dc7284c4389d6138c0ee9378985700d406c8c4297c7035c5f146c59856387211fc6c517c5042e11f810a97df04c45f74c71839a074c76346c581b61b12637c1d5039a074c62e8efe98db31746224c6b832e06e424285b698bb070c8f38b04988b073c0eb8efc98870b6480f4c2d83e2218a615ce150ad63892355c0450082372211fcc2b1cce08fc737423d8d5608ec11e8ec8985708ec11e8e68985306ac0154c238062494a344ca530d112f5e5eb898e978b04cc09881291cb503265e28de30192367a60ccc19184603540678d74984736940648de89833034406c80cb1af12fbe09b812b1c012f9e02480dd00f52f8e7698e2b1be12f5e25d8be29793184c3204bc581a2032c6bb4bab85ee10da5ccc5230b763172445d0350b82453a362c0cd1bd11abe0208dd08ceb07cc445411d819a034c6ba40e781ce047232cc0bb0cc22eaa130c03504ca1abc35986c125ca3fb204ec2e304c1000632c800101390ff607083ac86df45fc90282f307bd0a7629c940e84b315040c3c5c91ee5001e6698b990a2e141430984591aba116c6b28d6b08920f241878d4706720b640038d53050e0a74362867506de2f12003cd5d05b20c3c06c825907fa181c6b88d2103ae001c65980f581ea44ca003c13106de061c33880070d9a0a7212cc259178b05446594259992605640b9825897333574638845b1aca0f2c6b543fd85d20ff409fc13f086d2e16281851306712c866d381631d252c4e6d58e9702c63b8a584c5d9048a16da582cb05161207540e38f0896132c1478281cb1e252c160e481d703a63c1a05cc185203a02e2195c4670656213a2e7c5cf0a7a4c7c836474b8d1605a43a54aff8bda102a565d0f923492b1e04d831c9587379474681791cb92b060b081631af91a2e818868a8013084400446b1956e1ac40b98dd4956f3a5c3588dec801b0b640064ab5854200aa2aec53103c6182c17f855d156a1cbc3848765201e16248774ab58b26161c8ea4aad9f4e43ba554c80f0671099e13c81e50a62512c1334aa78976473a439c873286d1bfe17e86fe953f149438f86dd062a4fac2b64a978bb212042f7805a952311fc2a0851c915b07944564a8f8a6242f2545c3b7084a0f7a541c0ef22651cce307837d05fa15c439e8fc727ba1cca539c1ff032b06540d94a6b85be0712529c135027204ec70b49bb8a1a145c1b549118a26142c1b548fd80624952401c80325291ac60ba86b09193375c74481771c99045e08b903d02e605dc6ee48c3829227ca45ecbe913f122e645c88df276a27b245cc8b9127a051c59d48b9828a052c4bd48b5860a158c1b548a78e22117a452c8370e11222602681db00f509ae0a48273262609aa3c5c6dd1f8e191c3c54197832e06e2402c805111122860b581691c45227e1be837512c922762a9802c913326344a8837712bd22466de8e3d02ca3b8a0fbc1f71117122443148899e0207cc6db402d84ee00b2443c035006600bc6d7488582920ea2441c12700f519ee0a4867a90ff4a84951815490f739540bb8dde805b0794299802c899f122416e84ce90eb13c42c4843890e71dd43238f7690c729ac43189ba90df09cc16248639506218c5484865829642423c5c2fd0a4a0df43c5843c8c573f0438587670c55218e47e814717ce443c54791bb281229ca430c4610ebe187242fc5b707b20a6400743e78bbe1ca4387910709420f9c2fc485d865e174c280941690a70bf41be885290b316f4367848d03360922429c14702f63de421e45738a4a0df42b9485181323dd2391c7230635213e03b90c6909b14941be93ee909714bc8d490429093225c9d34845a14a1d72421c4d1264d20fe1148aec9077154c2a68ac0900712648f1478b88c2056c9ff46bd84ea1e2a349c54f06f220ea33dd0a30b2119962c2858f100518ae30e861b09de161432440818b2218ac316870b223d002e0eb92908013071c33d86650172) (ReplayFast.packedGroup 6 0xa4e14982cc94b30a041418a5895d714c47d848318b9610bc2218f6b055a20c253fcaeb04fa29fa378cb170b86304a1c6c6f1071910fe7ef8f7d180900b617e802d04ee10fa476c4c311d910fe2c3843e94c709cc13b8a629c4316ec2fc4b378bb6178c59b4e138b76465a27cc5bb0bbe08a427c90d89c23176c4374e0d97022f447b68a86887f164c2c68595087d38267b590a103521e0a701cfa72259380625891e489f31d747ef87630c1613e23c1c5470f0513e61d884f8802b079400a48978b76225a6ffc2811bfb09ec5694df982921adc278843c9bdf14fc6f746b78c321d747ef8149087a10ec27e85970d6d37d608880fe8403151c100833889f7158c997443f89f610fa361c5c30d8537c61dc90c89bdf0ab42ea93168dd3033c374914a9bd3130c88a4de78c6a2d2a3fec2290ff9378e261885889f7184427d4de187624f0244ec47d1139217e2d2885e89b3157c2f784d925d20b9c9624ddf89762e626edc5230b7651026ebc2991115374e2f385c92365360e6c1815d02c238926c1ce1102ce3a62684ceb51a123b925f2d25d19812be6277861c914344bc7b08fb291233fd4928481390262242412d12f1ec22be2409c8a11b56059c6c1429790260a5a128c82504a23bfc0e68f1297af263c5eb8be4814700bc0e981f5014509460ea8250970b003c14c8b849ba32fbc584820290bf16742d985b110bd373e03b806f0755028e06d80a306fa3ff2403c1d3100d372e26f84dd00f508ee07f802a81d303a411d40a381b6074c0514dc98bd6016a423cf171bea0844786423b8476211a6e1c32d000e0cca6dec5090a22160a32cc1750cb133860ba81731b9919c66cb8eaf03ea3a8213fc67119c209fa6d9c7710e1e1dcc81384c30f6e16d49e74db182923ac26d6c4c30f6d338633882810506296a546cdad151a0a0c13d8a68951b2a3413b8b4e990f33846438ce104f60a0456a454189a6173224dc541093536be0d387ba9b5b264496788fa8d5b090c356861884ff249c13f88fa8ce32a344c8827d15f519762e182290d6d0f5e0708dad25e10ece481841511ed03ce0a8845107ae34f494a8f311e3a3b047798e471e46035c07483b3047619c4079865d02ea13b46fe918b1b8536b6858832287af05442288d3d1e3a3b0477983d71d0936a606c865e9b4f04e40958e808b4f169c1ec4da5928e24c413889049b3f250c4d4827912010ba625882e89b174f2c4a14d81a79629b413e8ad69aff148c29389049afb2a3c47b4b19974a2b7413d8b188c0b18142ff85b696232c4449689a904ea250a43bc877284135ee070915e9af301cca00483b94da09fc56b405b8bb2016a316c83b0c59295e1418a569aef09e413f891c8bf7176c8da85fa96672cec5998b1f0f022d2a6bac54d075135c611693550bd64e92382c6b90c8a099a267cf2d1dc2116c79343a18e0a3bca1cec3a1073a01ea0e8c1d1099d2ad60f4802a8e0b3d1c22d8f488cb3032c32c457f85fe1c149cb433f8af215fa045d0c301624bc4045836c81fb21ec19f80fc801337e478c8f0f001239fa0b2c0a91569057e0b28e231b56057c74b416582ca383c0ad8d8282cb05940ac8d9a9acb1dc43548773204e06847ac9405048515fe2bf851c9ac30bdc17985829abb003c16e82d11aa9118e00d80190092012c0a784630e1a1e126add00725a51d7e0bd875f08bd21d630e88750c351d7e3af90d89aa73ebc7ea4d518a724e326a4d0350a521f643b24d479f923d9c30d4d178a463f9a55bc6071a2d21ee282851706711b4606f8c1a85771b4415d4143828621ec55b4d4584a63f4a695ccd318af32cc0ba8c5699b34fa4525425183a2075c58282511ded046e095818481d703ac08d4a71843229c2174c4ab05d1003606a800c8ddb116c37646b18ba234aa344c1310d11050e0a186b0911714a444548398a4e20e208dc12b0235311629193f0843f071c10f412999b22b02073c12901cd20960e98c44877b0124412430b86160ef2109c5510425350e292942284c70344131441f8b7e107a62ec54b239909a60ad8c30807b00f41344ac18a26142c1b6471998ba2b02246c719091931c62ea918e839f31c476281cf1d9d2c0603881b4932b265458048199f5a3ed440c4d41826e04ac7384d3f9d123a642b58e909a7b3cc4760815d1de531a669e8c691c4205747064c699a7a059c6344d3d9c763b840ac8eb09a6b3b0472381591de534ae8dd8b612261348669a815d195d0c3618680969a3f464c2b84d198a42149c4314d079bc2084474e4b8d9a0e3bca580cb011719055607781549a2f0bdc98d84e2893706a424d4c87969e09cc57d468d990e3bd20d2c68d03490476291852512ad032608e80c888df11bc1d24c17982e3b52147c005051e0daa600c3cd066d1c36600870c8e271c4c61f411d81ae0472689c54704112f8e28093d8847f2f8c11f4cef819a33ba0bccdef1d3205e47324ce392ae0ddc4b44cdf99be338c7704d0982ba056471f443780ca018421b4c759bce31d40ba81731b9d306e17983ac9193077484e474191921d040ba81731b951d066f181791cb1045e60d81170e8240f2683cec102e63a12681cdf302ba377267ec4a904b533e619c844899cb0c14834416b82d633946bf81691c5d05ae7688d9f02d63852677c12d001133960b281671b650a467b5829120d1))))) (q (q (q (ReplayFast.packedGroup 6 0x32fc0968c7887f704ac09b8c8087bb0bf485c413f87f204fa1eac031093211421e7c40d07b903ee2d780fb27450f268dd8e2484fb09f44f0438b87ea4f7a1b1cd8f265507ce0f98db4827f358409f435da4922faa186c281050626ca185c0210032007c0f5881a85c305244fa42af95f23792152ce4f02ee3762147c2d105b63532129c28104f62742128c251110605740b38e0484a33b4471781591d3d08ee0388075244508e60b2844881c7038c4fa41e984a22c840b4815d1b2d077e0358448839f17c412d419980ee20d20bcc40d1979055e1018f430411047e2a3839502ae0f4c9bf40e3829228aa018c03108a102ee4d38a1b0176291a06ec5f7134d02ee4ee89f309f228a203ec2c315fd01ae9c083d3270500c6018815119be2e2434583b723c6114c035836325a101ae229815100621a2c1db8cdf1712478c035835125a101ae01880c901ba114c0a8868b076e18d466f8b8923c60f3c1e9830b2376188431183410c260f940718ca500d601f4386874118ea00d416c92d108020d7415e82c30b9e0ffc83a851d188631ac129812703321c6435580bb0ad605e40bd88b903be3afa05dc741019236040e7900b19c237fa03ec0c908a60edc8f1815119be0f4c18583410c264b4420082bd0586173c6218c6b05c21c64443807d24b61cd203ec401009e0edc8f183e507fe41d44108253024e01f435586430cc219dc05d811f097e3732035c613050a3dd4186879903d2013c1ff8235005500c606e815100620fec634403182a2037422986350ba2295c1ea8a530d12111c311918b0682184c11f828f07ea0fe41e4812907e21abc44f803103da02cc058937100e200842b181c1213a4c6455b8b0507163424035823b201619347cd82390bea05ec2674031913e1abc11f81510ba23514018428f8ba20edc309818d07be0a3c05980b126e201cc03880230042158c98c82ae851f06342e883b70c26095414740318d12324c55b8d0900d608ec38c8bd717a600c40bd8c3714710a3e2e883b707be0a14928918b0c260f3c99a929b00e60a3c152882087ab111c712828507a60c2c1e586230ba20edc30983d4899f29244e489dd10de27ca1ead1e324a20f3c94d8820879f0d8496840dd81ba054466f80dd02a20b5e224868b07a6114c9c086408477342466286c481bb054411d842907ea114c320856105ae0374070812906d626ec182844918d20f3c62c42d785ae31a41e68115053a48ba11dc15108a619041ea83b7047601cc038806f01c21bb42588abf14d631a42f8840b05620b0c58584e9099e175445c8ca320e929ae07080dd00de01c4039815107aa0edc224832501564f7c1aa8401058629ac83b84e88ddb15846a892e90892389463443d5a3c6100c63482d788920c94196918b27bd08ee22986411122159c2b08341076e054416b84b10b0215ec606840b05620d8c1ae82c3057e2c2c11d84cf11723a347578dd91c9e3ab40bb86ec84770edc0a8844928e629ac28e929b2162208440b81e907aa08ea535c3e5187229aa585cb19228e250413d8273161530362b085a30b4a10048c58c7d18190b5e44885611aa202cc057853b25d2008400f808905ae0d4440d85a3081517f62ed91b50bf9294e5298d5a99fb478c2f88fe0997b0ab42ea83de9563373c08a4a7194e22ac2389c713197532161db8dc494d738ac6518c851a6229ac69644bf897e05a40ae8d84897f361c0b18e4a895312a425f4c5987ee32a25e2cdcb20bd07ce5e281f31b412f160ae81691b21294e7038167267907ce0b18e8a839f073c6d18ec903e63ff2018c0311106294c7fe40319da238640188ffc867f159c7738ffd197a32ec19f4b8987961a2a545ccfd1f39167e2cd859f08110fee8dd8f4d1c490fce1fd83f294c739040ac8eb685cf037c1734a57865a0ff41069205109e007c08a8a8a885b398c76a8edb1d9a33bc6f642e185c210b47a282dd1e69294e01880351c35220e6ca8e888d13360c5e242e185be0b82099c68914a604ca04ac09518b11e2e70a8ede806700c40198e2886ab298c3c58a5684a33b7c6dc8eae83bf013c0dc84e3000a221c12881df11061942173c35505cd1b1669f86c502c22e22099ced9026604dc70f42e185b20b8479c442d85b60b8c79b442b885a10ac03d418789a6061a5e2cbc51db9385671c8eae9c17496c6604db982b636e2703ce0702ba385a6ffce8d08b63aba6cac1611c2932966ff8ca502ba05a46ca4dff9b6e3ab40ad8edc9b07360c0ae81671c15360e74881611c3934266c18d089b8b478c1e584089acb0b7c3284d5b9d4e38cc0ac8ed695f337140ac8dd8875737fc57942e785ce0eaa296cf2f07d239da0d0c1a10a5a07f2453d0a5114d2b6e53d809b16dd2a962e28d648cf33f9433c875109e24fda53fcd5b27cd21162588c4485971044304429385960a4a324c6490762211252bc27b14ad209656c882502922bc2537c5c9234d209656c8b15154a09ec412464995f2192252cca5914fd298e3c58a6315b51e2e13e8273050229ba2e4c7730ede1e2c3ba42a98b921384154448d8a421232715ccc3194634c40ad845b184e0cb46964e278a8e370c1044df39be639d478f8f1519de3c2a712c0b1281a02ca711c0211bdd363e996815d02d2363a604c4451e9930167e39336811715848618e5f011517962f285df1811) (q (ReplayFast.packedGroup 6 0x181c242847f0372082c00782990b3a1c640c5830f025212042418c6500ea18ec947809f167a481c6aa401d803e0c3c01b8129001e0a6428585b308fe140c2408485090616741938b8507964a3c59e82c91f22181c2c18719018e31940dc801d0d1e059467980e50caa4fec45940c7825217cc0078035240e1e446918cd119a9007e01b85b30c7a031c0bf801f014211fc24283fd006e007c30385150a060814007829908fe34cc6858d6d19ce3e2461640c7806e181c2408483084e2cf46ae84350866007c05085f30b660c9c0e8823704920444052939319da33cc0078035018d02965f781ad24a201ec052880a83a3007c050847f090a07441fec1b9036e08ec5f741d1806e181c2408483084e2cf400f85f3064e003c01a8ccd1ada346c91e8d4f19ce04dc02381d082ff092431d82f30a2a11fc281848522da0ff40389462818f33346688d1a803f00dc1e585b31f22007c179847f090a031c0dc8bef0c7649a2063c00f053200dc303859d0b660f2c7c887190902120c9478b3d003e18f431d803718ca181c6ae82f3025217cc007803522da1b441fe80c70676082c66880751846318a00fc037079600dc303800f0532140c2858583064e18f409485b308fe120424284830b3a3e4438c928f086a2cf427381b9036e07645f7807119e6457c2d98f91001e0a64641928b096e4aa400f85f524d6003c01a817e8beb049438644e7806e181c2d98f910a06142c2c1863d0252319425bc91f125a249c903837d1abd0f260f881f5183d0b2600782d105b2352a132c1310256316a0bfc0751fdd02fe3b787750c8a191c22e938680eb04c409b8c62806f16ac35a8037031a01d405f817f10bd01d62d9807482ff063401b86b509ce05fa130c00f013e0a3c1308d1482ff18f400782990a26140c5418cf8806f063401b85b30d6a02fc0ee824903b6478c8ac40a3931230f44c84037859e14542d9818d074e1ad4094847f0a061214164818104ca08243189449049205fc01b8cc9197e12dc65b88ab197620040514037859e49ec01b91e30d4909961648327059e16cc0c683a70d6a04a4007803508fe12141329449218609240bf85f523c60f24020870d1fde048425b86a284cb0b24193818d074e1ad409485150a06081490b81dd046e09940c2c6b3030a32fc0e98cba830b485c93d811105de17d432c817506820614a1c868328ce198467a8bc319ed1ace0e481c719fd099619382cf074e1ad409485f3001e00d43558cbf04ca1acc7f69467008a32e2355c2cf001e00d493d929f0d4a004c09e8085014a20242fa833b273d0b2631e812908fe12044c4898b0c660b244c846a59916116c64646a388fe1204494892b228224c21d1ccb70d4a22ac431420b8416003c23f83a28ceb003c23f8c2519ba19d469d4631a50e30722facc3f189e116c628432780fe0c9a147c28f001d05fe2fa817f039a336a097cd25025d0e9e3558b0f19950cee023804118990b3e00782d905b6355a10fc3cb1f2104a6167863d001e0a642d2850b0a2616c42d985ab08fe140c2408485090604a4179833b043e1b140b180ef03460f2c213860704923744879806300e200ac1d38747252e35c210fc33b059e0f2c31891f50d220cec1678129079618c40d180e122be0c3c620838716d207b48fa804d001e12042418b3d0c0e0fec6ae8ced0d8e027c3518c4d19ea087c68241898c961b04188417782ee062219dc12906ba0cec0b04129859e109c09482cf0e6a1d02318c6f9199909a6007829901de0f2c3b64129859e1d04318863d079609a40d1812908a91e666808c9d02ba32ea318c6310e811db619a91f28e8305440b04735879635a2362c3cb23b918c6167863d001e0a641e58b53066a4aa4094438f83ba092203ac075071d173e6338c54874732dc6608c1d03ee33521b3c5a50b620d9c0099295010a1014560943886cf491c2d2850b0a2616c4240848308124abc1b391f70182050c50b42cf831a18f42d982cf15061ad411084e708922e141d180bf23e20e3e0ee838e89cf16cc23f8485050a18c4a2491f1071f09247c542d785ae332a167c1630b56217c35a863b23e2519418f818d0be616cc23f8481090a1b14124944903ba1fec0f684e7059e0444177838f28ce33cc39a85cf19961c4c65d8cbf02761bb22e7c00f006a173c93a815d202a327239ac00f006a33046878d010b9e4052376c00f006a420463b81d324e91b168f894650a2a485c08a801f0ed91abe8f19472863f0cb418f46ab827604e465f45f582fe33fa2e7c1391956057469744f9a496003c01a807f0ca2358a1eac1210b6216942029295028647dc50f8331941228547e689fa825f332c0978c7885af30bc0b48d2e82c32f9492e8c9702c2317a0b1d25b1c1630740b18c9684d309a4666423980ca017c1d640f5857a012c01882d701ea0f54309850508a212fc229844907f2100c1c983311376454486190af04710f5615e80311006443216bc1510d16337c09e80ed07960f1440192952586184c0ef817c857b13e416b803107aa184c2d185ad0b5e11442298449112235443e18f910492044408983cb03ba01f420582bd0ff613a40538c288047008c95744f982a200c42288499097f3484667440184ee0a0c4fb42d782a2337c31a82d6827f142c281813e87ff01940318abe84d309a465643fb87f6) (ReplayFast.packedGroup 6 0x1ac009800d001e0a642818485003e43cc03c8071088e0eb200fc47f184234dc00f8d6e8003021403580010026003400e850b0a06160c923805719aa34ec08680a302d247d461a408587960002035c0ed00070004052800d003a000c2428503001e0a640428515041243cc1e583a708fe06e411b81c30316142c32085830892077c1878087013e01ac6aa40a58006021428a85030412004c0634003800602160068001079602f400e850b0a0604bc009800123ea00341b34003803a063c5c281208003003c01a851508fe140c07c812904120d740c580a5017e308433a83c910c6000c16e82ed010a12242b38c1f18c2089409886a10002489a001c3c919d631cc61a9143039a000c098916311f904a607c8129014a0a14006801d0a16140c05e812f8b061902094c0f90b663e4463285150a060814009801d0a1629542c186731add03e600e818f090211fc27180f9170a18d4090c00d089103e600e847f090203e40ee84e905ee063207cc0dd003a120423f84e3002614542818205254a022c0b086350a2a16cc2818205049a11e423f8c6511de24c44948925123a248413c8d491211037600e834c817b00341cb401f87920212009c01f002603e406e8635050a29540c58329003a0f2c007803502a2058c9048d0d1a76359c6918c351aaa32d40de80bd0cb613b206ec00d002603e41e585030a16160c00e800f053211fc24080dd021a028c0188b9723ea068c11b8c15170a1fe469d8181132a2e0a06ec5030a16160c00e847f19aa32fc6658c9101b90436281850b0b06007400792091a1a357c6b3924d037a04e43d48c2a81f3007c076c01d2459021600e847f0902218c61b8a95152501ae007809f04c234542fb8d4c803f004c1e58013001a00742858503003e19041d3858306520a3c0428a55089201ac22940858a06142c2c18567001e00d414c85130a2a07b45f78205041a47d4042833b01f203b465d8c3f019a0cfa07cc4810386064c67640ed80fe003c01a92270c9e340467f8c9d188e1a1c07c40bf8a2a140c102800f053211fc1d140a3803a49dc9428056803f004c006801d0b6611fc242818f059e0c9c1d3801f0146512412486ae81470e9c193847f096200345f788a923ea066c0ee80a3030a11fc00e848109d20bac0f68327059e138c2b3800f006a1aac9368cba803f0074240847f09c6159c00780350b6612140188249289207740f684e918920bac3cc801f008e3ff40e99275197d007e6948cc68027004c00682850c6a007423f848109c6007c052c5b308fe12147c881b88027063490880131aba1044006801d001e0a6428585b308fe140c242859d1f22190438c8583027e489405281b9072e2fba052c3870a06142c2c183730ace007400780350a2a16cc23f824d040a00c452a80bf0416308413282232212048200fc01d0a2a16cc281824d040a00c49048d0d1a7633ac8a181f111dd004e00e818d05ee2afc0ed800d090211fc271813f22b100362398471088a0b3c009801f08d206345f7800d077a306469b80a523c6007428585b308fe140c2428249289203b2052c3bd23c6116411b85b308fe12141249449014900360b191e3003a142c2d9847f0a0612141d3824927265124676858324120032052c3a7001e00d414c82d7172e305461f8cd500820642006c00f1abe003461a401f802616942d88481090611a4204810d014a068c56082cd23ee007c2e7895a803f11a4086801317de029461d8483090216c42d2840903462b0416691f70a1611fc281858321ea16cc00f824914b10296234801d02c630ec31f80a4821b11a40098c3b06ba0074285850301db160c052d2091add007e5c2801d001e0a6423f84810ff2007c69d89951715004e0c691f508d204342218013010a478c2d9847f090a092405281b500e202ca052d1e30b6609241d38327158203b409e82cf08b2007400780350532120424180a5025230ec31f82f92412095c1668d67249633b41f286508253478c2d98249027a03b405281ed074e0c9c56082cf08b2003c14c848109061e6409482f9037a0b341f2825724961bb427c8712825350e41ea410d831a47d4234812f003a043461d863f2412335465a8c950f72348a086c5150a0608140bf81ad08d216c42d28409070e47d422c800f0532142c24084830f3230ec0de8129015202ac405810d25460be4166918b267105fe23f8485036e110c11d412f8b62169420484810906430c3868ac1059a47dc4db88db142a27a42008149194104a62d885a5081204bc167800f006a120424192a91582050c166922523ee19445048c6718a1031e0638d3681cb074c41e40c7801e11fc6b78c3303ee33a203ac51508fe140c103825f10c500de6858cfb0422314a00fc00f19ba122469d401d806e04a400782990b661204241801f003a0cd463682f301c201d47c882490282031c2138111167a0bbc80c807b03b203943898a651225039600f800f0532007419a8c6d01c200dc2d980751f2205041798129018e406403d81c302220bbc21389150bea12042418b3d0676357401a807f1fde4a541fd40c7801e0a641c2833480eb003c14c801f003a31b4187803702521204241859d0c0e1c6403a923b23c6109c1c383fb013e2cf46538c890cbe331a03ac0a1003b00dc2d9821f006e0f2c00f801d065a14542818209006e))) (q (q (ReplayFast.packedGroup 6 0x28bc50383b10b76041c40f4121845a096a02ac95928862532022c5bb232e1d8c38787650e3e148c8e8853518ba4cec9ad8045038e0dfc09540158c7a01544d3801517b226a45cd82fd1822291c0a385db2171005631e8055002a047e4c08953021b269c4d594431f9a42dc7d7897312ca0ebc7ea844b2396267a00ac63d00aa00545be8bdb0173269c2dd90610eba3d3c89440158c7a01544d385bb01722804524906128863f343b2876314362834395870f076e112c8e58a3f0aa617c48e784b1096a28e48f292b30336005205cc63d00aa269c2dd80b9173a4c242ed8f548173269c2dd90610eba3f7c7be930916ca20a456440558c7a015405c8985135a26c447491a712ae0bf43b78fc7087a052c4a340b98172261c06ec29b130502e605f80b90b76465c3ae8f4f01ba469c4ac40dd817204a40a58037129102e64aa8037135d02162a69429155d015631e845908d201540428b7f145a2f745f085251686469c3b8876f0d723d5c8628a8515e6175c1168de3179d021606e83e5076e02e45258a4f0fe228143f7854d0bb614940428cd9148627dc2f88149080a0ac408f93bc810b281417e854d0bda472c2028a11010a0ac48d7943681730edc1f28147021a01444638ba3119614940a88ebb175a472c605854b0bba12ec2f88405056202e408fc7270e521cac7e3873f0eae4cdc99d856d0b120dfc9ad85f903a604aa028c3e50a9a176c8d387730ee21dbc395871f0e1e3f1c21d91ed087a162427882fd16da21a443391cb00a22e52086cc13173e0bf421e910f16cd037605e814702420544658811e80ab148c02a80dd145e27ac13d88af1389037631e805501ba0edc2918469021a16ec8cb87650ec61d74395870f1e9e3df4097854d0bb642549cb8b2b239617c45538940821b148c5ef854d168209ec84a8aaf0b0a162c8dc40dd821a03742dd91970eba3d3c8d385bb232e1d747be812f968a03b64148aba81bb2ecc5ef93a70ede1914557827b16810156234863d01da037402a829b025d04c62d085a9190a40fa097ca07020e04a202ac3b7140629347e68a0f239629044fa81490bc201547d68589180a1dba06ec1471a2e0372095c13b1ac904a62dd91970eba3f7c7ff40f9898612e206ec14701b903b607680f90b76465c3ae8f4f0252027c7d641299fbe28845038de113f103e65018a4d0f022872076c14701da16ec8cb875d1fbe4c2490980f916ed03b60a38d17177e2e8482b80ed0de1047e08f854d0752176c094411f97822e8c5b58acd242614942a8811e817b293c2a680bc82530f745ba4121977a35d4609411f83ce2292086ca2b053628ba06ec0dd163209ec0768b28820f051c45e40f985fa415c21e8147144103b617e843d21961c2c3b38aaf232e0a0c2dd8a9d0bae2ffa075c4fd283903762918aaf0eba3f7c21e843b05fa162435b8b28818f26144ab877f12ed02fe46e88d711d200dc47540bd945a287c3bf8a048173152c39c4015948e28044f9801513790296a2d8a4c813b148c04e40a3a25a280a050c5db2855027e2ed85e3143902768cb90950eba2cdc9dc4087940e0ddc509408594220ddc502407f825605da03cc2750cb901d62a3883080d7156c53f400d8886003202bc0ab023d00de7d790551f59007e6728290803b04ec04e40138a4a1cca007c0cb0171003629f881c800714c4456400180023334001801d001a16ac000885f086e0f9400e83ff009e35740258387009a00fc000800f006a323c67d8d4f1ada04ac0e58287093e0aec321400380060034000801d001e00d414c8ccd00fe02840a080371ada0b74009833518da0bcc1ac80e123ea0f9403d8cad0386007c6478043025641bc075401f80020fe46b440138002000c0508141006e35b4666800d00260bcc02b80011862004c00780030142050401b8d6d05ba333403f800d006a342c00f8d1b026e01ac03881d9183633ec2b38045100e34ca035c001014211fc2818485090606dc0da81111029015e03f8001001e0a640708d7b23fa4aa4978807b195a0d0462981ed038608ec0d68175229608dc7c481a519cd007e000800f05323e2403a40138002000c05080011ab2050401b8d6d199a003400e800f08fe120402b8d692422004c1ba8313186209a4954801f1222258c4b384b512c1004e0008d6d0a16140c2c1801280af00046b6801d0a16140c2c18056806f0004666807f003a003c01a829908fe120427180dd05ee01ac68585671112070c0ee8d1b19f604dc02280851ffa088c03c825f006e0a7406040858002003c16882d91a9e35649088107179615146298cef191d01e60008cfb008a342c00780351ffa088c0f6825f226200da035c01d0731007e00086f880270074240847f132a2e2c61b8b90801b000c000846b1ad1000e11080018002017c00c8003050a00341e580ad08c5003600182850002017c00c80ad00260032001c01f00020064001820d0025007e000801d08fe12043e387bf0f621ed400685bb216a177425a84112109004e000806100be018c032887f02c500363d3801d07fe013c025847f09021e743df87b10f6a12d452e4003803a00041ff850b0a06160c001801d0c81000e239850b00020124289804f08d20dc42d885a522aa00741ff804b08fe120423891f7110221e443e886d096a1d2a000c0030c6a000c142800114aa) (ReplayFast.packedGroup 6 0x2e4223861305ae039e02a863311ca237446b88e711d6335c17e91a70a9a1dcc38f8a9f235a130c470406b80d609f2047c08f02fd02e6229832707ea109405c85d10c4a14dc28485010c261ac407840b98ba20c9c229861301720fd41fb83f923d617443128537084e109421480e901ce0ca2074cfd3222e35e444440e7879a337c11385d1084e189429b850123d62d841db83e50c26138c0c58197113e0ba4724810b0cd619dc0738e791cda395c0748e7285d35164174862d125a24044cb8d8b15490ca621483b70ba2184c0e183e0864f17448f591bb076e184c84990cd000a063496840f181e21b2a191c05512f6264c8dd895105fa22e437d893c82d339dc0b98ee282cf3a5c759816702d2383c6cd818d2316050a02ac32311be288c4f68329131e0c9c02a8a32864f0c9c46f83290062184c0c58450865322e45118323146a18cc68b8a32864f271c46f8327146627b413d83230a4622bc51a4327864628d42a6861311be27b451181511172221450b818b13b209cc7594323946a0c86518863b0c6a28cc4c785bb0bb622e48738a22863b17bc2754133848a04ca0ecc2f500de0c840ec8dcf06560d5c05143138b36169a186c94f126a052c46b430b86a2426a000c53b00010be63338dd485e73b042368eb885df052433d85910b1e165c38592f709fa13d49d542ed84f609e4467416386aa058a175c60b15d50056232801483f314c4128869d03f10b861a586e5284d0b5e0c58030859f14949a742cd8a96377a15ec2bd00a22dd215ecb77057a2532164cdad234d0af658d89fb04f60f8c5b742bb840e11da15cc27b0c3e0794a26826d0e1650ea11dc94d00a22dd45b784491636054411d405193f62ddc31a8b710c662dcc2ed894d1f5a1dbc5b78fc70d7201442cb8ab3220a2c6a157c275112a1af43ae876f1ec903160cd87ba812342cc04880c485233f545e9428f8bd2172c1db809c850f11ec2618730850b1c2c32386f72426117c22e8da91fd109f6485891b121e09a448c88d10dfe46ec48642699216246c487886511a1099620a88ec84c3184c0c5425f8a46476212bc5b5078a3e4212ac5c304ea4b2411492ba84a314c430c40a1814225e42ef89ae848f108c9b7423b84f636c2112c1eb1569058e0b18da48447033c1a282b8820f2fa44a48107168908862328206843f282c50a8761144d024604880a2841712c425d848e840f111400a4201828e230a0fbc14705c1077e2968f2483b7051c0a489f68003000418541d9800215da07dc00101f5074600082bc81eb000407a41cb80020fca0e3c0011c4d070e0008768837b000410041b98002370a0dbc001161106960008dc883470004302419380020f5a07ec00101f9016e000805a832300049b8418f800232a20c6c0011005062e000849882ff00041af417580020f0209fc0011041024e0008092826700041e3412f80024b6a094c0012535047e000834e821b000488c40f7800203da078c00122f503760008332818f000419140bf80023a3a05dc00101e102e600083f08147000428e409d800216da04ac523279901660a391ec802b11cc00a4045808a291200ac4430029015629185bb008101460a3843a808309ec35b4033828e345a00ac033002a0a641e1863d008211a402a863f00b2251c4d480bf267e014202cc05101720164051814b1269015622c89b112b226bc04e9434808318f401980410c7e021c02a8094817302fc47240a3806e043204ec5bb20c21d9436e87c907ca011400b89a5239625aa02ac0a1010e01543b78fac812b153406340879302269c4d4944312e501563228fc702ea435402a405188b2014408f8d1701b901464d4898500a226b202cc0dd130101064bc89b112b2261c82c89ae806718f42348041002a0f4c1e18032805b05240164033810e00cc5278a4b13ee176c02c85f1080a001497989e110de273202cc63f012900ce019827b050244344e840338c7e054414c845901461d9436e809d00b2443405c85db099e054405187650dba027414c803300b102e614c89a7140628ac291831d01321a2a04ec129013e443405d8ddb025d021e14c8087145a28144df89f7013614cc20081e5063a10fc36c408788b218fc14c812b01461d9436e8a7501721d747a7808702a200cc53a80b9274e0272097ca0313be28ac4168a1c8147448c051405987ca292450387f5145e293496c804500b2472c52240bd861a09f44df40b9940226f45638a28813b28544fd8ac7136d021e5038a4f145e04fc4e0852f010d025605e8a46810f026c7dd831c80b3021c52440418c7e005402083d307860f440a8818508d2062c0008cb304a9010600a84690c7a0f4c1e183d1008201644d3813701722df202cc15108b20274019c3e50d161a24529825102664aa406d856b03a6342402c8247006604bc04a8354813b15340a8818d0b5e02747c885850b76170c412404182a2063a019c17f0f1600cc0208d64831f06342d7868b1f224aa458c8c571985063600082550317050c954868a830b051c99f8b4283034d4ca05412b850604aa0bfc68b25520aba02ac055129d05de298852f11e505d64aa8983208625d20b1cd7711e209d44774161927209d4491413fa25a448c5d041378bb616ec7aa9308825f09ec14083ab15a23f34567412b84f626d200ac63f002904a65108a4f149a)) (q (ReplayFast.packedGroup 6 0x2e843098f4d0316095c5bb8a970bca099218acb2908b225640188a07043b0544078421b8a4a14845bd40138aa20df4009845d08c2087410d841b08323fba143c55103ce0a1a17cc58f08710bb60d687ba857317c402d42a783160af2151d38f0b2e437214bc2fd06fa2a7a0fcc27903ca07e2138c521098608b43db91a684773f948a28fd48473256449a88f3151e255a117c5110a12037c05f410f907209f2073c0e711d2043c3ae8f4f11d6089e884827c844b09c416240e78c6e039a0abc46908e611c415d40e78c6a039c8dd88d681cf0c3c073410f844e043c46b90d5045d043e1128055021e14e485a88e10472397c1c98007025e462c31d8d510afa4e0447385bb21de233c9db81568473236411788eb216a23842dd85db286e1dc4387912d21de233c00c93b711a609d446a4225844a18f470988e6821f043c113c8e5044e23ac46e803711ae2abc8c882ad11a6175c17688d4821f043c117c63b11cd043e11388eb0b76176c83088d70baa417c1568f6b27fa4be425884df11c6154c7ea87730ee21cac38784a10bf20ac4208863f08a611441829381072640fc87793df119e2f9c0d4810f027d089e85a88e0844b18fc47242038bb236ca0fdc30f06fa0c5422489f083e716ec33c407983ce01e200cc0191c11077e00c822482f300640bc41d180320f3a0dcc0191789059600c842a80eb006403a414f80320a5a0a6c0191b9504fe00c8164824300641ce40c9803208ba063c0190f05024e00c813e801b0064006407b80320a9a032c0190545018e00c881680c300641cd405f8032203a027c019081900ae00c802a809b006403d404b8372031c1d0404980320f4c0888aa8807f024c0a7401d88b2484c21e82fd0475006e42c873e8033074400c87e1007e0744024804f003a006c1b487de807f0744090806100be018c03287eb0fee413c01f877500aa191c02584111f4100fe31b8049009e007400d836903a2018402f806300ca00fc3ef87f30fee51543f1404b80360074027804900960de41a682f8807f074409087ea8037006422881d100c2017c03180650fee006400e81d10242013c02487eb0fc215342f1801b0fbe1f8c313877f0ee61f74813911308864ccc45a8fe305321fa43f3919b0b8218dc3f9401b898200660e88121009e006c00c804b009a1fac0648407007e053c05c40c98846013634881d10242018402f806300ca190430987ed0fee1f6c2ed81d1044e1f54437818b0fad00fe0e887f30a46018402f806300ca112c3fb87e31f961f7a00ec01b003a00640a6401d80c2006c00e811503f500760ef801d024218dc7a68447047100760e887db0ef204843f5822703be07ec11b803f009201943f9827b155e1d94813804d24d20f2c1e9820303e603241b181e90bae066c0e9801d26161f9a0efc1fb044e017c00c80ad19be0f2c0e88121044e1f6c3e8827703be119c11c91bb0fe61f8c108c1490571077e0e8804f0096101c0ef87e083f7089c3458c69065a49420e8c1d1003600640a681fb02420844320807d80fa1142108c1d103f61a4422841d183f60124025903b03a107ee00d80190092012c0a78142809b0134024804b1be505d60ba8f90824340ec09041d188d2045a090c2270092012c09081fb028618fc0e841fb83f61f6c3f685bb0faa089c0f3878d0fc5048619f81fb044e018402f80490096018c03281210422050c3fb87e90fb61f5c12987210fa9084611380610036045434586391122114a0fdc1fb0c6620ac02784d71162155c46685e10fe6233442a822702422104139907d111907ee113804d00360064024806300ca18d442a88bf105607ec408814d0fe6051419f88b10422210497988a309d212d46838ea4842322fc46685db10de089a0fdc6351056089c00c885504ee079c00d8049029a1fcc0a2877b0d761a6c0fd886b1fea21c405b8dd883f7089c02f801903da02b40268049013607ec6b982111b190d5e2a68d1e85234e9c14843559ef6189a1a8c5db25e90d3633e8f3a8243013402585eb0241089e1a687c70c6e1e14024804b044e40ec0a14227869a1f1c31987bf0f9e44a43b786b90f0a0134025879304fa1e942289105044e073a1a7c2fd0a9a2b2a1a6c7cf0f0a1e4c43287a4867f013c026833b8abe452219ac53104d322bc1344333988a147c0294005a2ea43341ed84050baa0012195c5db2386469a193ca291456130c512410d845a0432174c53f26350b862ac80b705c10b5e56c82d7162a44dc57882e915c60bf416b8b150c6a2c5c4d3837d0a9a0ca454f832716050ca638487730ea610e2193c47b05ae2c5458b8635134e15341be852515e20bf430786dd17da4f549ff81e110a22982174c2d723762c5216bd00115e22c5c1f189de832f101c2cf83b7278e424a078c17b028a3a5a075c18d031e1022074c1d303ae15ba05cc63700fb02e422386350c6603a4078832308a601f44aa8983128a1bfc4d7407d82fe0edc2e8861301d625644a489870a4a0df417e90fb0e123f7c36e871f0e220c5422e8299082240fc0c6807d134a516442640eb8a9a469c3b9871f01d624ec49a82fd06fa46b454f84c3127d03ae8d3876f0d723f1c3b9871f032e253c186843d01d64e3a0cbd1ad21f612c425d911712fd05fe4c0894313561bfc4a9410b90a62d12078c6130c660b5a074c6330c6a) (ReplayFast.packedGroup 6 0x8f47b5412f8392069403b806f20be14fc2ea82ad23be04bc2758189027a10d412b8cbc825f4e04858812e83930694037813d0312111c29f85d5055a477c7f1905f1ed606546f791e1004202b49bf81d9023e0724981815e839309f40b18846834b04f429f85d5055a477c7f1905f1ed606e49bf90c3034a29cc0148def025e0084056806d251e4abc2288368834b0ab429f905f0baa477c0d281b985ea0e5402641a58312111c7f1905f034a138426e8640834b0ab429f937f1ed606ac09e85d523be3f8c02680a702f2013c0d281a38a7e4dfc861830505d246041c5808a827b062429f85d5055a477c7f18f6b060a0f2c09e93810726158404590c303f60dac0dc8835014e06ac8a8802b057e114209ec1890796111c29f85d5055a477c82f8f6b061e083c17a8395065a13ac0268127022604f46f791e1034631fc98181631a62330c6888cf11a4e328c61381c905b6098a0d1cf6b20be0bd429f85d5055a477c1ca804d022623241e281a2848b3c446fd8e831e3633bc790420f855a06241e58f6b0a7e17548ef937f03f620d48a881ab20be3f8c2238245041e029c0a7802b057e01b486183c5060a068c286845106d9083e46084e10c8107ee03781131c4602b20c4c53f0baa0ab48ef905f060a0cf47f9829d01c202b417a88c1004213ac21a936702260f6a002c3b7000904ce17887bb0266077424985eb256901a61c38069131a264c45c8d1712f5033636a825080d3264c49e863b131e44a431d8387131e16ec2ed80690ede1ae4322826711f64bcc97e406986460e1c4938c87260d011e38786cf0bb24f3c2da8858802f0e6c1ce8069002e03340c489af0b7641843b2871f04fa2fc40238906831309f41ce839b00d2005c0668fcd1306062439d8f4f286d06267e685250fca02545f8897d096223e4872892525fe24ea066c2fb0a9e14944d889ad0bb64e5c3b986dd0dca1c7c1a387e50ada0ac44cd84b1097617544d185ef062241e2023c5bb0a9e14948cb87650dba1c7c96b87e50ada0a64700899c802f18f41ce82fb0a9e0e6c1ba80170822011c06683550b0a4262023c60b05f6153c2928993213211742c38715041e1cba00bc37500d20e741cd804713260bec00b818912f207ec384876520c21624820898683f70edc2e585250dba07ea00bc2fb0a9e14941a383330dc61b8425886db0c8a1cec00b831b0f7a18742b88299133a07d412c890683130adc4d281890eca1ef48c8899d0a8224ca0c4c5e70b96153c292871f0ada12c4304404786ea0e7417d839b05c6011c066c8df05c209f2023c5250bc60d5c82787730e3e02540ea82fb0a9e1b941a580cd068e0acc02386dd06321dbc32283550f7a005c20b818885c70dd41d0879b0f2e25bca108f4f05c50e861ba85cb076e0e82172c7650ee60b921d0c39d00d23f3417d85250f461e7c4bd81fb05c61b747a7876505c90dd6034839d13620e1c1ba839b073a01a44d883870a9e104421389770bc60d521bac5cb06ea436c8d643118532005a06bcfb70fc901a6319839d073601a44d7860d05f6153c4c18329153e083c5f6899880d318dc1ce82fb0a9e0e6c0348a9f0e121dcca1b8987020e10f2034c39b073a18541c380d7073a18541c3806926961cec7a7943712f20edc29282fb07361b842a784c30d260d1c20882b102f9035e17d854f0a4a26743d587af0bb650dc3ac88730ee60d5c20c841b01ae1b74372871f002e0d1c8d683110996422a107c6e50e3e083c13e4207874a11bc103439d873a25a41d0839d12d20e6c1d1896b234e468c3b989610c6e257c14b895c874715344b5439d92ba00dc4b5439b86ee25ac1ce83770736259c2dd906106ee0e6c1278966874318cc4b3439d86ee25a4187863711310e6e187863d11310e5e38e827c870f0c8c4c8437f8b760e1c7f284b106fe177c20a89870c2e0a143b343878b761d447e38645130e42fc392437f8a5e14a44ac905f133905864bc801b803625cc31f863b072e25d200dc37f12de0e6c00d827d1272148c0b088ae803709f449c8387003635f44bb439b8c6e25da1ccc279258d0e5e4b7837f12e618d44b685db12ee16ec87380e7029624e2072c2ff02964c042c985870b1a16549a1401b872e25d411692f312e2148407284c300350e5e1bf863d12dd03961c389770a4608dc2a687970f3625d405084c30f7602542b7819b01b623b43ca82df01c90e1e1bf83858c6e0c8a1bfc27d127250843b7864506fe25dc2918a8f25fe23dc49192f3216a25c21bfc63312ea50843b9854d23760af49e18971052e25b2171c29b06fa14942a687110e76117423085710ada0b8c09c80d703aa449a1bac73b1e9e3f6a150c2a103bd0dc65388b6486cf18f416b436389862e621afc297065100767e3801c86bb051c7ff4359860a3ba4051434d86f217845a4433f828e484a18ac2b1181d0c26139907a811f023c184426584ca18cc18a890d126a25548d3876f1f8e1ae44a78f5311ad0c563198265062a184c19f85d325e611640c5910d0796159c12b8a9709c626541a682bd08b2114450184151e950d360c6815108a21a3219fc63302a21164018833f02f603c40a8941916390cfe4e98a0313ca38444e1431584ca30242a6861306462c7c5bc8885057a062c570827307c60152132c2650c6e2e1a132c633062a4bcc5c787bb0336)))) (q (q (q (ReplayFast.packedGroup 6 0xedc75682070246029475a806d1f09078622c863316ca2a6c0f08031043a29220f0c0d10c26078420a818b1775078607880d11e9a2d945ed861325e6062c8868bfd17760f146f08a970e0e2f4c38782aa81e318dc8dd80f1171e14f40f7832f155646ec0f08959170205245c38a7704ee281c0a8817b1d1907be8dd8b8712b218cc01891bb12b2281c10e81e081e303c40f0cb290c6e18cc1ca8949020e00c422381511d8103c631a8633237625640f08a0702a218dc5c3803101e107868dd8b810c6e46ec4ac8b9d01a2184c5c382a7242a420c03340e382f63a5a068c63301c626bc06880e30c6646ec4aa40d18c6618d44d3854d0c6e263c292837d03ee16441a682fd21c621dc38586df006a0b748478329063610e422e913f0e3e02642c980d102724f6c41b81d503c207bc8938f75101907de319898301c718cc31a89a70c6e263c1c580e303ee28ac50185c9284107de31981f7072a0b5a004c42d08b600221ccc68b065a1a221cac4470a850c961928506871718cc52680e38c6618dc0a880e30c260e1e03e816683ef18cc31a89a70c6e263c30a82370062038c0a883871d6609cc0fb885323762c921c3c6370c6608dc018898f02a20e1c0788a2a870f18cc5a04385929e005c4c0437b89c6310c1e991ea86eb06240dc906886db10545ad41af8aea15ec051414d835e05340264369828e059a1a6c2fd06fa4dd419443378062039a178c7630ee2429a170c1570c81097629c83388493039c0a88142847b088407a40e981d2241a0c4d05f055a14fc834833d05ea45f2072c0e504f903a6124890101060d9c07489051afe06240fd890306223f2c47a41fba0be12c47b582ad0a9a176c8d385bb0ee61dc438f870f0ada17e4850837308220eec834833707b6017c0fd81ab0229062643180e9120a092448090b50eba3d3ca1040e986ce062443180e90b8a0972074c367010609244808189047a346443185d10a9a1e1c3c4830f0c66240c8d386e7098650b45af8773053204ec16d871f212615b42b780e911ee0ecc06d9413265108f64318411285a18cc481418986ce062447f905d120608f42df825d8a860a8a11ec2491202062447f905d1206469c3b8870f0bb6417c2588367214217e41db83b30709062682f84b11ed60ab42e8824906ce12740c4823d11ea424c41788f6849323c412482f10105092631a89048327064c19e40f9a3c20b82041c9870492260c12e898111f20d9c07c896d010626142dd854d0bb6149c1b6909e8107150c31b82a300d216fc9d39145010503e607c91bb130903e64c089830c2a1904835842312fa130c07c82a30bb2424c49d829904f2222a124c8f904ba2604293824912ba261c319863d130a01a41a6897d06da18cc4c285c10a9e172c81a943f0eca25b438f842721b64fc21a6d05d20be25fc258834c8493261c188825d13020da44be88f90c6626142e0854d0ee61dbc3228f69206a0a8c3d9822d049212c42598f9309f625fa1b4d421130109764c3837504ba0e4c1b3830520d225f43d082b106d20b0c4bf8fd51f8650ca1b4c25d0c7e0d9c228931484bb09741b483758c76260a1b4c95d130e156447c853106d10db613c893a86d30e6449d4367840a0d9c4c340839fca019c258905f12f9003e0418139001d0d9e1028447136208144a482050697241c073834783ca09e40a5861f0d9209b4385858b0ece1f4a199c14b225a0c1e30f82fb8eba3f7c3644205840a24ec13e830705f60814478855d126e0c4449f8323a16a0c663ae80819e9e0202183c2fb040a23c413e855b128a16ec55691a485f708142238946840b111c102898509fe039a171c5e30c91081617888f903a309e419a407b8bb237c42a385d9215e01ec0f581df0222074203dc547215e081410481ad015202ac027807a85470b8c1b381cd863224c417d892d0a460b8c183891f088624cc15189210ab21e3c3c885db286e16ec96387730ee2058c813871f0e1e006449484c30dce50b498585fb012a4d6416c813b039a0dec326430786320c1c49843198c6e0b8e17182fb8c6a0bea171c2a312422494499892d05c6515449842e3854624b400b891f00d2248449984470c660b5ca1b82e31e9a1dcc49488ef0e3e4fe482f42a3923a24cc49282a312460ec49c780e68547249449982a301ce24740a88865017224c2188d05d00450a8e0738933124a0edc091892b1faa1dbc7e386b905462472183c925223a24ca17dc931123a249449982f190ca039a174c63f00d10b8ea1b8fb526950b862579305095906864dc89d713d62894193809b03ca445434c81a0826704cc886408f8a8e023a0edc1db1b3d0afe0d28d02829b17540a642ab8b7a3dfa03fc0cb00fd070e0a081c2853b0c1c8cf422f8a3208ba133c5e71515098e13d8df884b310cc21a804c829b0aac0a6932684a727e413a8a4e84474fb44d741f793ea18cc4fb40e381c607dc0a28b40841f10044df41db83b609ec13b8a9883b729b41418b6283b3110c15690690a7e477c03041c984a6039a0c2c5db1c0644ba09ec185027906968c58cde832f108c0cb411f845e047a0d1c20127a62cfa09ec1db145904be16982228117017c9b44023860a1754156905f1fc604f409785ad07be0bdc0d293810726136c04590c303464f7c05683f50045069682f813d0baa0ab409785ad07be) (ReplayFast.packedGroup 6 0x12fc08b818d18d105ae0a884be82b70bfc7b487650eba2fd4175411f834a045a067c0cf068a4a643748a130cd200dc1c640298baa00a2009c6370025042e37986f51f8e1dc439284f51f7903e607488f281e3047c82540eb873231a2071c7730eea1c7c32393cd08ba12c49b640d18296506c3ae91970b12162c880843a80533dac01480f88173051c07140b3806205ec77140b18a9a1c02052c28101cd026e04d80d128a5026e04d86371495026e29189f5149a039c13d88af139501f60a587fc80e3051c83892128073186c30e85890b1613cc01c826c80db08a42df859880a34a54886403b8286039a016c0130c81007600983670891006e30081748027006c01686330c2600ec31a80130062054400e82ef06d227ca00ec03b002600b417791bb00360344016801d0076004c53781510c6600c4309836913c900ee31a801301a200b400e85db237600ec59f8b1d13d615343138c0327a100ee016801d0036004c8dd803b02a218cc018827300a2068c759405181a200b400e801b002646ec01d82730452176c2e886330062184c2a6920313fa0df41b68a15076e17c407580511e9a47ac0d04051876e1744794836f18dd00ee5778adf13ae15341be817b227d007600d801d1bce007400988b9007618d45e3403b805a0c8406885db00763d3431a8a8915ee089455e403b805a03442ed844700761dbc313912f09ea09ac551403b9f8e1ae41ae830915c1007601680d10bb6153400e84470026006c02a88b900a200ec8d382730ede2b845768fc706b9014659d834f163d00ee02a907d107e480a00ec02d1e9a03448f580130036007402a8145234e1dbc35c8f570612296a00ecad5168e29a46f491bd0e35006e8dd8635002600b406886130316006c599801d16622cd45378050803b03440168635003a2cfc1b68b1c803b034420a802d0f76066c31a85db07621c0c45390a50d2a27cc2a693a70b9235d4847826502b6057427e84f103fa299a00dc6130026006c02a88b902a20e1a00dc613031646ec31a8013005a006c0368071052200ec3b78149003901c63dd86350c66184c2f78a9704ae217201dc0d1082a00b488686350bb2004c319829109c61dd4323807116c20f2c854803b221a17645b083cb022218d4319913300fa0c9c7a540718f7646ec03880b1016600845804071a21a004c038815119bd01c61e5803a80db034400d8415221a184c8dd8635002618cc8f592f304ae0f2c1e98a9720da01b4059803b82a207a200dc0d1005a184c0c5910d237618d4009863300a2006c8f592f304ae0f4c54b906d00da3e14059803b06fa01c453d8adb04ee36da01dcbb114fa22745e9401b85de2ec41388bae802746ec31a801312a6006c13288f28037004c4a980d1005a24d49cd891f0c6e18d4068802d00d2004c2ed861312a6062c0288415274e1dd4142894e802718d431b8069061e00b40688013070a2604292837d284221dc3ba84b10976191c4bf911720a2006a009c0130c6e01a401d802d0dfe039a038c2fd0a9a0d7a01dc0d1005a250c49d854d234e0a5c3b9401380260c3c073863502fd004e068802d0c6e01a49e180d1005a18dc03487af0f5624fc4be827d0dfe079c8718012805b026c016894901a200ec0e6822900e203c431b898700d209f42a882970d764414073409b805a252430880d100e203c4292899d0c6e261c03482fd06fa0a1c13e40718c6a00b44d5403b805a18d44d58637005a01a407880d1130e184c01d818b02c100b631b802d02a2041c02a80710c26059a038c63702a201f2016c63501e2029404d807116ca09dc05c8623054e2d9407881ed061e184c0c88549005a2f6a05cc0a500e22d9413b81ed01e20c3c05c93111d6205245ed40b9814a01c45b2827701e2026c6dd4071814a07b4078830f01360df40f080b900e24bc40a881071b3101c66e08f03016602c4038802123d606d205cc15103de0edc0b580f1061e042c10380d1014a02e409181f1097615a45ea802d128107c61db80f1061e081c05c8123014a07b452a8621013618cc0838d9d0d160bd41bd41ef814a07b40858a5508b203c4187884f01a2026c319824b02a207a420a8b39176a09dc0a48d9282d702940f6810b14aa05ac05280f101a20df404d81e1043a0f4c13084b120da07da085c62301e20df405281e103da0c3c309810b01664c44058819100e21a2401083d303de3bec13084b121e507be2a481ed04320dc40168aba821703c41be80a5013636dc13b810a83c3066c078837d014a026c29981ed061e034430981e104c207c40f7853d26f60a6418b86df0e8a15b42a48191054f041c0a88d9283df03c405280d103360784130837d01360c3c31981f103da07bc05992f11af23caa130c37d013614cc2b9873d0db61a5c9ff831b168a13f49d941ef833607c44028dbb1b7e35e47c241e18962130c25d8fab17f62f445ab82a7222e4d4401640a581e203440f080a503de174c5558261054e031426185bd06fa12342958551204e1d5c0338ab8854f2f4401d8bb8843b14942de84c3091a14ac27a872283ef2f444298a3c83df029407881e101a2184c543803b03162a02052c0f103c202944e08853150d029607880d10c663d340838151014a042e08589f8814b02945178af502f609cc74640a588b200c41be830f0076214c4f18a2104e6)) (q (ReplayFast.packedGroup 6 0x1dbc32281c50b76513c06d81e3045a0a8a000c5b50b5e176c0e285bb08420bc4387820d127e14a47e5893700021f0c049420d80323dac82f82ad0aea160419281bc840b42d40e241e3838a036c29182a31eda36b449f41d382c207142dd84c882e302ac026411d823a05c42ed81d3126e225c9cb41d3802e09e4074411d81b60a8c97985bb0a4604744ce91c9234d047606d82a30f76066c2b384c326161c6c7a791a70035005e00b80e70b76465c3ae8fdf053625244ac90fb130d005e06d82a3045a04740ae8047002e469c0e68dad25e6023209dd2f31339036e06d820d0b7e0a3206dc20d038a08a48d3876f01ce09f435c910503c101762ea82ad0936031c1ec4047836a011c02e81c4808f06d425d85bd011a16fc15192f3039a011c13e405d897611f40d381ff0bb6153430681e310323eb48a38b5f01620cac0e987730ee21dbc16a80db02761ae441e805d122e08a436b9081220e0f9c9eb828b0686408a0f1c5db09e61484129808d25e60a8c0738fad0ede1ae41039062802f09f400b84b1008f46fc41c40178bde176c13e82190a4e0d5c2ed852703da15440f181c5002e08e4102905f127e4114261891d1072011c39f4017802e445c0b0877f1275078e10c852703c62a3c8d38773042629442b1808d20be09b20fcc2190a4e078c0f6855102e205744a483630b760b345cc81f9133a09444d284b103361d942f784970a02084a14bc56700590a560f3855b0c510a467e3864510e90a1e02080e684ab026c4d340e584f6039a06cc06902ba26ac29180d90c2e1d9438f80e50447417401640e59356417c258815d00d231144b5853f055a148c4d2854b0ada0dcc9bf802d004602a40558f6d05461754156849b1ed6066c82f81dd02ba09640bc810104aa252206cd05f096205742c485bb0b8626bc151905d1eda008c4c3896b201e2e4c622401b9356039431e80690be608dc3e687c902ba44343dd822d033630f485a84b1098a131c3b385cd0c8e104400d83cb08be117468e80d919a103960ae8529135e00b44a482230bba02844d293c5130e25ac07280e6844726ac13e8487044626bc11b815d0a5217043e687c90aa21eec116819b10b223b43ca848d0e7e04ec16f8b5c85070a8c0ae852912924bfc13e424d820e4d12057cb1d03fa2c9459480af126a04dc4f241fd83fa18ec59141fd965202bc4f2893500662c720e5d0b518961d943699410825308c46fa410598020aea076cb45221a1eec0cd8105045a223c0948893145e261c13d814502a23aa46518ea7031a393c09681cb150e41cc5e890350eba3df407641cb84f6051465185d9046e14c40f28b4d0d3650c487581fd03a6026432682db05b20b4416e86711d5a3aac75a801b08ea05040e58baa820b261c094824d17be16ec0828bdb0a460a6430b8765204e1a6c5508bd125e60ab45438b8105064eec55d424d849a18f41488151020e1144760424d87a64432082c299045a04a431f828700e60f4c156824d020a2f42143c1290c762f7c2dd8987050e04a489e9061216a3832148c16b03150a1e3b386470c762f7c31f8987179a05ac0c58bb5215228ba107c15d06fe26ba0b3ccb302cd04ae095820e84ff478c2ec909302c1045e0c6811684ef42d48cb8bb682d305a4759401380260b8205ec013017905c6009817084e3004c462413d802604f2107c013041d08e6009823882c7004c0b140878026021a136c01319c509ae0098ba6823b004c08e426580262c62130c013151909760098b1083b7004c0ed4253802635fa125c01304fd09160098cd8847f004c497421d8026321a106c0131749081e009933e83ff004c3e041f78026287a0f8c013142107be00989ac83c3004c4c241cd802624120e2c013128d06d600989a28363004c4b441af8026255a0d6c0131351069e00987c48343004c516419180262d0a0bfc01315f505d60098bf882e7004c527415d802626c20acc013169d055600989f682a7004c523413980262daa099c013182104be0098b628253004c5f0412180262f62079c01315e5033e0098a048197004c57240af80262c9a046c0131335016e6d58d8902e6366a025c01304a6278a004d10d035a069c025855f038211442bc92951342462c541814300aa08fc2168d41001209141e58d3d0075012e02593950a0e146402d8dbd0266097407980738026112202dd10d035a03cc009844902260482025d10d00a206c40d6863b0a7607fc541918b08a2050c02a805b0b4617bc094804b0b060834079404b89d2487c039804b015d016e29d81ff08a2443402881a7035a08b42ec825b02a6136404692e9000e06bc02d80bb02520a54015408d81c2044c026407f811a055200ac151002601fc0ba846d08d6112c00a8459034a37ac7778ef11d2a0b7c0658e6108063bac1a28a0b019e2842065c01300fe00542368eef08d63bc416f8e9502ea0f9422c81c480ff004c0ba846b002a0f9422c816b0196057415f8c691d7a063409c8e53203601fa065c013002a05d4236846b08b204bc00983e5002a11ac2368175019639d46d38eb101b211640ac40cb82d6069422c82f31e8237dc4a581390196063473e8159a5621bba097c16b034a0f94201818d14c6252c169817f02b239140978dc682ff0b4c75e8ddd025f04e420e812f0df905d60098151002a06940098151002a) (ReplayFast.packedGroup 6 0x2892043c07d0106097c4248a2e810705cca0981a080fb284c4f381f101ce09ec03e40138c7a004a03ec62b141501ee3e580e68027062c03d80e702a2068c0098cae80f70a6c12a406b9586338415240679f8e19148bc900e80733e7c01c40098012058201dc63b0076006c4d5403b8c76039c00b803b00ce0f8c47c81e513020784129854d0d3d019e073803b002e019c0e6886511f1019e073827909fe078201dc03b002e18ec0d6808301cd00ee00481610ace062c00481610c7a0544073910d05da17a428285190b5a08248c58c391a56114c4dd920501c205942e6840b063e09fa00dc01702ba039c4c380d104f90026004803b003618fc10780688037002401d806b0026006c00489ab0012057400b82a325921d8c387803b135e16ec1f280a100d60a0c4c3899d20ae00644ac403b8012057400b863b1356039c01d82a304d64b243ae8fdf1efa1b244c3403b8c760024035801b803604ea004c3e50012005c03382af054600ec0dd85e300a209f410b80b50c7a11441244067802e019c15180e700fa0782033c00900d6005c1f2803b03764bcc046910d05da36bc2ec863b035a15342f585e301ce01447de87730e3e09f40e08217016a02dc0d8863d00d2019c2588f9d038605442288d2a80cf148411685d910ee46b41b981af116a044c02b882304cd00ee11685eb00a2096a015c02b02220322004c0e707ca019c03592f3045a00242f1801704fa156c313876f0d723f1c31f815702a200ec0438f53043603644c1403b80a244342a3803b23420f3403d403b88ae00ec060904b020903664c08dad12f9019e00485e3002e09f42ad86270ede1ae415182c5221608fc06d863f03590026034801701ce002403381ef10ca260a033c5e3002e09f42ad86270ee21c3c035806705460abc16280db0359019e9798067035a020e432898080cf019c046886512f900262f1801704fa156c313876f00d60f9404186bd0011020e07385e3002e09f42ad86270ede1ae403583e5040e079c8318009854600243dd4047808e07ba035c0830c7e01aa041c0d900d6005c07180f9035a042c0d78083021e504c0d8410fa74e1dcc2a68fe3011a039c1f187ff0c7a07ba085c0f9035a047406c40f981b2038c0e8801681c7240407c854d0efe23e206cc06b286a01ac31e8907135e07e413e406b80d600b406c815d00d606b40718017274e1dbc35c87730c5e0f9448b82a300a208b42f5825b03760e5a06cc0e300d6042c00b81d104f2261c42580d912b1042e00b806b01c6042c0e8899d135609e412887650e3e17ac073810f134a09e412887650c5e09f410a90df0ac625aa087c4b3021d042e071806b002e042c08c82790b82265c419899c8233005c07181e50b16057403581ad274e1dbc35c826f040e039a085c06b021605740d6854d02320ea40f0411980d2042c0ae806b035a4e9c3b786b904a6005c308858701c607942a687730e5e046448b82a282334e9c3b886f50ee61c7c36e854d034e07fc24385850b1217cc11b811907da0fbc32985c70822105c20982890d9a374c14f81b5056e06c401181af235a350c25e864a823308dc9d387730e56121c2c485b90be6194c342811908220fa46e981b521b61d0a08cd3a70eea191c3b886f508be11743d683830235042e00b80e300d609e408582e310662602085c01701c609e4035913b01b21d744ac8fdf2086261a071c06b00d2073448089070a464e9c07c837d053620cc48180e302c501ae0a681e1002e01a41f2863b0142042c0a6815d03de01ac20a81cd07620f8c13e855b044a455c14a85910bfa08ac3a786f708823f941f6811903ae19fa035c58b00d50536085863b002e05344d7833512050536085863b00d2005c10785bb2156020c0bb8268821718ec00b8271021609e4481944311f1042e034863b03de10540b1910d022609c43dd83e50142042c0a69181030e06d47ea8775050a07820c3c5d907ca4ff42af85ef108613449c28187061612aa085c08d1f2607140da833b03c20ac408583ea838b16f425a823a830f01cc7a4411d8f02078200bc18700d218f40e281cf128625142dd8017023a513c3ae8f4f126e50dc4a44017839e250c4a2818700d207144a4801702c2082c225893b006e469c05780130ee64f141b2872b0629005e0e78943129215344a285db038a148c2dd818700d24e9c84f801701b60a8c1168dad1fc624fa0e7c2e9030f00044a4409383be2a42000c1c5012625142ed8001126e073c3be89348003024c4a281c5000224d486a875d1e9e19b4049c63b038a250c2918187128a024c49b8fcb1275061e14d81c48127071404989410bc224ec000875b03f9024e049893f0a9a108482e85e709a624d488b837d02c2178c16583548127024c49d4001838a24ec000894305362514049893f0a7e0ab40c383111282175c2f082a30b86226a049c3230389000649d81c508b2024c49f85c1216a42ac3ae81611e9e3f544a0900505862514000801d0f41024e9fe84950126008a0e7c1c5126e1564313876f0c8a24ec85a94551f9243bc49f894311e21254049c9450003198c049894303a6073c000893a839f07142ed86630126250c0e981e30ede19143b8870f0ee61cac2108205127e4ff482f82ad128212c42a984a31c4206ec20881cf23c640fa0f1c76f0c8a07147b686568127))) (q (q (ReplayFast.packedGroup 6 0x17a014c04d037202ac9bf400d8046009c7b5905f03ba0ab429f830f001a00b42f9831100ae0964014937f1506097400481a31d1a3abc3b58eac80530544006802d06223dac82f81dd00ae096402e832d00520134093802323c6009c156825d0012068c01a405f86a60d6c04b814e806b07b40f48ea91d1a393c753803505b6010c5628e9e805b0034015cfe3005900a60068fe320be1384016400d8202008c013905f09623dac00684d50336019403f8009104e020a006cf6b005206a482f81dd055a17540158443018e0f640a08171001900ae82f8f6b03ba00ac27580290352009c01182ad0baa01d4043805f00ee129c08a8dcf04ba00240de80311a7101d682f8f6b03ba0c72014c02b005a3dac82f81dd004600ac013819908863dac82f81dd055a13ac0148313028220d2014c4431ed6417c0ee81b300420ab4014801f17c60e7c056402b804e417c82e917700461754015807500ee17ac04340898ec6435a043c0ef0176002422681a3196501de7b581a9055a04fc558808a80cb2ba45778b0703022b9a015d05d0046009c82f84b100fe00ac032894115ae2cd45368b2d0ec2170c0664065a0ba0404011802720be12c47b5819b00fe182c032853103ca01dc5748aef160e2b9c23e85550ec20bfc7c040778a6204047b5819b0b8608a4356406580fe297c5498a7914fa170c114824320261d82015c83b04ea09e452f4023804e3dac7b6806500ee110c0ed8023078a06dc01680871a71008e7b6807703b6110c00e802720be12c403f8023062200aa011cf6d00ee076c221801d004e417c258807f004600ae0158bc716960844544402b80fe269c2dd912d0ec61d743878fdf1fca2ec41318b348047009c82f905d22ee0194011809d1ed606ac82f81dd055a175404483df053a0964053802a813b3dac0d582ad0a7e175407e808b10f608c41dd80f701fd008e03b84430046009c1968f6d003a024e2268812804701dc1b984431eda007429f80230ac63e4407d80ea8113095c03bcf6b0356417c0ee82ad0a7e01dc63883db0b5a0eec02782f700be41a419e80e1011209640268c9b08623e346e740779ed606ac82f81dd0baa0444089805f03b20dd2032cf6d055a14fc2d180770a22146c032819320d101de7b581ab055a417c03b805f0222454435386030123110c01640778b4614fc051905f094a3db401185a90baa3e44032811303b20622032c443005a17fc82f4027a0d60edc032851700ee3db40ed8091031200745e4842720ba0aa40be82c7004e068c6514091a0d60c44016407780ca16bc8358f6b20be0774156807723c200b4947874d106901de8358077084e00b203bcf6b035201942d785f1076e417c15685d507be478ca2b91e30be212a412d40658be241ac1db8f6b20be077415685d5013a062c1198235213a017c0488065084e4a3c82e90770262478c03787371f0e06f41b0856480cb3dac0c5905f03ba17542f883b7013a427411a823300be0ab403283df20ee478c03b945709d60b04253809280cb17c40c58f6b20be07742ea83b7013a427411a823301220ab429f84250852326c0268065015607ac0458f8d25b902461db82ad0baa31c40c7909280ff06b4090812f05de04ca024d18b02d21a2c04f918b00fe055c0488049049602c405e4091a316268403985470122015c05f4049813e055c039918b00fe027c0ab804904c204ac058c17b162501268c58daf1a26151c1178048813f462c03f8cde812b04e45a8875f15b90236a109129134d021e188844c810725045968b3f03022cd2029c05302a628a45008fcd1491014e02980830bb2021a041c34102ae020a043c5b90b96175412a8087016e023420f89fe811b095429183771f9a0c9c0584087940e28f406b906080a7033c31e80528107108c86680e7002a05ac0c6819680f728f4a2a8a2480a7159c12a8173286e1dcc38f86e508460edc02982cf056209142f68405002a039a00cc08300fa153c2b3808d08860284043809f274e178c3b987710ede1c3c322863d04aa006403d8523258e1c7c81389db09861b9c3ff930b012a0a644d9819b06e650ba00cc5bb0886148c00c81fa813f148c4ea80b50c7a027a05ac5c3014a427a043c0a1010602342b3807d010e02d43ae8f4f0c7a469c12a40b58886148c2b380c90bc6413c3b78fc72816289410180b48193032450c4087810e0284041808d0886148c2b3905d1eda07ec12a40c981ce40d413d89e8810f028403e80870142023403e904f0ee61dbc3958fc70192417c258940b043d0326050807d209e1dbc32287730e56020c0648a37105e12c463d842f01ce1f2c2e689da8193507c81a80e704f62502050ca2101060234291807d0ace028451e8a2f0192417412a85bb23b1032603e8a2108ae17542218a4505260adc79f40a18b82148c8ec8a2e811b01f4050808d01ce28bca05870b0ece0306557827b13f10286046807d209e1dbc7e3940b014227f205bc9d31f9a275a05ac63d04a90286827876f0c8a1dcc38f86e50dba148c1bb91b100a63e8c167906105660ad40ea92d7216a16ec14f872d099902361988a20810701f422a808303ee2884043c5231f962852041c07d0106021c02a807d06f2159c2e0808d074a01cc7a3408d8a4602348278a2f147a019c82f873d1089023629187730ede1c7c0338c452356) (ReplayFast.packedGroup 6 0x170c0bd803f16ae14a481a87650eba1d9c8138fdf0d0201640b78b2f0132008c9bf8299091612c402b401d806a0b5a00cc035000a004413280310666054400280b9131d00460028017054608a400880350032170c13a801d055e0ccc4d7401d93060d444c34019802200d400b82a30452001410381ef02ba176c450827c8027005c0f084ff02b9004600b82a3000a004413a81e109fe09aa008c017000a00445f4815d130e187c17d8c9e802308a415782070079002e0108068800b002c01080e700ea00140088a0701821d747ef80131442410c517401380ea00140088a070fea002c22c83e500a601f431e93c5008a0072008c0e7000a002c03a80270a4600440508a2f1fc628f42e080368023009c005844301ce001403a906b002a28f40608765204e004414c8aa10c7a2932008c42321260c4c1ed85d9161900160058075004e001403e801900a6002c31e8075004e001403e80e728aa002c2218019002a065c211801d0022130c00989d723c60a046eb83da802301d401380050032002c835807b00f90016005800500720044020403981ce01d400580051fc6289401c903504f627aa020c00b000a3f8c013807500824e9c3b78645216a510c31e8a3a8083002c0028fe3004e01d450c85c100ca00e60058027049e00e2002c00b02ae002c01c80750082001415e944313f9001600580270846112c002800b089601d40098cfc8083002c31e802700ea002c00e85bb049e418403a40398c7a0072013c0210017002c01389f900ea00e451e85290b820a1c0764039801628bc013800b25e627044fc807700e9009e03a8027006a002c4f191910eba3df44fc8be90081009e0058a2f00ea278c2e18055149a009c01c8a2103e6415c2588a0720be28f426180568073009c0058039148a0cdc0df402780fa039c0058a2f00ea009c4fc40418016278c4fc82290096440c00589e300ea01e44e7403980da01d40058a2f13c600e401a804b21ae01041d88a21075e29342e1807f009e12c425a905f147901fe03a800b145e278c01c80350096435c3ae8f7d0ec61c3c3b2872b13f201041d88a210be20ebc52685c300ae039c258803117ee13dc8e7406d80ea002c51789e30096435c3ae8fdf13f2281ca0480e6809f1d8c38787650e5617c403e84530aaa473a020c00b007200d452685dd00ea11f44f1860b13f2012c03680888073002c4f1800b00ea170c2918a2f01ce00de02089f8804b00e4872400b804a015403a807f13d6013c01b89f5010242dca2183af13d20ae4286851901ce04ac0b580730016071a01bc025009e01d401a803728aa0b94057807d204e021c4f488490b8227bc9798310810f00943dd819b045a01d401480e7096204ac985907313dd013e03a82e31a8e0a444f4807d0ede3f544a083bf009e12c44f78083818a30f203fc07500fe039c31589c5030a22bc0418a2a80ff039403a402580ea01fc01289eb0e922712041c52300690096012807e8103020403a402580ea170c01283190c2d013e03a804f09a6020614d809a804b01d427784f1014a009203fc07f039201d203fc07501ce274431589d680ef08440734075834205540b982ef01cd01be0118391052d019e2b3808c80a7159c02940138ace004a032c56704ed002e11e800a80c303d4005405f8ace0b9a02ed2c50015015e6a8800a809f4e44005404da5d2002a01fc495001500e6268800a806b18ec005402d8abe002a015c5390015008e1c9800a804318fc005401f80ce3f7200ec63f04a900462218246801b0eec094400b801a0074015875d1fbe007c03f802113560cfc5dd80591752002c9e28c07028e19947ff843d004613d40e5863d186d002e010801d001a00ac3ae8fdf00fe007c4d58059028e1d9c34086470ec61aa43b29027117622dc5f9817b20123ffc180843d087605b40b7845f05be03541c48023060616242cb83b5026a1bac85d866f0022002c084819d0481007603f801d04f600344d5401d96ca003600f802100fe00340a3802d26121c5c385876721b23d9485a8ad703b64bcc00e402d828e43b2006c07f001a254c0108faf044d0036006899700fe09f49d89108805701fc81a9123004500a621385cb16b1009e17f827b029200e497b4025a1ae0a443ae876f1fbe0be4313401f804a007c3ae80271491007e03f90b520c2007a013c08100410096012802100fe16ec2e089a71472109c0068dd3140229246a98bd2804b286c07389f300fe0084100827b00724852011cb9d001a2ff2010cbdb130201fc59f87551451007e500800d1471007603f8b550eaa28e2006cf6b003a06a400683bb0772013c0ef80a91a2500360148027001a007400f84431ed6417c0ee82ad0baa0f7c01082590156024c0044021801a0074048801f9ed606a40638c70803b003401180271ed6417c0ee82ad003a110c35383db085e10c464d8061003d007682f84b1004e008c01482230042019428785171ed607740d98195001a14fc00e80252606113c69a402580fe03a44b2898102b609f200ec025003a037401f844f02bd00861118f6b20be077401181b3004a0084014800d004e12c40c4801d2606113c0af90c3015a01bc0928143143601f45148181147d00a60158305001a3dac82f81dd055a14fc82e82a9062206a40148435197a05e42d683bb03d602a41ac808b02a2)) (q (ReplayFast.packedGroup 5 0x44a422987730ede409c322870521aa23e44a787bb25e6015c0cd93e312f900264c380170696004400c89a5000600944ce8529216a004423d80090962020a004c7670c8e1d747ef87650dca00644d280090bda005c00d8069000600b44c3804d222e01741b9896b05620bfc00f87d9087a11741a48ffb001d006e0018020803300644838987002e0d1c002401980224bcc00c8011093a2674a2e8082801b21940024003804618f400b800504fa003429180110036079c033876f0d721534001822d004e139447c898325e60b244be4027801a006c033876f0c8a162c8cb400d802e0024011863d03de05740f085db008e00149e2820704fa06c435f857e800f0544000c0070002055c6b54007800a00340c68007000100368868010800f055c5c6400180220004006800700a1008e008803b052d001e0c580108003001469580072096001400385ad19a632cc45c810702f600040048019040e052c091898312fe01bc2dd8ff706190076039816a800f001c45c8cb2801b00440068005003a008c00281432316305c01785470a0e268407880268047008c00281430b4616b4018800700be103c004817b19a5008e002801d0056050c018800701be008c0614031800a01a445c8166805700ac0028c1702860044006918b01e200bc28389a1004d00be00281432316016c0b4804903ea03a2013c3390542028a00ec0731719006601d801182a2009c0088005003a478c0b4806b005e05ec00c8221034900be0028027003a478c0b4806b00223a3476b8ed12316337c6d18157005e034c00c8031027a00d42f98e5d025a010c291818310c100760138011000a31a40ab801902f602cc7468035027a021412640198022001400e801902fe05148628167200e00c43bb8175284200d2013c011004e00840198035006100ce00880050066059a013c011000a00cc0138167006f114c00a8456804f004401b803302c60014135816728421dbc7e38fff004e00e410e8451052e05ec64c808f051e1f0c03140398022001401981670442337c63484bf2316045a01bc0371bfa03ca01bc28104e60642019c005028a051c09e828115a5009e057827b04e6032a00ec15900330064008801d16760abc5e6401d800a2b543aa8afc803300440028019026e00cc984870b0ece436400e4019800a00440a382650032009c1838aae804f148c132814710ae2d4442d8add193e214c0bd85c30eca1d9c057809510c201c4813868108220e041c18b3902da0edc0808103197a2d5c14b85f3251e449c14c819f092100660088151000a00645a88027006202e2013c01915ba00441328005028e2d4436180af0056) (ReplayFast.packedGroup 2 0x400880070006055c00a805102a2047c0024003800a0044116910d0006001c0a8803708a2002400e84bf0052044c1e9838f037221ec8c585170a1a30e41b540098bd60432001c007052e0182000c00500260024000800d002d0006001800b000600d400484590022005c0a889830002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27374 : (runProg 6 (evenMask 217) (s27374,get4 s27374 0) p27374).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [48] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h91 h95 h96 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27374 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4127,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1121,(R Z4998 u79 79),Z1121,Z1121⟩,⟨Z2232,(R Z5862 u127 127),Z2232,Z2232⟩,⟨(R u128 Z3084 128),(R Z7042 u92 92),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u1 Z180 1),Z4612,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1519,(R Z5164 u127 127),Z1519,Z1519⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6190 u92 92),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3456,(R Z7283 u46 46),Z3456,Z3456⟩⟩,⟨⟨Z440,(R Z4764 u78 78),Z440,Z440⟩,⟨(R u53 Z1888 53),Z5404,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2737 117),(R (R Z6454 u88 88) u94 94),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3732,(R Z7525 u94 94),Z3732,Z3732⟩⟩,⟨⟨Z771,(R (R Z4879 u78 78) u109 109),Z771,Z771⟩,⟨Z2047,(R (R Z5686 u109 109) u127 127),Z2047,Z2047⟩,⟨(R u128 Z2902 128),(R Z6738 u94 94),(R u128 Z2902 128),(R u128 Z2902 128)⟩,Z3954⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4222 u87 87) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1205,(R (R Z5028 u79 79) u127 127),Z1205,Z1205⟩,⟨(R Z2268 u42 42),(R Z5982 u88 88),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u128 Z3196 128),(R (R Z7078 u46 46) u80 80),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z251,Z4686,Z251,Z251⟩,⟨(R u106 Z1743 106),(R (R Z5194 u87 87) u93 93),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2634,(R Z6254 u94 94),Z2634,Z2634⟩,⟨Z3546,(R Z7338 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u91 Z529 91),(R Z4788 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1952,(R Z5527 u93 93),Z1952,Z1952⟩,⟨(R u53 Z2754 53),(R (R Z6524 u47 47) u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3780,(R (R Z7724 u47 47) u92 92),Z3780,Z3780⟩⟩,⟨⟨Z882,(R Z4895 u78 78),Z882,Z882⟩,⟨Z2072,(R Z5706 u127 127),Z2072,Z2072⟩,⟨(R u121 Z2934 121),(R (R Z6782 u80 80) u92 92),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4018 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4308,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1310,(R Z5048 u79 79),Z1310,Z1310⟩,⟨(R Z2321 u47 47),(R Z6044 u80 80),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 (R Z3311 u127 127) 128),(R Z7154 u46 46),(R u128 (R Z3311 u127 127) 128),(R u128 (R Z3311 u127 127) 128)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4725 u127 127),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1805,(R Z5303 u87 87),Z1805,Z1805⟩,⟨Z2675,(R (R Z6310 u80 80) u94 94),Z2675,Z2675⟩,⟨Z3599,(R (R Z7392 u46 46) u47 47),Z3599,Z3599⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4821 u78 78) u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1977,(R (R Z5563 u93 93) u109 109),Z1977,Z1977⟩,⟨(R u117 Z2786 117),Z6610,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3829,(R Z7833 u46 46),Z3829,Z3829⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z4920 u79 79) u127 127),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u106 Z2166 106),(R Z5816 u127 127),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2951 57),(R Z6870 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4490,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1418 u27 27),Z5085,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6114,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3382,(R (R Z7198 u46 46) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4745 u78 78) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u4 Z1837 4),Z5356,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2706,Z6374,Z2706,Z2706⟩,⟨Z3680,(R (R (R Z7449 u46 46) u80 80) u94 94),Z3680,Z3680⟩⟩,⟨⟨Z658,(R Z4853 u78 78),Z658,Z658⟩,⟨Z2020,(R Z5581 u93 93),Z2020,Z2020⟩,⟨(R u117 Z2835 117),(R Z6674 u46 46),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3875⟩,⟨⟨Z1023,(R Z4950 u79 79),Z1023,Z1023⟩,⟨(R u106 Z2187 106),(R (R Z5837 u109 109) u127 127),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3010 57),Z6930,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R Z4088 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4166,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5003 u79 79),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2238,(R Z5867 u127 127),Z2238,Z2238⟩,⟨(R Z3102 u92 92),(R Z7058 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4638 u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u1 Z1672 1),Z5174,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z6206,Z2576,Z2576⟩,⟨Z3472,(R (R Z7295 u80 80) u88 88),Z3472,Z3472⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4768 u78 78) u87 87),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u117 Z1907 117),Z5409,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),(R Z6474 u88 88),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3738,(R Z7586 u92 92),Z3738,Z3738⟩⟩,⟨⟨(R Z783 u32 32),(R Z4883 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2053,Z5693,Z2053,Z2053⟩,⟨(R u57 Z2917 57),(R Z6761 u47 47),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z3979 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4246 u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1242 57),(R (R Z5032 u79 79) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2272 106),Z5998,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7085 u94 94),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z264,(R Z4691 u127 127),Z264,Z264⟩,⟨Z1750,(R (R Z5223 u87 87) u93 93),Z1750,Z1750⟩,⟨Z2649,Z6270,Z2649,Z2649⟩,⟨Z3566,(R Z7354 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z548 4),(R Z4793 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1963,(R (R Z5531 u93 93) u127 127),Z1963,Z1963⟩,⟨(R u53 Z2758 53),(R Z6542 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3787,(R (R Z7756 u47 47) u94 94),Z3787,Z3787⟩⟩,⟨⟨Z897,(R Z4899 u78 78),Z897,Z897⟩,⟨Z2080,(R Z5749 u127 127),Z2080,Z2080⟩,⟨(R u121 Z2938 121),(R (R Z6789 u46 46) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4023 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4386 u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5053 u79 79) u127 127),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6062 u94 94),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3341,(R Z7168 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z335 4),(R Z4730 u127 127),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1815,(R (R Z5309 u87 87) u127 127),Z1815,Z1815⟩,⟨Z2681,(R Z6326 u80 80),Z2681,Z2681⟩,⟨Z3633,(R (R Z7401 u80 80) u94 94),Z3633,Z3633⟩⟩,⟨⟨Z609,(R (R (R Z4825 u78 78) u93 93) u127 127),Z609,Z609⟩,⟨(R Z1999 u47 47),(R Z5567 u93 93),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2806,Z6622,Z2806,Z2806⟩,⟨Z3843,(R (R Z7843 u46 46) u47 47),Z3843,Z3843⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4933 u79 79) u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z2173 106),(R Z5820 u109 109),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2974 121),Z6904,(R u121 Z2974 121),(R u121 Z2974 121)⟩,(R (R Z4045 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4507,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1470 u31 31),(R Z5108 u93 93),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u128 Z2483 128),Z6142,(R u128 Z2483 128),(R u128 Z2483 128)⟩,⟨Z3390,(R Z7205 u94 94),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4749 u78 78) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u68 Z1853 68),Z5386,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2716,(R Z6390 u47 47),Z2716,Z2716⟩,⟨Z3689,(R Z7466 u80 80),Z3689,Z3689⟩⟩,⟨⟨Z666,(R Z4857 u78 78),Z666,Z666⟩,⟨Z2025,(R (R Z5585 u93 93) u127 127),Z2025,Z2025⟩,⟨Z2866,(R (R Z6690 u46 46) u47 47),Z2866,Z2866⟩,Z3879⟩,⟨⟨(R u117 Z1056 117),(R (R Z4970 u79 79) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2198,(R Z5842 u127 127),Z2198,Z2198⟩,⟨(R u121 Z3028 121),(R Z6940 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R Z4104 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4184,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1135,(R Z5010 u79 79),Z1135,Z1135⟩,⟨Z2242,(R Z5871 u127 127),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7066,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4646 u109 109) u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u65 Z1698 65),(R Z5182 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,(R Z6222 u47 47),Z2585,Z2585⟩,⟨Z3501,(R Z7301 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4778 u78 78) u87 87),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1931,Z5413,Z1931,Z1931⟩,⟨(R u117 Z2745 117),(R (R Z6496 u92 92) u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3758,(R Z7624 u47 47),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z825 1),(R Z4887 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2058,Z5698,Z2058,Z2058⟩,⟨(R u57 Z2922 57),(R Z6768 u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z3987 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4266,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u121 Z1271 121),(R Z5038 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2281 106),(R Z6014 u46 46),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u128 Z3301 128),(R Z7110 u88 88),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R Z279 u78 78),Z4704,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1765,(R (R (R Z5234 u87 87) u93 93) u127 127),Z1765,Z1765⟩,⟨Z2666,(R Z6281 u47 47),Z2666,Z2666⟩,⟨Z3583,(R (R Z7358 u46 46) u94 94),Z3583,Z3583⟩⟩,⟨⟨(R u4 Z557 4),(R Z4797 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1968,(R (R Z5551 u93 93) u109 109),Z1968,Z1968⟩,⟨(R u53 Z2762 53),(R Z6552 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3801,(R (R (R Z7763 u46 46) u47 47) u94 94),Z3801,Z3801⟩⟩,⟨⟨Z908,(R (R Z4903 u78 78) u127 127),Z908,Z908⟩,⟨(R u57 Z2095 57),(R Z5792 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2942 121),Z6800,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4028 u78 78)⟩⟩,⟨⟨⟨(R u4 Z143 4),(R Z4410 u93 93),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5059 u87 87) u93 93),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6082,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3355,Z7180,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4734 u78 78) u79 79) u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u4 Z1822 4),(R Z5329 u93 93),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2693,(R (R Z6338 u47 47) u80 80),Z2693,Z2693⟩,⟨Z3642,(R (R (R Z7424 u80 80) u88 88) u94 94),Z3642,Z3642⟩⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R Z4842 u78 78),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z2008,(R (R Z5571 u93 93) u127 127),Z2008,Z2008⟩,⟨(R u53 Z2810 53),(R Z6642 u47 47),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3859⟩,⟨⟨(R u4 Z986 4),(R (R Z4938 u79 79) u93 93),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z2179 106),(R (R Z5827 u109 109) u127 127),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6910,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩,(R Z4052 u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4548,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1505,(R (R Z5114 u93 93) u127 127),Z1505,Z1505⟩,⟨(R u128 Z2492 128),(R Z6160 u47 47),(R u128 Z2492 128),(R u128 Z2492 128)⟩,⟨Z3417,(R (R Z7245 u47 47) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4754 u78 78) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u68 Z1860 68),(R Z5394 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2724 53),(R Z6412 u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3696,(R (R Z7479 u46 46) u80 80),Z3696,Z3696⟩⟩,⟨⟨(R Z678 u46 46),(R Z4870 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z2029,Z5676,Z2029,Z2029⟩,⟨(R Z2883 u64 64),(R Z6704 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩,Z3883⟩,⟨⟨Z1087,(R (R Z4974 u79 79) u93 93),Z1087,Z1087⟩,⟨Z2216,Z5847,Z2216,Z2216⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6976 u88 88),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩,(R Z4115 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4200 u87 87) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,(R Z5023 u79 79),Z1186,Z1186⟩,⟨Z2259,Z5962,Z2259,Z2259⟩,⟨(R Z3180 u64 64),(R (R Z7072 u80 80) u94 94),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z228,Z4678,Z228,Z228⟩,⟨Z1712,Z5188,Z1712,Z1712⟩,⟨Z2610,(R Z6236 u80 80),Z2610,Z2610⟩,⟨Z3530,(R Z7305 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4782 u78 78) u87 87),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1947,(R Z5417 u127 127),Z1947,Z1947⟩,⟨(R u117 Z2750 117),(R Z6514 u92 92),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3763,(R (R Z7675 u47 47) u88 88),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z854 65),(R Z4891 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2066,Z5702,Z2066,Z2066⟩,⟨(R u57 Z2929 57),(R Z6775 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4014 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4290,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1299,(R Z5043 u79 79),Z1299,Z1299⟩,⟨(R (R Z2316 u46 46) u47 47),Z6036,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u128 Z3307 128),(R Z7132 u94 94),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z302,(R Z4718 u127 127),Z302,Z302⟩,⟨Z1787,(R (R Z5284 u87 87) u127 127),Z1787,Z1787⟩,⟨Z2670,(R Z6298 u80 80),Z2670,Z2670⟩,⟨Z3591,(R Z7384 u46 46),Z3591,Z3591⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4817 u78 78) u93 93),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1973,(R (R Z5558 u93 93) u127 127),Z1973,Z1973⟩,⟨(R u117 Z2782 117),(R (R Z6560 u47 47) u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3823,Z7810,Z3823,Z3823⟩⟩,⟨⟨Z915,(R (R Z4913 u79 79) u109 109),Z915,Z915⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5806 u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z2946,(R Z6843 u94 94),Z2946,Z2946⟩,(R Z4035 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4418 u93 93) u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u95 (R u91 Z1386 91) 95),Z5079,(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2454,Z6094,Z2454,Z2454⟩,⟨Z3373,(R (R Z7190 u80 80) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4740 u78 78) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u4 Z1831 4),(R Z5337 u93 93),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2698,(R Z6354 u88 88),Z2698,Z2698⟩,⟨Z3671,(R (R Z7439 u80 80) u92 92),Z3671,Z3671⟩⟩,⟨⟨Z653,(R (R Z4848 u78 78) u127 127),Z653,Z653⟩,⟨Z2012,(R Z5577 u93 93),Z2012,Z2012⟩,⟨(R u53 Z2820 53),(R Z6658 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3866⟩,⟨⟨(R u68 Z999 68),(R Z4945 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u106 Z2183 106),(R Z5833 u109 109),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6922 u94 94),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩,(R (R Z4066 u79 79) u93 93)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4600,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1509,Z5144,Z1509,Z1509⟩,⟨Z2507,(R Z6174 u80 80),Z2507,Z2507⟩,⟨Z3424,(R Z7255 u94 94),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4760 u78 78) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1865,Z5400,Z1865,Z1865⟩,⟨(R u53 Z2731 53),Z6430,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3725,(R (R Z7502 u88 88) u94 94),Z3725,Z3725⟩⟩,⟨⟨Z716,(R (R Z4875 u78 78) u127 127),Z716,Z716⟩,⟨Z2038,(R Z5680 u109 109),Z2038,Z2038⟩,⟨(R u128 Z2893 128),Z6725,(R u128 Z2893 128),(R u128 Z2893 128)⟩,(R Z3898 u79 79)⟩,⟨⟨Z1098,(R (R (R Z4978 u79 79) u93 93) u127 127),Z1098,Z1098⟩,⟨Z2222,(R Z5852 u127 127),Z2222,Z2222⟩,⟨(R Z3073 u64 64),(R Z7024 u47 47),(R Z3073 u64 64),(R Z3073 u64 64)⟩,(R (R Z4119 u79 79) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4134 u93 93),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4999 u79 79),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2233,Z5863,Z2233,Z2233⟩,⟨Z3086,(R Z7053 u80 80),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z186 1),Z4614,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1520,(R Z5166 u109 109),Z1520,Z1520⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6194 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3469,(R Z7284 u47 47),Z3469,Z3469⟩⟩,⟨⟨Z452,(R Z4765 u78 78),Z452,Z452⟩,⟨(R u53 Z1891 53),Z5405,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2738 117),(R Z6462 u88 88),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3733,(R Z7553 u46 46),Z3733,Z3733⟩⟩,⟨⟨Z773,(R (R Z4880 u78 78) u109 109),Z773,Z773⟩,⟨Z2050,Z5689,Z2050,Z2050⟩,⟨(R Z2908 u88 88),(R Z6745 u47 47),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3958⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4230 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1207 u32 32),(R (R Z5029 u79 79) u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u106 Z2269 106),(R Z5986 u92 92),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u128 Z3198 128),(R (R Z7079 u47 47) u80 80),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z254,Z4688,Z254,Z254⟩,⟨Z1744,(R Z5201 u87 87),Z1744,Z1744⟩,⟨Z2635,(R Z6256 u94 94),Z2635,Z2635⟩,⟨Z3547,(R (R Z7340 u47 47) u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u91 Z535 91),(R Z4790 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1954,(R Z5528 u93 93),Z1954,Z1954⟩,⟨(R u53 Z2755 53),(R Z6526 u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3782,(R (R (R Z7727 u46 46) u47 47) u92 92),Z3782,Z3782⟩⟩,⟨⟨Z885,(R Z4896 u78 78),Z885,Z885⟩,⟨Z2073,(R Z5707 u127 127),Z2073,Z2073⟩,⟨(R u121 Z2935 121),(R (R Z6783 u80 80) u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4019 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4310 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1313,(R Z5049 u79 79),Z1313,Z1313⟩,⟨(R u106 Z2385 106),Z6046,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3321,(R Z7159 u46 46),Z3321,Z3321⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4726 u127 127),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1808,(R Z5305 u87 87),Z1808,Z1808⟩,⟨Z2677,(R (R Z6312 u80 80) u94 94),Z2677,Z2677⟩,⟨Z3601,(R Z7395 u47 47),Z3601,Z3601⟩⟩,⟨⟨Z599,(R (R Z4822 u78 78) u93 93),Z599,Z599⟩,⟨Z1978,(R (R Z5564 u93 93) u109 109),Z1978,Z1978⟩,⟨(R u117 Z2787 117),(R Z6614 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3830,(R Z7834 u47 47),Z3830,Z3830⟩⟩,⟨⟨Z970,(R (R Z4925 u79 79) u87 87),Z970,Z970⟩,⟨(R u106 Z2167 106),(R Z5817 u109 109),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 Z2953 57),(R (R Z6878 u46 46) u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4498,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5086,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6126 u92 92),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3384,(R (R Z7199 u47 47) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),(R (R Z4746 u78 78) u79 79),(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨(R u4 Z1838 4),Z5360,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2713,Z6378,Z2713,Z2713⟩,⟨Z3682,(R (R (R Z7450 u47 47) u80 80) u94 94),Z3682,Z3682⟩⟩,⟨⟨Z660,(R Z4854 u78 78),Z660,Z660⟩,⟨Z2021,(R Z5582 u93 93),Z2021,Z2021⟩,⟨(R u117 Z2844 117),(R Z6678 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3876⟩,⟨⟨(R u53 Z1027 53),(R (R Z4951 u79 79) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u106 Z2188 106),Z5838,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u57 Z3011 57),(R (R Z6934 u80 80) u88 88),(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4092 u79 79) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4178,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1127 u94 94),(R (R Z5004 u79 79) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2239,(R Z5868 u127 127),Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7062,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4642 u109 109),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u1 Z1674 1),Z5175,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2581,Z6210,Z2581,Z2581⟩,⟨Z3489,(R (R Z7296 u80 80) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R Z466 u42 42),(R (R (R Z4770 u78 78) u87 87) u93 93),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u117 Z1909 117),Z5410,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),(R (R Z6478 u46 46) u88 88),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3739,(R (R Z7593 u46 46) u94 94),Z3739,Z3739⟩⟩,⟨⟨(R Z784 u32 32),(R Z4884 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2054,Z5694,Z2054,Z2054⟩,⟨(R u57 Z2918 57),(R Z6764 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R (R Z3982 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4248 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1254 57),(R (R Z5033 u79 79) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2276,Z6002,Z2276,Z2276⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z7087,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z270,(R Z4692 u127 127),Z270,Z270⟩,⟨(R u106 Z1752 106),(R (R (R Z5227 u87 87) u93 93) u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2660,Z6274,Z2660,Z2660⟩,⟨Z3568,(R Z7355 u94 94),Z3568,Z3568⟩⟩,⟨⟨(R u4 Z551 4),(R Z4794 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1964,(R (R Z5534 u93 93) u109 109),Z1964,Z1964⟩,⟨(R u53 Z2759 53),(R Z6546 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3789,(R Z7757 u94 94),Z3789,Z3789⟩⟩,⟨⟨Z899,(R (R Z4900 u78 78) u127 127),Z899,Z899⟩,⟨Z2081,(R Z5751 u127 127),Z2081,Z2081⟩,⟨(R u121 Z2939 121),(R (R Z6790 u47 47) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4025 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4390 u93 93) u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5054 u79 79),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2432,Z6070,Z2432,Z2432⟩,⟨Z3351,(R Z7173 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z339 4),(R Z4731 u127 127),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1816,(R Z5310 u87 87),Z1816,Z1816⟩,⟨Z2684,(R Z6330 u80 80),Z2684,Z2684⟩,⟨Z3635,(R (R Z7412 u80 80) u92 92),Z3635,Z3635⟩⟩,⟨⟨Z615,(R Z4838 u78 78),Z615,Z615⟩,⟨(R Z2001 u47 47),(R Z5568 u93 93),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2807 53),Z6630,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3847,(R Z7846 u47 47),Z3847,Z3847⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4934 u79 79) u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z2175 106),(R Z5821 u109 109),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6905 u88 88),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩,(R (R Z4046 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4508,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1471 u31 31),(R Z5109 u93 93),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u128 Z2486 128),Z6146,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3412,(R (R Z7235 u47 47) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4750 u78 78) u79 79) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u68 Z1854 68),Z5388,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2717,Z6394,Z2717,Z2717⟩,⟨Z3691,(R (R Z7470 u46 46) u80 80),Z3691,Z3691⟩⟩,⟨⟨Z669,(R (R Z4858 u78 78) u127 127),Z669,Z669⟩,⟨Z2026,(R (R Z5586 u93 93) u127 127),Z2026,Z2026⟩,⟨Z2878,(R (R Z6692 u46 46) u47 47),Z2878,Z2878⟩,Z3880⟩,⟨⟨(R u117 Z1059 117),(R (R (R Z4971 u79 79) u93 93) u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2210 u47 47),Z5843,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6942 u46 46) u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩,(R Z4108 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4186 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1151 u31 31),(R (R Z5011 u79 79) u127 127),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2247,(R Z5872 u127 127),Z2247,Z2247⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7068 u80 80),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4647 u109 109) u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u65 Z1700 65),Z5183,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,(R Z6224 u47 47),Z2602,Z2602⟩,⟨Z3503,(R Z7302 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4779 u78 78) u87 87),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1937,(R Z5414 u127 127),Z1937,Z1937⟩,⟨(R u117 Z2747 117),(R Z6502 u92 92),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3759,(R (R Z7641 u88 88) u92 92),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4888 u78 78) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2059,Z5699,Z2059,Z2059⟩,⟨(R u57 Z2926 57),(R Z6769 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z3996 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4270,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5040 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2282 106),(R Z6018 u47 47),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u128 (R u96 Z3303 96) 128),(R (R Z7118 u92 92) u94 94),(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4705 u127 127),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1770,(R Z5249 u87 87),Z1770,Z1770⟩,⟨Z2667,(R Z6284 u47 47),Z2667,Z2667⟩,⟨Z3585,(R (R Z7359 u47 47) u94 94),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4798 u78 78) u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1970,(R Z5552 u93 93),Z1970,Z1970⟩,⟨(R u53 Z2763 53),(R (R Z6554 u46 46) u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3803,Z7801,Z3803,Z3803⟩⟩,⟨⟨Z911,(R Z4905 u79 79),Z911,Z911⟩,⟨(R u57 Z2100 57),(R Z5793 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2943 121),(R (R Z6819 u88 88) u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4031 u78 78)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4414 u93 93),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R Z5067 u87 87),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R Z6086 u46 46),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3357,(R Z7184 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4735 u78 78) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u4 Z1825 4),(R (R Z5332 u93 93) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2694,(R (R Z6340 u47 47) u80 80),Z2694,Z2694⟩,⟨Z3644,(R (R Z7428 u80 80) u88 88),Z3644,Z3644⟩⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R Z4845 u78 78),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨Z2009,(R Z5572 u93 93),Z2009,Z2009⟩,⟨(R u53 Z2817 53),(R Z6644 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3860⟩,⟨⟨(R u4 Z987 4),(R Z4940 u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u106 Z2180 106),(R Z5828 u109 109),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2979 121),(R Z6913 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R (R Z4054 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4590 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1506,Z5132,Z1506,Z1506⟩,⟨(R u128 Z2494 128),Z6162,(R u128 Z2494 128),(R u128 Z2494 128)⟩,⟨Z3418,(R Z7246 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z422 65),(R Z4756 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u68 Z1862 68),(R Z5395 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2725 53),Z6418,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3718,(R (R (R Z7483 u46 46) u47 47) u80 80),Z3718,Z3718⟩⟩,⟨⟨Z706,(R Z4872 u78 78),Z706,Z706⟩,⟨Z2030,Z5677,Z2030,Z2030⟩,⟨(R Z2885 u64 64),Z6715,(R Z2885 u64 64),(R Z2885 u64 64)⟩,Z3884⟩,⟨⟨Z1088,(R (R Z4975 u79 79) u93 93),Z1088,Z1088⟩,⟨Z2217,(R Z5849 u127 127),Z2217,Z2217⟩,⟨Z3052,(R (R Z6997 u46 46) u94 94),Z3052,Z3052⟩,(R Z4116 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4206 u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1189,(R Z5025 u79 79),Z1189,Z1189⟩,⟨Z2261,Z5966,Z2261,Z2261⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7074 u80 80),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z248,Z4681,Z248,Z248⟩,⟨Z1724,(R Z5189 u127 127),Z1724,Z1724⟩,⟨Z2611,Z6238,Z2611,Z2611⟩,⟨Z3531,(R Z7310 u94 94),Z3531,Z3531⟩⟩,⟨⟨Z515,(R (R (R Z4783 u78 78) u87 87) u127 127),Z515,Z515⟩,⟨(R Z1948 u46 46),(R Z5523 u93 93),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2751 117),(R (R Z6518 u46 46) u92 92),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3775,(R (R Z7679 u47 47) u88 88),Z3775,Z3775⟩⟩,⟨⟨Z864,(R Z4892 u78 78),Z864,Z864⟩,⟨Z2067,Z5703,Z2067,Z2067⟩,⟨(R u121 Z2930 121),(R Z6776 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4015 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4298,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1300,(R Z5044 u79 79),Z1300,Z1300⟩,⟨(R (R Z2318 u46 46) u47 47),Z6038,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u128 (R u96 Z3308 96) 128),(R (R Z7133 u46 46) u94 94),(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩,⟨⟨Z303,(R Z4719 u127 127),Z303,Z303⟩,⟨Z1789,(R (R (R Z5291 u87 87) u109 109) u127 127),Z1789,Z1789⟩,⟨Z2671,(R (R Z6302 u80 80) u88 88),Z2671,Z2671⟩,⟨Z3594,(R Z7385 u47 47),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4818 u78 78) u93 93) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1974,(R (R Z5559 u93 93) u109 109),Z1974,Z1974⟩,⟨(R u117 Z2783 117),(R Z6562 u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3826,(R Z7820 u47 47),Z3826,Z3826⟩⟩,⟨⟨Z917,(R Z4915 u79 79),Z917,Z917⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5813 u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2947 57),(R (R Z6844 u46 46) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4419 u93 93) u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R u91 Z1391 91) u92 92),Z5081,(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨Z2472,Z6102,Z2472,Z2472⟩,⟨Z3375,(R (R Z7191 u80 80) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4742 u78 78) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u4 Z1833 4),(R Z5338 u93 93),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2703,(R Z6358 u92 92),Z2703,Z2703⟩,⟨Z3672,(R (R (R Z7441 u47 47) u80 80) u92 92),Z3672,Z3672⟩⟩,⟨⟨Z654,(R Z4850 u78 78),Z654,Z654⟩,⟨Z2013,(R Z5578 u93 93),Z2013,Z2013⟩,⟨(R u53 Z2821 53),(R Z6662 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3868⟩,⟨⟨(R u68 Z1006 68),(R Z4946 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u106 Z2184 106),(R (R Z5834 u109 109) u127 127),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z3000 57),Z6924,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4068 u79 79) u93 93)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4602,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1510,(R Z5157 u109 109),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6176 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3425,(R Z7275 u47 47),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z430 65),(R Z4761 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u53 Z1874 53),Z5401,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),(R Z6434 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3727,(R Z7506 u88 88),Z3727,Z3727⟩⟩,⟨⟨Z762,(R (R Z4876 u78 78) u109 109),Z762,Z762⟩,⟨Z2040,(R Z5681 u109 109),Z2040,Z2040⟩,⟨(R u128 Z2896 128),Z6732,(R u128 Z2896 128),(R u128 Z2896 128)⟩,(R Z3907 u87 87)⟩,⟨⟨Z1100,(R Z4993 u79 79),Z1100,Z1100⟩,⟨Z2223,(R Z5856 u127 127),Z2223,Z2223⟩,⟨(R Z3074 u64 64),(R Z7028 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩,(R (R Z4120 u79 79) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4142,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5000 u79 79),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2236,Z5864,Z2236,Z2236⟩,⟨(R u128 Z3089 128),(R Z7056 u88 88),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4622 u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1526 u32 32),(R Z5170 u109 109),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6196 u94 94),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3470,(R (R Z7287 u46 46) u47 47),Z3470,Z3470⟩⟩,⟨⟨Z461,(R Z4766 u78 78),Z461,Z461⟩,⟨(R u117 Z1900 117),(R Z5407 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2739 117),(R Z6466 u88 88),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3735,(R (R Z7567 u88 88) u92 92),Z3735,Z3735⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4881 u78 78) u109 109),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z2051,Z5690,Z2051,Z2051⟩,⟨(R u57 Z2914 57),Z6748,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z3976 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4238 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1208 u32 32),(R (R Z5030 u79 79) u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2270 106),(R Z5990 u94 94),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3209 u94 94),(R Z7080 u80 80),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z257,(R Z4689 u127 127),Z257,Z257⟩,⟨(R u106 Z1746 106),(R Z5205 u87 87),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2644,Z6262,Z2644,Z2644⟩,⟨Z3548,(R Z7341 u88 88),Z3548,Z3548⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4791 u78 78) u109 109),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1959,(R Z5529 u93 93),Z1959,Z1959⟩,⟨(R u53 Z2756 53),(R Z6538 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3784,(R (R Z7751 u47 47) u94 94),Z3784,Z3784⟩⟩,⟨⟨Z890,(R (R Z4897 u78 78) u127 127),Z890,Z890⟩,⟨Z2077,(R Z5742 u127 127),Z2077,Z2077⟩,⟨(R u121 Z2936 121),(R Z6787 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4374 u93 93),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1322,(R (R Z5050 u79 79) u127 127),Z1322,Z1322⟩,⟨(R u106 Z2386 106),Z6050,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3331,(R Z7163 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4727 u127 127),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1813,(R Z5307 u87 87),Z1813,Z1813⟩,⟨Z2678,(R Z6318 u80 80),Z2678,Z2678⟩,⟨Z3613,(R (R Z7399 u80 80) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z602,(R (R Z4823 u78 78) u93 93),Z602,Z602⟩,⟨Z1984,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1984,Z1984⟩,⟨(R u117 Z2788 117),(R Z6618 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3831,Z7835,Z3831,Z3831⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4929 u79 79) u87 87) u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z2169 106),(R Z5818 u109 109),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2955 57),(R Z6891 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4043 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4502,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1420 u32 32),(R Z5087 u127 127),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2481,(R Z6130 u94 94),Z2481,Z2481⟩,⟨Z3385,(R Z7200 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z387,(R (R Z4747 u78 78) u79 79),Z387,Z387⟩,⟨(R u68 Z1848 68),Z5361,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2714,Z6382,Z2714,Z2714⟩,⟨Z3684,(R (R Z7451 u80 80) u94 94),Z3684,Z3684⟩⟩,⟨⟨Z663,(R Z4855 u78 78),Z663,Z663⟩,⟨Z2023,(R (R Z5583 u93 93) u127 127),Z2023,Z2023⟩,⟨(R (R Z2857 u87 87) u127 127),(R Z6680 u47 47),(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩,Z3877⟩,⟨⟨(R u53 Z1032 53),(R (R Z4967 u79 79) u93 93),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2189,Z5839,Z2189,Z2189⟩,⟨(R u57 Z3013 57),(R (R Z6936 u80 80) u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4098 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4179,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5008 u79 79),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2240,Z5869,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7064 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4644 u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u65 Z1689 65),Z5176,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2582,Z6214,Z2582,Z2582⟩,⟨Z3491,(R (R Z7297 u80 80) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z469,(R (R Z4772 u78 78) u87 87),Z469,Z469⟩,⟨(R u117 Z1913 117),(R Z5411 u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2743 117),(R Z6486 u88 88),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3741,(R (R Z7594 u47 47) u94 94),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z814 1),(R Z4885 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2055,Z5695,Z2055,Z2055⟩,⟨(R u57 Z2920 57),Z6766,(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z3984 u78 78) u87 87)⟩⟩,⟨⟨⟨Z35,(R (R Z4250 u87 87) u127 127),Z35,Z35⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5034 u79 79) u109 109),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2278,Z6006,Z2278,Z2278⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z7093,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R Z275 u78 78),Z4697,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u106 Z1755 106),(R (R Z5229 u87 87) u93 93),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2661,(R Z6278 u46 46),Z2661,Z2661⟩,⟨Z3570,(R Z7356 u94 94),Z3570,Z3570⟩⟩,⟨⟨(R u4 Z554 4),(R Z4795 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1965,(R Z5538 u93 93),Z1965,Z1965⟩,⟨(R u53 Z2760 53),(R Z6548 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3794,(R (R Z7759 u46 46) u94 94),Z3794,Z3794⟩⟩,⟨⟨Z901,(R Z4901 u78 78),Z901,Z901⟩,⟨Z2082,(R Z5752 u127 127),Z2082,Z2082⟩,⟨(R u121 Z2940 121),(R Z6796 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4398 u93 93),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1338 u92 92),(R (R Z5055 u79 79) u127 127),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6074,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3352,(R Z7176 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z340 4),(R Z4732 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1817,(R (R Z5312 u87 87) u127 127),Z1817,Z1817⟩,⟨Z2690,(R (R Z6334 u46 46) u80 80),Z2690,Z2690⟩,⟨Z3637,(R (R Z7420 u47 47) u80 80),Z3637,Z3637⟩⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R Z4840 u78 78),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨Z2005,(R Z5569 u93 93),Z2005,Z2005⟩,⟨(R u53 Z2808 53),Z6634,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3854⟩,⟨⟨(R u4 Z982 4),(R (R Z4935 u79 79) u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z2177 106),(R (R Z5822 u109 109) u127 127),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2976 121),(R Z6907 u94 94),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4047 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4520,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1472,(R Z5111 u93 93),Z1472,Z1472⟩,⟨(R u128 Z2488 128),Z6150,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3413,(R Z7236 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4751 u78 78) u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u68 Z1857 68),(R Z5390 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2718,(R Z6402 u88 88),Z2718,Z2718⟩,⟨Z3692,(R Z7472 u80 80),Z3692,Z3692⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4868 u78 78) u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z2027,Z5661,Z2027,Z2027⟩,⟨(R Z2880 u64 64),(R Z6694 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,Z3881⟩,⟨⟨Z1076,(R (R Z4972 u79 79) u93 93),Z1076,Z1076⟩,⟨(R Z2212 u47 47),Z5844,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z3039 121),(R (R Z6943 u47 47) u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4112 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4190 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u31 31),(R (R Z5021 u79 79) u109 109),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2248,Z5954,Z2248,Z2248⟩,⟨Z3158,(R (R Z7070 u80 80) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z219 65),(R Z4671 u127 127),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u65 Z1703 65),Z5184,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2607,Z6226,Z2607,Z2607⟩,⟨Z3527,(R (R Z7303 u46 46) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4780 u78 78) u87 87),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1945 u46 46),Z5415,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2748 117),(R Z6506 u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3761,(R (R (R Z7648 u46 46) u88 88) u94 94),Z3761,Z3761⟩⟩,⟨⟨(R u65 Z843 65),(R Z4889 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2060,Z5700,Z2060,Z2060⟩,⟨(R u57 Z2927 57),Z6773,(R u57 Z2927 57),(R u57 Z2927 57)⟩,(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4278,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5041 u79 79) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2284 106),Z6022,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R Z7123 u92 92),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨Z281,Z4714,Z281,Z281⟩,⟨Z1776,(R Z5266 u87 87),Z1776,Z1776⟩,⟨Z2668,Z6286,Z2668,Z2668⟩,⟨Z3586,(R Z7360 u94 94),Z3586,Z3586⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4814 u78 78) u93 93),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1971,(R Z5555 u93 93),Z1971,Z1971⟩,⟨(R u117 Z2780 117),(R (R Z6556 u46 46) u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3806,Z7803,Z3806,Z3806⟩⟩,⟨⟨Z913,(R (R Z4907 u79 79) u93 93),Z913,Z913⟩,⟨(R u57 Z2102 57),(R (R Z5795 u109 109) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),(R (R Z6829 u92 92) u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4416 u93 93),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R (R Z5072 u87 87) u127 127),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z6090 u47 47),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3359,(R Z7185 u47 47),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4737 u78 78) u79 79) u93 93),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u4 Z1827 4),(R Z5333 u93 93),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2695,(R Z6342 u80 80),Z2695,Z2695⟩,⟨Z3647,(R (R (R Z7431 u47 47) u80 80) u88 88),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z4846 u78 78),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z2010,(R Z5573 u93 93),Z2010,Z2010⟩,⟨(R u53 Z2818 53),Z6646,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3861⟩,⟨⟨(R u4 Z989 4),(R Z4943 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u106 Z2181 106),(R (R Z5831 u109 109) u127 127),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6914 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩,(R (R Z4056 u79 79) u87 87)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4594,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1507,Z5134,Z1507,Z1507⟩,⟨(R u128 Z2497 128),Z6170,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3420,(R (R Z7253 u46 46) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z424 65),(R Z4757 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u68 Z1863 68),(R (R Z5396 u109 109) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),Z6422,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3719,(R (R Z7486 u47 47) u80 80),Z3719,Z3719⟩⟩,⟨⟨Z707,(R Z4873 u78 78),Z707,Z707⟩,⟨Z2032,Z5678,Z2032,Z2032⟩,⟨(R u128 Z2890 128),(R Z6716 u80 80),(R u128 Z2890 128),(R u128 Z2890 128)⟩,Z3885⟩,⟨⟨Z1090,(R (R Z4976 u79 79) u93 93),Z1090,Z1090⟩,⟨Z2220,Z5850,Z2220,Z2220⟩,⟨Z3061,(R (R Z6998 u47 47) u94 94),Z3061,Z3061⟩,(R (R Z4117 u79 79) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4210 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1192,(R Z5026 u79 79),Z1192,Z1192⟩,⟨(R Z2264 u42 42),(R Z5970 u80 80),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7076 u80 80),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z249,Z4682,Z249,Z249⟩,⟨(R Z1734 u42 42),(R Z5191 u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2613,(R Z6246 u88 88),Z2613,Z2613⟩,⟨Z3534,Z7330,Z3534,Z3534⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4785 u78 78) u93 93),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1949 u46 46),(R (R Z5524 u93 93) u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2752 117),(R (R Z6520 u46 46) u92 92),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3776,(R (R (R Z7682 u46 46) u47 47) u88 88),Z3776,Z3776⟩⟩,⟨⟨Z866,(R (R Z4893 u78 78) u127 127),Z866,Z866⟩,⟨Z2068,(R Z5704 u127 127),Z2068,Z2068⟩,⟨(R u121 Z2932 121),Z6777,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4302,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1302,(R (R Z5046 u79 79) u127 127),Z1302,Z1302⟩,⟨(R (R Z2319 u46 46) u47 47),Z6040,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u128 (R u96 Z3309 96) 128),(R (R Z7134 u47 47) u94 94),(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩,⟨⟨Z304,Z4722,Z304,Z304⟩,⟨Z1796,(R Z5294 u87 87),Z1796,Z1796⟩,⟨Z2673,(R (R Z6304 u80 80) u88 88),Z2673,Z2673⟩,⟨Z3595,(R Z7388 u46 46),Z3595,Z3595⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4819 u78 78) u93 93),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1975,(R (R Z5561 u93 93) u109 109),Z1975,Z1975⟩,⟨(R u117 Z2784 117),Z6602,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3827,(R Z7824 u47 47),Z3827,Z3827⟩⟩,⟨⟨(R Z938 u27 27),(R Z4917 u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u121 Z2123 121),Z5814,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),(R (R Z6845 u47 47) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4039 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4478,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5082,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6106,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3376,(R (R Z7192 u80 80) u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4743 u78 78) u79 79) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u4 Z1834 4),(R (R Z5339 u93 93) u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2704,(R Z6362 u94 94),Z2704,Z2704⟩,⟨Z3675,(R (R Z7447 u80 80) u94 94),Z3675,Z3675⟩⟩,⟨⟨Z655,(R (R Z4851 u78 78) u109 109),Z655,Z655⟩,⟨Z2014,(R Z5579 u93 93),Z2014,Z2014⟩,⟨(R u53 Z2822 53),(R Z6664 u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3873⟩,⟨⟨(R u68 Z1012 68),(R Z4948 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2185 106),(R Z5835 u109 109),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3001 57),(R Z6928 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R Z4076 u79 79)⟩⟩,⟨⟨⟨Z175,Z4604,Z175,Z175⟩,⟨Z1517,Z5161,Z1517,Z1517⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6178,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3427,(R Z7279 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z431 65),(R Z4762 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u53 Z1879 53),(R Z5402 u127 127),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),Z6442,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3729,(R Z7510 u88 88),Z3729,Z3729⟩⟩,⟨⟨Z765,(R (R Z4877 u78 78) u109 109),Z765,Z765⟩,⟨Z2044,(R Z5683 u109 109),Z2044,Z2044⟩,⟨Z2897,(R Z6733 u80 80),Z2897,Z2897⟩,Z3930⟩,⟨⟨Z1101,(R (R Z4994 u79 79) u109 109),Z1101,Z1101⟩,⟨Z2224,(R Z5859 u127 127),Z2224,Z2224⟩,⟨(R Z3075 u64 64),(R (R Z7031 u46 46) u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R Z4122 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4158 u109 109),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1125 u88 88),(R (R Z5001 u79 79) u127 127),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2237,(R Z5865 u127 127),Z2237,Z2237⟩,⟨(R u128 Z3095 128),(R Z7057 u92 92),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4626 u109 109),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u1 Z1663 1),(R (R Z5171 u109 109) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6202,Z2560,Z2560⟩,⟨Z3471,(R Z7290 u47 47),Z3471,Z3471⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4767 u78 78) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u117 Z1903 117),Z5408,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),(R Z6470 u88 88),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3737,(R Z7576 u88 88),Z3737,Z3737⟩⟩,⟨⟨Z780,(R (R (R Z4882 u78 78) u109 109) u127 127),Z780,Z780⟩,⟨Z2052,(R Z5692 u127 127),Z2052,Z2052⟩,⟨(R u57 Z2916 57),(R Z6749 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z3977 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4242 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1235,(R (R Z5031 u79 79) u109 109),Z1235,Z1235⟩,⟨(R u106 Z2271 106),(R Z5992 u94 94),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7083 u88 88),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z258,(R Z4690 u127 127),Z258,Z258⟩,⟨(R u106 Z1749 106),(R (R Z5207 u87 87) u127 127),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2645,Z6266,Z2645,Z2645⟩,⟨Z3550,(R (R Z7343 u92 92) u94 94),Z3550,Z3550⟩⟩,⟨⟨Z546,(R Z4792 u78 78),Z546,Z546⟩,⟨Z1961,(R Z5530 u93 93),Z1961,Z1961⟩,⟨(R u53 Z2757 53),(R Z6540 u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3786,(R (R Z7755 u46 46) u94 94),Z3786,Z3786⟩⟩,⟨⟨Z895,(R Z4898 u78 78),Z895,Z895⟩,⟨Z2078,(R Z5746 u127 127),Z2078,Z2078⟩,⟨(R u121 Z2937 121),(R Z6788 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4021 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4377 u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z5052 u79 79),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R u106 Z2391 106),(R Z6054 u88 88),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3337,(R (R Z7167 u46 46) u47 47),Z3337,Z3337⟩⟩,⟨⟨Z334,(R Z4729 u127 127),Z334,Z334⟩,⟨Z1814,(R Z5308 u87 87),Z1814,Z1814⟩,⟨Z2679,(R Z6322 u80 80),Z2679,Z2679⟩,⟨Z3620,(R (R Z7400 u80 80) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z603,(R (R Z4824 u78 78) u93 93),Z603,Z603⟩,⟨(R Z1998 u47 47),(R Z5566 u93 93),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2789 117),(R Z6620 u47 47),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3837,(R (R Z7837 u46 46) u47 47),Z3837,Z3837⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4930 u79 79) u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z2171 106),(R Z5819 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z2972 u42 42),(R Z6897 u46 46),(R Z2972 u42 42),(R Z2972 u42 42)⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4505,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1469 u31 31),(R Z5103 u93 93),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2482,Z6138,Z2482,Z2482⟩,⟨Z3386,(R Z7204 u92 92),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4748 u78 78) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u68 Z1851 68),Z5369,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2715,(R Z6386 u46 46),Z2715,Z2715⟩,⟨Z3686,(R Z7461 u80 80),Z3686,Z3686⟩⟩,⟨⟨Z664,(R Z4856 u78 78),Z664,Z664⟩,⟨Z2024,(R Z5584 u93 93),Z2024,Z2024⟩,⟨Z2859,Z6682,Z2859,Z2859⟩,Z3878⟩,⟨⟨(R u53 Z1038 53),(R (R Z4968 u79 79) u93 93),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2191,Z5840,Z2191,Z2191⟩,⟨(R u121 Z3027 121),(R Z6938 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R Z4100 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4182,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1132,(R Z5009 u79 79),Z1132,Z1132⟩,⟨Z2241,(R Z5870 u127 127),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7065 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4645 u109 109) u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u65 Z1692 65),Z5181,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2584,(R Z6218 u46 46),Z2584,Z2584⟩,⟨Z3495,(R Z7299 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u106 Z470 106),(R (R (R Z4776 u78 78) u87 87) u109 109),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1924,Z5412,Z1924,Z1924⟩,⟨(R u117 Z2744 117),(R (R Z6494 u92 92) u94 94),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3756,(R Z7620 u47 47),Z3756,Z3756⟩⟩,⟨⟨(R u1 Z823 1),(R Z4886 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2056,(R Z5697 u127 127),Z2056,Z2056⟩,⟨(R u57 Z2921 57),(R Z6767 u88 88),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z3985 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4258 u93 93),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5035 u79 79) u109 109) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2280 106),Z6010,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z7108 u88 88) u94 94),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R Z276 u78 78),Z4699,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1761,(R (R Z5232 u87 87) u93 93),Z1761,Z1761⟩,⟨Z2665,(R Z6280 u46 46),Z2665,Z2665⟩,⟨Z3582,(R Z7357 u94 94),Z3582,Z3582⟩⟩,⟨⟨(R u4 Z555 4),(R Z4796 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1966,(R (R Z5541 u93 93) u127 127),Z1966,Z1966⟩,⟨(R u53 Z2761 53),(R Z6550 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3799,(R (R Z7760 u47 47) u94 94),Z3799,Z3799⟩⟩,⟨⟨Z905,(R (R Z4902 u78 78) u127 127),Z905,Z905⟩,⟨Z2083,(R Z5790 u109 109),Z2083,Z2083⟩,⟨(R u121 Z2941 121),Z6798,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4027 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4406 u93 93),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1339 u94 94),(R (R Z5056 u79 79) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6078,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3353,(R Z7178 u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4733 u78 78) u79 79),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1818,(R Z5328 u93 93),Z1818,Z1818⟩,⟨Z2692,(R (R Z6336 u46 46) u80 80),Z2692,Z2692⟩,⟨Z3641,(R (R (R Z7423 u80 80) u88 88) u92 92),Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4841 u78 78) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z2007,(R Z5570 u93 93),Z2007,Z2007⟩,⟨(R u53 Z2809 53),(R Z6638 u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3858⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4936 u79 79) u87 87) u127 127),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z2178 106),(R Z5826 u109 109),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2977 121),Z6909,(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R (R Z4048 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4542,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1473 u31 31),(R Z5113 u93 93),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2491,(R Z6154 u46 46),Z2491,Z2491⟩,⟨Z3415,(R (R Z7238 u92 92) u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z418 65),(R Z4752 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u68 Z1859 68),(R Z5393 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2721 53),(R Z6410 u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3694,(R (R Z7475 u46 46) u80 80),Z3694,Z3694⟩⟩,⟨⟨(R Z676 u46 46),(R Z4869 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z2028,(R Z5672 u109 109),Z2028,Z2028⟩,⟨(R Z2881 u64 64),(R Z6702 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3882⟩,⟨⟨Z1079,(R (R Z4973 u79 79) u93 93),Z1079,Z1079⟩,⟨(R Z2215 u47 47),(R Z5846 u127 127),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6944 u80 80),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩,(R Z4113 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4198 u87 87) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1155 u31 31),(R Z5022 u79 79),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2249,Z5958,Z2249,Z2249⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7071 u80 80) u92 92),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z225,Z4676,Z225,Z225⟩,⟨Z1706,(R Z5186 u127 127),Z1706,Z1706⟩,⟨Z2608,(R Z6234 u80 80),Z2608,Z2608⟩,⟨Z3528,(R (R Z7304 u47 47) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z493,(R (R Z4781 u78 78) u87 87),Z493,Z493⟩,⟨(R Z1946 u46 46),(R Z5416 u127 127),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2749 117),(R Z6510 u92 92),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3762,(R (R (R Z7649 u47 47) u88 88) u94 94),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z845 65),(R Z4890 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2062,(R Z5701 u127 127),Z2062,Z2062⟩,⟨(R u57 Z2928 57),Z6774,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4013 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4282 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1288,(R Z5042 u79 79),Z1288,Z1288⟩,⟨Z2293,Z6034,Z2293,Z2293⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7131 u94 94),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨Z301,(R Z4717 u127 127),Z301,Z301⟩,⟨Z1782,(R Z5283 u87 87),Z1782,Z1782⟩,⟨Z2669,(R Z6294 u80 80),Z2669,Z2669⟩,⟨Z3589,(R Z7379 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4815 u78 78) u93 93),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1972,(R Z5556 u93 93),Z1972,Z1972⟩,⟨(R u117 Z2781 117),(R (R Z6558 u47 47) u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3809,Z7806,Z3809,Z3809⟩⟩,⟨⟨Z914,(R Z4912 u79 79),Z914,Z914⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5803,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2945 121),(R Z6842 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4034 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4417 u93 93) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5074 u93 93),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z6092 u47 47),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3372,Z7186,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4739 u78 78) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u4 Z1828 4),(R Z5336 u93 93),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2697,Z6350,Z2697,Z2697⟩,⟨Z3651,(R (R (R Z7434 u80 80) u92 92) u94 94),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4847 u78 78),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z2011,(R (R Z5576 u93 93) u127 127),Z2011,Z2011⟩,⟨(R u53 Z2819 53),Z6654,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3862⟩,⟨⟨(R u4 Z990 4),(R (R Z4944 u79 79) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z2182 106),(R Z5832 u109 109),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 Z2981 121),(R Z6920 u88 88),(R u121 Z2981 121),(R u121 Z2981 121)⟩,(R Z4060 u79 79)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4596,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1508,(R Z5137 u127 127),Z1508,Z1508⟩,⟨(R Z2502 u80 80),Z6172,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3422,(R (R Z7254 u47 47) u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z427 65),(R Z4759 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u68 Z1864 68),Z5399,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),Z6426,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3722,(R (R Z7501 u88 88) u92 92),Z3722,Z3722⟩⟩,⟨⟨Z710,(R Z4874 u78 78),Z710,Z710⟩,⟨Z2033,(R Z5679 u127 127),Z2033,Z2033⟩,⟨Z2891,(R Z6719 u88 88),Z2891,Z2891⟩,Z3886⟩,⟨⟨Z1093,(R (R Z4977 u79 79) u93 93),Z1093,Z1093⟩,⟨Z2221,(R Z5851 u127 127),Z2221,Z2221⟩,⟨Z3072,(R Z7023 u46 46),Z3072,Z3072⟩,(R (R Z4118 u79 79) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4218 u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1203 u32 32),(R Z5027 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2266 u42 42),Z5974,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3183 u46 46),(R Z7077 u80 80),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z250,Z4683,Z250,Z250⟩,⟨(R Z1736 u42 42),(R Z5192 u127 127),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,(R Z6250 u92 92),Z2623,Z2623⟩,⟨Z3540,(R (R Z7333 u88 88) u94 94),Z3540,Z3540⟩⟩,⟨⟨(R Z518 u27 27),(R Z4787 u78 78),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1950 u46 46),(R Z5525 u93 93),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2753,(R (R Z6522 u47 47) u92 92),Z2753,Z2753⟩,⟨Z3778,(R (R (R Z7693 u46 46) u92 92) u94 94),Z3778,Z3778⟩⟩,⟨⟨Z879,(R Z4894 u78 78),Z879,Z879⟩,⟨Z2071,Z5705,Z2071,Z2071⟩,⟨(R u121 Z2933 121),(R (R Z6781 u80 80) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4017 u78 78) u109 109)⟩⟩,⟨⟨⟨Z88,Z4306,Z88,Z88⟩,⟨Z1305,(R Z5047 u79 79),Z1305,Z1305⟩,⟨(R Z2320 u46 46),(R Z6042 u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7135 u94 94),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4724,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1802,(R Z5295 u87 87),Z1802,Z1802⟩,⟨Z2674,(R (R Z6306 u80 80) u92 92),Z2674,Z2674⟩,⟨Z3596,Z7390,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4820 u78 78) u93 93),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1976,(R (R Z5562 u93 93) u109 109),Z1976,Z1976⟩,⟨(R u117 Z2785 117),Z6606,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3828,(R (R Z7827 u46 46) u47 47),Z3828,Z3828⟩⟩,⟨⟨(R u91 Z958 91),(R Z4919 u79 79),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u121 Z2125 121),(R Z5815 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2950 57),(R Z6846 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩,(R Z4040 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4482 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5084,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6110 u80 80),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3378,(R Z7194 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4744 u78 78) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u4 Z1836 4),(R Z5355 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2705,Z6370,Z2705,Z2705⟩,⟨Z3677,(R (R Z7448 u80 80) u94 94),Z3677,Z3677⟩⟩,⟨⟨Z657,(R Z4852 u78 78),Z657,Z657⟩,⟨Z2018,(R (R Z5580 u93 93) u127 127),Z2018,Z2018⟩,⟨(R u117 Z2833 117),Z6666,(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3874⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R Z4949 u79 79),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u106 Z2186 106),(R (R Z5836 u109 109) u127 127),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3002 57),(R Z6929 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩,(R Z4080 u79 79)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4610,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1518,Z5163,Z1518,Z1518⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6184,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R Z7280 u47 47),Z3428,Z3428⟩⟩,⟨⟨Z436,(R Z4763 u78 78),Z436,Z436⟩,⟨(R u53 Z1885 53),Z5403,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),(R (R Z6450 u88 88) u92 92),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3730,(R Z7520 u92 92),Z3730,Z3730⟩⟩,⟨⟨Z767,(R (R Z4878 u78 78) u109 109),Z767,Z767⟩,⟨Z2046,(R Z5685 u109 109),Z2046,Z2046⟩,⟨(R u128 Z2899 128),(R Z6736 u88 88),(R u128 Z2899 128),(R u128 Z2899 128)⟩,Z3950⟩,⟨⟨Z1108,(R Z4996 u79 79),Z1108,Z1108⟩,⟨Z2226,(R Z5861 u127 127),Z2226,Z2226⟩,⟨(R u128 Z3083 128),(R Z7038 u80 80),(R u128 Z3083 128),(R u128 Z3083 128)⟩,Z4126⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27374 ok27374)
