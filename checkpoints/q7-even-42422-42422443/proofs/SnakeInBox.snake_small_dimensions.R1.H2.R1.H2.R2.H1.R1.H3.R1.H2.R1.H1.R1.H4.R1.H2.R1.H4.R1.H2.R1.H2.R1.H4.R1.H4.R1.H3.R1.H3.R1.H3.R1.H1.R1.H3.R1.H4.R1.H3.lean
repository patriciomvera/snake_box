import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s30313 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 229383) (lf 286725) (lf 286725)) (node (lf 88858040197222780681601030) (lf 15435874382) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026937276495052932) (lf 7010429357724455305228) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2023603)) (node (node (lf 13624369291) (lf 17046757502) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 1144031961552781398) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726246480931749908) (lf 6789122473134578204686) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8389566573)) (node (node (lf 12282159251) (lf 1135023662652096540) (lf 12282159251) (lf 12282159251)) (node (lf 103916265447603) (lf 1022425976996937748) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698504347) (lf 6789122477532624715798) (lf 14698504347) (lf 14698504347)) (lf 3244321)) (node (node (lf 10805797015) (lf 116560312827956) (lf 10805797015) (lf 10805797015)) (node (lf 103916399583387) (lf 1022425978204897318) (lf 103916399583387) (lf 103916399583387)) (node (lf 13282196222757367775272) (lf 8117423164328507850784) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3408215))) (node (node (node (lf 1597579) (lf 94567060471852) (lf 1597579) (lf 1597579)) (node (lf 3825541159) (lf 138552827412566) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 8117261023746805940236) (lf 5973286981) (lf 5973286981)) (lf 7852433461)) (node (node (lf 1140973581) (lf 1144039658738401380) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155303) (lf 9298194966416557129828) (lf 105015240155303) (lf 105015240155303)) (node (lf 12618104419557713788998) (lf 8117540248023215046670) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8523817057)) (node (node (lf 10268893333) (lf 1117019159478976540) (lf 10268893333) (lf 10268893333)) (node (lf 34638441930775) (lf 1022425977131155478) (lf 34638441930775) (lf 34638441930775)) (node (lf 139103053766869) (lf 7010483408616565243930) (lf 139103053766869) (lf 139103053766869)) (lf 3408175)) (node (node (lf 12819030159) (lf 9371981916323250487348) (lf 12819030159) (lf 12819030159)) (node (lf 68723570745373) (lf 1022425979412856888) (lf 68723570745373) (lf 68723570745373)) (node (lf 909355) (lf 8117540260117842952228) (lf 909355) (lf 909355)) (lf 3514795))) (node (node (node (lf 319495) (lf 1135007170716205110) (lf 319495) (lf 319495)) (node (lf 15637815465) (lf 139653278580836) (lf 15637815465) (lf 15637815465)) (node (lf 14832722117) (lf 8117315066942334484492) (lf 14832722117) (lf 14832722117)) (lf 17114783975)) (node (node (lf 14161191059) (lf 837768490630152220) (lf 14161191059) (lf 14161191059)) (node (lf 1369121227842846736) (lf 1022424876948422668) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1777753) (lf 6493974571253223391252) (lf 1777753) (lf 1777753)) (lf 3260681)) (node (node (lf 10404369013426366930962) (lf 136350985551916) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515577) (lf 1022407286104293408) (lf 1515577) (lf 1515577)) (node (lf 811075) (lf 8117396139432208695322) (lf 811075) (lf 811075)) (lf 3178809)) (node (node (lf 2617548835) (lf 8486457137089800208438) (lf 2617548835) (lf 2617548835)) (node (lf 1432179320012849198) (lf 1130531062436134972) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 7315693613) (lf 8560118009296671146032) (lf 7315693613) (lf 7315693613)) (lf 3285391))) (node (node (node (lf 1253509) (lf 14630838362) (lf 1253509) (lf 1253509)) (node (lf 6862972516324592599178) (lf 9150548947436481200212) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698586323) (lf 5903624714399380570126) (lf 14698586323) (lf 14698586323)) (lf 136904835801273)) (node (node (lf 117110136283283) (lf 639004) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 1022435872199081998) (lf 12148170899) (lf 12148170899)) (node (lf 119311374647448) (lf 7969786154746709934100) (lf 119311374647448) (lf 119311374647448)) (lf 3277077)) (node (node (lf 51129237069845) (lf 125356003328046) (lf 51129237069845) (lf 51129237069845)) (node (lf 1116994424628740264) (lf 1022413883442593828) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 108203214782563847118798886) (lf 7969741125347505913888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195205)) (node (node (lf 99517145063587) (lf 119859250413626) (lf 99517145063587) (lf 99517145063587)) (node (lf 13356277955) (lf 1044959922616074328) (lf 13356277955) (lf 13356277955)) (node (lf 1958065) (lf 8117459208518689669180) (lf 1958065) (lf 1958065)) (lf 3539325)))) (node (node (node (node (lf 548875) (lf 125353251864604) (lf 548875) (lf 548875)) (node (lf 100617059360931) (lf 117661971955796) (lf 100617059360931) (lf 100617059360931)) (node (lf 56630687948871) (lf 8559955859918876213260) (lf 56630687948871) (lf 56630687948871)) (lf 1859795)) (node (node (lf 80999653353768227677749252) (lf 116557293027412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846771849111306380) (lf 9298276023513268551766) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510599237829) (lf 8117315068041846112270) (lf 121510599237829) (lf 121510599237829)) (lf 16980590812)) (node (node (lf 7896026202252887867526) (lf 1117010363385823260) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 99517816152213) (lf 1130524462681915412) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332555817045) (lf 6936723451720333836310) (lf 53332555817045) (lf 53332555817045)) (lf 3178789)) (node (node (lf 10805764239) (lf 125356405981236) (lf 10805764239) (lf 10805764239)) (node (lf 9224218816401005428890) (lf 1022418282294476848) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16712016103) (lf 8117540257918819696672) (lf 16712016103) (lf 16712016103)) (lf 3211609))) (node (node (node (lf 7158066364012550996100) (lf 95666572099630) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 126458467762266) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 6789122472035066576908) (lf 1663051) (lf 1663051)) (lf 8121147479)) (node (node (lf 3288473613) (lf 1144052852743716988) (lf 3288473613) (lf 3288473613)) (node (lf 105015105904807) (lf 124807724097604) (lf 105015105904807) (lf 105015105904807)) (node (lf 119311441748167) (lf 8117243013746342936596) (lf 119311441748167) (lf 119311441748167)) (lf 211114555015264)) (node (node (lf 10805780629) (lf 95669054717996) (lf 10805780629) (lf 10805780629)) (node (lf 93696104730988573316399126) (lf 1022405086678351898) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 17114554583) (lf 6125057707475405668378) (lf 17114554583) (lf 17114554583)) (lf 3211569)) (node (node (lf 855771900466610318) (lf 12214452278) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 139100905971885) (lf 990893079735795768) (lf 139100905971885) (lf 139100905971885)) (node (lf 109412288176133264657432618) (lf 8117360117232259432486) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457381))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1368199) (lf 1368199)) (node (lf 3959791659) (lf 138555109113976) (lf 3959791659) (lf 3959791659)) (node (lf 1810573) (lf 8117360102938608271372) (lf 1810573) (lf 1810573)) (lf 16577781943)) (node (node (lf 12013756563) (lf 98962489376796) (lf 12013756563) (lf 12013756563)) (node (lf 11879686313) (lf 1130524462145044492) (lf 11879686313) (lf 11879686313)) (node (lf 53332287348809) (lf 7969714097152671875092) (lf 53332287348809) (lf 53332287348809)) (lf 3195149)) (node (node (lf 12550627467) (lf 1035922479141093420) (lf 12550627467) (lf 12550627467)) (node (lf 11511025036863824265240) (lf 1022420480244023328) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1859747) (lf 7969849208440028119066) (lf 1859747) (lf 1859747)) (lf 3359035)) (node (node (lf 12013838499) (lf 8486466144289054965814) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866551) (lf 1022435875420307518) (lf 140200551866551) (lf 140200551866551)) (node (lf 7449927727) (lf 8117423173124600873008) (lf 7449927727) (lf 7449927727)) (lf 3424627))) (node (node (node (lf 1138699) (lf 1106016) (lf 1138699) (lf 1138699)) (node (lf 33538124849165) (lf 1026937269984690260) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430134467) (lf 8117234003248553295886) (lf 14430134467) (lf 14430134467)) (lf 1121531562716496056)) (node (node (lf 7822230218758660702340) (lf 786460) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 1022401787740766228) (lf 12550824099) (lf 12550824099)) (node (lf 51133398278171) (lf 8117396136133673811988) (lf 51133398278171) (lf 51133398278171)) (lf 3211543)) (node (node (lf 18143888187405) (lf 139649654702126) (lf 18143888187405) (lf 18143888187405)) (node (lf 1531963) (lf 1022424878559035428) (lf 1531963) (lf 1531963)) (node (lf 131407143297191) (lf 7969786161343779700768) (lf 131407143297191) (lf 131407143297191)) (lf 3162439)) (node (node (lf 99517413531813) (lf 136351925076026) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 6124958620587021942796) (lf 14161633475) (lf 14161633475)) (node (lf 958563) (lf 8117540277710028996676) (lf 958563) (lf 958563)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 126452897726492) (lf 1204357) (lf 1204357)) (node (lf 6715398561535624495238) (lf 126458065109076) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117661100425350) (lf 5903651734897633214476) (lf 117661100425350) (lf 117661100425350)) (lf 8389599349)) (node (node (lf 9887652997286160605188) (lf 1144034161180262490) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 26941189316623) (lf 9298185953719744233562) (lf 26941189316623) (lf 26941189316623)) (node (lf 990910679573217476) (lf 7010609502809062080526) (lf 990910679573217476) (lf 990910679573217476)) (lf 8523800687)) (node (node (lf 3825410071) (lf 125351037239324) (lf 3825410071) (lf 3825410071)) (node (lf 103915996881045) (lf 1130491477466808342) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133398294557) (lf 7010609507207108591638) (lf 51133398294557) (lf 51133398294557)) (lf 3309861)) (node (node (lf 1319055) (lf 139650057355316) (lf 1319055) (lf 1319055)) (node (lf 33539064504349) (lf 1022425978875985968) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638241449) (lf 6936723459416915230756) (lf 15638241449) (lf 15638241449)) (lf 3359067))) (node (node (node (lf 565253) (lf 1144009971924451374) (lf 565253) (lf 565253)) (node (lf 11342766245) (lf 15301640288) (lf 11342766245) (lf 11342766245)) (node (lf 1663171) (lf 8117288045344570212364) (lf 1663171) (lf 1663171)) (lf 8523800631)) (node (node (lf 1812111379) (lf 954857684640038940) (lf 1812111379) (lf 1812111379)) (node (lf 8781442908838841073806) (lf 1022401787203895308) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 135804250415303) (lf 6789095454835348815892) (lf 135804250415303) (lf 135804250415303)) (lf 3326211)) (node (node (lf 14563942553) (lf 9371783753541599313964) (lf 14563942553) (lf 14563942553)) (node (lf 135802505339063) (lf 1022418280818081818) (lf 135802505339063) (lf 135802505339063)) (node (lf 17047437526) (lf 8117315074638915878938) (lf 17047437526) (lf 17047437526)) (lf 3375413)) (node (node (lf 1297054836503805968) (lf 12214599734) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 138551150198956) (lf 1044959920468590648) (lf 138551150198956) (lf 138551150198956)) (node (lf 1958059) (lf 7969822193439333613606) (lf 1958059) (lf 1958059)) (lf 3457383))) (node (node (node (lf 335889) (lf 1144016568994218042) (lf 335889) (lf 335889)) (node (lf 11611234467) (lf 1135023662652096590) (lf 11611234467) (lf 11611234467)) (node (lf 1504262753983479878) (lf 8117396131735627300876) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 66528440164409)) (node (node (lf 46732801187861) (lf 1135006070465789980) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 1022405085873045518) (lf 3959857203) (lf 3959857203)) (node (lf 103971162662587912732344344) (lf 6936714443421567451156) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3326221)) (node (node (lf 120409073868939) (lf 819750796135940142) (lf 120409073868939) (lf 120409073868939)) (node (lf 11511308765289616048152) (lf 1022425977802244128) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 107598678076773038304280612) (lf 8560280126788628873242) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506491)) (node (node (lf 8338730055520019054755) (lf 8486529194683838267446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819292335) (lf 1022435875822960708) (lf 12819292335) (lf 12819292335)) (node (lf 1958119) (lf 8117540266714912718896) (lf 1958119) (lf 1958119)) (lf 3187075))) (node (node (node (lf 9597722763) (lf 15436144742) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511147) (lf 9150611997831264501844) (lf 103915728511147) (lf 103915728511147)) (node (lf 8043744303020015894674) (lf 7305586271203111387150) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1040507)) (node (node (lf 10256632912558071889926) (lf 16912449564) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 33538930286629) (lf 1022407285298987028) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584816600607743361050) (lf 7969849205141493235732) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3326231)) (node (node (lf 51129505521677) (lf 9150548926545760272430) (lf 51129505521677) (lf 51129505521677)) (node (lf 94905178124558541550665754) (lf 1044959919126413348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 7305739403486046912544) (lf 1908841) (lf 1908841)) (lf 3408207)) (node (node (lf 8412490009117514285188) (lf 9150548933142830039098) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 55531042054213) (lf 8117206980551277395980) (lf 55531042054213) (lf 55531042054213)) (lf 974899) (lf 3244417)))) (node (node (node (node (lf 1204359) (lf 139646903238684) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 119861129461846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 6936669403027247153164) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8389566549)) (node (node (lf 43433863553039) (lf 139647037456480) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943849737030778894) (lf 1135033558256894048) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 990910679573102740) (lf 7969876223440722624526) (lf 990910679573102740) (lf 990910679573102740)) (lf 17114718399)) (node (node (lf 5972893717) (lf 139646433230876) (lf 5972893717) (lf 5972893717)) (node (lf 846776247694688404) (lf 1022418280549646358) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 68725987057693) (lf 6125039693076896153626) (lf 68725987057693) (lf 68725987057693)) (lf 3260711)) (node (node (lf 1269911) (lf 9150548929844295155764) (lf 1269911) (lf 1269911)) (node (lf 68723570860061) (lf 1044959919931719728) (lf 68723570860061) (lf 68723570860061)) (node (lf 1007725) (lf 6936804524210208047140) (lf 1007725) (lf 1007725)) (lf 3490139))) (node (node (node (lf 1613957) (lf 98965106982964) (lf 1613957) (lf 1613957)) (node (lf 11879653541) (lf 17046683744) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 7231862344203410636812) (lf 14698504331) (lf 14698504331)) (lf 17114800375)) (node (node (lf 5570224147) (lf 11677319196) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 1022413881831981068) (lf 1450033) (lf 1450033)) (node (lf 16577650887) (lf 8117261028144852451348) (lf 16577650887) (lf 16577650887)) (lf 3383707)) (node (node (lf 50031738724379) (lf 119858310889516) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925142) (lf 1022425977399590938) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288929) (lf 8117360110635189665818) (lf 6510288929) (lf 6510288929)) (lf 3408183)) (node (node (lf 1297089471455625232) (lf 138550679928886) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 34638576148527) (lf 1130512370738184252) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056363) (lf 7969849215037097885734) (lf 2056363) (lf 2056363)) (lf 3359083))) (node (node (node (lf 79791760605869320014184452) (lf 14228185172) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 1135043453861691470) (lf 12550791339) (lf 12550791339)) (node (lf 5839167571) (lf 7969849200743446724620) (lf 5839167571) (lf 5839167571)) (lf 66527500640313)) (node (node (lf 83418980840616371454885892) (lf 1135007169977434140) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3959840787) (lf 1022418280012775438) (lf 3959840787) (lf 3959840787)) (node (lf 136903762043093) (lf 8117306064141126238228) (lf 136903762043093) (lf 136903762043093)) (lf 3260687)) (node (node (lf 33537319477275) (lf 116559910174766) (lf 33537319477275) (lf 33537319477275)) (node (lf 136901614297241) (lf 1022438072430329888) (lf 136901614297241) (lf 136901614297241)) (node (lf 127558718603428) (lf 6936714450018637217824) (lf 127558718603428) (lf 127558718603428)) (lf 3350935)) (node (node (lf 55528894341157) (lf 9298276005921082507318) (lf 55528894341157) (lf 55528894341157)) (node (lf 1144019321196298414) (lf 1022438074980466758) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 16040911023) (lf 8117423177522647384120) (lf 16040911023) (lf 16040911023)) (lf 3416479))) (node (node (node (lf 10403045515) (lf 16912539772) (lf 10403045515) (lf 10403045515)) (node (lf 103915460059277) (lf 9372081013107238862932) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972254741) (lf 7010456380421731205134) (lf 48933972254741) (lf 48933972254741)) (lf 2089211)) (node (node (lf 10268893331) (lf 981901273039798300) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 1022418280415428628) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853147) (lf 8560280123490093989908) (lf 14832853147) (lf 14832853147)) (lf 3375389)) (node (node (lf 51131384569877) (lf 7822239241346715402292) (lf 51131384569877) (lf 51131384569877)) (node (lf 105016045559987) (lf 1130506871703568422) (lf 105016045559987) (lf 105016045559987)) (node (lf 66527500754985) (lf 7969840204539308245024) (lf 66527500754985) (lf 66527500754985)) (lf 3391829)) (node (node (lf 1368103) (lf 14362001486) (lf 1368103) (lf 1368103)) (node (lf 11953940565910847266820) (lf 6124985642184786214924) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 111830139851395718072385586) (lf 98965106622492))))) (node (node (node (node (node (lf 155655) (lf 1105948) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 16643981390) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 7231790286609372577804) (lf 1630279) (lf 1630279)) (lf 2056419)) (node (node (lf 7453250302387237781643) (lf 9060483150) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846773498580123812) (lf 8486529212276024311894) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510599237843) (lf 7969714093854136991758) (lf 121510599237843) (lf 121510599237843)) (lf 8389500989)) (node (node (lf 14429642899) (lf 1144030862041055260) (lf 14429642899) (lf 14429642899)) (node (lf 101716973740181) (lf 972858890016981012) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410684874907) (lf 7969714098252183502870) (lf 120410684874907) (lf 120410684874907)) (lf 3277089)) (node (node (lf 10805797007) (lf 117659824472116) (lf 10805797007) (lf 10805797007)) (node (lf 9224227824150620029098) (lf 1022435873809694758) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13282196222757233557544) (lf 7305793446681575456800) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3424599))) (node (node (node (lf 1335443) (lf 1135001673023848492) (lf 1335443) (lf 1335443)) (node (lf 7046766631) (lf 139652339056726) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 8559982881516640485388) (lf 7047028805) (lf 7047028805)) (lf 2023543)) (node (node (lf 2214731791) (lf 1135033558861054054) (lf 2214731791) (lf 2214731791)) (node (lf 97318524477583) (lf 9372063007504822370404) (lf 97318524477583) (lf 97318524477583)) (node (lf 12618104419557713788950) (lf 5903633724897170210836) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8389599329)) (node (node (lf 10805780631) (lf 1135033558256893980) (lf 10805780631) (lf 10805780631)) (node (lf 31339772698647) (lf 1022435872735952918) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353243) (lf 7969714100451206758426) (lf 16980353243) (lf 16980353243)) (lf 3457327)) (node (node (lf 1237135) (lf 9372062981116543303732) (lf 1237135) (lf 1237135)) (node (lf 103916399665325) (lf 972878681226281016) (lf 103916399665325) (lf 103916399665325)) (node (lf 811083) (lf 8560280132286187012132) (lf 811083) (lf 811083)) (lf 3375461))) (node (node (node (lf 581639) (lf 1144014369836744758) (lf 581639) (lf 581639)) (node (lf 15637881001) (lf 136354877866086) (lf 15637881001) (lf 15637881001)) (node (lf 14832722061) (lf 6789194529629104635916) (lf 14832722061) (lf 14832722061)) (lf 17114783959)) (node (node (lf 10403111059) (lf 12080021532) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227708629008) (lf 1022425976460066828) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53332287348821) (lf 6789122476433113088020) (lf 53332287348821) (lf 53332287348821)) (lf 3293449)) (node (node (lf 10404369013426366930954) (lf 138550008840236) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 31339772813353) (lf 1022408385615937568) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876195) (lf 7010609509406131847194) (lf 1876195) (lf 1876195)) (lf 3227961)) (node (node (lf 87650737709102135901454371) (lf 9298113876334496874550) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1432213954964701238) (lf 1022424880303865918) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 8389500973) (lf 7010609521500759752752) (lf 8389500973) (lf 8389500973)) (lf 3482023))) (node (node (node (lf 1384581) (lf 786437) (lf 1384581) (lf 1384581)) (node (lf 1417261) (lf 9298122900026426048596) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 6124985643284297842702) (lf 14295916739) (lf 14295916739)) (lf 136905708339416)) (node (node (lf 117110136316053) (lf 14227767324) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550856883) (lf 1022438071222370318) (lf 12550856883) (lf 12550856883)) (node (lf 136354006220952) (lf 8117360107336654782484) (lf 136354006220952) (lf 136354006220952)) (lf 3293461)) (node (node (lf 33537051025421) (lf 126455514972206) (lf 33537051025421) (lf 33537051025421)) (node (lf 1116994424628740248) (lf 1022418281489170468) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 108203214782563297027211302) (lf 8117315077937450762272) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260741)) (node (node (lf 99517413499043) (lf 12483035194) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 1044959922884509788) (lf 14161584323) (lf 14161584323)) (node (lf 1908913) (lf 8117540273311982485564) (lf 1908913) (lf 1908913)) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 125351036682247) (lf 286739) (lf 286739)) (node (lf 127005338427555) (lf 119860995244116) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 5903633720499123699724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859763)) (node (node (lf 9887580933094851559428) (lf 1035945571099918422) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846773498580074636) (lf 1026940568519573594) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510599237781) (lf 6936768483318561112078) (lf 121510599237781) (lf 121510599237781)) (lf 16980590780)) (node (node (lf 1253401) (lf 119853210615836) (lf 1253401) (lf 1253401)) (node (lf 103916265447589) (lf 1044959918052671508) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725987057755) (lf 7305658333195195957270) (lf 68725987057755) (lf 68725987057755)) (lf 3195173)) (node (node (lf 12819112087) (lf 126455917625396) (lf 12819112087) (lf 12819112087)) (node (lf 9224227823600260169882) (lf 1022420481317765168) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257833) (lf 8560262115688654241824) (lf 15638257833) (lf 15638257833)) (lf 3227993))) (node (node (node (lf 106501) (lf 1035923580867362862) (lf 106501) (lf 106501)) (node (lf 3825606697) (lf 136354072559706) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 6936696424625011425292) (lf 6107553867) (lf 6107553867)) (lf 8121147447)) (node (node (lf 3288604689) (lf 1144052852877934716) (lf 3288604689) (lf 3288604689)) (node (lf 105015105872015) (lf 1022395190134030348) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564384967) (lf 5903651739295679725588) (lf 14564384967) (lf 14564384967)) (lf 3162371)) (node (node (lf 12416393365) (lf 98967589650476) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091763) (lf 1022407285701640218) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794263) (lf 6789149501329412243482) (lf 1794263) (lf 1794263)) (lf 3244337)) (node (node (lf 1318945) (lf 116560447045686) (lf 1318945) (lf 1318945)) (node (lf 103916332548268) (lf 1022438074040942648) (lf 103916332548268) (lf 103916332548268)) (node (lf 1958115) (lf 8560081975002093977638) (lf 1958115) (lf 1958115)) (lf 3359079))) (node (node (node (lf 1630343) (lf 102263641866298) (lf 1630343) (lf 1630343)) (node (lf 3154468899) (lf 139654620758136) (lf 3154468899) (lf 3154468899)) (node (lf 14832672909) (lf 6936804511016068513804) (lf 14832672909) (lf 14832672909)) (lf 16577650871)) (node (node (lf 14161240211) (lf 1026919677798285340) (lf 14161240211) (lf 14161240211)) (node (lf 97318457409704) (lf 1044959917515800588) (lf 97318457409704) (lf 97318457409704)) (node (lf 66526963769431) (lf 8117288049742616723476) (lf 66526963769431) (lf 66526963769431)) (lf 3244301)) (node (node (lf 14698111115) (lf 9372080991117006307372) (lf 14698111115) (lf 14698111115)) (node (lf 11511308765289750364200) (lf 1022421579755667488) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1876069) (lf 8117423161029972967450) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 11476983971) (lf 9150548930943806783542) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 1022438074443595838) (lf 12819325103) (lf 12819325103)) (node (lf 8523735119) (lf 7305793455477668479024) (lf 8523735119) (lf 8523735119)) (lf 3506547))) (node (node (node (lf 1006739467) (lf 15301910628) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 1035944469373648980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 5903633721598635327502) (lf 14430134419) (lf 14430134419)) (lf 136904768684216)) (node (node (lf 954862087049461892) (lf 15301640220) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12550824083) (lf 720657310883774484) (lf 12550824083) (lf 12550824083)) (node (lf 12765696388745191374922) (lf 7010609506107596963860) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3227927)) (node (node (lf 33537319477269) (lf 95663954706478) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638710399003) (lf 1022425978070679588) (lf 34638710399003) (lf 34638710399003)) (node (lf 9076870068535266394310) (lf 8117360113933724549152) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293511)) (node (node (lf 125906229469349) (lf 138550948364346) (lf 125906229469349) (lf 125906229469349)) (node (lf 8338874188302428700867) (lf 6493893502061884063756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 958547) (lf 8560280160873489334360) (lf 958547) (lf 958547)) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 136347495137287) (lf 1335429) (lf 1335429)) (node (lf 8486285992611741450374) (lf 136353669906516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 126457193447558) (lf 6125012663782550487052) (lf 126457193447558) (lf 126457193447558)) (lf 8121131093)) (node (node (lf 11610988683) (lf 125353386082400) (lf 11610988683) (lf 11610988683)) (node (lf 34637904994319) (lf 9298276025712291807322) (lf 34637904994319) (lf 34637904994319)) (node (lf 990910679573217428) (lf 7969849201842958352398) (lf 990910679573217428) (lf 990910679573217428)) (lf 14093884496544902529086)) (node (node (lf 5972893719) (lf 126450683084828) (lf 5972893719) (lf 5972893719)) (node (lf 846777897163571364) (lf 1022407285433204758) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68725718605853) (lf 8117414151631694954518) (lf 68725718605853) (lf 68725718605853)) (lf 3162407)) (node (node (lf 1564833) (lf 954862083492184116) (lf 1564833) (lf 1564833)) (node (lf 68723570860085) (lf 1022435874480783408) (lf 68723570860085) (lf 68723570860085)) (node (lf 16712016041) (lf 7010510435711887654948) (lf 16712016041) (lf 16712016041)) (lf 3391835))) (node (node (node (lf 1155205) (lf 12080685108) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 15435874400) (lf 11879653543) (lf 11879653543)) (node (lf 1794251) (lf 8560009903114404757516) (lf 1794251) (lf 1794251)) (lf 7986798679)) (node (node (lf 3422724115) (lf 94564442800156) (lf 3422724115) (lf 3422724115)) (node (lf 8781505959783715651726) (lf 1022405085738827788) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 6936669407425293664276) (lf 119311441649815) (lf 119311441649815)) (lf 3416479)) (node (node (lf 14564139161) (lf 11543363628) (lf 14564139161) (lf 14564139161)) (node (lf 101717107859607) (lf 1022420479841370138) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321753) (lf 6789194537325686030362) (lf 6510321753) (lf 6510321753)) (lf 3424565)) (node (node (lf 10625756950164750401552) (lf 125356540198966) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1135011022429913260) (lf 1022421581634715708) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1859787) (lf 8560118003799113007142) (lf 1859787) (lf 1859787)) (lf 3506535))) (node (node (node (lf 598033) (lf 1089614) (lf 598033) (lf 598033)) (node (lf 12550774955) (lf 138546787385422) (lf 12550774955) (lf 12550774955)) (node (lf 1504262753983479822) (lf 7969840193544191967244) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 8121032793)) (node (node (lf 83417800140907063963435012) (lf 12214255644) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557187619) (lf 1022407284896333838) (lf 3557187619) (lf 3557187619)) (node (lf 103972048106303450790821912) (lf 7010501419716539875348) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3162383)) (node (node (lf 981886983751221386) (lf 102266258800686) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 101717107974297) (lf 1130512368859136032) (lf 101717107974297) (lf 101717107974297)) (node (lf 107598678076771388835266596) (lf 6125057710773940551712) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522875)) (node (node (lf 1351717) (lf 9150611981338590085174) (lf 1351717) (lf 1351717)) (node (lf 140200551833775) (lf 1022438074846249028) (lf 140200551833775) (lf 140200551833775)) (node (lf 2089199) (lf 7010609525898806263864) (lf 2089199) (lf 2089199)) (lf 3219847))) (node (node (node (lf 10403029131) (lf 16644087928) (lf 10403029131) (lf 10403029131)) (node (lf 97318390292621) (lf 9298185950421209350228) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 8117243010447808053262) (lf 1744981) (lf 1744981)) (lf 1007707)) (node (node (lf 10256777027746147745798) (lf 17046683676) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33538930286613) (lf 1022408384810631188) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388194831515674) (lf 8117423157731438084116) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3162395)) (node (node (lf 51131384602653) (lf 1144009971320225838) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550600218) (lf 1022413883576811558) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500755045) (lf 7969822190140798730272) (lf 66527500755045) (lf 66527500755045)) (lf 3440975)) (node (node (lf 8412526037914533249156) (lf 1144016568389992506) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953868501719538221060) (lf 5682263784414951669772) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 811091) (lf 3342721)))) (node (node (node (node (lf 1597575) (lf 139647037456412) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 14362083414) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 7010456379322219577356) (lf 4899528773) (lf 4899528773)) (lf 8389566517)) (node (node (lf 9961448974183116652550) (lf 1035953267547095140) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524510375) (lf 1144040757645852768) (lf 97318524510375) (lf 97318524510375)) (node (lf 1761367) (lf 8560172033800502018062) (lf 1761367) (lf 1761367)) (lf 1148555360443678910)) (node (node (lf 3825475609) (lf 1117018059967332380) (lf 3825475609) (lf 3825475609)) (node (lf 846777897163456660) (lf 1022420479572934678) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 68725718556701) (lf 6493974574551758274586) (lf 68725718556701) (lf 68725718556701)) (lf 3309863)) (node (node (lf 12819062927) (lf 1035926877187604532) (lf 12819062927) (lf 12819062927)) (node (lf 33538661785629) (lf 1022420481854636088) (lf 33538661785629) (lf 33538661785629)) (node (lf 893003) (lf 8117396144929766834212) (lf 893003) (lf 893003)) (lf 3539291))) (node (node (node (lf 1105927) (lf 12214902838) (lf 1105927) (lf 1105927)) (node (lf 12416524453) (lf 126459138850916) (lf 12416524453) (lf 12416524453)) (node (lf 1663173) (lf 6789149493632830849036) (lf 1663173) (lf 1663173)) (lf 16712130791)) (node (node (lf 10134659219) (lf 95663954444316) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365777) (lf 1022418279878557708) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430036119) (lf 8559982885914686996500) (lf 14430036119) (lf 14430036119)) (lf 3178761)) (node (node (lf 50031738707979) (lf 11543511084) (lf 50031738707979) (lf 50031738707979)) (node (lf 9076626847213796245654) (lf 1022435873004388378) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 6936804518712649908250) (lf 1859683) (lf 1859683)) (lf 3424567)) (node (node (lf 10625756950164750401552) (lf 139650191573046) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216705591) (lf 1022435875286089788) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663147) (lf 8117423167627042734118) (lf 1663147) (lf 1663147)) (lf 3391851))) (node (node (node (lf 1106053) (lf 14362386518) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 963886874932985940) (lf 11745452171) (lf 11745452171)) (node (lf 6107603027) (lf 8117423153333391573004) (lf 6107603027) (lf 6107603027)) (lf 136905775456473)) (node (node (lf 83418980840616371656237060) (lf 12482723868) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12282405043) (lf 1022420479036063758) (lf 12282405043) (lf 12282405043)) (node (lf 136903762043033) (lf 7010510426915794632724) (lf 136903762043033) (lf 136903762043033)) (lf 3178773)) (node (node (lf 51129505521691) (lf 117659421818926) (lf 51129505521691) (lf 51129505521691)) (node (lf 136901614280873) (lf 1130524463487221792) (lf 136901614280873) (lf 136901614280873)) (node (lf 125909249589412) (lf 7969732118148251156512) (lf 125909249589412) (lf 125909249589412)) (lf 3547567)) (node (node (lf 88253503491431971867082756) (lf 12482887738) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 1044959921408114758) (lf 4765294659) (lf 4765294659)) (node (lf 17114718383) (lf 8117540271112959230008) (lf 17114718383) (lf 17114718383)) (lf 3441021))) (node (node (node (lf 11476787339) (lf 17046683653) (lf 11476787339) (lf 11476787339)) (node (lf 103915728511141) (lf 9150566962934502342742) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132995510293) (lf 7969687072256372719630) (lf 51132995510293) (lf 51132995510293)) (lf 2056411)) (node (node (lf 12282175639) (lf 116554675683356) (lf 12282175639) (lf 12282175639)) (node (lf 93091568025198314593337364) (lf 1022420479438716948) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733439131) (lf 5903651740395191353366) (lf 121510733439131) (lf 121510733439131)) (lf 3522845)) (node (node (lf 51131384569869) (lf 8486322028001467220020) (lf 51131384569869) (lf 51131384569869)) (node (lf 105016045559979) (lf 1022421580158320678) (lf 105016045559979) (lf 105016045559979)) (node (lf 66527500738633) (lf 8117414157129253093408) (lf 66527500738633) (lf 66527500738633)) (lf 3424597)) (node (node (lf 56628540153895) (lf 14630469710) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295802051) (lf 6493920523659648335884) (lf 14295802051) (lf 14295802051)) (lf 2056439) (lf 100064618266652))))) (node (node (node (node (node (lf 155659) (lf 117656804573212) (lf 155659) (lf 155659)) (node (lf 88859811120682653817520134) (lf 16912449614) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56629748359235) (lf 7969660049559096819724) (lf 56629748359235) (lf 56629748359235)) (lf 2056403)) (node (node (lf 1155085) (lf 138547391594574) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 9150611998930776129622) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530389) (lf 8117288046444081840142) (lf 119311307530389) (lf 119311307530389)) (lf 8389369917)) (node (node (lf 118209782145171) (lf 117654187327516) (lf 118209782145171) (lf 118209782145171)) (node (lf 103915996995749) (lf 1022435872601735188) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224362949183415074970) (lf 8117288050842128351254) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326241)) (node (node (lf 12819112091) (lf 119858847760436) (lf 12819112091) (lf 12819112091)) (node (lf 9224227824150620029082) (lf 1022438072832983078) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257893) (lf 7969876233336327274528) (lf 15638257893) (lf 15638257893)) (lf 3490135))) (node (node (node (lf 1597587) (lf 11678031918) (lf 1597587) (lf 1597587)) (node (lf 3288670245) (lf 14630518874) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 6125039685380314759180) (lf 7047159881) (lf 7047159881)) (lf 8523817079)) (node (node (lf 3288473615) (lf 1135033558995271782) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155279) (lf 9298276032309361573990) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419007622332438) (lf 6789077440436839301140) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 211114689265784)) (node (node (lf 12416393367) (lf 1135043453861691420) (lf 12416393367) (lf 12416393367)) (node (lf 34638307581975) (lf 1022438071759241238) (lf 34638307581975) (lf 34638307581975)) (node (lf 16980353237) (lf 8117288053041151606810) (lf 16980353237) (lf 16980353237)) (lf 3506479)) (node (node (lf 1564823) (lf 102266795671606) (lf 1564823) (lf 1564823)) (node (lf 139100906021045) (lf 1022435875017654328) (lf 139100906021045) (lf 139100906021045)) (node (lf 811051) (lf 6789194543922755797030) (lf 811051) (lf 811051)) (lf 3391845))) (node (node (node (lf 1171591) (lf 1144014369970962486) (lf 1171591) (lf 1171591)) (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (node (lf 1810629) (lf 6936768482219049484300) (lf 1810629) (lf 1810629)) (lf 17114783927)) (node (node (lf 12013723795) (lf 954862082686615580) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 1022435872064864268) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 6936696429023057936404) (lf 66526426882133) (lf 66526426882133)) (lf 3326217)) (node (node (lf 12550627475) (lf 139649520484396) (lf 12550627475) (lf 12550627475)) (node (lf 31339772813337) (lf 1022413883174158368) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892579) (lf 7969840201240773361690) (lf 1892579) (lf 1892579)) (lf 3277113)) (node (node (lf 11208532131) (lf 9371900852629469298742) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309487) (lf 1022425979815510078) (lf 105015911309487) (lf 105015911309487)) (node (lf 8523735143) (lf 8117414165925346115632) (lf 8523735143) (lf 8523735143)) (lf 3359091))) (node (node (node (lf 1384601) (lf 1089632) (lf 1384601) (lf 1384601)) (node (lf 33538393350181) (lf 981901273442500692) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916691) (lf 7010429358823966933006) (lf 14295916691) (lf 14295916691)) (lf 136905708339384)) (node (node (lf 810731505810817156) (lf 14362001436) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282388643) (lf 1044959917650018318) (lf 12282388643) (lf 12282388643)) (node (lf 136354006204568) (lf 7010591491709087449108) (lf 136354006204568) (lf 136354006204568)) (lf 3326229)) (node (node (lf 51129237069837) (lf 136351119769646) (lf 51129237069837) (lf 51129237069837)) (node (lf 1116994424628641944) (lf 1022420480512458788) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 131407277777063) (lf 6789194540624220913696) (lf 131407277777063) (lf 131407277777063)) (lf 3293509)) (node (node (lf 125905692565667) (lf 125356808634426) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 5460875833932270125068) (lf 13624729795) (lf 13624729795)) (node (lf 15973810352) (lf 8117450202418946539582) (lf 15973810352) (lf 15973810352)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082332) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 14227865684) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821732469624815622) (lf 7969669056758351577100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1728691)) (node (node (lf 9887652990688889487364) (lf 119855827910746) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 1135026961187078234) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 7969786151448175050766) (lf 119311307415701) (lf 119311307415701)) (lf 139104999932092)) (node (node (lf 1677910037) (lf 1026940568519524380) (lf 1677910037) (lf 1677910037)) (node (lf 103916265447573) (lf 1022401787874983958) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332555816989) (lf 8117315072439892623382) (lf 53332555816989) (lf 53332555816989)) (lf 3227941)) (node (node (lf 1319063) (lf 136351522422836) (lf 1319063) (lf 1319063)) (node (lf 1548349) (lf 1022421580829409328) (lf 1548349) (lf 1548349)) (node (lf 136904835915945) (lf 8560280130087163756576) (lf 136904835915945) (lf 136904835915945)) (lf 3277145))) (node (node (node (lf 172037) (lf 1135002772535476270) (lf 172037) (lf 172037)) (node (lf 7046832169) (lf 138553095848026) (lf 7046832169) (lf 7046832169)) (node (lf 6107521091) (lf 7010483400919983849484) (lf 6107521091) (lf 6107521091)) (lf 8523800679)) (node (node (lf 1204243) (lf 810742494416699420) (lf 1204243) (lf 1204243)) (node (lf 7010555477762724118670) (lf 1022398488668962828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16577667287) (lf 6125012668180596998164) (lf 16577667287) (lf 16577667287)) (lf 3195139)) (node (node (lf 14563877013) (lf 100067101294636) (lf 14563877013) (lf 14563877013)) (node (lf 105015777091751) (lf 1022408385213284378) (lf 105015777091751) (lf 105015777091751)) (node (lf 2089179) (lf 7010510430214329516058) (lf 2089179) (lf 2089179)) (lf 3260721)) (node (node (lf 53328528777241) (lf 117659958689846) (lf 53328528777241) (lf 53328528777241)) (node (lf 1135011022429913260) (lf 990893081346408504) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2056431) (lf 6936804525309719674918) (lf 2056431) (lf 2056431)) (lf 3408231))) (node (node (node (lf 139271) (lf 1135009369605242938) (lf 139271) (lf 139271)) (node (lf 3959808043) (lf 139654889193596) (lf 3959808043) (lf 3959808043)) (node (lf 120959836651660) (lf 7010591487311040937996) (lf 120959836651660) (lf 120959836651660)) (lf 9372063017957162926262)) (node (node (lf 7748434236364146507923) (lf 1035926877187244060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1022398488803180558) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 8560009907512451268628) (lf 53332287332425) (lf 53332287332425)) (lf 3260685)) (node (node (lf 14698373275) (lf 98967723868206) (lf 14698373275) (lf 14698373275)) (node (lf 94300641405253634983526424) (lf 1022424878290599968) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 57731139018789) (lf 8117540254620284813338) (lf 57731139018789) (lf 57731139018789)) (lf 3440955)) (node (node (lf 12013854883) (lf 1135007169977778230) (lf 12013854883) (lf 12013854883)) (node (lf 140200551866543) (lf 1044959920871243838) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523735087) (lf 8560172052492199690288) (lf 8523735087) (lf 8523735087)) (lf 3252619))) (node (node (node (lf 1812045835) (lf 15301927012) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238057828838834188) (lf 1135023662652194900) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698569923) (lf 6051207674188580175886) (lf 14698569923) (lf 14698569923)) (lf 2056315)) (node (node (lf 954862087250813060) (lf 15435874332) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 6863008549520194945170) (lf 1022405086275698708) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12765696388745191374874) (lf 8117414150532183326740) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3277079)) (node (node (lf 51129505521685) (lf 1135002771931119662) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638576115755) (lf 1022435873675477028) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076870068535266394278) (lf 6936804522011184791584) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342663)) (node (node (lf 125906229502117) (lf 139650460008506) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 7010402336126691033100) (lf 1613893) (lf 1613893)) (lf 974947) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 136348502523932) (lf 1597573) (lf 1597573)) (node (lf 8486322021408760414342) (lf 138552693194836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 6493947545257412608012) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121131061)) (node (node (lf 94567463469188) (lf 126452897726560) (lf 94567463469188) (lf 94567463469188)) (node (lf 34637770711055) (lf 9372081016405773746266) (lf 34637770711055) (lf 34637770711055)) (node (lf 972894631594852500) (lf 8117423154432903200782) (lf 972894631594852500) (lf 972894631594852500)) (lf 17114783983)) (node (node (lf 2214797333) (lf 136347495694364) (lf 2214797333) (lf 2214797333)) (node (lf 846777897163571348) (lf 1022408384944848918) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 68725987057749) (lf 7969849206241004863510) (lf 68725987057749) (lf 68725987057749)) (lf 3211559)) (node (node (lf 10403111055) (lf 9298113875234985246772) (lf 10403111055) (lf 10403111055)) (node (lf 33539064438813) (lf 1022438073504071728) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117020816129425576) (lf 8560036937906308562980) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440987))) (node (node (node (lf 1220741) (lf 12080701492) (lf 1220741) (lf 1220741)) (node (lf 12416524455) (lf 16643981408) (lf 12416524455) (lf 12416524455)) (node (lf 1663115) (lf 6125057699778824273932) (lf 1663115) (lf 1663115)) (lf 7986798647)) (node (node (lf 5570207763) (lf 1035922479140667420) (lf 5570207763) (lf 5570207763)) (node (lf 8781505959783715618958) (lf 1022407284762116108) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134471) (lf 7010456383720266088468) (lf 14430134471) (lf 14430134471)) (lf 3482023)) (node (node (lf 7969822190145161576596) (lf 116559775957036) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7010591510958326464662) (lf 1022421579353014298) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555800609) (lf 6936768489915630878746) (lf 53332555800609) (lf 53332555800609)) (lf 3473717)) (node (node (lf 1297089471455658008) (lf 126456051843126) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 138551150149804) (lf 1022424880169648188) (lf 138551150149804) (lf 138551150149804)) (node (lf 1859755) (lf 7010609516003201613862) (lf 1859755) (lf 1859755)) (lf 3211625))) (node (node (node (lf 598041) (lf 1105998) (lf 598041) (lf 598041)) (node (lf 11611234443) (lf 1117018059967332430) (lf 11611234443) (lf 11611234443)) (node (lf 12322920480632667160590) (lf 8117414146134136815628) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8121032761)) (node (node (lf 83418980732527781374738436) (lf 100062001020956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959873587) (lf 1022408384407977998) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297584074776) (lf 7231862348601457147924) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3211535)) (node (node (lf 18143888236565) (lf 837765194645454894) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614297269) (lf 1022435873407041568) (lf 136901614297269) (lf 136901614297269)) (node (lf 128108474179749) (lf 6493992592248802672672) (lf 128108474179749) (lf 128108474179749)) (lf 3162431)) (node (node (lf 55528357404707) (lf 9150620988537844842550) (lf 55528357404707) (lf 55528357404707)) (node (lf 17114325175) (lf 1044959921273897028) (lf 17114325175) (lf 17114325175)) (node (lf 1958063) (lf 8117414170323392626744) (lf 1958063) (lf 1958063)) (lf 3375485))) (node (node (node (lf 11476770955) (lf 16644104312) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059301) (lf 9298194957620464107604) (lf 103915460059301) (lf 103915460059301)) (node (lf 51133264076869) (lf 5903651735997144842254) (lf 51133264076869) (lf 51133264076869)) (lf 1007675)) (node (node (lf 84023517546404981246148614) (lf 6443089948) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 1022413882368851988) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853203) (lf 7969876226739257507860) (lf 14832853203) (lf 14832853203)) (lf 3195163)) (node (node (lf 33537050976269) (lf 9298276001523035996206) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178115550791936065562) (lf 1022418281623388198) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 57731273498697) (lf 8117396142730743578656) (lf 57731273498697) (lf 57731273498697)) (lf 3457359)) (node (node (lf 8412526040113556504708) (lf 9372080998813587701818) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940559313576148996) (lf 5903624713299868942348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 811059) (lf 95666571690012)))) (node (node (node (node (lf 1204363) (lf 11543814188) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 125358687682646) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 7231817308207136849932) (lf 5973286983) (lf 5973286983)) (lf 7852564565)) (node (node (lf 11745222795) (lf 1035953267681312868) (lf 11745222795) (lf 11745222795)) (node (lf 105015240155307) (lf 1144052852273938528) (lf 105015240155307) (lf 105015240155307)) (node (lf 48934106488855) (lf 7969885230639977381902) (lf 48934106488855) (lf 48934106488855)) (lf 8523849849)) (node (node (lf 5972959257) (lf 1135032458745249820) (lf 5972959257) (lf 5972959257)) (node (lf 1499191) (lf 1022421579084578838) (lf 1499191) (lf 1499191)) (node (lf 12839492374438441811996) (lf 6789122479731647971354) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3375405)) (node (node (lf 1269903) (lf 1144013269855109172) (lf 1269903) (lf 1269903)) (node (lf 68723570810925) (lf 1022421581366280248) (lf 68723570810925) (lf 68723570810925)) (node (lf 892971) (lf 7010609514903689986084) (lf 892971) (lf 892971)) (lf 3342685))) (node (node (node (lf 122887) (lf 12214919222) (lf 122887) (lf 122887)) (node (lf 15637749925) (lf 136354743648356) (lf 15637749925) (lf 15637749925)) (node (lf 1810635) (lf 7010510422517748121612) (lf 1810635) (lf 1810635)) (lf 16712130775)) (node (node (lf 10403094675) (lf 1116988373152940060) (lf 10403094675) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 1022420478901846028) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577650839) (lf 6051252713483388846100) (lf 16577650839) (lf 16577650839)) (lf 3211529)) (node (node (lf 10404224881745549475850) (lf 125355869110316) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9076653869361651826838) (lf 1022438072027676698) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 827491) (lf 7010591495007622332442) (lf 827491) (lf 827491)) (lf 3473719)) (node (node (lf 1319064) (lf 954863183003811894) (lf 1319064) (lf 1319064)) (node (lf 69823216705583) (lf 1022438074309378108) (lf 69823216705583) (lf 69823216705583)) (node (lf 1126030763894587562) (lf 8117540261217354580006) (lf 1126030763894587562) (lf 1126030763894587562)) (lf 3457387))) (node (node (node (lf 1253511) (lf 14362402902) (lf 1253511) (lf 1253511)) (node (lf 12550758563) (lf 8412679184486756958292) (lf 12550758563) (lf 12550758563)) (node (lf 6107619411) (lf 8117540246923703418892) (lf 6107619411) (lf 6107619411)) (lf 136905775456441)) (node (node (lf 99516071190675) (lf 1026922976333217820) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550840499) (lf 1022424877082640398) (lf 12550840499) (lf 12550840499)) (node (lf 136903762026649) (lf 7969741118750436147220) (lf 136903762026649) (lf 136903762026649)) (lf 3195157)) (node (node (lf 15944730714125) (lf 119858445107246) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614280857) (lf 1044959918857977888) (lf 136901614280857) (lf 136901614280857)) (node (lf 57731273252903) (lf 8117306070738196004896) (lf 57731273252903) (lf 57731273252903)) (lf 3359043)) (node (node (lf 88255274414891845003001860) (lf 116560715481146) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5570617411) (lf 990910671921840216) (lf 5570617411) (lf 5570617411)) (node (lf 1958121) (lf 8560280143281303289912) (lf 1958121) (lf 1958121)) (lf 3473789))) (node (node (node (lf 13624270987) (lf 17046741118) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 1035945568885276758) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632900) (lf 8117261024846317568014) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056379)) (node (node (lf 14429659287) (lf 1026937269984591900) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025196665124454420) (lf 1022421578950361108) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510733373595) (lf 7969687076654419230742) (lf 121510733373595) (lf 121510733373595)) (lf 3178785)) (node (node (lf 85837127663781805736280084) (lf 102266661453876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105016045559963) (lf 1130507971215212582) (lf 105016045559963) (lf 105016045559963)) (node (lf 13282128667113555558440) (lf 8560136014899087638560) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3490133)) (node (node (lf 56628003266595) (lf 786510) (lf 56628003266595) (lf 56628003266595)) (node (lf 15369543875) (lf 6789068428839538032652) (lf 15369543875) (lf 15369543875)) (lf 2023651) (lf 229381))))) (node (node (node (node (node (lf 286731) (lf 9060483100) (lf 286731) (lf 286731)) (node (lf 127005338443943) (lf 17046683726) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 8117234002149041668108) (lf 47834058006599) (lf 47834058006599)) (lf 2056371)) (node (node (lf 24740957921293) (lf 139647037456462) (lf 24740957921293) (lf 24740957921293)) (node (lf 846773498580123788) (lf 9298194958719975735382) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121510330785941) (lf 6936723447322287325198) (lf 121510330785941) (lf 121510330785941)) (lf 114852565098911132447113276)) (node (node (lf 14429905047) (lf 1035945568885194780) (lf 14429905047) (lf 14429905047)) (node (lf 103915996995733) (lf 1022438071625023508) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810525) (lf 6936714444521079078934) (lf 1810525) (lf 1810525)) (lf 3522851)) (node (node (lf 1319067) (lf 12080382004) (lf 1319067) (lf 1319067)) (node (lf 9224227824150619963546) (lf 1044959919260631078) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136904835916005) (lf 8117450185926272122912) (lf 136904835916005) (lf 136904835916005)) (lf 3178841))) (node (node (node (lf 1597603) (lf 11678048302) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 125358956118106) (lf 3825541157) (lf 3825541157)) (node (lf 12101532535098123534404) (lf 6493974566855176880140) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 8121147495)) (node (node (lf 2214731789) (lf 1144040758250029158) (lf 2214731789) (lf 2214731789)) (node (lf 131404458762415) (lf 124805710831654) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564384979) (lf 7969669061156398088212) (lf 14564384979) (lf 14564384979)) (lf 1729451534465302624)) (node (node (lf 14563877015) (lf 1144052852273938460) (lf 14563877015) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 1044959918186889238) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553297944788) (lf 8560009910810986151962) (lf 138553297944788) (lf 138553297944788)) (lf 3178801)) (node (node (lf 1564815) (lf 837769592691966006) (lf 1564815) (lf 1564815)) (node (lf 139100906021037) (lf 972878682836893752) (lf 139100906021037) (lf 139100906021037)) (node (lf 614443) (lf 6936768496512700645414) (lf 614443) (lf 614443)) (lf 3424613))) (node (node (node (lf 1237127) (lf 12483338298) (lf 1237127) (lf 1237127)) (node (lf 3154485291) (lf 139653412798566) (lf 3154485291) (lf 3154485291)) (node (lf 1613965) (lf 7969786150348663422988) (lf 1613965) (lf 1613965)) (lf 16577781975)) (node (node (lf 14161207443) (lf 981883680853491740) (lf 14161207443) (lf 14161207443)) (node (lf 11879702697) (lf 1022438071088152588) (lf 11879702697) (lf 11879702697)) (node (lf 48934106603545) (lf 7010483405318030360596) (lf 48934106603545) (lf 48934106603545)) (lf 3178765)) (node (node (lf 14698111123) (lf 94564443078700) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136309) (lf 1022418281220735008) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859779) (lf 8117414153830718210074) (lf 1859779) (lf 1859779)) (lf 3309881)) (node (node (lf 11476967587) (lf 963870382258569270) (lf 11476967587) (lf 11476967587)) (node (lf 12819325111) (lf 972881979761164350) (lf 12819325111) (lf 12819325111)) (node (lf 7449927759) (lf 7969849220534656024624) (lf 7449927759) (lf 7449927759)) (lf 3391859))) (node (node (node (lf 92369178378372) (lf 786439) (lf 92369178378372) (lf 92369178378372)) (node (lf 26941055082509) (lf 9298140914424935563348) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698602707) (lf 7969660050658608447502) (lf 14698602707) (lf 14698602707)) (lf 136905708208312)) (node (node (lf 954846693886673028) (lf 14630469660) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388627) (lf 1022399588717477908) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 7969822183543728963604) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 51131384569883) (lf 138550143057966) (lf 51131384569883) (lf 51131384569883)) (node (lf 1116994424494424216) (lf 1022421580024102948) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 128108608413863) (lf 6936768493214165762080) (lf 128108608413863) (lf 128108608413863)) (lf 3342661)) (node (node (lf 125906229436579) (lf 126456320278586) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 5903597691702104670220) (lf 14161600707) (lf 14161600707)) (node (lf 974965) (lf 8560280146579838173246) (lf 974965) (lf 974965)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 126450682527751) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 125358553464916) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044291) (lf 8117243009348296425484) (lf 127008023044291) (lf 127008023044291)) (lf 1126035161941164210)) (node (node (lf 9887652997285959254020) (lf 1135026961791287386) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 34637904994343) (lf 8486529214475047567450) (lf 34637904994343) (lf 34637904994343)) (node (lf 121510330671253) (lf 8117360104038119899150) (lf 121510330671253) (lf 121510330671253)) (lf 2089087)) (node (node (lf 2214797335) (lf 1135026961187029020) (lf 2214797335) (lf 2214797335)) (node (lf 101716973625493) (lf 1022405086409916438) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718605909) (lf 6936804516513626652694) (lf 68725718605909) (lf 68725718605909)) (lf 3260709)) (node (node (lf 12819112079) (lf 138550545711156) (lf 12819112079) (lf 12819112079)) (node (lf 33539064504365) (lf 1022424879364341808) (lf 33539064504365) (lf 33539064504365)) (node (lf 16712016101) (lf 6494001601647080685604) (lf 16712016101) (lf 16712016101)) (lf 3342681))) (node (node (node (lf 303109) (lf 1135002772669693998) (lf 303109) (lf 303109)) (node (lf 7046897705) (lf 139652607492186) (lf 7046897705) (lf 7046897705)) (node (lf 6107521035) (lf 7969714092754625363980) (lf 6107521035) (lf 6107521035)) (lf 8523800663)) (node (node (lf 1543675923) (lf 11543085084) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 1022399588180606988) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384919) (lf 6493947549655459119124) (lf 14564384919) (lf 14564384919)) (lf 3260675)) (node (node (lf 12416458905) (lf 102266124582956) (lf 12416458905) (lf 12416458905)) (node (lf 105015777091735) (lf 1022413882771505178) (lf 105015777091735) (lf 105015777091735)) (node (lf 2089175) (lf 7969741122048971030554) (lf 2089175) (lf 2089175)) (lf 3309873)) (node (node (lf 53328528777233) (lf 119858981978166) (lf 53328528777233) (lf 53328528777233)) (node (lf 138551150198964) (lf 1130524465097834552) (lf 138551150198964) (lf 138551150198964)) (node (lf 1958091) (lf 7010591501604692099110) (lf 1958091) (lf 1958091)) (lf 3424615))) (node (node (node (lf 204817) (lf 1135009369739460666) (lf 204817) (lf 204817)) (node (lf 11745468587) (lf 116554675683406) (lf 11745468587) (lf 11745468587)) (node (lf 43435743043599) (lf 7969822179145682452492) (lf 43435743043599) (lf 43435743043599)) (lf 2039929)) (node (node (lf 1220629) (lf 1116991671687872540) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1022399588314824718) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 6125057704176870785044) (lf 66526963769429) (lf 66526963769429)) (lf 3293453)) (node (node (lf 120409073868947) (lf 100067235512366) (lf 120409073868947) (lf 120409073868947)) (node (lf 11511308765289750265880) (lf 1130511269347491872) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 107598678076773038304280644) (lf 8560262112390119358490) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473723)) (node (node (lf 12013887651) (lf 1144014369366736950) (lf 12013887651) (lf 12013887651)) (node (lf 17114325179) (lf 1022425980218163268) (lf 17114325179) (lf 17114325179)) (node (lf 7449731119) (lf 8560181059691454447664) (lf 7449731119) (lf 7449731119)) (lf 3449251))) (node (node (node (lf 1812062219) (lf 15436128358) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292645) (lf 1144030862041153620) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569875) (lf 6124994650483552600078) (lf 14698569875) (lf 14698569875)) (lf 1024123)) (node (node (lf 1237015) (lf 16643981340) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1130491477332590612) (lf 1482805) (lf 1482805)) (node (lf 12765696388745191309338) (lf 8560136008302017871892) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3293463)) (node (node (lf 33537319477261) (lf 9298113871936450363438) (lf 33537319477261) (lf 33537319477261)) (node (lf 94905178124558541550665770) (lf 1022438072698765348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076870067985174806694) (lf 7010591498306157215776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375433)) (node (node (lf 6641602578041397330052) (lf 9371900854828492554298) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55531042021443) (lf 7969633027961332547596) (lf 55531042021443) (lf 55531042021443)) (lf 974931) (lf 3178881)))) (node (node (node (node (lf 1138823) (lf 138547525812252) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447494) (lf 139652204838996) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 126458200121478) (lf 6789095450437302304780) (lf 126458200121478) (lf 126458200121478)) (lf 8389566565)) (node (node (lf 1171471) (lf 138547525812320) (lf 1171471) (lf 1171471)) (node (lf 91277957943850287122169894) (lf 1135032458745249888) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990909030104334484) (lf 7305793436785970806798) (lf 990909030104334484) (lf 990909030104334484)) (lf 17114783935)) (node (node (lf 3825410069) (lf 138546787385372) (lf 3825410069) (lf 3825410069)) (node (lf 828761849185206420) (lf 1022413882503069718) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 53332555767837) (lf 8117423158830949711894) (lf 53332555767837) (lf 53332555767837)) (lf 3227943)) (node (node (lf 12819062935) (lf 9371900851529957670964) (lf 12819062935) (lf 12819062935)) (node (lf 68723570860077) (lf 1130524464560963632) (lf 68723570860077) (lf 68723570860077)) (node (lf 893027) (lf 8117360116132747804708) (lf 893027) (lf 893027)) (lf 3473755))) (node (node (node (lf 1351813) (lf 954862082686615559) (lf 1351813) (lf 1351813)) (node (lf 15637749927) (lf 16912449632) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 6936714439023520940044) (lf 14698504387) (lf 14698504387)) (lf 7986667575)) (node (node (lf 1812127763) (lf 1144008871808172060) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 1022408384273760268) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134423) (lf 7969687075554907602964) (lf 14430134423) (lf 14430134423)) (lf 3514795)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1022424877887946778) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321697) (lf 7969786158045244817434) (lf 6510321697) (lf 6510321697)) (lf 3506485)) (node (node (lf 1297089471455658000) (lf 136351656640566) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1564735) (lf 1022425979681292348) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 7231979452087373643814) (lf 2056395) (lf 2056395)) (lf 3309929))) (node (node (node (lf 598057) (lf 14228168788) (lf 598057) (lf 598057)) (node (lf 11745452195) (lf 1135033558256894030) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 8560136003903971360780) (lf 1728595) (lf 1728595)) (lf 8120901689)) (node (node (lf 83418980840614172431630340) (lf 1116992771199516700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3959840803) (lf 1022413881966198798) (lf 3959840803) (lf 3959840803)) (node (lf 103972048137830297449857048) (lf 7969732111551181389844) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3244303)) (node (node (lf 18143888236557) (lf 11677581358) (lf 18143888236557) (lf 18143888236557)) (node (lf 136901614297257) (lf 1130522264463933472) (lf 136901614297257) (lf 136901614297257)) (node (lf 127558718603460) (lf 6789140497428692369440) (lf 127558718603460) (lf 127558718603460)) (lf 3309887)) (node (node (lf 55528894275619) (lf 9298194941127789690934) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114325167) (lf 1022435875957178438) (lf 17114325167) (lf 17114325167)) (node (lf 17114718439) (lf 7969849224932702535736) (lf 17114718439) (lf 17114718439)) (lf 3391869))) (node (node (node (lf 13624254603) (lf 16912523388) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 9372062998708729348180) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133264076821) (lf 6125012664882062114830) (lf 51133264076821) (lf 51133264076821)) (lf 2072827)) (node (node (lf 10256777044238889312262) (lf 139646433083420) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 33538661720085) (lf 828743701940862996) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832853195) (lf 8117540251321749930004) (lf 14832853195) (lf 14832853195)) (lf 3244315)) (node (node (lf 51129237020685) (lf 100067638165556) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124557991190806554) (lf 1022420480646676518) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731273498665) (lf 7305757417884556427296) (lf 57731273498665) (lf 57731273498665)) (lf 3375445)) (node (node (lf 8412526040113757855876) (lf 14227767374) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 97926681115941660810297348) (lf 6051198665889813790732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 679987) (lf 98959536390151)))) (node (node (node (node (lf 1335435) (lf 11543830572) (lf 1335435) (lf 1335435)) (node (lf 3288670247) (lf 136353804124246) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 7969687071156861091852) (lf 7047028807) (lf 7047028807)) (lf 7852564533)) (node (node (lf 95667109314694) (lf 1144039658604183652) (lf 95667109314694) (lf 95667109314694)) (node (lf 97318524510351) (lf 9150621013826612281444) (lf 97318524510351) (lf 97318524510351)) (node (lf 47834326425623) (lf 8560181040999756775438) (lf 47834326425623) (lf 47834326425623)) (lf 8523849825)) (node (node (lf 5973155865) (lf 1144039658134208540) (lf 5973155865) (lf 5973155865)) (node (lf 34638441930791) (lf 1022424877619511318) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832853205) (lf 6936696432321592819738) (lf 14832853205) (lf 14832853205)) (lf 3457325)) (node (node (lf 1564827) (lf 9371972909123995729972) (lf 1564827) (lf 1564827)) (node (lf 68723570810909) (lf 1022424879901212728) (lf 68723570810909) (lf 68723570810909)) (node (lf 909387) (lf 8117423166527531106340) (lf 909387) (lf 909387)) (lf 3318163))) (node (node (node (lf 188423) (lf 100064618610742) (lf 188423) (lf 188423)) (node (lf 12416589993) (lf 138553766936676) (lf 12416589993) (lf 12416589993)) (node (lf 1663117) (lf 7969741114352389636108) (lf 1663117) (lf 1663117)) (lf 16712130743)) (node (node (lf 12013707411) (lf 819754091852234780) (lf 12013707411) (lf 12013707411)) (node (lf 1369121227842879528) (lf 1022421578413490188) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9076770979996205891734) (lf 6125039689778361270292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227913)) (node (node (lf 10404368996933625331722) (lf 126455380754476) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 9076653868811560468630) (lf 1044959918455324698) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843875) (lf 7969822186842263846938) (lf 843875) (lf 843875)) (lf 3506487)) (node (node (lf 1335331) (lf 8412670160794827784246) (lf 1335331) (lf 1335331)) (node (lf 69823216672815) (lf 1044959920737026108) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389501029) (lf 8117396151526836600880) (lf 8389501029) (lf 8389501029)) (lf 3506539))) (node (node (node (lf 1384583) (lf 14630821978) (lf 1384583) (lf 1384583)) (node (lf 12550758539) (lf 8486466160781729382484) (lf 12550758539) (lf 12550758539)) (node (lf 14430150867) (lf 8560262104693537964044) (lf 14430150867) (lf 14430150867)) (lf 136905775325369)) (node (node (lf 117108257235091) (lf 1144016568389681180) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170915) (lf 1022425976594284558) (lf 12148170915) (lf 12148170915)) (node (lf 136354006221012) (lf 8117315071340380995604) (lf 136354006221012) (lf 136354006221012)) (lf 3227925)) (node (node (lf 33537051025429) (lf 11677728814) (lf 33537051025429) (lf 33537051025429)) (node (lf 833265998702641304) (lf 1022408385884373028) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 108203214782563847118798918) (lf 6789149504627947126816) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178821)) (node (node (lf 88255274414894044227608580) (lf 117660227125306) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 97322144410151951708749891) (lf 1022438076188426328) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16040927409) (lf 8117423179721670639676) (lf 16040927409) (lf 16040927409)) (lf 3506557))) (node (node (node (lf 11476885643) (lf 17046683655) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511117) (lf 1135024762163822678) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726248130400632852) (lf 6493974567954688507918) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2072701)) (node (node (lf 118209782161559) (lf 1117009263874179100) (lf 118209782161559) (lf 118209782161559)) (node (lf 93091568025198314593222676) (lf 1022424877485293588) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14698569883) (lf 8117261029244364079126) (lf 14698569883) (lf 14698569883)) (lf 3211553)) (node (node (lf 85837127663780156267462668) (lf 12080234548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 103916399648923) (lf 1022424878693253158) (lf 103916399648923) (lf 103916399648923)) (node (lf 108807751456828358694338600) (lf 7969849211738563002400) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359063)) (node (node (lf 56628540203047) (lf 15301640270) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369674949) (lf 6936642381429482881036) (lf 15369674949) (lf 15369674949)) (lf 2023635) (lf 1089564))))))
set_option maxRecDepth 524288 in
private def p30313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c4144bb9815e03ca455c67b0cf222aa427c537144a143c506482f96f216242c98571178219ec33c866d0c0e17ec2dc85ad1dce2ee4333884f105e22ae03384db0a611b263a1872a8287050c364482f8a7a011c022804911562294158833b0b8a18b4417884103fe3b8c2b0484f8cf2181c2fd867d076e213c033812706723b3a5dccb790b262ee44278ed306b2019a769c6790cfa3b3e7728a4c909f0edc33c86070bf619f402380491156213c19f83bb10811cee3e7873a97732de43308ee70b12164c7768ecf00ba0d7409283591da63ba410a8027148a18142fd8413097e288433e83ad13d6250c502898f08120e3c5dc4ef18cfa0ec2776cb791dce16242c98eed1d9d3bbe3e787c90bf13bb62dc867d00ba0d741ac8ed31dd208540e283af05053bae3e6878a8da71f443694ee98b7216b415881a7055d3b9e2f18b789da73b4c522896703fe26e2772c9eb077626e2771c7af0d253b86756874e9dbb1f4c3644e618646398276dc10706753b56098806696f317ec2d685e50cca3b6c11f8b7910ee3b3e43c806696f319e45bc8ec590fa384634f886496f317ec3328edb0b5a180c2fd8e430ada08fc033804b0cf219b433e8881109221c42e2862d16fa0b14767881f076e09241cb8b79075a0d5441e8e111ce52df633c88810c5a171433e88490cda209c1de824d16fa0d5441a839305a238441b74b7d8cf2220433e8849104e0ef41ec883d03fe2df25e0c6030bf616b433e8ec51dba3b542c785e50aae19942ac823f0072019c721804b0ada21e4424887116f20e5c1c9881f03da20d25bccbc116f215745dc4edf8726247276ecedb0b1e3b5276dc5fb0cc604cc3324ed98eee11fa76bc6870e421a4a762cec51dab28fc33c8ec89da719e433e83d9042e2df2764cec914811ce66fc87389da3135c360c0590d821e32767c5b90b5a390c0338ecd808a0ada765c03d005601ac050809b03ba228636b870d8f9a1c3244fc89f1142019a764c69f14613b1630185ad0cfa163c76285e50ab209ec1d647998c5e117427687990f421d443f583730b421a4a763ca3f0b8624f2762c6030bf6163c332830b0ab13b0e124839706e53b061628ebf8baa0aca75ec3731d6a13ca75dc22503b53ae675485050b7a11bc236825504a200a275bc2eb05d23a0a747c6790bb63a3a75ac7530eb61e6a759c6790c82175c34d4e6b8cf639aa74ece9d0d351e0e3e787829d6304cc11f80669d5f1d6c3a94ead8f861ec273ac5a91cea1d3a739c675077639ca755ce0b0fa91a2e33e868a9cf314fc73c4ea98b6618242824ea78812157a752c15b02da32d23ddc23f06cd1ee6679816b1b011e4e3c987bb0f713a1621984610a3e14126f8c67d1bde0e246f882e905d63a12751c45d09d51bce3e886f28e071c0c750c6c100b137be33e85bb04ba097c6f74e9f8e021d0e3e687428e8f1e7c3a344a388ba128a74ec60107051f5e3de85a88d671acc3eb4e9b85c61f8a74cc2590b793a5e3f287909cbf016472f83509d2b19f417183c707091196231846500513a4e3258107067d3a4629f85629d1f0f3434d4e8d87a61a6a745c5450a92084a3dcc4eb0be616a235cc6b90f7216a2744c6870b521f543f287b88d6f1adc3cc4e878fb21e4a742c439086e00a2741c435086200a2704ce090f253a0604083e9019600a23d7c7af0fd139fe2a38549005139f62a185588fc7192c08383388e4339943f146b58a7e16a43dd86b30fce1a4a227c53f0e961d3c35986b50e421eb43de82990ac6113c2d447af8f9e1eba73dc24d052d39e620485629cef16a43cb8e758f861ef2703ce070d2539ce16a836e9ce3093416a83769cdf11642504e6d8b561562735c5210d1139a609983669ccf1e44732c7e50fa91c8e3e187229cc7012410885d91c4539861a780591cbf1d14360c7c10d813976173860f018e0ce272dc3e10825396601b8231038a07ca04ac03304fe02520a1c7d30dfd05060a180050281030605381b0817f030405f860e9caf0b741c14e558baa025403b825b0b79394e16d83389ca300d416d82e701c937b63248dec9c9f129c256860e9c9b00d4719c12b00cd159e2b38e328ad315142b485bc9c9707140f84e49847a16521f2c04b07c9391e119823105050f961f284109c8b19f412985bc9c6701247194e43809208d40334e41817a039271fc22b069138f628085bc9c7702f409580e49c7319ec7148e37849e38d621985bc9c6708540138414897312e425a860e9c63012c0334e2f850238a2716c0bd061e0392715c2831c5300cc04a4e278fb21eb2712c7290e171f4c3854e1f8092387a711c2310092071410a4e218542387270fc2150026019a70ec0490466085a3b4c7d10ed117ae33787490ea21ae435b87d50f3213b427785eb0b361a1a70dc6770d15386670b86870faa1ae43a487c506de16942fc4e178b2e167470ac5f906de384e3e487cf0e9938466fd86929c1f116426184a09c1b051c0a580289c171f943a44e098d661f9a703cdfb06e50d8e29e861f0b820d8a702c2dd0631380e2a185569c03192c3074dff8cf610cc282468d8cee1a326fec1e900cd37ee3f38df98fb21d2a2a9c2d106dd0d8e0ec855286c30d8c03283609bef0b541ba4df58ce6116c28784ea9be71f943f14df18a0a18341c44def8a0a11b423780289bdb15142ec820f0add) (ReplayFast.packedGroup 6 0x21ac412884710de1d2c41985bf0c2e223c18c831710760e341a083b905aa07fc31a8687064e1cec3ed479380b6113c43b80390aae152c30d85fd0cde21ac41288470b7e0e4c3a586870faa1f943a48553076e0ef4454474b8b6600cc01c850708991cf62158df480b7016c031844f1d1615140198037104a21bc39e8833111e1bcc1d1883b059620740ff8b73156e099c5af473d889e1514437882500b6018c7458061006a00dc177873d10760d7c0ff8b7515e60bd45af473d8072155c435844f10ee152c1e385b50c160e2c09b8d290c2e16fc02d80631d1619bc3ff8cbf0d0e1f543f28e93029a1e4442d8b1110bd158e0ae8b28889f21dc01c8557006a016c009803700c6152c22785630d1e1e4c4358825108e20cc29e85cd049a0ef4447821110760f646ac863105aa21bc0ff8db71b2615342b087ad0f621f643e1874b0e7a39cc193838d06820c6a3c9c5630cde00e42ab886b104a20cc2df86170b9a223c379883b071a18c41df8d188de700d401b8e048ac719bc01c855700b6004c03186f30422356461a886b104a21f4423883b10de14f42df824d0b9218d40ff852f0a5a216c432885310be1024215850b0f26389c2b14c3580b6018c00986f30422356433780390aae00d401b886b104a21f443788330a7a16fc30b86390ba619b42e482dd06320e341d1837b103a1ffc2de8247197e10a474447bd9a3633040ae8c268de7223c419444f90ee00e42ab8061006a016c009803700c60bbc3de821106be35642278ccf0de6209441d886f077e07fc0c98c349a5300cc01b838d073a20741298288999f1a3c03082ef00c60d7c02d8013042200d401b83d9104a211c41d886f077a07fc61a46f380c20bbc031835f00b6004c1088035006e21ac412883b10de0efc0ff86f3186b36bc66d82f51b251bce41d882510de07fc2df836900b6018c00982110c3600d401980371c260b2c40e839d03b2363c6678d53186a364434f80ab022a05a41be81bb1a521bf403680b10de604f2709c3bf0c6217343378033006e094c144838d1a331ffc76b8cbf8a322192227c05b00c6004c3de82111ab221dc01c85570a9632fc43e866f0c7219b41db886b104a211c41d886f10a616fc1c9824d0aa6172431a81ff089d154e1268552997f152c43e8639079e19b2612cd19184a057465f4d598b1218ec2db47bd8f7a2f0670888768f7b152c3de863f10fa064c3364b7d84e216f23dec0390aae1ef44354b7996ae07e415c82968f7b18fc43b82ef0a961ef45bc83ad006a00cc01b881d073a07646ac8c3719a205a43ff4b79969e3b125abc58916a717442f24b4f879219b2454c66d10f91ef643b85bf0a7a18fc30d866f006600e42a588a90cda21f441285cd169e211c1c9824d05a20ef43de4b4f8c7e00cc01b8253050a1ffc2f182e307060e341c581370b7e19bc02d801300c6053442f85130d0e1f543f287911622216c74982130ba215ac2b4842909dd2c4622e84ec8eeb1f0c3ba48a99152162443788a9076e21dc2df853d0c3619bc0198039104a172458888470726093416887bd8f7a0dba588c033006e094c577c5e30509296e4558c2b02ba347a455c15502d23062454c8a90c7e21bc2db832d0cc922a61db88770b7e14f430d866f006600e44548847104a0e4c12682d106de17243dec7490e9e1f943e187d50f7a1a1c2d4850708521132254c4a90c1d22a61e48ec48f5319d412683b906dd1cd617c87a90f861cd2453c2e3078a0ed41c148a3806600dc162824f05092266391874e9123384c2fc488f806a00dc442c2db06aa0c5a428c1d916c9213e10e8b86909b214402c482d853e0a941c5482380b22144048477180c60b2a336c5d30d3516de2e8856c8b5b18bc73745578a86163c2ab454b8a9600cc01b803916f216242b88bc10cf619e433685b90b6e16b433e85e3050a11342838ec50a7a223c454884d1146208c44282490c5a17142e0842b0f261f643b887ad0fce114c2b08693012e0a540fc82b1105920be3e187a88f8f09ec18b46bf8f9a1afc02c478b824a019a3c3c2a10425135608e853908421352373c7870d6b1f4437344d58f1613522fdc7d90f8e17e22a5cbc1105e2de42c485930bf616e42d685e30d6a199c2a5884f0bf6199c3028e4d092a11142494887910e24bc1c9892a910f0e5c1ce897c90630a3c4a7454b8d6a178c2c48593106217ec33385b90b5a213c2fd86670a96019c726812f024a2bbc5ab8887080211145ad84770a660f845888b570c0a17ec25f8b53093a296a443caef16ae2d3c23c8679142e220e34f8a0c906317ec35a86670bc6185c2df85890b2614f441846dd8fa61b72427c04500920ac45be8870906319ec33c866d0b7216b433e884f008a012441882b116f9213e033835d06b2213c441869f148e26ec50b8991145e27b431a82d50726116c2fc86871cca1f12441ca0d147228cc4f18a25130e26c4316845b05a20e4c1dd8e188f171e2c3e687010371214676e86bc907f1c040dd46b58cc2178c2c485930ae21ad2418c8a70d3e2252414c83f0d3e211235ac5bf0a7a19ec33c866d0c0e17ec2dc85ad0cfa22ac023804500920cec15886b5111a1a7c44846b5905220c444c88951106212c1de85cd0c5a10ac12686b49063142c34f88a7108a214444385c903fe18d4126842b0ac2389c3c948299062)) (q (ReplayFast.packedGroup 6 0x3b9e1c686869dc708fc1af4ed785660ad412b82149da712843c187949d9f04ac0724ec584b20e0a3a4c1d90e913b0e05f80e49d7b1af439782c09d7707b41894eb99cce1a1a753c5c30d0d3a8e230851f07fe12426a7cd3f0caa353a74ec0f51d1b1ad43584e7187fe380a72ac5230d1138b63ba87969c3314943444e1788b637de21584ea9b6f1dec3ca4d918d7a1cbc1614d8f8b7e1a1a683c24d06ed1dce3b987830941333e123878e986f0f8420c47498c3e1d22411c02b10452ee633d8eb8969f19d475e4b118cde3862455c5431b1d1e6633a8798905b00cc72a45998b32385a3f9c6331d4d1f9633c8e9c8fb314fc6db47d78ce236423e9c67b186d1f4633c8b4e8f9f19e474647cd82da341a3e5c67d10591f160b588aa8aa719d42a947c3807e2ee23c3c0490f0d1f063388b108f7f18f466747b78cea3b0a3d5c6731d451e9e0178eba8f4b0ee473847a1825638b21b9c67506e5153e29e854e81a700b4069455f8a7e157a0eec02f03b9076e01781da87eb00c41fa43f380620fca1fbc03107ed0236015808c811f00ac047408980560222045c02b01150246015809081eb00fc07a40f3807e03ca07bc03f01ed03c601f80f081af00b406b409b807a026a101c0410405081602082048403010410040db805a036a1fcc03107f1077e01781de81b300b406c40d5805a03523cfc6751bed102e021840a881b010c20645618a7e15823bcc7d90ef11e763ec87a48d871f9436143df8fca0f7a3bfc7e50f551d8e3f2877e8d5f1f04357475b8f821d8a38cc7c10e311c3e3e0870e8d9b1f04366472d8f821cb236cc7c10db11c5e3e687168dd71f3437546df8f9a1b7a0e1c75b03851bee3ad86fa8f0b1e843c2477d8f421df23c7c7c30fad1cce3e787328ef71f3c3bd476f8f9e1e9a3acc7590f391d9e3ac87668edb1d643c747618eb21fca3aec7590ed91d5e3cf87b68eab1e7c3ab472f8f3e1cba38dc79f0e351c463cf87108d5b1f4c35647138fa61d8237ac7d30de91aae3e886aa8e0f1f443aa46c58fa21c4a2fcc7cb0bf11b0e3e285f88b531efc2d444278ede109a1efc75d07bd070e38381c280b31b1402c46bd8d86016235dc6bd00b11ac635d8058801b1ac400646af8d5e0032356c6ad0019381e1de85cd0ce204e41268e068ea71d4c3ad87ed0d250dbe33a836e86ef19d41bb43718cea0dc21bac67506e91a1e33786868d2719c434944ef8ce613ba279c67309e513ae33984ea89db19cc27644f18ce613c22a8c53d0aa11c7e33c871e8cdb19e433645b78a8a16da2a5c6770a953b061278ec09cc708c47314e5b8096396a72bc67d1cad392e1188e4a9c7700d471d4567846e159a720c0351c8138be0398e2e8423012410842138092084a10ac0490429086602482188833012c20c44138096104a208c04b0821105e02584168d3719e434d42178092085a0f8c03703e10e2e33e838a8a0b19ec2824ea98a461a320e8c54903a10fae2a383ea81d700d407540e7806a039a072c03501c9027e022809e8adf15142b74109808e0422074c03501d103b601a80ec8adb15142b6456b8a8a15aa0f7c03703dd07de01b81f683e700dc0f941f5806e07d2200c03908010e0e33e8382870b19f41c243878cfa0e1a1c4c67d0711156e2a1855a8d1319dc3444a958cde2a52742c67b1d093a2e33d8ea899f7012474546ab8d56003203ec07d0b79105620a854707ce183a605cc0b1946057467d4e898c1e033470f4e658b6a097c12e860f1c4f11a423580289c3f16d42d980831cfd384e19b81a5067536de2e285609b5f17f43314d9d808a01241584d598a8a083c6ac45598a861564332823b18e936662c786629b270b8c1e38e92952b19cc3388a949b23172431686929b1f15242da81f30509357626e8666950f18b43178a86986b0d6461a4d538c7a13643334d299b0e15346ae4c5b98b633cc0b48d809a3304c40de4d0782aa05a46104cd1824e04943334ccf89b612fa65fc60118eb198c332813306bd30de230860e986b0d5c03348a9948a102451048a78c7e164c1ab866490b730b466381771b011f260238049067d1ec663a8be702ba31823c9c63f06b203ec19c47918a7e172431a81ff0ac11d2629e87a30e62154417c85038ae20eb61a08664854315146ac405b90ee152c02d83ad1066223c41d8503108e0a84762871f8c7219b2150c2d5114620741cb82490072155c43586170b7e19bc1db836f0e921d343f287cf0faa1f243438ec50a0e00e42ab886b0c2e14f433780350c720a8443786350bf2115c24b88570a2a2192281c88f0072155c43586170b7e1754337806100c6096416e86f3071a1ffc65f86870faa1f943c883cb071604dc0a6885f1622216c31e85030a8a1c7670f819d056d140e2de81370c1e1c74281885e85431514150471d8b7a183c214845709e10eb602d88a30baa21dc33780390aae00d4019803705de186c435881d0b7e0e740ec871f075a211c6688c3705a2092438e87e50e920dd40ae87fe8e3b14f43d1871d0aa209ac2b8874b8572179238fc2ef00b6228c2a58877103a0e7401c855710d6076412c871f10760184031835f0e960ed401b8d99070e367419081991a0d1d2e1e5805a8e3f096445188a6889f1f0c38f42a18baa16242b682a116ad016e43b866f0072155c01a8037089e1514305805b0f26) (ReplayFast.packedGroup 6 0x217409c907588ba13b2839c8030ffe30d2838c86d10d630d2837c5430a8e3864200506d8a86151c2448400a0d71d5c35e50698a8a151c2558418a0cf3b740444afd91de1a241d383a915f9418e164904d8486179257ec38d0bfa16ac2a18545148628f44c689e90c3e19d4168906315fa292c34d904d0e9a14bc1ea852d143e26dc515845d1e5541361db855307ae259257ec98d0a8a290c1c6862d0b8a2bf41db86930fce37e42a98965058a15142d585b50a8617942ca823d166b11241424afd8a8a290c2fe85ab0b6a182c2a18afd166a17942ca8243046e0cdc15789b7209a259259ac27f058a25941de8b4b166a055c55f4afd8bfa16ac30585430a8a3f4c0de8065024604a42ca83390bca26dc13f83bb157e2cd40ae8afca0c7419c8318a4aa0cf17f42d59065833e1a6a831d06309f228aa831c545148618b44f48e0712ca067c0ce8ec0a0c30c8c587503d806a40f282fc5fd0c1615142a4833906760f44109505d96e22c2c17a8bb0a0b704ac076476780b21d9c1fc505983fa231282bd057158e05a4583505782da05c4556505596c615345cf5053a0a62d64563816902ae2c1c8148b3ca0a7414c559815b02da2ac48148aaca0a705c40b28177165240a4576503f97c6056c81f505182d22c2a827c1a3067d41160998067047e4112826c3bd03fe2dea825c5fd1fa6412668c8666a08f1124344504584760a12821c5230a613f860a581471cfd0b4e11d81f2849704541118fe083fb2d1c5a082f515d9075e16285e48387092c0fe81d705a6070a820c24306bd40fe59f8be302da05c45858acb207b02f40398e7ea077122c7bf50398f363abc1b85037885613ba360c6c109a140d63ad878ca06708d410a5031838a07ba6d3c2951b4d3e5622e8f94a05f0ba412e8382a05b15bc77b856aa057156c11e8e02a05304b472050278bc216f20fbc23b03ed40960cf8388a0470a845ab902184660b2a80fc5450c8e3d1280ec4950896124a80dc63f06711fce29f87f29bdf183427a84ff1bde0e2a80cc4ff1be120fe35f883ea02f18fc7adc67d1eb540561098336a0270b6c3258338a0233b74394500f85c202fc18c500d819611c2805c2e30705402616786c2a00f1dd422850058682130433350038cf21914800c2db0c1d3ffe124836e9ffb0ffc2ab4ffb838a08427fcc24306c93fde31f83551ca53fd60a68e849e7f19f479f4ff38b26016c0334ff18cb6183a7f7c2950401031e17a81da818b042406380c50c1d3fb622185bc9fd70ba412e83889fd3034c1a487470dc51b9620d83db01aa1b941f94fe78252039a7f2c55d04053f8e35a80f09fc3029c015803f015e1aec36e8fda9fbf05a40484fdd8bba16f27edc16901a93f66058815501a91bc63ae86f09faf01942714fd581e2002c1004fd3825e06f27e8c5ff09253f3e76e808e8dcb1d9c3724fcd8262138a7e5c41f0d7d3e6e16d8f9a9f9319242ec820f0ad93f1e21f85bc867b089c017803f02223a8219ac33d0c020cd27e2c119015e127407a4fc389c618ec3074fc1819201cc1bf81529f7f1b7c36b4fbd8aaa10027ddc0c90c1d3ee605780d4839307240f94309861203927dbc0bf01cd3ed624680e69f6739f42004fb1817a039a7d7c65714693eb638886e29f571a743508a369f531a8c5264e25940627f43508a0680af014c02b81df1c4a0b0a7d3c48b01cd3e9605b813f01e61bac37b4fa3895610427d0c60b0bfa0cea7cfc23903e53e7611d81f09f3718fc19b4f998072019a7cbc98f12860e3c4f54f958c52132c2504f9388ca12527c8c2d516213e3e095830d06cd3e3609583189f172f5c5c1855d17c1160e35e87570b053e26197812506c9265e4cb89a30c4229da4cbc6130c2a265a7c3c1c103b53e1613e81f09f070a941654f81873e22ba700c67d05c638027bfc12d01d93df612983869edf0b8c7b74f7b8986034422c847e9ef317343494f7781a20bea747c3cd04b23a3c300838a9eeb0e84753c6191d4d3d7e17183c91ebe3d827b9c385070e18042d8869a9ee31b343704f6f878a09641c54f6d9d421e342694f6b8c72198a7b4ce6507053d9e1d38e1a9ecb083c19f41ed83da0c5a7b1c3551ea93d8632283c90d353d7e2d8838a9ebb0e9470d4f5b85c6183a7a8c63f1ea13d660ec861f0aa13d5e1678eee9eab0b6c18a47cf8c8a176c3e74f5385ca084a7a8c3550ccd3d3e16d835506253d3612782869e97093c1594f49849e16f27a3c4e70a4d3d1622f860e9e87116c2764f4183da0c6279fc2dd1cca395a79ec42b0b9e115279dc37f0c1d17ae1cc81390bd53ce61df87d69e6f168c2754f2d8c36170c7964f358ef21e02799c07100513cc609c87989ddb186c7764f2f83da39f2796c39d0d0d3cae29f86351ddd3ca616e8384999f173c6674f2784be0e1a792c6c30fa91c0e38181b09e471afc36b4f2180ca13922f5c5eb06e13c7e11a82169e3b15c473e4f1b825e0d9278cc3fb09213c5e36482c29e2b0b7418a4f138c1e0b341b84f118dba1aea787c1ed0ab53c3616e860e9e17094c72b4f0984ba097c2324f0780ea38a2782c1e305053c0e09b838a9e0318847774eff8d6e13b277ec46109213bee1f084109df3185c2df87970d6e20bc3ef85510d0e074c1c6831a9def08dc1084ef5871a386a779c0bf06060392776c39f0d0d3ba61f9876700b1))) (q (q (ReplayFast.packedGroup 6 0x134626883f2a293190c3364f0d8cfa3c328a3c5db07ae1a6a15ac5ff0ccd0ab615a85b10559451633d80731d1601d28a1ce7f07c2183c1748028a2830b8c762513f8a8e150c200513d87220dc289dc0731c513eee7dd85090a1a142c4804a8d8a362a3289cc09304aa020a89bc1870a093eee7dd89170a1e23ea7ddc5130a2229b27dcc10d1f71266632c82f51331032e0658fbaa26301ac89851358cb2134a899c065037944c6050808aa25f09dc2de512d83820802895c019002204b403351298286022a893c31d0c9e0d327c9c01d003200440118f92a24b03d4891c6f108193f1623c83db1f8a1d6c1fb512189f2149a2b2c5650baa084a2aac5550b2940d600e8e2889a340d4268511f82660d9288ec15d2231446e70181f2a23301b404551178486019a88ac111045e03c41a791138e8e1bba888c6450d35443e2c785e4a21b04cc72143318dfe06ea195c3310656183a885c0731c55442605e8fa6a20f010c7e5510585ba393a881c0110032019a880c00f002e019a87fc5fb0f5a3a4287ec04307b63ba27ecc1151fb143ee065846102a543e61868e3a80eb01d403b85bca1ef049c25784e081ab00b40dd86ff0e021b7435f800301a91476342851ca1eb0a5404d5031846240c2861c29101353b7e01690c291bb237476f88ca88170f6c2ae840a9f6b02f47da50f387aa0f5c10850f181620584877c47b0dc943b624e80f2a1d702c417a80d2811b099c04650af844242ba874c6bd0e8e0d22873c041083e157435e90e58e3608127d3c12d1f4d438e10e81c103b94386121823b1cf9437e22f84d909290a7e03d829f013d437600f809ea1b700c42108ea0a1b301bc04d47c58f8a2fcc0ac8bfe80af015c70d50c1a18205bc0ac8ab0a1af12745934fdf814e3f7a86ac0791cfd434e1aa90969cc3011c0248fa0963b43444f14abf979a2afc5ce8b7b163a08bc01580a702363982868c3bb1361433e1788b6317360bdc57c50cd891642da865caed02322d52723ce470429432608680af01e1431e2fe860b031e062419f50af863e0d22427d0af109e2dc2862c11d022a2c12861cea10dc20352860cb3302ae2af285cc5b50c16150c2a48287050640f485c50bf814e42f603680889f3f150c2a48f9ea17704b424584e4a1730c540f950b7824202ec07350b5827227a2859c129037942c60c882b685e342c457d82f115e142c617982f516c93e361b08f8d06c942be114822316bd42b6018802f16d12986530816b02b22ba2530cafb02aa2cca48ad0951229297652e8a60a15700b40188afea14b429455e816915f542960b590a4861f0c3c84b50a9808200f456a50a780e2027a852c16f1559428e8518b99043e2e1a851c22d04462dca850cb4d02aa2cda84fcb01093a2b9a84cc10f022a2c8c5778b0481db04a407646e781e61b9c2685091817a03aa577c12115dd4236369809a8287050c0d94aef8176039202bc3a90a861514577864f00ae424484c909f214242345ae50a18c9e150c2a28549037a019409481f30b2a41744c3509f80ae2bbc2a18545146615cc5185099a1220ea47e98aef0c9e427484c8b5ca13b150c2a2909b8486165284cc64f0b56194c8318e6916a9425e2a1854905a542562a18545122615cc48850939c161cc2848d09100ae2bbc1d485ab0a861514474886510d228c45198573207e424c565827f0bc9424e0b4815716162cfc81d8e3b15f94246577864f0a861514846c5950d1216d41d4907f04822cd2843c52509c9015e577864f075216d42a1854500ae41fc2ca8241166a1a2202bc0570d1141562a68b4c90db043c079475b8eb61bb202bc057210e0ea4577864f0b5640ec83685e504fe09ec164886d1cd24152436c5b50a862d345ae8b410caa1534436886b208a2d1a82ac5ab20aa2c2c82e88c30bca05a413f8acaa0ab16ac2f2827f0caa150c82a8af9211a2aea847c0ab1b214226021803f1641297e2868a0a80af38648438aef0c9e0ea42a185450a8e098c2008a5f099e2d545e88031211241fc2ca8243046e09045b6806504362e945c18b9301da046c02080ab160a364417a83f100ad4226267864f0752150c2a48be1211207cc5b6854d211609fc5628afd1f1e2c14846c16911d5422e2d585e494bf0ea45778a5f211642262d59088a117422c1d4806501da421c83f8243130214e40fe508b875201940768b0521162f8483f824316da2e9417a8980a11716ac2b890898592179252fc5470a86100432785450a9207cc2ca8a5f17a22db45f0854d141d297e2a285430c9e16542658afd06ce04948428a0894bb150c2a28a5f0ae62972843caef0c9e150c2a28fd31a3206f4032859515f942162fe8609209715142a38413097d2bf657e86530caa2e9257ecbb10cae2f82577c3a9209641fc2da8afd00662bba841c3752103169c278507d9c2e238257ec68907522bf483e904aa0ff150c2a4823d03e541f62c985e3089222aa83dcdb708fd41e62c98066a0ef2d3423c8b54a0e7069c158507195da14e4582504b95fa17f42d5866520c61a241d485fd15fa198c81d86652096141c1d3838d0b56150c63a907120e6179413f82c520ee30d429188470022003c0a9885f02722ca45748169156141de2fe86650682198c3058849106a1f2441382d10c3e0edc2a9874d0ea21ccc35b82fb01a2216473584d910c2) (ReplayFast.packedGroup 6 0x482c5198bad1c0e257a914ce8709d947d6325866c9d77484476c864b05b6116c23988e9146204e42888ebb12760e5412491f5076e47e68fc8372a3eb0b6c3f18e9310ca47d275dc5430cee0ea475d52278c9246c23bcc7790f59489671384bea4473d7490852218866148c282509385a209240ec837521260bf290fca390fa2278a90ec6291b6d3b669088e55144936de3098459098a1b0c76c44eb88fe36dc275516d85a20e3c7ff81d922d93f262e685c512be3f245195211a42228da90dce77232948662c285e4a42f15346c54e15978e3852908d2110d3a0f5451c5215a3761e5a909c39911d146ee21591baa4231a7451c920f8c8a19b22d3c45b01a2184c1688139072217e427885a70b4622441ba520d87fa0faa905c5730fb148262aa83eaa40f359c81782128ca309341ba41eb83d60c5a2fcc2d10c261e543cd86b70ef61ccc757847f05f60dd432885a50bf148168ed8066a3530b948d452038c86183a900c3050c1d47fe33d84670c9640028fec037006a0c628fdc2610b7907ae0f581e7042545d61e89174a3f33ad427651eb829a46028c4c1ff1d2137e61e382e3086647040a6852304be097428285ff08da11bc8f591888bf719d46fc85faa3ef04e4288879892d717344b54e378cf6175471b4e099c1237da279ceb509e547d61a98e4292d7172c4b551f38baa3a62546c5d51e9105462398fbb151a23e20a7c151029e39fa8f8cba720112d3e09c8b4ea3df19141ea866ca397472c1c551ed870216f22fdd1c70bf547ae01c8033089947a61d39172a3b33a340794f41898a476275dcf4122ca3aea8d1d1512345479e0ba8c10a3cb103c81651e3879a3b12804c62b201147862848e16a3bf015c7a446af8d5e03ca8eece4f09bd476e01c80370ab5466e22c919aa3b3102425051d798b235fc0b48cf0a3ab071414251d38a7e171c215878ea3a3041423580cc9f9316147e451cf8bfa0b8c1e3918502921f240a28e7ea39b192c73251b985aa18648dc51cb84a60ed28e4d14d0c1d471e2d285f506dd46e622c91b8870f0e2c1c382dd076947162878f42a387057461851c1829a46128dfc2dd230146f631d856aa377173c3c751b98c6e2c422b7c049009615ba8dbc5bb050946d610087198e321bb27c8c62b1f21465622d9194a3670714109512980da029c0ab9128a33b14fc8ce51b1817e03aa357c6af0dd946be3be85f8a35b14fc2e3878ea3573ad41b951a985ce00a28d3c4f10b4e0dca8c3c613230d46960398152a1073a5c7059082a347032c0a951a18e9a467e27885a31ddd46763198eeea30f14fc3139186a2ef0b7c8bb456d8bae19042b6519b898a11fa8ccc6750f2a1e6c7778eaf0b4a0dda8cbc45b0a22465621584f0a2ef09448bb4f578c563d5a8c9c065059546466768c5502d235ea8c7c23f059546360ba81771af5462e0958fb0a2fb094c16e83a307113c2e1d18f0aa28310ac2794c519a8235d40ab8c50a1c305ac0b78c089ecb08fc1b24e819a7a05846724c5b9d023d940b68c5aa05718ec2b64d67878a4502622cc451acd34d61e5917c9a37346c0b18c26988b31140ab8d3498b73d940b08d1a90b7316c42d816d02e230027b2ccaf02b63302740cd6b19c6055469c440f8096103c0144e6d846a084a5d6c6491ec92ea65d68ba90d850fa61f484708acb18341bf850481ff40ac01c85430c1e032c74083e30b7a11c407f83372062159473640ffa1c207bc1b38e6d01fe159419f51898f9200a28c3c67308b617ea87fc065046a039c18b44a58c6e14fc20490ff0bf20c943c284a4a057156c81581eea30b0b8c1e3838aa3070b748c08149028a39fc6c9864b0412389c786518184b20f2c1c5517f8d6e13ba782c2511e0945f612c8e56a2f716fc30b85509f1b3e34189515b8052012c8ad5179804e0f9c8ad517783c607428bac5d5049e0b141578e59050545ce129900a96f32de41504fff85a20e3c7ff516d8c3e1d3c3a6882f0e66154432a82f8a1ff14fc87f40d5822a03527e1c5451f853da633e8f6889a3108426850fd883643f2873c22321cd3fa608b8fe89ccb19f4732441580961052882c67d22093f1620e8fc4a18701bc861501989ea40622f5c5130bd545ae16a916ca2b7175c8b540f5822603d226bc42509ad452e08b915aa28b011c8a550eb822e43aa876c44922890236054808c8817108c2054565846e159284cc11321d93f9608e9098838714f40e14fdb822a3f6a7c0c2231fc9031e11380c68a830e747c043df8a820f7a2aac23d0aa945c61d2868ca27310d489c4f9381c23e4a7c3c21d1f0d42fe0ab90be9f370d547cd47f38b8e1fca7bac51b1ee93e1611c8f848fb318b43ec47c3821a1f0a3c3c2330f0d1e9633a87a48f4300d43d0508d814a0b0484687268fa319143e8516f80e238a27fdc2311ff5398e0e28e629c9700dc725516d84920eec1b7516b8c8240b28a6c2e122993d361628f4ca2d30ea470d51678b0a1114701516582563eda8b1c55b213503d624e80b701e9458601f81130d7d457e70181f080fb027c14f807ca2bb047c35f44d7823e196426b515b85ea036a8acc1432261455e096912b01cd3ed60968fb4a2ab16c4141490f84ce22ba47ccfbb121623e428a890ea2a709040335151810201fc2de514f825a3eda8a6c2df0051452e09180668e730b54194873906dd)) (q (ReplayFast.packedGroup 6 0x25741dc87990a7a14fc5139167145112962978a1905aa19d48a383d70c8238544fd84a514514206309862b05aa19d422d852f216244f421783b707723acc4ad896321023f2289ec2d50cea239445c87a90e9a1d4477786b70b461eaa858c52f08b60b5433a91470c8242c409c84ed0f2a1e6c7778eaf0b4a1e7a858c45b11ca238447691e1210346743ca436d98960db45268e55145d0db616b850908b6184c625862b05aa19d452688f322d2386c09c8945071a09243cf874d06da1d42808c7a912994026284851711cd2f76516851111e128fe29e853f17ba28fc8b38a449f9304e47a147a985aa1ea27c8c25104213d060c990b083af17540eb4f37a0220af2373c1130dcd3c46020803f06513b9e77384929e0704e489e442f827219d4309845b085d38267048ba89dcf038c0334ed987da125a75dce5b097d3aae12785d5058a0aba625cc4b1f553aa6516813911e1035e78880d698971a846258e399c3228326b6c0751c7134f609c919e90cf184c31582d50cea1ccc777886708b6239a69dc5a10d25312e35082d69753172c34948678c260b5443344c58b9a13122a8cc4b1ada055c69d426f84de16f2262c5cb12d90bee090810881ff03fc4d882d785ae15441e78d3d0aa218ac07f86130c9e28e433884c5144a116c7ae898706c20d1c1678ea9071a23a428880d105f61cc48048ba90a7a14fc518916714653aa670d8d3c898b28e43388d3d0aa203fc309864f08e623a47ae898706c20d1c16780d11d520e3417d87310a56137c50d8459098a2e8c8044ea99d5234f62a882d71f560f3c51c4c4d84a60b2a2a8c62b05ae0edc30989e30cea0b54626838d11d21544512845b0a2204e48cc91a1234d313670d8c4c8aa314b42a84c4d8aa2278c16b83b70c2628dc474851b07323e448dc845b143614a4512455193c628e45e388e91caa289422d8550978f3eac51c442f8a2246648d0842e975b09343c74867868e218e068839105f51e6612682d50c56184c22c8eef0e9a1e941b7816702be36da074c01901d11e3e1b78eab0d0d1e062e892188ef31ccc17c475b8c26466a074c05d01d11a2e11f8e4c8bf7011c02281a88bf3183428245a98476455483145a783fe1d3439d832689e314442d341b78fb61f547778e971e6d06d60da804f036d12962e384a489470ab411b8ed6885f04e4840837685af03fc327847313620b5c33b842f094623a47ae898706c20d1c06884f10b5228e41df895f0a5647ac26f8a1b0c02182c26291b119cd16a632782d7085e128c4748f5d130e034407f89b1059e0d1c1b0861308e6386c7598529071a28cc26f8a1b05f614fc22c84c523e21cc2278c64f05ae10bc4748f5d130e034407f89b1068e0d8423984f119ca0e9c076909101d635bc69e801d02ae38a462644f18c9e0b5c21784a311d203fc4d8847309e2261c1b0834701a2339484880eb05d60e12278d17105ba13e41c244a3885e0b5c07f89b10c26289422d8f5d130e0d1c16788e90a220344251873105f60e3434544a38ce63a5c79b9008885f278c07f89b1085e28e41dd82d50cea0b5c31586130c9e11cc27884df143611642628bc71dde1d3425188e88aa303fc4d882d50cea18ac30985511466128c3a68eef0a7a28c48b3868889473bd407f89b107760b5433a862b0c26471c8b586c312761cc425145519dea03fc4d882d50cea18ac309853f1e561b0c3a687310aa113c6278852b144915468b5893b094745a425144f185ae278c21780ff136228e41dd82d50c56184c4fe845b0b961a4c3f38e870bf6385c1c685070d19128e4c383471eed10be4f1842f0a5a289223ec237042d10be07f89b105aa116c7598a33230e1e0407f89b10c5614bc50d8f4113f90b5e51b82d70d3a28e216bc52d144a0b5c4f191491436131422c8a3701fe26c43158613085e1e04250866d0c8228cc20489fc885f143c74386b31bea47142cd81371dce3dca16bc52d144a03fc4d882d52292286c22c8a370cde184c336864114663cac3ca873d13f903fe16b89e3078e3b64474851108b6184c07f8a1b098a10bc4c380d108fe1ddc74b8e1713f910be16b922313c503fe16b89e3242247a449d886910ca3b64474851108b6192c1fa898701a20e6c07f8a310b82076421782e3239a3c0c276442f8c261e5c3ca882f0ef61ccc2a8847f0cb20bfa07fc42f0c4a23a4908886510d20b5c4f1864b07ea261c06891e905c63b64288845b09ce19dc309864f08e647341c580ff1b2607e4818820d1f9239f42ad8a330ae20fb42b08779090110be16b921e87eb0e9479f43ef8b8216a21b6ceef0d6e168c27842d9a2a2054a16bc2d71db2116c33988e9130e04e40688511072217e427642d79d76484476c88e9143604e428882d7076e0f5451c8ef50f310b5e75d8a1b0c52131476c88e90a2204e4433886305b6116c3399211063a184c1fa853d241e28e43e087970f2a1dec3c18eef08fe11f425182d905ae0fbc0778e1b071a0ea48fb8e0712760db44af90c90b822eb43748a330d5a1714217878e87eb23a428881391436116c18e920f14721f043ca877b0f0611fc23e84a30942106c1ed90c90eb60fd275dd2111db2116c47481390a223aec1db8e1b22d20e3449d824923f13aee76c88e90a223aec22d921123ea28e431288e902720b6c70d838d020e3a4c0fc92290f5a) (ReplayFast.packedGroup 6 0x3fdc25a87350ad60f0c17f91e904a6461409b88570fde1c1c1c6845b09da1e6c37d869f131e28143108cd290af220c50a47ef97ba466a17fc4b50e6a15ac29582ff08d7115c471846994be283222bd00911d2144451242ff9b26192c17183c70f9212d439a8e0108d247348c2814908d600a4106820908ae041c7fb867d0f263b0c74d90310e0e0e341e186710ad607e42958e7d05fe25fc4c3898b13022624495894d130a478429f87ee85ff04dc1a0867d05fe215c4ff89fb13ee24cc4708f430c3e07649174857826e215c5058a2511ce24e451380d103b2393c0c38cd7197b14e465e48578ce210ac6fb87970f361bec42b861f199e24d4457893b19a7034483d89618a7205f242bc7950ef61e5c7568a3b11d6283c3ec80d10c4215c423f84c10cc50bfe45c896112ae24a44ac895d01a2465c30e81d905fd1fbe12385c124291c1e25a864b05c60f1c3e48f68878714bc25a87350ad6285c1e388570a5e0f0c8f48a4c8787215c29783c7020e3fdc1718793096a1cd43258d93063a19f41b49031239648a476188f301a2193c73e86a514821fbc0ec87070786334a914c52f1289472e1e381071fee14bc4c84e7d8b1e39f242bc52f10ad45ce8c082e90425359e8e5838490af12d439a856b142e0f1c29781071fee264442b8a390a5628bc3258a070c36142c39e85bf1482366447984c120f5215e1c6839d22e6251225ac3c7020e12d46b388570cfe48a47fb88a3076948a642b852f10fa1a744394857896a359c6c983c71d3608d442b806106ce0e9443b48578ffe0f1c74d864b05c61f246c98235245204dc25a8d67071a48b40838ff7006a00e486f834110ee20cc8f4922b10d620740ec861f10ae14447a1922f81a20bfe17f8794a45b14ac42f522b80c248128fec51720f515ae22f8e00896b0f1c6c98e9b046a14bc03082e3096a0d9c8fe83a510e621f434e8876896b0f1c6c98e9b046a33ec3258e01002608d410985890ba212d42b55229878e3a6c171810723023f4c00791c89e3b3c743ec51c9813e06a28dec4d90cc51ece2c491bc88a73b0404b84528f0b11743d687b31d0e1e14858853309411f4e31f87d2a373215c42c80669e070b4478142978b920a5a8a0c5c307421a1a7ffc3bb237138b619b81970675115621590b11c5a1152780c45d228139e63198e78962319ec2d98439239117d6316869289e318d427845f39ffe37ec43345ed88b63c022f4c5f30bd217b42fa8b10a44715142a185949adb19ec6b6521f8fba226641785a687df14f433a824907dd0a5e1dc87a903fe226414b521b826e194290ccffb042208d41895217847a07c2174c2e904ba0e2a17fc73305fd17be18c831504763c6a277ce971be613bc276859f0bde1a4a73cc5c71cf1484621b83eaa41f01cc0144d85806e00d418b436d86da26ea4d6cd5b242e36122bdc9df05ae26b21f8c3f10af6153a3c7c3990a321e3a905c51911f1333e29e8ccea3f327b48fbc39911e547d6215921aa3e70a8c81051f1877a0efc4d249bd989626f28f5c14d1bfd477e13680a904d5473e1078eaaa377133c07f4ccf8b82333a74fc11b03763a7c1a44eb9849a46ea739c39911dd1cf639e850f1d71224633882d5112239ca8e3c6311c11469e2ea8db6a343143c486519f895e137a8cdca1511c6144c5054bdd97ba146c28788e6a333174c31c9186a0d741ac2c0518d87da12428c3c58f221e36648b8ceb10cc9455628990b0a0f74784068845b20f5450e1d58e1aa06f007c01181529fab08cc0e5829b04213dde37587171fa92bde035809a89f7183c06584fb02a51df601c80451d611d6e13f913a81af046405880d686db40dc5268e1b2286285c30988f3206e29347ac89ed0cfa18ac327831d071a0e941b0836d13220b3c0688f770e621cdc3be9155145e19cc288845b0d861d6c29f853b15ee288c52386472361455681b8e5514993fd67fa8a2ea28740dc70c8a4ca27b07fc52345978736165a861d1810c163adc6fa47799e5a0e740ec87790fb542c622e8df6a1033c2c0cf917ca06f1a8c51c4f59989628e46258fa918960b5c70c8a169ddf04e473ac50d206d38d60578ede9c2b0e4c4c845a9859216a26fac67d23e5376e0b4918c9b6f19ec71a4a3f814a430a433c62f17511e6633b91de8e6b16d48e745a78b823d622cdc04b2285165e2e08f5903b21cd2278c2d50b4e1ea2252c391072a26445269169128910be1268e750f510db61a38990836f116c28781b70d0e165c2cd8eef0f2a37d216bc42f06da0d1c17784730c56193c16a8675063a0d8425282d7099e14bc26f8ba30a5a239c50c80d10a2e36da252c64f06da0bbc18e8361085e0d1c239862b0cea139c27882d7099e142429784df1746219c3ca907c885f1294217836d068e0bbc2398c4b0c9e0c741b082d7099e28bc52688f30a4614ac28b84df1bb510be33a836d0c5613c462588f286db12941b6842f0f3214b44c2442f86da184c31582d50f320b5c461842f077214244c7894d1dea42c23ccc36d189626421b6c4a506d916963ca879b1dde3abc2d28374894b1a8c07f436d86da0b5c267861308e618ac32782d50cea1294478852f0a2e137c5108a3f08b23bbc3ca8fc90a5a28b2252c2d7099e184c239862b0c9e19d472a91690d12386c283838d2102239c49c852f0492137c50c8459094a)))) (q (q (q (ReplayFast.packedGroup 6 0x210c2fe8663133d47d642185ab0bca3ac402d899ea3d317f463a8360a0ef41dc57651d1861a416a8e6cfdb16b9472e0a281491cfd0db61b68a4aa2db41cc4b4513d93da47dc5265073a27a26ea82fc545148d210e421854503a61524121821520be16ac2da85e3055d417e421854503a6152412182150b5616d42f1907293eb2d1429c8b92926327b41dc89ba908b111424a4843947242744fa835d0cc215140e98549048608544b48fd311be24c4422884300cd27d684e86610a8a074c2a48243042a0d7c0978a3911be252c49889689297074c4dd49318a8a44f246fcb830a722d0a45bc8df129622dc1cc893091bf417c4fa83a111bd417e1cb8395124d074e2fe81d3110221f482f8c350cc9417e43e888103a630d40e9887d110217f4333905f024e41e282fc1d3114e417a82ad1011c51158e2b1905182d2055c5744ec78a8615247004bdd9fa606f4091806520bd09965a282651691074e0e980570a8615245258a4117ba422c90b89450b8221f42fe860b2446090c11b833b066e0edc763899122da1cd44f64ec783a6182c70ac3171c3242da5eec6c90a8a150c520905503a6015c4a2887d1102182c5ee8e1b0d123a6c5b88eb12176076418b899097bb1b242a285431482415452581d300ae251443e88811c362bf474d823f16e207644c8835300cd1b26120922283a721f444086c903a62f741ac907897bb074c84e86c9949a21f439a81d30d920d544cf46c993da1b2470a83af177d214644085b50c1640f41c491f8873b2acc5a282671681074e0e9860b10fa2f74428839d1cc21b242fe88f320a20ce47d0873520be0ec4763823716ba112481f505190fa39840e9860b20a20c5c05d8e7f10a20e742da89970762466e0498284a32f2cac59782671561414643e81d310a20e7439a83ae873b182c2a1831314820e74526485183a64024428860b06262bbc867899090a3074c2fe860b20a209fc7d48337078e21422b1c56315d92146305905103a621446c283aea0a341441d8517b846633ea828c60b076a361439a4bdd97ba414411990090246398443e8066a0a32f7480485fd0c16062c19b4bdd9cc217f4305917b17ba16ac2f285fd0a86151482882370262199c2ca517b9cc245ea8c6cb651716099c55e517b8bfa182c19c8337024641462d585430a8a179411b8ff30b2938b65ca8b6f04ce2b1a5b0cb8916c6099c55d476f844e08ac5b0434b87da12520e9c0370bfa182c2a1854903a608e40f882c519f638b419b41d383a6422c11e922283a70afc1a581d2857f17f433341d38d920afc73085fd0cca074c2a1854920fe485c5208a4d147216fc30b917b0ede1f6c828838d0a6e1a1a828c60b062a04b48c642bf8c9e00dc730831d0a8615245ae8b4720fe178c2c9921705de2d14131822b057e465c1468aa399f63e82364c5fd0ae241443328aa2869700dc73085fd0c1604c4033823119ad0afe5a38b4506961b2415f5197824e019a8c6c0371bf90e762da828313220e744a244b38a8a151c25984189c5b15142a48787201239842fe860b0a863e7c74d8f85062a02ec0d08e2d1c3d45ce5af854d16fd2a8e2a191731545460e246913ea2e7151482a48519cc217f430582c5059209fc67d8ec7066d0e761ce8850a1ab00e461a5051a0a2151482a90510a862a8e2a2870715454156523857314954146440903180b630d2804c5fd0c1615142a483390f0e3e827edd05516813b1e2fe85b50c160a147d482c505920cec76381010342387a7d4c5b5050a0b141648cfa9e87141c8c642f985a20e4c17c4f3f83b2251278ec5450a8e104a763c5fd0c1615142a482131c593a6e2a1854904f6380611c81f09b2741445654cd7866e2f760c5833a978f2dbc2a68bd2952b00147ed49a3818643524d0c5fd0cc925864b08a34933f2f7451c48f98a3e3a14219913b08991c1e5238573148112d64d1899f0ae626821e1c5b10bc90bfe35080ff0d3a29b2106c3c70a5e0bfc25a87351b263a6c11a852b041a0d9c38383c3240e0e342b588f892c303fc53748f992c223e450b4961826e297c4c688ef1456284c51a862101a2116c2868f430f2a1e6c3bd86fb12c211fa52fc6a114cd0fd65ee8bc71469083617f84b5078e14bc4cb87351b2607e432582e30f9214ac74d867d23063cfc1fa8f0b06163d148e68e01152a46147138137041a1fbc66b8a491282290c5158a1312ca091c2e18a5f1405335e54a8cd70d3a28bc5238945142e25a412385c314be281a66bca95142a28b44a18a45149a259c1238a05232a297c3cb85c11d5a3c747634bdd97ba292434f8a4a97bb3eac7d44a6781fe28324cbc25f029246121e1c4b50c960b8c1e387c91d36364c08381330e0e05240a283c291f3115c297899711f228bc47989911472281c8dd907a94bf14fc2e391f491f314bc5254707878e3a6c0958133096a364c11a864b05c61f24083838b22e6474412f83c289ab482c7dd88f90a2e299a240c0ff14690f0e325820d081e489217fc2e3078e14ac25a87350ad60bfc8f487ef04a6461409b81071fee19f432587931d860f0c327849b0a4e215c3838a3711d228944c3861b08b603447a187951c9e061c0ce877b19ee332c634848101461352383c3c707860bfc8f4870713131a7c4784707878e14ac1e182ff23d21c1c441c69f14591c1e1e3852b020e) (ReplayFast.packedGroup 6 0x15144cf8b9b163e3e8419185e317aa19944e9857513a92e6e01a804702422ecc8a98bd496370d045988b1b06462c7c5cd8bb31c43178c5ea4b9b86822cc458d8323163e0c7c5e18b9b169a2f3457f8b6905ea045c855822100823a843a28d85933e0d425e6c0a3177f068456e4bb3913e107c2598bce97370d045988a9d16352cc63058e9b062a3e7a58dcaff022e08845b481c105ea0804362874106911c661778f9f16d20bd457f81c115de039458f80ad064604444a5871901e1267e4cf864f0d912a76191831f163e062c5e1499f8caa2f52493cb372212249a10ec30f212e2bfc1778169022a034a042c085043a067c4cf4a3d882a2f3a4cfc0ad166e02c405b8aff163e00d40238e1e929708841918200843b16ac2da821d0f430adc4d082b2843b2b745e1885100d602844a586d70e2e002c2a2854904322dfc4cf8b1f016e02bc1928b3715fe0804110821d173e1e845b4499f815a02140238199166e387c058803515fd21462a28549051a0a54428494b8a8a152404d90f5051a214610c8b7e8e0f028c0558ad685e328f43508a3083a708dc91141c38b5616d44284103953a070c08183b703a625a438382f090a3011402482b68e0f16ac2da85451c463e7c15742f1933e070c428894b0206074c2da85430a8a1524383831f16362d945bb8e4705e12c6e0e18b1b133e0eba383c99f0386214458d8707075e2e6a58dca9d12d221f440d4a9d9296040c1db85b50c160ee44f6888110fa2a720e1c94b02060edc38385b50c1636140e183b913da220454ed1cb0715070e4b48103076e074c2d585b50a8a070c71182af058a3b1a0e1c103076e074c2d585b503860b1454e82ae8387074c0e183431342422a0e1c7070c160c5c189899f02060edc2d585b5055e0adc02280790385267e38381d30bfa182c2a1854900ae267c6c2888106da199490b87ad062d267e2a480570a8607d4081894b0e0e074c2fe836d05e219942b8899e95b70c9458c499f96c62dc418f834316bd1eb62fe86650cce04b483c41c38f960ec2081c1d31376074c1b681c312d2267c3d6810311020b142fe87070cca199c74d860b1fe604b4553c317076926862a285490466085240dc81b00922682194c329168d26862d585b507963b3440d499f83a6267c2d585b513422a7415849a1933e074c55381a713412a9e2b8908a9037182c40d4a9d8686422a53cc48b09c101e601a85490a8e01e405e8028934316ac2da82af06862f324cfc1c312d11eb63d680570e0e17f430585430a921a244cf86650cce164c90b8317025a440c7d3499f83a60db23d6c54900ae150c0fa87ad05e22d9a3d6c1c30f5a0f2c4b447ad8206015c1d544b582d22ad21a1c5450a9208dc10a41038386417c3d6810317650bc64c88f3f1481040e08181a51635040e08187071736074c2fe860b0a8615142a4832316ee0854711823706262efc33284b482071c1c5cd81d30a8a1524177834302062ddc10a821905563884711806515b62e2c86782f11c822cca178c06f2119040e3838b9b068a0bbc2a1854906462c6c081899f00ca04840f982f082070bbc3838b9b0a8a151c05d82f120fe2efc2ae8bb7020610624cfc197031606845998b4915b6028c86c86d30dfa06c40728a608f5b1eb44288057132225141cd88f290a32644526839f11e51eb60e187070c16150c2a48313062a25a43d6921700ae29344288f4c8f5b074c1b6870713411abe58a8b270aba2c821eecb2d161a0c8c5984329a0c22d0a0e1c1d30a8a1524146821903860f648b68b7a8387074c14685b50c160f741c58329071215142a482190e0e17f42a18a41110221f41b69073165a23cc3578b43031e2b5403781c3232641e433246af9d36056c0ab8b85156e112c13f9173232641e45c343dd910221f48e54329851a074c2a2916d10fa22042a2854903a60a3410c8b7b133e0df438385fd0b56182c2a1854714820db43d6802900d2070c4a285e50cce485c2c98b5f03b2264418b812d2201070e2a28a470c6a172443d887f0a8629042a481d3051a08645968aa70e0e2dd402b917d14f229344c887dd0fb61f8430b82cf03860d14756873b06523cac74880b7093e0f7435747ad8a8a074c2a4828d04322dec4cf837d03a60db42a28a470a8629042a487070bfa182c33286670ae21e443d6879d0d6629e44a292170b4e164c4c8912b062d29e62a18a410b66182402b917d149a23cc4c885bf1dda141c2898505145d267e2da860b0a92151c1c48149028a220443e80288f1f185c2df878e924f14e45e84707933e41bc383490392062d4248cc41f083a2f82481cb430aba2d7244fc423084a2f42421c5450a9240ca40cc8191206249c28a891890332064537851b1539206628c851714f11c1e38388191086074c2d585430a8a15242f2823f1d36085482a8133113e45cc523855d14ee21f4718505583a6210c2fe866306d929de5e7854d16d527be5b6847915e127165608ac508f22ab2383c9c51032210c2fe85430a8a198c3838a4a938b04cc42181d30b5615242a385e51c3608fc7b291032202016c44080289037472c8c0481990862f540e985fd0b5618242f2823f23d2267c02b8e1b1eba0c347e98b0b16ba20643318be1092a11e44f789c51eb229da40cc23f108604cc82a8acb02d2206c40c8eb0933f267c44091f4933f)) (q (ReplayFast.packedGroup 6 0x109a0cbc0b316d2000c59b80b100aa2e7c08b808501a61b8c3a386e10e1e02d42a2826303be3e1c5bf88cd03162f540e991270685062e02a8b9f022e15cc1a840b380062cdc0588055173e045c04280d30dc61d1c05a907f17aa19541a8408980da02a4044408580062cdc02a8b9f016a045c067802d0a8615142a4854705ea0bcc5b48bb5166241fc0fa8281171e2f541318ac1015242f405986ca800701545cf80cf00060bbc17a8b69166241fc845400380062d340c58ac1032e01545cf81170bfa182c0ce8add030a060419c8bc310a202120c5c055019e182c0c583171c5e0c520cbc0a10581062e067860908922f4c24b913b118a015c46885151191000e00180a3032d000e02a8b9f022e000c0d840b5845e08ac3a0400380aa2e7c08b80cf155214ec2a185450e021d0c0018b6916622e3c11580b505de0d4432786551c922f5205ac055173e033c5988b8f0456045c01685450a8e41fc5ea80b3a20e12ea001c7010e861bfc38586dd022e00b411382f52296034c1a883490006002c05a80b30c56184c35f81db03ba1b0c2e087a307e103660ff87f480ab01545a6820101b22f4c29b88e881b303645c78055169a02ac100818b0dba3b742da8449158210540448005043a0a1445742f7845a441a02ac18700a9036602a80d90402061c5a6420182d205b4560819588922f4a06cc05503161b74067860b0a86152406c8ac1006601cc7c2875b16d22ed418c82f7032a2d3408a80d3015a02bc73f8047163d06563ad84490d1a08fc09787bb06be1fe481840d981b23f4c5a640d98b02062c76e819515ba01ac0448263047e3b1c5b482cb051a178c5ea822901b2080436e802d022a034c0578b1f17661afc36b8af6832b036402a818b0dba060c5a6811501a602bc0ca8b1e8b03160402a40d980aa03642c0c0a701422d34160c18315b9036602a818b1dba0364044806b032f067456e40d985de425c5b485e317aa08a4100802d03b20364085813317a2227c329858281b30bbc84b8b69047e178c0ec8bd50452080401685430f76193c0de8b4d022a160c404819680ab062c76e8b3705822b040ae8581171e03642f1805517a903660c58b3705822b040ae80b10dba034c06c8119021a11cc5e890f7163d01560c58edd166e0b04560815d0b022e3c02a804f223916060548415217901562c08b4d05de425c5b48055025e2cdc1608ac102ba08040c58edd005a08fc3dd835f0c9e1b540508add008a1c6402b90308e3347cc86346d5845242f40ec858280ab16045a6812f166e0b04560815d0162062c36e8edd0a86014c02a90bd0e52034c20a8bb5171e3a6c11f85e316d22f540ec886b032d160659b82c115820574058818b0dba3b7408a90bf0e52034c1318415176a0bbc5c7823f0bc61c62160cb37016208040c586dd1fa62d34850811501a60bbc84b8b690582160411282290e810b06160832f17aa2ecc36a42c180662f4444f82c1083a2f540928bcf048638c2100c0410402210c5bf47298162062c36e815f01a60bbc17b909716d1160659b80b103161b745a690a1022a034c177909716d20bdc5da8581171e08fc2f1827f0e330b2c8f48f6f075516065a68115166e00b405586bf0dae160456e90d905220a4c5bf8bc3065a210a2c0c033019e182430585490a8e011403880290346033220ac5430a92098c1338f9d16d1062e374818b0e32210a0c5c18b163e1ba405785fd0c16180c2a2858117a2421420a9099179d16065bf818b163e267c37486d50f6a17f430586030a8a04cc1978bd50f86126c20a8bcf0aba138c32785808dab15142a382c1065e2f5420f84bb88262f3a197c2430cc2488a160c5fd0c16180c2a28bd1083a421451e418b8daa0cbc5e184bb0582062c5c746c581422bda0c5c23f024a011c033818b034200cc5a68add15822f3457b42c1865e2f0c16080ab0d890b065bf821f09761ca416046c583162d3225dc32f17862dfc25d8b8f05222efa197c125065e2dfc1db86c5051e2e3c54e8103047e0a341db918f06be3c2c8f84a9d8bfa16ac34d46c596fe12ec5c7821f0e52068c56e80a5058112ee1978125047e0d942f18daf220612bc084432f96fe1b141978115031a2d32197c32f17860c7438a802d0a8615244cf8b1b17aa2ecc2ba8b9b03822da401b9097047607c41858f0b176a12ec56e80a501422a7225dc0470a8a151c4d18b3706d6279c2ae8bcf0976106258dc32f17860c7438a8b1b16d207045cdcfef03462b7258dc24321a6488a54ecac11f0a2e3a4cfc21f04461d067108b8e8d8b0c7437486c48e330ccc18e86c5a1922c7a2bac04104461aea100c041007e2dfc1998b1e832f107c7188bce810b2b740428af71f7e034a000c001032e0c741918201163d065e4cf81968403062c0c48bc310a22b720cbc34103f217f430585e30cca335c4db4001844201042a18549163600d42ba8197133e2a745cd8b4d02521c641a687410e8a1b14100800103823a845b482391f0a2b040508add008a019a5cdc197153a267c2ba82210082150c2a4834f0e821d143628201000207047508b69014e3e145604a9d8216046c4e9c1bd1699065e2ba8b1b006a088402085b30b6a150c2a48323063e2c7c5e18047017639fc54e81a1032e020c5a68add166e3e1408d8bcd21b242b4791457596360d040fc85fd0a86) (ReplayFast.packedGroup 6 0x2acc239802b014244c436586df1dd6109c8c18b55083a077c58784bf093a458408989070436134c2bc864f24462d720efc09703bd109e23985fd0b5616cc3048aed09263ee458784af0332141429881a50d3510562a28e5a880b043471a43f1883a45721efc33310850cf65ef849d16490cde3428b48827f000409f82a3088e2ca45598165088a2d62151c001088a06f409882a285e7111c00042c18bfa16ac34d8530854700e4304806500ba44fc7738609092604a488180e4843b0c8488a4201808e030c0594195888a2d642238194827f04fc0008445088e061c0d8caed16b206560bb8ab2827f000489f848f230615142238e5b08e600f42a18549030e2d545598b5916a201ac050817b083a2d2487c8b47023e04fc032812101c607cc5878b41057e127419e92230f1a44d45ae413f830e43e45a3811f083a00ac2398e4103320c445878b41093a089c19e86bf0f1a1b2c269808d0cb22d142f18b5c816b17f43048047009612fa02ac0451e6500060008aff0a8a151c05a84e7040206c427c8b3700aa2d3409481950322063420c8add163e2f3c03780b7027e1bdc375909914f22f420cac52b0169015605a852b00022bfc0ca8b1f15de087402a80bb02423d440844195843a2f4408e80b5036213e459b820109ce3c745e7849d1f4a01b40ca421d816a06c40008aff025a122c29584e083632f4c0d88b4d0a6e000457f80b50c1216cc2828201006a15242a388071c19080605a85b30c1208045e98505043a44dc5a6421d80022bfc0b98171176a2b0487c903d173e011c0248e61163e2dfc191883c840302d427c8b3700022bfc2248ac102ae42cc5a641b1816a065e2d98609226d01560cb8b4d00aa06c451a41d5852642320d8c00115fe14dc29c8bd321762f4202ac00115fe02d4295815117a2015432b8b9e80ab000457f80b50a5605445e88545061e458c02a4151825a138a05ac1d503621a3c0008aff0bfa16ac34d8193169a054433f8e1b0d12149485b91d1163e2e7c08780b5040214e45e8812d0a5e1382100c5fd146a1a9c33387f120761d0c177835082a3000457f81b10bfa16ac34d8193169a075401a85b502a2076c2248bd1158214e451a8daf0cce178c095830f04862e3c5b4828500ce099c410415180022bfc0d885fd0b561a6c0c98b4d03aa05442d98bd30402113410e8fbb0a6e41a426c8bcf0546144c0ad8897207a2cda151c5451226241420488f4840318245e984911f75075632781b102a2000457f820105462f543298655212a2f445cf81d521760bcc5e942a38c9e150c2a2833700020b0457f42018c9e06c40008aff04022f541518bd1058304b429784e28547193c2a1854505450806351815100022bfc329865517a22e7c0ea81db17a6143447841b183622f4c1608200866f2f44151c65721362e7a0eec0bb1cfd06c610081dd0c9e040c0a885fd0c12182c28382a30a1a144c3448fbb092206c40e9832f163e2dfc7098b9f06462732151c5070d121a8434e8916840307740a885430a8a2f541008bd305460bcc84a850b123a15cc49142f38a8615142868513153215cc54b42a38d1208060ee864f00022bfc85d8bd503ba194c5e841dd8546000457f82f3040242ec0ee81da85e70a8c160c00115fe080485d848b0b26455a151c1510c122f4c3448fbb0922087426c8530843b28d4285850d1249080601a85450a8e11242988413034242140efc0470176066470f41dd8bfa198c0ea866483b7122c29341d58d12386c24591d08363000457f8199031a433459b8b4d02b62f4a0d0c5fd0c1214c40c5c1a3097d0546473815117a628940c58b4d032f00048598afe8317062c0cac4491581062e0008aff02ae249a0a8c0d303162234485850700022bfc2d9860902a22994248812d089a40f459b815b13a5062e283860901a61354248800115fe04b429b89d281a7141c3444079808a01e202ac65317a9000e2a2854708310006001800100aa2b045a6816d032900060008b8f03262f0c2d585b50a8a15240de8bdd00ca048c10a8b1f16fe0abc192883080ab000c0ae8169166e2d340c28055000600040ae8b3702d22d340698b7f171e2e7c2fe85ab0b6a182c5e182af066e0a3c18f894e81a717f42d585b50c1615142a48185030606041598339043100060018055173e15142a480d3158205a45a6800116fe08cc5ee821481a701545cf85450a92034c0008b7f0466062c10a40d380062d34850816b0eb62ed2059c5490a8e00cc907408584660a8c67d400380aa2e7c08b80cf0c16151405a8003166e02c404282ef062e034c59886db171e1b4c0598add1fd20c747118a3f16fd02ce0018b37016201545cf8117010a0bbc06986e30e8e033c3058317016a15147f4831d1c462dfc85783231786068458f408580062cdc0588055173e045c04280d30dba1bfc0598b4d032e2e3c05581b0832f01540018b3701622e7c08b808501a61b8c3a380b51b0902ce02a8b9f016600045bf89a10317063480440b381662da40018b37016201545cf8117010a034c37086cd171e062c56082670111062e5c780b316d2000c59b80b100aa2e7c08b808501a61b8c3a386e10db602d4067802d0b5618242a18545032e22b43fb88cd119645bc714818b03aa112456e806921da1aac5e98497014a231c21688c51d4213a423b840507be))) (q (q (ReplayFast.packedGroup 6 0x1ca45ca41058002151472d810483e71b1c4264105811e0bcc000834307e200e42bc86d10e5e00ac89f81f3023a160428e87590d7e1b2c082457987e21824000913f0926011c00c8e610d9a0c3c2bc410587e20c740478343023a000417980390a8a1b443978789011630dc0349085020a39fa0f9c6090926150c2a4821b109e428c18781f32012011c77347898056022c898800715ca2b548738ade8e3318242a185490e311d661f8831d011e0d0c08e85430002182489f849305e600e42a480450da21cbc05387590e33086c4278ee703e51b462fe87888d9f0fc418e808f068604740008609227e124c17980390bfa151405586d10d9e011472d85810e3214743ac872f0f1330d4334475980f200ac35f86b10d96022c034800500da07747f18b0c8e330fc42a280010d9e396c2c08609227e124c03c86d1011e02ac1a1811d0a860bcc01c87190e5e1d04021880b101e204c2b98bda8e8300ac2a188230d7e098c13386cb1c96446459546cf8c12000489f849307e21b4404780ab0686047417980390d9e1c3c38c872f0d8e1b52397cacb158e1ca629a89148e3317f433483591c851c3e2a28043007a396c56f46d58056150c35f88230d96098c13391311c962b4a368c22d044a08ac5b8830f17611b1e00085450d8d1b3e04782f300020d0c1f884d7005642a415c90a3015604743678ae515c6109429a883e8d9f00ac2a291310d961afc363ce5b0b01135e2da85ab05720ac45638aab09ae2ada1f8c08f06861824000913f09260bcc2d585b50bc61aac35386c705620fc455b8aab158e2ae426bc2910a6a22ea1f8d0a90002178c04785450056135c5ca8b7315ae14d489888070d961b545c4822107e2396c5c846c78d4e17f430580450daa068c19d46a780921c3a26bc08f023a135c5c28ad50a6a456226bc5b50b56178c158821f09ae0a4445c44d7863a000404785fd0c162b8c29a88070daa2b6419d8aef05de3a7a1a1c0010c1244fc24982f3011e16ac2da8ac5014e1c6436786c70e5e1b4c35385e31726135c57083430da201246ce87f505222e0a1a1c0a706862e0c1488af689af00043538609227e124c1798ac5011e2f7c022807916761ca408584d704863e62394c08f0a6e44a2368c0010bc62e4c3878b83043e023c1798ac5014e182489f8493007217f430585430a921b5419d86d115de04846fe92168e1f0d0c0e986d5057d1a9e3048001227e124c1798ac5011e029c38c8edd0e1600ac5f086a70b023e2c5c1870f0ae91c66045913100da2b8403c8b3a8e1f2b142da85451fca135c186830f05122eec5b6826911691a9e1798ac50e1616045f08bd70086023c053802b0002182489f84930072012438c8ae100f2021459d8b9300da08b404586a70d962bbc3878ee68e33029c01585450a9244c436586c70da61c3c109828d15ed1c3e10d823509ae441a385c41500011bde47e91a112391b9e37386eb967a055458346e782b605b457446e397be05b458246e18a8a2cec5958b0d005e08a401f86c10936127461b8b388db71b6c0ad81591779077602381dc8db72cf40b98b328dab435484e46d196da099c1614579811e028c2a28001210a30dc2c08579211244fc239844709761b445658ac5158e2abc5618ab50a6a127411486c08da3000422384bb011e028c03591310d961b1c35f86d309660a3404d418395562b145638aaf158601e429a849d03062ac2366c5450002421461b85812112151c304913f092611cc223808f0072152418784bb0a7601140148e4d00d2086c11f86a70d5702ac0538ab88d4f15e441f86bb1dba022c309cac50a6a2b1a2c0c91917ae10945ed4579823a043c591453b897642245728ae115c62b4c5558acf15be109408e85350452029c24e86c08a3b010c0208b8089d30cf45ec44d7823a135608d8ba4897700bc0158ab48967086c67d884e88ef29ac2b98a68855717f430585450a92084c10a82ab06710a8e5f090d717b506565ba8adb173906264848a7b139627c409c83dc830316d42a1854903ea06041434183816e1b9a09fc05d0379023e09f80010c120a8c5688045088a111c89f8b59156611cc0c18b5d011e0654131847716aa124c2998079061e2ca45a3816500da062426b4477832a00e42d585b52306411459885e4832b16ac76385e4811f060c5ae84470bfa182c5a0847723062bb40ca808f073a1df45a3866503fa0c5c32a88ce811f460c576913f08e62acc01c84b30dc21b343878091011e02a40038b45018e1df45a344b395da01142da85451f72452c5878b470966049c8228e43120622d223bc18316ba11145ac8b551b5e14cc3298a3483133f3c3c44183888e2acc015913f08e611145ac80450c1215142f18b450152060c0c48b55092614cc03c8b2902ca42f436586d10eb214745a48e5b16a2010c0ef8b41044a0fc45a3842d848639320efc31120fd062622385e303062acc5a280a9227e11cc8c1832f15da2d1c0ca811701221b2c36f80db05de41fc0fe41838a8615241319217073906062a48547008a01c401486090c1606240c180cc827f000409f81df000244fc0008181088a182468c8492830300042238097007210b402380bb0302387a216c0012306151472d86090bfa12fc22285ab0b66061c2828531084f064c34d41df8a8a396c01c85fd0c122d442228447227e) (ReplayFast.packedGroup 6 0x1c2c0d986ff0e02022c55c82f7158506ce047800100b2460c836844720ae050c3558091022a06ea06dc08f000201648c1906d088e415c0a186ab012204540f981b30662023c0008059230641b482b81430d56024408a913f08e61b7404580db15760bbc17a907f156906ce047800100b2460c836844720ae050c3558091022a44fc23981b283e7023c0008059230641b4223905702861aac0488115227e11cc19781b395960cc4045cedd0dba2a540454183a0d22f6a048c05920d2000402c91831602023c0a1800100b2460c57a80ab20da150c2a4844720ae2ab40c18b0b065e2be408d834303761bfc76e809104c6099c90b8af08307000402c9183030606cc57c41838286000402c918315ea08b42238aad0056023c83690570156046c88386cb2262060c566819d15d106ce0a1800100b2460c57a8447155a023c8369057007216d42a281331c862bcc2ae81b3159a0114033904504762bc413388b48367000402c9183026600e47218af30aba2ab4047906d20ae050c57a85ab0b6a151404b913105220ac4365882b0e2e019c7c0823b03822bc20a1c00100b2460c01c85e302862c2c3858b01036608bc1118af9221a2bca0d9c08f0286000402c918303662be408d82f3155a029c01585e31616092c0f98043083e20fa0d9c08f05e6000402c918302862ab4053802b0bc62c2c0f980390efa3ac456680470076012c8988ae716021b2c0878fca8287092c000805923060bcc2f1808f0c1615140a180a701462b2c5558e5b010a1df45618ab716620c5c55d855d156a0bd44cd414383e606cc04781150496050a0d9c00105e6151425d83f1036612ec1f8808f000207cc89f8473082a44c402c80010a8a134c72d819d1671134e8348ade8977000417985e303e644fc239808f159610548988b3f033a2b921f8c043011e0454016800100b20bcc0f9913f08e600e420f83f1080a1aec76f86dd000a036c04582ef155e3e7c0238ab51d62452c55d43f1800201641798039045e08a411183f11576443455b43f18bc607cc04791311fbe098c763884f010a2b4a125c2f300020164836913f08e6023c1a184b5158e029c3858bd904960fc459e424b811e000402c906d05e612d456380a70bc62f8c1a18115005a07cc89f8473083e092c57191310d963b7436f91070aea3ee41178b85164a0f7c5d5424b8002016483682f30bc612d45f18ac7068644fc239808f0072011404289a3170a092c59244b58a6e023a20ac0a707e33f647b881828687000402c906d2306023c29b8b0683f7107c75041f3800201648369183011e415c0f9875b03f62c1c0b98afa83f7000402c906d011e05b40b58bbc83e7000402c906d23061b9c04740598002111402c41df8a8615248518f85109d06be8528e9b096a2bc20c1c1572231041628e83df211102c60588ede80b3023c000860905e644fc24981050306184c0b8815702de2cf45de90f903be04140478183035a06bc3048001227e124c2398545005605c40ab8bdf17c62eac59e84250cb208bc03c8ae3007a0164750876d0e8a134c1a882ef1cb62bbc2744183820a1824000913f092611cc04781830056029c0b8815702de2f7c59e8bbd023a01e487c8ae3175600f40ef8be3084a19641178ed083bf023c08281710c12000489f849302ae2cf403c8ae300d605bc5de90f91756029c2f186a703be2e545c2876f16de0a441338f370119060e0828609000244fc249847305e6023c2a28ac5158e04740ad817315622af403c90f915562aec01e80a30306178c0ef84bb0ede3ebc3278ed1083a06ce72d8ac283072aec56285fd159619a432c8a34820b1824000913f09260bcc047834303061a9c0828ac70a6a201c0d992231c9a0afa0d9c001011e2b1c29a8ab70082178c55c821f0d56047411e84bb107e107420a8ac2820b023c17980010306178c35586a7020a0d0c0158571011e0474000913f08e6150c2a286891cb6147429c88d5122223d448b89130c6a171c2df86170a9e1e8c3bf85610fe6157c0fd841d0d81060e082808f068604740008609227e124c17985fd0a8a15241f886ab03060854421821b0cd21cbc35f81b3210a30dc2c090890e8201e436a41b3811e0bcc00083430bfa04140c188430cd21cbc2a28e230976152410a821b04320fc4355811d0c1244fc249803903ba01a404e808b0e1e07ca0c1c3f106861824000913f092611cc179808f0bfa15140d98acb1572135c3978425008a025c72d8669030639341ad8aee8367428c04782f30d560d0c08e85430002182489f849308e600e42a28549005606cc8428c370b02147435d88231dba098c045913100d201b429d8e7f01c202f40fa91968a77150c2a4805f008a07c429d43f1820a0d0c17985430a8a26842bc8047009602d4408880d100a1abc151849d0aee0fc45614579820a26841a18609000244fc24982f3011e00e42fe871907e21cbc345866887e304144d0808f068604740008609227e124c23982f30a8a00ac05381b3210a30dc2c0851d0d76208c76e8263011644c4763806d0a7601e459e8b3f0a6a1b820d9c08f014e00ac08e800100720774034808b1dba1bfc0d9853517c62e142128574820b0d0c3048001227e124c179808f007217f430585450a920fc436785790da21cbc05381050d7e1e1c1198e4d00ce048419c46bf9732)) (q (ReplayFast.packedGroup 6 0x304539890102f22d2414091cd065e0c5c0fe8994811f00242a280b300aa012402588a515a2240c05285e316890166005800900020fb42a18549011e015456880a5168a3e142f191cd208e178c78e8058811f002400585b30c120074714844900ae2d64282808f0fdd03060008b55210a11d40018a63093a2d42047c6090b66002c00e860b019a1124282800916b238a402b8b2900020fb42fe854308e61244070912b011e0304140830f1cb22d2419d832902ce2362060c0b70012013c029800107da3c745a883db07e61d7c8e6832f046e0ca47f1408f8a862474548850d152d01662a185450a922a840d487871205015601985490a8e0152005c059001602a40508ad7001206445a2400b811e421400180590142002400083ed0a8615142f180c100160c744d08fd3161e2b445aa8b5d1686240c5a88325093a2d2c5418fdb03360c3c2b189068017030402c80a10012002c0428fd315a1002e06085e3011e42140018009009e014c028800101de3f4c5aa8b4312062d441ed849d081a44943b5800b21c903be02c80a100122c3c0c88ace8183178c04790850006016405080090bfa151480486691342030409d80ef16462c9c58c86af01e104ee2fe8669168e15145aa8b5d120603c632c89d481df40244d085fd0bc619a484280030a8a2bf44ea89cb1f1612740c88ade818340244d085fd0bc619a48428003065203bc57e80f101820c8c5c0849d143d03c62a286af1485037e2fe866901be0302077d00913422b640c7819481bf00041f6854306462e045c39173093a196454240db8002150c4f7847923762c2c84f854d150903065d2832317050246304800107da12542fe86690a86151406d89ef01823e2c0488be081b7182c18b85430a8a26fc4e0897900e24172060c00108f246ec84f89ca812315344e8408f9a32016405480a1001200041f685430a8a2b445a280451e3a178c0428b431206023c7588037239a226a047cb5d161e17f42a28b4720121994191865513a9016602c8ac320d24214001405980122acc02c81911555016602c8aaf00122acc0528ab9011e06f42f18acb155a17f4305812f026242145988abb062e19a456289991569023e0048ab3093a34645624059801242cc559400980a6000405380a300b2002455585e3010a2b2c55b8f1d15860f6c2ae8091155e067455880b7011e030420686f110d9030678e8ac300020fb42d9849b093a2b140968a790899023e00480a701222abc02980a3155601640428ab70bc62b2c78e8ac30aba023c00083db008a182c2a28aad018212745628eb116622aec18b9009156a0bd4191897a8183448c3e1408f8002150c2a28037011e226a048c009014e028c0d18aaa811f153455a40098a9201642a18f85014600042fe85450bc600245728ad30a9a3c7456f808f15c2030402489a10f0e0c7406d83df0cd22b64048865914aa10240838a8481b72b8456f81ab00022b3c7e28acd207a06a2060c0a30012023c5708f1d15be000402c85e315ca15242a18f8515a615342fe854515aa15740608663153d03062f1865315c902465708ae50bfa150c2a2866915b2196454f408f8146002478e8adf000201642f18ae50a92150c7c28ad30a9a00cc2a28091159e023c56a855d113a3ac48048ad906462742048c0010146002478e8adf07b601642f18ae50a92150c7c28ad30a9a00cc0298047024e3ac40338ad904662b542ae80910eca0fdc23990f68123070402980510e361c443ab820521c60d1c2bf408f80922684758900880130674004407180020fb453b855d22e50026022803300e239fc02c80850bc615242a18f85009a182c004809f051a1f2c0488f1d034602b400085b30c1215145868b13162a2c84357844903820f6c7c089e70a0a023c38a409180b200242f181a3164d023e00080310a8615140e0854d0d5a04ec547400980e2027c2a480590a863e140388045006639fc05686090c1603bc0668449011e0214028828d054a024437780090e362cb459580db225902460568059010a0114027886d01e2126c00180c1015a2dec5c0832121322dd45c1823f225500260ad8059054a0a340388095008a00cc73f80ad010a15242a18f8500a6014400086ef0dd21ad437a87130dfa024406d8b7b16ee0dac0da8141027a142400483f281b700cc060c32506462e7411f8e3281231d5438d80c101222d9c8968b7a81832ddc8968b6481230dac1e0408f80b20214027805116de2e140e0809f051a0a945e58325011746d4078405981561aac02c8449172901660558001011611d45c9847b15ea04b43558707008a11cc02c803300e239fc05685ab0b6a027c0d384e5171a0abc83c864f1c862e6410e8b88811702ac3558707008a141c02c803300e239fc00083ed0b6618240458497092240f406f8505006601c40278053000216ac2da9069013e2e440d382af07b62e3472183f317120b043af832109361ad407b408b81561aac383804511c605b40ad8af5207a2cba02cc1a3162d0006000808f0286016422386aa80b3036c000805920da023c8c1809105e62b1c82b808b022a030206dc4b501b5022e047800100b241b48c186ff0116111c82b408b800244fc2398091011e1b747ec808b1f72111c5588199155d036e0478091022a00b40a1800100b241b48c1913f08e6111c355905701b6) (ReplayFast.packedGroup 6 0x24aa172c63d1e89082617283d504ae082419e82b686d718847bd414f801e053c74543679ca2014a1b1c45f09b2124a1a1c47b015e043437241c18096011c26c863d097d016e096848b2176016c31e84e080b704b402d40598382016219ec645209d0cde07882a10a8a152c5ab8fd507ca409a198c58b16a50cae007911680a704b40298fb68653150446142f988123e5217bc3351ea60ce217ac02d00562fd2179c12d090a3eda176c3d3239d0b9e1a7911301ed0ae614982911b7509b66478c89051e3252135c63d237902c61c7824905a2076430f85c10fba1f6c3ea882f089e1ccc705836304d6477c13682f905fa0dd4211822b02ba045c05842af801e181c75b8e98854b00840128152852f3e1c4508a3e843b09548cd40638ffa1c0a02dc48b1f6d00de1708318806b044c0794033801e454c8b8401586721e1c19d4013801e011c3c540118c360e4c5d6400f8022003c43986a310c9003e00788768023016c007ce1b001e00441d28846801f0e3401980370026005410e8571001e209441d87a90e9e3ab43c8803510dd003e01b8013001e00441d283a904c200cc33b8063111e488c2e982ae843b004401b83a90ee207cc019406182d2055460a4011806647bc01980370026005400880358bae1904816852f0821004601a806300220e3401991db0b2a174c2f282b9006e20944378847107600e61268296806b018c030801106ce00cc01b8013006a19147b082e30792175c80a4035874e00448ed803510e621ac43787ff106620ec40e86150ae60b3c1a38596806b018c01b801300c200440198677006a005401c85450bae1904759902d06f616f47d1843d093221cc43287ff106608748dc4011854a0042157c689055710f42de42a58066092e1e7871e802300cc8f780330c72018c030835f0cce004c00882ed0cee1a2429784e109060eac02b860e843b034428b84cf19ed00ce019887c840b07fc73c42038656183c1808cbe83e7174c2f240339c2221dc338803700c2018c8ed882510d6173429e81f3103a091c2e08e19006646e442f885310ca10ac73b91e083e721948b48833006e209433b86a110e6386c7b38689071a06ac423886f077a154c75787ed0fad06ee1268b4e836b144470b41b389fa054a0d5c5d116ae0a843d98271087a15a2078c5d10f6503b630c873c81b7116c70440c18c0216240788664806f00dc451881c806f036c0d591db10d618740608061006a00dc019885f10ca14240de87ff10a6172c8f0842b0d6e0fbc42380ed106607640688cbd20f506ae5e080c081b7036c0608e191781066e01f8404832f18ec2c48662832b18c44484033806600e421985230899063e01f8e9c8183030443e813d00c200d401c852f09c612542ff914683033324617815d1a45050e2ff84968183030409e887c828340e4276413d8c72451a09dcccb23863492078c3011c3503be6948d8c81db0e9437940c1818221f206fcbff198a055c65940c78236339a060c0c1018e036e03080632371031e43988470f9e0b5c41d40c190fa3a3c43e80c1079a09642ed806100c63acc38e40c18bb63d8204cc049008e18342ff833e8123012402285bb0b5e0ada047c14505d6460202cc0c71f5a43aa02ac6770cfa0eba029c4850c1d013e17380cc801b120447d400b801611240068009161e34640068b2500122c3c00083ed0c121244026c689011d00360068d190016014c224916f009e013471485ab21da00041f686090922014634487ee809f002c02984491c52007489d8051001a013c00083ed0c12150c2a48f850bc640244d08d19092242147f380030122037c1ee8ba1175643c457c4053801a3464029805700a20034005800107da17f4304860b0a8615242489085000601540478bdf17b20cf402c8f850bc60c4c3348be301da036c52e4059801a015c029800107da1824248808f00aa014400580590099023e2d98609226e1fba02cc5b5050600cc30590b3062a060202ac05300020fb4304849100ae0034005827f032e1fbc5ca80a503222b8a029c449001501467e9800c809b2e540528ae2801b00240478b29016e016433f800b0c12182c0068019003a0334714804d168a0294568805500a210b4029828d214d014e004800b00b2023c59480b7001a182430580cd003a38a433f804d168a02945688055168200640288099168607040008f1d16a20f6c131804f00a62d1c194894b1fc61c6c384875f0dde3e1c1f980f505de11cc7bf8b5480a3002400083ed239a014204cc2371c9a0aaa02ac44916b20a0419b40518012002c30485b3089214145ac854300a214642898a8a80a32d642a1890d0a162442026c6090b660074224850516b22ca400083ed0b6a182c2a185491f0a178c04a91cd16920e240b386f701c22372006c0091652002c2a1854900aa2b44052806f168a3e142f18b41009a3c74006404d8a9201542a2878703510036000800916a20f6c5ae804d00a200c45a1890303820034356875d0e2a102c04c8202811f002c004800107da150c2a28549011e02cc02a804900962b440528b451f0a178c8e689031139023e004800b0a86152405e819d15a202945a28f85000211245ac8aed08f60fb430484970a861d6c2f18b49239a05e447e40598016016489d8057001200041f686090c16150c2248b59011e02f4576849708f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2107c20f20451dfe22e8ed321611df62a28649200115a631d85688ef315d4722412f825e0caa157c60b055d143e28791c51cce3a9a3b9c04500cd1dc630684908edb046408e811f19851dae24385268ebb0744014475989f206a23aac13906ea3ad43e0474b996a34840b48c1a8e93360467981551a951d060e682148e7f04e40a0473d856a125239bc15d02ae331a39ac3bb06e11cce26c845f0c7a2bbc8258ec28e63011c02483348e5f012411b806687a70b4422d813921060f4a1b8c139072245fc1b8426984d2153449e4729806200bc0158c388e4f1c9c4f989cf077225ca393c72712aa0efc4d34727877a0eec4a847259c3a074238ec5c10e911c6e20489468e3304e40454717a202440c0a946f980ca1382373c7e90be91b5e2a684230b051b4e378866a8d2318848fe45f79f36392c44245f185be07c22f3c4a50f29073e0e785bc8b9b18dc0ff84090f0a39e22dbc3550cc90dce12683bd06e5168621b86e68b3f183c24883ed000115fe80387968adf0bac0a283848ad717248c444ef842208d411b866489cf08f41218316898b16147014401861607ba04dc3e30801001e052872b0e4e1c3436987a7000e026a1d6c24f1f2109de13b8fc681eb00fc07a841d1d190dde8f8894f0776254a045ceff0355001610f8f770dae026c002800701150c9e096848d09c109061de8f7883571a7c12084e7064e06ac3f589671ab226e43188ba914090c9e19381ab0fd6173434986310c5e26e44f5820d14410c9e26281ab0fd60c9c349863113710c9e1bb869109ce0a840fc85890c7613140d5873f13720b541d6832686ef13140d587eb0bea1d444eb86310d2616841bb8922898b139c0d587eb0bea131438e8a44898b13142e584e70e4a09345bc84ee898b139c0d587eb0bea1c9452b85d10b120a846ac81f912da13143a58e7a848306ac12044ef83561fac2fa87510b9a1a4c2f88d070272248a273c1ab09cd0dde16a813906ed06ae0d5868886e304e41b841ab89de06ac17ec63b0ba215a20d5c2fd03561fac2fa8525142115a62c48b570ade1994331813300650dc63f5875106e217dc38b44ef83561a8450987eb0d4217d452182fd09de15a43f586a10a8a287c4f4856b136e18c45d48a028ad319dc77a87eb0d4217d43a88a1f148623bc323845f0a8a04e478944ef8fd61a3c4338e2485fb0bf4273c68f07e90bf60d582fd09ce1a7c2c48a1504d62882273c2fd0a0e1fac317845d0d26167c3d587950f060f1631d80f10b12100c33184c109410bf634f82418fd617d452241ab83561c62107c63b0b122d5c6ac824118e906ae1e284730fd61a842fa820f09ce149c2b482fd035613ba2b4c67705fa15a4277d0b511dd0bf64f3813911d9083e1e2813708b6141c3f585f505fa083c7b78a01238e26d217ec47309ce1fac29383a5074e116c28386a10bea1cdc33882fd1402262c521893f11da258c8f0842b1c1218848fe8797199e188c2608d9914750f1623984e70a4e1fac38c85070e361ca41e286a10e6e0e9c1d284ef05fb06ac8b382f10c3a0bf2277c3a5071a1fac2fa84ee878b083c1c685070bea0f141d284ef940213bc37c845b0bea38242f3898b19a623b21e2c4731e8d083e33e856908b611cc28386a109ce1a3c1078e091c49083e29385d90c4618c4317856f143e151412c85b7136e15fc10783c51d251ca634f89eb0fd617d44f386a10e5227a42fa81ab13cd1ca64f486770ad303c41508d5916ae10f47ea856885fb2594178898d128223bc2e680d103b20e6c34985f105f917d62e285f48e3b35644b3471b8a0e116c3f587510e2e0e3438cc47309ce386c293471782820dcc2f88d3a87a71ddc398862101a20f4c802847e8e2b46ac8ca4713846246ca2dbc6770ba216f20d5c6770d12386c0d590228483090411985b68e2310c41f5470f804a009c1f5846501cd1c2e015802f006200b466c8bf708963352384c36b0c4211648d747078c72199a380c58f1e5d1bfe1ad8e4c8dfb08ec1af44bb877e12ea044c0a9043e213404444518c6610242e3842b08ba1dcc22846f782260464654400f801e1eb20eec00f03b91bd6007881a8de7003c8e546f1801e41e2373c00f16211b9600791988dc3003c8c346df801e430a36ac00f1dcd1b4600791e48d9f003c8d446cd801e3832365c00f0e69103e007840e8d8f003c8ad46c1801e451235fc00f22991ad60078eb08b37003c2cd46ad801e40fa355c00f1fc11a9e00790448d17003c6f74659801e3c2230fc00f2031184e0078f688c0b003c71345ed801e39922ebc00f1155165e0078e888b17003c70f4581801e3b522bfc00f1d6d15e60078bb88aef003c6f84575801e3a0a232c00f08c915860078e7e8abf003c7214541801e38c2014c00f005114ee18a84fd8c02199a25dc1ff097513c63048ed90001135e30b8d8e89a719e490144bb9cf21ebc43344b5842e3c7c11b866a80cf003c03341b78cde06da252c6730bd900461688010893303fc4de44818ce63ae2227c61b0ef110b630f859688170e64252436b8a2e0daa179c60505e50f761dc84f087a718841ee438f871e0f4a104c5db0411070622f81c0880b04ac096866a87ef08c487f43f18a223f221eec2d110c50f4e30f9092879b18547ab43c1806243f21c9c00f04823b5219ec27d22750ca619483a1073e) (ReplayFast.packedGroup 6 0x90244cc7dd01622262076c5c301d9016655d8ab1155a2ad402c8ab6938327044c349cf93460de40d449cd8bb2468a153cb1d14710a7614e82a70b79272e33b863d09b6032c019801702a5272631e84db006524c64cf83aa8f8b0ddc49887c49383278c51283d31419022e4fb89db13f627f4503813901151f0e74680f38f8603cc05b8caa937f1da420649bd8a56149a436c0b710d91fb65338a348d9f1b3c19c40c7822a031a045c509011506ce04081b28f4316ac3d04431822a1fb2200c43124190bce11d8400831317fc17940d79f420622016c02d01ad1b4632386d08b3719f42cd49b59aae099c61449a7875245ba4b0c4af0351126651a849912c1221651a8a5f12c107ae1e882db03d622124d1c67d1e75267e33e837f0de6183a4cdcbe702ee3182495c321063e3432489c2911879241664d841f192d20ee473850b11e1089e41d8d55044e359215ec2bd120a244c66581591971244e48981671955241615e892b02d6241215ec2bd198a244c67642bd925635ec0aa8d46800f001c15e4999977a056459e4995817a40a416e815292f744ec44747cd8d5a2d7209dc13b0f9a25ec6088177195525ee0b2816117e925e602481cd0f4525ce0b4816d159125b600f81cb1c55221e4438f9692ab02f40a94951889a16ec0e88574901320246c648dd87620ebc14083168fef1a241d742b98cc20d6c18588dd05710f8e90083e31f7a1992050c7f70141235646a815702aa2ff24a5c3950732250a4a3d0cf118511464d489af08a226d2101c2030cc925061f18470925705e448981611a3d1ef60e5821080c301843de4927946e27f451280ed141906de30c81b6924b182c30485968f9b1f3409d815b02e22fca3fbc0ab0fed2476128828491570eb47fd8284908722b44558d7a8f9f1f3c421491980ba138a483c30d0cc91c0e11587028f13011401942b98c1e19941808c7482771e2409d426d857209b44838dc8922f0e1c1d8491382da05cc0ad8cb292230394761801d1c52242228ac51511c5242e28a8509145923661d8888e9003044440048bb886a020a456c8ad117631540ab8d4682f7059c0bd8c10915b05640b988ac919b388c3a0831690c7218c485817102da2fea43ec8cd10f9231e46389111975018646c806102ae2fea488c1691845243612f809e90cb2194634490b989205a467149098b66113218dc31b06291e8e2ba87a310991ebe817856f0f5d17c612f8028863717c418d47a18b6a1e82483c2951b51158630586090ac124160af8d248c571afc18a42fb81760bea313c6290c56189c4e4490180ba138247ec3150636182c897480186460012031c80100c523ee0968fb08ff300fc3fc48f585be0c5a46ec3e31f651eb609380c28f131f3465c8157180d037e3d680df0f12479c65548d980c232ba46acc1702d232c2466d0e118ae05a467748cb8522259a463c15502ae30222b1c563156641445568155156122ee0b8815b183121ae029830710d522b60b78c20915730c40b18d249147303c0b48ca891432d645a4816716510ae615c826c913f0e441cf89ea90c735ac4318cc091370c4414248978332068c2c542898b6a0a221bec0cb06fa0b62448c5b5050d0c2609680bf0612014a447c897111e22445fa817b1995225e44b816f02d605cc6034897a32205b40b88bfe912305e46ed8c30911f30ac6ed8cc490fb35f46668175186520266a8815519f10436404810c90ef19e406588738a5a0b62437cccd18660574693427584ea16f2435c12d1d8521960b4816d17e1218e0bb8c2690bf25044968f59125d214e6878dd3064a36b2428ca3b143a27fc2288a26909b00a423283ea908f22a4502402b805a00c40158c028ecf446c0e487668ff3010c3fc410d821a328c0888cc2904b2094113822f1b45210e32282f68ac303342b0482b807e20aa418c03f1061202608a8808907708941158d56906720cc6e6841b1b9d20ce211841f1b951d9e2a4860e805f00bc2a684230ecd20c602180411a1520ae020803d18dd20966cd82291bb9203e01f880e904301241198066903b00f4639481b833212fa409c6bf0199203e01e8c6a818f1db4063410d822e04540868d00814f08e411f831a8143029c63f80a1184d16de31f85b69013046c0878ca48feb07c418b4587847208fc18b40a7814e028c5f541eb8676392c2c381ea8233045408c4109824a0422199c0490fe9042619981088fff0d6c1fa47fd884a108c67a47f9807a31c23fbc0a501522f9a1a9c3530abd1fd635f8029038a0c6208cc119021a340a3f6c10f023a329a3f5c5490c16457c18b41fb808607ea061c0c302111f5e03490668f970a3c1498c628f8b0ddc4b447bb985e058c69147b58f6a36fc1128d9a8f6b089c1158d968f671ecc3da822d043e36ca3dac7b31b4a088c6e047b3844208bc1158daa8f5f3c9c014408b88b6022a3d6c0df02de1f123c6c647097d1e260af816317e9037e52d80de800b0a4400243059a3218e47e98666818345a472a878d060a1e2c33a8789059a386c0608e7d071a22bc47388ed11d609242e0836f0e9e474c470478d85b6234c3c588ef1c321e323d5d0b10f4f14bc4724305860a386a3d1c3fb00511e263c4878b85ba236a3c4c2db0c021e2c3c4478d85ae238a3c5c8d30772451c45c47898f120eec479478985b6234a3c2c1532422)) (q (ReplayFast.packedGroup 6 0x14c2145c32911e2250c1cd898e83c3078414587cb0dff1bfc4a5892f074227aa37fc8db115e0e5c47842b986ba0ae236ac59306b619aa0f0c5310dae078228ac6ff1d9d078614585310fba221c28a8461092623e478c8e8501c23bec36a814b0f46078435f87ff06251f4e0e392168f0b0f640d442398472457a145c53105161b5e0a685768517204c3e5853108660a2a27fc2290dad0a2e298867b151a44f442c828b0a0a15e42ff85dd0cc60fd2145c531102606740cf814702960fd427f867b151a1f4c14590270bc609cc335918b111e2622145cb5704da105c25a8f510c7e366472c828b0506111c12887848fa7124c2488efb01e21f4c13685e3080a0e9a3e9c4b50fa6229c7a9485992a6259c1cc88b890af094401448358a6e14cc6bf48138a62204c7428514902714c427f851507ea052c2498f1910261b3471d82510cd617746db45158a2a146428b8a148a2b1454478481381c2038c01483a71e091f7629985371af11f2e6f185391af51ede38a88e88f3f000401783c116d51e264d88f5913c51d4e40987a28e3b228c6824715944a144c51b470192be09b413f885b0d720a542e146c384f23f1a35cc865190917c61b689af189628aa2e1cc4119be05a46b145598ab2170a2efc22d044a087c6ca45c38b860a3c1498be88b87244c5f645598ab205742e1828f052631da2e1cc79052234b22acc7cb19b60a4463244eb8b76097c714844c8947033417485f10715119e48284230836327a214c5d5094617921f7c2ff14dd036e000842308362f6a045c52b09d6022c214846700ae141c68c84d90032136c07380171c52150c02f863d0b5614bc08180db0cc2179416586f503860f4442481530ac60fbc40340db8b5616d42a28e610cca178c6ce882710e2218442c8855107a0efc31680da89d71a242334429811616ac26d842888cf119c434808b09b618f401985ab1fe61792233c08b0b56136c29781030d3e21e421443ef80be46e443083ef10a910a64e489d481db3c341da408b81da21a44e4808a81db022c26d863d0f1203b468c867d094e12bc4e78e4e8407116c27541eb82721c52076c52f0a56136c04581eb074e212407686770d120ea416484671a32141c31e8789139625841db84a70406177c5be8429100620d41b8886083d714ac07684d90c7a19dc8a7808b09b6170c1d581eb0ab20b1c8dc45c388ce022c07686891a32141c26d863d0f12136433b914f0b860eac0f585590baa0b1c8d1806712c20edc72780c10e3221822e1c08b09b618f4424803288cf119c04545598116346426d863d0f1219dc1ec89610bc2468a233c881139103b626d808b01da0ec41d3869f10f10e9e1648066811714bc04541b78f6e0dcc49d8e3712bd03b626c8466811714ac045820d09b6136431e80ed036e15644fb83a5074e19c41c685cb09022d5c4d58a0b10b2260449a8a11141e10ac4ea82cf0a7e170438e86b90baa091c4ac455989b2215a252c61b132506de076808b041a136c31e838d098206dc1d283a709021294338897f135227ec4ff89330c420b3c318845b0a7a1b0c38e44a596ae1a2428384a5136228944c38a330c62385c167853f0bcd12962408b57094a218451489af130a24e451389d5059e1c742ea8df31e722572252c671085647843cb86b703560edc2ac84a5077e24b466789b28ab317546fa809113a9129645c8691129906de07681b713fa114e34f8a04836f03b4045820d09b20e345ab84a507461fbc22989b1146e28944c38631059e06da229c4531105129604580ed09b20e3425289271276170c51b44a596ae08344858883220a114e70b87950d3e26e4522898f0c6214fc16784a481db136450b8a070116130407683a508a628e2076ca390116130407683a308a512062c7855888a723cc5178691132103b61c68a4d145e03b44a243e389ae16fc24087dc85730d6c033408b89b613641c6879f011627742958b57142218b447188591416381c4eb895881171c0426c863d0cee453c3cf808b0a562d5c519862d13c623a434485070c7a0e3451289c108b60ea44fe81eb21a23822045c52b0e021a2428384d90c7a19dc8a7879f071a0ae44fd88e113b6022c1e983bb12fe26a41d481ea85731a2428384d90c7a19dc8a784db071a130415c83a907c6114c43086f10786199422486a688a7172c8f0842b0f2e1adc3ba81ab076e0ef422988b907a625321f1c97d11b61a444f042b98b962d5c26d84d90c7a0e341d581eb13de1d4c1f78e7d0aae0ae41f14753945224e44d7862d22d60eec3a943ef8b96478421586b703560eec49683ef136527be42489e1134a116c3188e0906ee275e2ea89d48e031e7c26c88570a560ebc1d8870109b20e344eb8a37146216fc49349d793ae1e7e26c863d13da119c33b914f0a5628e450b88f30a2e18f41c68a2f07a604e44c88a0707523bbc4a281eb0f3609244dd8eaf0f3d119e51c8a1711e6145c4f688810c7a0e341d783b1149a1c0452084d70faa382c4f7867b08ce47fc2d089bb151a1ea44b449ef8faa3a5c51c88f3145e3bbc50349d78d3e28b44f789f103561adc4eb49f1876e3b940838ff693df27ac4c782d116ae291429f862d094a1e544ebd1e114090ae633082b91c0507ae31e810706aa16dc0f58ff693ab1bc42f249d38a363dd426b893c8e33116c38c49d19bf6) (ReplayFast.packedGroup 6 0x90404e83d5076e13b40e6409d8162007468c809d0762138c093812d138e06a204ec01d04823f5c04e911f03de093c1628eab09c604b475982151c46078c14141ef89da13ba04ec01d09be090405889191a3219140f7841705ee3b0404e82091d56068c23284e3026604b419c804f12f10bde68c801d048202c426f81ef0c8a19e448c8fd705ee128424142f78352437417b44838346049c080858b06ce037c09d83af09064002250d0a7091306a4176c12709c507be32282ed09c6049c099812d0352394c85383af01bd02c6120801d123228d468c84c1026e02c41e7852d0de605140f7819d09123acc3138a1b144a128451b44898ba63f5c48c8f0b1d8239148148eb3042e1de4817843d0e2a1c020f7d1ef048102c60cf824123de090400e8a3509be13b42e982a5206e1d2c33c80ff12323f5c68c84c10f5a447c0ce84110ff213bc76087a122760ec475982151dae0adc03f82d9017a18ac44781ef0a0e12242ad85e310a221f451b89e31276101c058898689df07344f183b992be0ee44d842f785ee084c73482db067d13b6296824089431174308851309da1e5435b87830fbe12848a0871b1291133e12c8c4c88971754853424184821a24120801d0a4a137a120c3f5003b007431c8241228e1c7c70d83b7079e0e34474852d037727f45128a1b13c6257c215845d0375090600e852d0e3e47bc1db83cf039b03b447441c98e3e0f5c8f782a101e210440e480270df243ca0e4c463039903b65128a3713c6270c4d8401d91d228e400e8077a0861a2200ec01d048234640e485f901da01dc3c2813a80ef090400e81c90bf203b437c89011a3238a400f80770f0a0af429885050aca0ed415c831712aa163c0f840ed8df2240468c84c10a0e149c27a86df12d6112c3c280df071a408c16580ed0c5a196c1e18445070e155c1db84ef0d25112e48086df12d6141c260844b1c52155c01089970822133c0788577076e1a4c19484ee8aef3c1c1c34407946e135c51840ed81be158c07641c9803a09042fc853121023dfc37c890104a6461468c84330dbe0cdc10b81c90aee04ec6ff82810aca024c237846d0eb9072668c90811efe10cc22485631c8a17848408f7f1a322404129918509ea11242b186f904c619f414286a7080e163c0e44407866e1be448086df042e105c27081271062042c68c8f7f00c225ac26784c1197e1ecc6b38445076e069c015869301421fa43c18a0d13fa286c6c884071cdd17e64168530803b007429843278dd62d6200ece55105a1be41208d19064e00741d891570579007668c8241105a0c9c4808727003a04ec15e84330bf22742393cf7f075e0af2193c82d0df224041208d190e4e0ec446c82b9064d236639383b1105a090468c8f7f11b116b65308b4889df1fa43f387830d6613bc53f8a53153210242d64727905a13d448082411a32273c00e84490cf6158c71b8726803b42dc09680e70de200740eb85b706e5274615c88dc939f3dfc1d788d98892037a193c8d9064e112c06f48d98aae455c18d462d8c5e18b453e482d84823a120e4c1c91fe11c9e32e83d90e4e1cda3c2c6f922ad1aae1de89d10aa516b653f85ad14d90dce04f8784848323a4298837311f6240409b8d190cf613e40a685010d561a244168241147120b6546882d11b109064f18241073228da120ca1b12be18bc120437394723864298814d06e61d2e51b839913c50dce0a689e3029a13e468c8373076223e4246897a86e705340ce819f026e3b044fe8a1b12be26ac1b9886684830dcc12046d7848237ec36b47378e961cdc61681551801078e1d783b105be078c18b49cb998630a40ae8d1c86e737ec1b949c9943628e451289e3054e3cc2277c9d309ae29a20e6c4dd0a960a8431d8fc3039a13ba4e3d16f01bd24d6306893493870b542f54801814a20024e0c2e3203526ae4f18a39077a257a4c9c6251c0d25be18a89618c0219924aac5ff0cc9254e204877e92971cbc3324943886204646644939a02e0b8c49a434b8c120d2c00049358cb20e2a2cfc60b0c12167a2c8c591240924be0e38e00922727dc26189f8921717fc2f18662920b1a241fa48a384b622ea443cefb07ca113232ec63f200101be32e860e80db01bc0368bee90cb119478c802890b301cc4aa464d817a00a22c2c5850c9920ce1688f2487df03fc1f748139856059468f47dd82261f723ffd12f0f951f7608f8d00815702ac6b48c831ae6340c4008d608f973c1c7e346d7877a341a055c6d70156028c64646d79ad20294641446790660a4423346d39c52111c00f915e8d3b29444b78a63138612ec53a40cf819e14c228ac53917bd033e06786ab1d15133e3178631138d12761cd8a09099e287a067c68d019d0e6e26584c314250e3e0cf8e84865328dc47483a11275033e29886d7019d079651b88e9073e261a0f0c1e51cf9051e12b91a6819f078451b80cf06520fd46f18a3913c6286c4fe8147054e0ef44af8d59146610240dbc4171bc1051e4fe8a1b1bbe219c0d287e71a261acc24e84d71bc228c477d8556819f14c40f081b713c624ec51b8a390d3a28d4474851b141a11847518e85092628c409b8147019e14541c7898701c61b4a0dbc1e10a62278c51c8a37143618bc19488e90a36283471b8e8512be04dc1de82411bf606da194ca372426278a0f0c1e10dae))) (q (q (ReplayFast.packedGroup 6 0x227c0be81d70d3e28145108a87108e172c2888a15036e141c29b84ed08c210cc89b84171aed06de5108241036e28b20ebc89f140e288c52689ed148e0ee428c861b081214440e68a17145e06de28f81b682fb18ec2e8858903ae1a7c51089eb0c5e05f44b382071ab231d20ebc5890ba218ec44f8a07144621fc52689ed05fe146426b87db0faa1dec74b8e0b06d63bbc44c8a2f128a075c282408f810e08d4171869f140a288454388470b96144450a808f145a13b4120c42b0afe42c2047c14d05ee09044b382590796023c1c342e3846a021c50384891446293452383b90a3210242888a171ffa290426b87d51d2e45547fa423581e21624150863b0a9619940cb8411026608d463a83e705c63f0a288c36b1e6a383a282c96913da1414168921a8a0b3a1450b43bf877e2932279c9af134a0e440e644ef859e1c220e6c50d08ba0b4409c81cc88ff287c30a849d08fe2822276c5190a1a28b2175c9e105d62572152c89f12fa0e644c741cd839a41d2080c2a50e62054c08086ce89131224526416598a2056e0b2817102b6305a0b2c1651a39131e672816d1add05960b28c288983346c0ac816f182912966218d3302ae3592250c985135e0d1c5154489873e26421dfc967077e26e214ac4090529025e33985c7012d120e2ec82b288ff03441014459941215ec50f445592b205f44c04407854a40321feca290baa15a21f7c39105a227dc2e58675141617542b48f310eaa28441db859d012d06ee1c881ba83d714440f541bb8c5206ea103c2070b1a40aa1f1c3bb136d0f3615c8666877318bc3198a4683df25744d78a2903fe0fbc3d44097881214fc22e8df708aa0d043cb8097048a3ab40f782b685ff22043708a40841f083c26b42959cf20a5479e42eb82fa381c4c24241937212ec5224147940a051c51641958c3a0652107c7d51d2e1f6c337845d0a2634f20ddc45d027209040a3417d87221aaa058c53d07c5021e474801d803a021c05883cf0a5a1f4438f8eb31eba28d43448507143628cc5128987136206ec29f867308ba05f20dcc3cf0c8a1b2c17189971eb61f24232417d879a1e52058c01d010e47bc29680b1146a03fc71c40b18e3e0f5c50d89e3144a27f44d8895f0272117421584f30f49021e50d801d010e18e451a852d0c4602c43db8a25146627f40dd840902f9021e00e81e10372021c00e40b1803a190405881e1879e19b20ddca1b216227f2058c1b9003a1904043c74b010e451c05889e2837347bc00e417f88ba18a42048df702fb1dfc3cb8ead0ca61fca058c3b90375021e296801d91d228e400e80b105fe07841fe8e1914be28d404386890a0e3d741078671143621a4512893b14661b7c29f85c512be0bac12389fd0c7e0d046cc85c11461021e05882ff03c2386470d8f5d07fa0e3434485070cfe04dc52f8a1b144a24ec4c386a9141a11743e0876101a218843ca879b0e0a1dec37d847f02fe05f4263808703710ff60588f6703c30bfc058801d07ea078420383fd05ba3d440cb918105d50ff61da8e9507f9101e0f082ff07ea04dc51b8329143628943db893b0a1e1f0450686b71ffa1f7c20341e185fe0fd4058825303c245f48c283fd866e28dc3388a1b10d228944c389b114661b7c22e861b059e257c8ce83bf0dcd07861fa90810292051409b81e5143621a451287b70f821adc3ef840703c2155c1fe8028868310ac73b90b085ff02c417f8f5d1cd63d9c52f8a3501321a2410782eb0dea13dc6fa42ff8162053400e8e8505fe28d41a084592046120c1da8f51146e257c49d89b1146628341df85f50e423dd2241c14d1d0a0bfc51a834108b2408c74a82ea88b30d040a68e8505fe28d412991c1066e0baa21cc3bf0d2510b62318f18811f053433e86f5011e0f2c54682e901210abe2ea8d9d055d0d0637a8259234d0cfe736833e85ef0f1c17186cb127218fc3e44091887210dc0484099878e1b2c80b80990d15024604880288163278c51c8341085a11641a0801d0162283450d893b08ae0bdc1ca8f51139102c650d80b108b20d048b482f78c5e2834512898708ae04e41c882d10c420bda22cce55016110b652f8a3487df3b8473c43419c3202c217bc45d039a1f02120c2d10c2a073633a85a4828f04e478040ed8fee1a32058ca3713c61d2c07683ef146a02c451c8a0d143626c428d8ffe816319bc00e874b01da3d4431f80b11b320ebc764853d0b7e051c8ba8d59039a2a04537899d153611644e982d10c663c920e6c0b10cde18b450689871436116441989d2828f26ac506898712be146c00840ed93c60fd451b801d048228e47a882f7054e21a407681471d92163c15c866a828f16fc0cb8a3308c2051c2b881cd0fce17d20a3c46110d236bc0a342f79472065c175ca33143626c44af84bb13f9090600e8197048228e41d7801d130e286c16882eb054e03b44c382f7127617cc4fe42f78baa0b1412781d71e9a0a0c83f8d6c85d7261c31f8d990cc6199c8ba8ec90ae20d04216893a848328e4316895f0d56261a104c5fd0b3d051e28f8e85028e3c6436641ef83f239e20e6c6170f3a1acc2a78f430d0d02c630c84a4803b0074474409d91aa272a00ec01d09be3864120801d1a3202c404e83cf039a0e1c12c825f013e12220e6c241013a0f3c05882e9003a2464129838b0c160bac2e98778813b) (ReplayFast.packedGroup 6 0x176e4de82bc8bb326f409d445787fe12520c0c4570301171e11b88aa8b8b231c43743c59a2a324c6eb8db91002371a0d9c6770c8e17441e281b28b4b18f415a84be831718340c54331808e24ac4148840816f02dc1084229845222ac05bc331043100d66b5880f1a0a36246c38c851a4a02dc01a8421014a3a322d1c15718b9107629c8f6d083a10846c1459b9c32166a18fc85306420c7c684422983964752017c229005d167e3dc8dde8b3b3a04250c4a10a1a073a2cdd03501d516466748d7502d637522c6c17102da2f922c5c5fb03521b7c85344ef89de35022bfc5911ce115ee2a285d10861073e51a81cf130d15de3128631136d15a62bb8569185115de0ac816f182d15a60b18d1c86e30a3c1b843759ba60dd46e145659a6e055c623454f9dee3fec4b6452187fa06b4055451b843e08ac6d845138cfa47b2218c64b041a468a089c431022514461498ebc85cf044417343b98772261a22ac4551849141613c85bc89f7460412c82ad09061d02279cdd519d2057c6a044ef99fe31f469c88011a61045e1278117050912c66e48c951bb2345c4008dba8953025c37b871d0d7200142e142e786420b9a1afc10701fa0d7a0bdc843115a05ec409447f9a420584663415582aa3532234c4b1095111866428d631a0a35d44008d6a823306b4089c1191286044c651445788ae30140ab8cb688af05a40aa8c1e88ab11545fc8157195911560b481551825045e7a58e630559031e063876d022d11066978157187d100e653816918190ff608e87dc870f35e41c38d4487e3276c5018f591351045e08b8d7287df1c941424117822e046c66443e789b6019a1e2c54513990a9e4c382a7147227f4512836b13c50ee61c889e2873f3b8c37e8e2a85ff051417f439ba1822d221c3c15718a50dd66488d11100236d21b8c293190d0dae2158370868f136422f863d10360bfe0a4859a839f0d1c4d841b38a8a454406584fb0da206cc0e742f9a05e40da175c45708d1073616a81cc846b369c64542058926110424a41b9a05e06e2101c13309c1070e2a385491d16070c36641efa32606f20e6c45d0e7d06ee2ea8799011f10f43444011810e023c00881cd130627e40f78a1f0e3e386c1eb83cf0a5a0eac4ad81bb143107be04789f9130600440e6864f0a5a2864286842b1c3211fa0ebceb51ddd073603b80108393175421e879883773d9c70d89df071a05f616881cc82ef14cc29b8c2f02ee3322047c087011e00440e4817d03ae26140db87970f2a1e6c75687831d5e06ec31c9147129a0bf48f7898b040a25da0ddc98d05f2262c320866d079e25f48f78e1b228e25dc1c6901082fb0724043808f0022075c0be8e1b1c320e341258639228e1c7c17e91ef076e06ec0db87950f361dec757836b1e0627720ddc1ef13c105f60eb81c9010e023c008820309be0e6c107862903760f3c75986890a0e05f4348877f081228420beca2902fa282a0ddd1ef0736083c1b081ba841f284c3488a2a837718a430a84f3068e0b3c5d38ba30e12282c0dd89dc83af14b40e4c087011e072410789910b96075c4c2850d0482100c20480f11315072604381c913221a844c641c98022072429885211209083e0e482039c3200420e4c08f010e00440e4820309be1274107851706d61ddc6f982350c5e1a84433851113d20eec1de8403081226dc4b28ded148508d60688677020627b4525836d0cea0b4490e853f1606489c523420f942e1a8450942038392021c04781d70406130c1b586910eee28bc4f087630c5e0e4470782eb08120ff2101ca1714162774317850d07de11520ebce5500210726043808f0022072426581d704061a443508a1684071a8451741d78c9e37e4350836c8393021c04781c90a1a11740db87950ef61e0c1b58a17142618bc2e5824108120f1450841c9811e021c00881c9149621d45098a2b06d605343bb8df310ce0edc34592208393021c04780111caa28bc505862f0a22100c20480f11451025e67b8d8902d23172047c08f12fe021c008852d13f638642868673122627dc310836b01a21ddc1018e970b4641d41f8813713b63d7c4d4863709dd023e2988e2512fe021c008808f1cd6281c317867113ee144438484030a7e03c4500408f859e0b444d4809913b5004600889830022263c04381d70a320044047898b0812171c04b82411309023e0438011011e1a8c4c681c9032d075e008897e839b04e47778eb50ca105062f38e16802300440438a210282051e3518a1e82830044510839f010e146442e808f13f2025c50c871f0dca0f3c1eb8a1d13be02c44ad40978a5a023a008c087041e023c00881cd113e27ac168852d09da28b40a38ea908ba1e6c0a08eaf076e19441ba8eb312ce167452285db012d07361e7852d1d6613b451688a903ae2912008c20f011e021c28c861b073e1a8c11a801113d247bc4db8637039a0b8e2968a2a802314643518235073e18e48a3852d0e3e0edc00891550f2a1e6c35b877b1d5e1f7c1b58f0309ae27747fe89e4802321844ae89e10dca00442df8a26846b0f3c2968eb30e3e28ac1038a42841f28141cf861b010e146404788550d46280c8f7871f0dca26a429683cf13fe18dc16789fb041e276a047c08f131e021c047869f1321081e20481d78b8e09020dbc50d216105f62048510811f0fd4043808f075e)) (q (ReplayFast.packedGroup 6 0x416c095807a81270044012809301db00d48a185f480ab00947e98055002203b4077808b03ad03be82380ee81fb18f43df8f1d0c1d03be0088055006a0ed40e485da81db00440128093006a0eac02a81ba812708341b04055806a009481a8ece806b0044049863d00aa386c04586630bc6004429580551ece024c01a802500ae386c045863d0cc619dc8d185b1206e03f4142858f05a5015607e8011012618f401a819d0332067c0c380251c7614ac0aa838d00aa0ebc045837f041a0524129817d0a4e1fbc42d8ec1090203b413d8ee300ba1bcc0778605032e0fba077c52f030e14ac0be87ef0a4e025c0cf885b041a18f440d806f05fe0efc76480ef0b7e14e449340ed8142218c11480ec82fb05141a390de82ab223c0aa852681fb0044049863d006a14ac07e86771ece015c06591a481fb00d4049819d033e009471d80110a5614bc07e820d02fa022c3ad81c90a4e1fbc5ab8ec11e3e09b40f2c96712d21a7c4af41c988be40720bec20d04a60514039863d033e0404817839f0c16017409986630bba1de207ec093006a06740cc819f030e009471d80110a5614bc8d283af054a03242a581551d82149c3f7859f177a35ec4d58e4f0a72378a076c71d09520c942e14093806a06740cf8025002214ac2978361041a024c1c681c881270044297808f9c360fd201ac0251fa600d4047802506b20d5c3b98011011e00d4083820d012603f470d864b0a5603b42978e190a0e0e34012835906ae06a41db81e502fa019a0f2c067237222044308719109105f6425883911120f4c446408f802200d4083820d012603f402b86770a5614bc0f2838d02fa023c54641e5806a024c0ebc0df0377112415e40fd802214bc1d785db02aa0fd2049c0110c96009409580930cee015c7614093804a04ac82d80110bea01ee2a58732806b00947e98011004a00d41b0863d1c36022c331824306be015c7b386770a5e12040dd83d906e606a400f807b086a024c16985bd0bc20a1201ac011004a00d407e84af097a0d848208662806b0044012836103ae055401a85db0bb2162c1d74035802200940eb8361006a05542ed827f0bb10556135858903c900d601283610022152c0d381d704c614ac24d8b5703ca176c4de85d90fde0ebc045832705020f2c36184b50bba20ac0898c5b1012177c223870b006a423c3fe842502a9079631e845f21be136475d41d786c2416c095904104d505062bb836c81a31e2451a4025804a0044297852b022e03440c881930282083470d838d07560726760817c82830094008852f0a56045c0689133032606440c381c903ca050427d844a839f3894153836c83933d9c0f24141827e44cc36f82ca822f18f4333808b1c35034608b80d100220834012852f0a5605040be82c5228505060a083b882fb05f4712414182821a840e44141931a0e444f440d1839e0044295852f004a38941b6857703ae0abc1758a5f146a263451589b71426083c16780d1028214e457542af9c3200920e7c025002214bc29581e51ece045c712836d055e0dac2fd82e7013a073c36f83e685cf19dc57781a9053e0e2c300860b1c3246c2157ce29002e386436f82a794be0f9c51a41e5891207920ebce192121072620589ec822f004429782a7071a14ac0128e25022e08341d587f7039205f60eb89ab02b628bc4b4899102fa27b20adc6a113d20ef44b24117802214bc712802505ce0a9c295836d02b6067c0ce811708720cc208bc38d0756045c3e281d682b700442978e2506da0094173852b02b607941988259055e46020adc4a102b5122628380ec85cf0044295852f004a0b9c1068f6722de10e4225c36d1c4a0cc61f3833088730f2c1c143e78b9615dc35081b5136e10e44b2438384b23afa1b5c0110a5e3894106836d0b9615dc012852b076e1a4c0da8331946a386452f41b58fce3a1c3508a2b036a386450942e780220a9c1c6852b004a19dc1d5805704f2112c1738107066206a47e087e286630044295852f076e0f440ebce2503ae28d44f1895f1472264c51241d783ae1a844c68a2b13d214341b541d7945e25a44c889ed03ae154a173c025054e0eac13c867700ae0044297844b0a560b9c0cf88591d7e07943e284a1098d0b9e15383ab04f2009402b80110a5614bc33b844b05ce2bbc0d28ebf03ca1f142ce42e7889606a41ec85d51f8d0a9e70d802483cb38942f8836d054e10ac350898d13d21cd44db4025804a004429784af097a199c1fa4101a04a0e0a012c0110bea18f482480110bea00940f28101076a022c16481350a821692080c52b1aa61fbc293863d0a5e16442ed888f12f6067c03982c50592167c080820d205e084419883e70ccd040608087c482c333ac6a181611bbd0a2e15687c483cb00442fa8d530c7a193c29585270fde00940f28187031a064c0758011093613cc2f38dc51a260b9c6ef41e5802217d4012863d0bf206640f2808b0cd60ad440d81350b2615020f2c0110bea354c29587ef0a4e17e40cf819d033214bc012864f0936167c2c88611054a0a2c0f28489041a3b0434f83be8c23371468982e784560b9a2fcc0110bea00946a9852b0a4e18f415e80eb8116199a012cd5315de03ac7bf80250cd616942c484128897112c7e345f5802217ce29783f48bcf0a947be828a83d709340f5431f863e214c68883231b69) (ReplayFast.packedGroup 6 0x3cc37686d921b628fc3628c1c838b393c25584a709ca1c44109400583520c7416d864b07a2393c0e281190302463c19685390142018422a8c0b000a1ec20acc07d012e06a410e8689089201f404b81a9043a386472a8011074a14c41eb86970d3206cc18380bf0c1e11c41f48021004e47ea055c0a10ff2055c0ac80ab0882052428d8323100243a464e841b193108761d883cf07e9084e02e86be8367137c0d987ec838b0b6c18b833b038a392c11884c5042506fe1148736836712740c04169897a12dc78640978022025c1868307017a05a40cf852f0a561f8c0d983a505b2175422541b38be605a604b80bd00220c44183830d036623ec7d890b7033e067400e81690a5a06fc1d28407043906fe75980650f9e01f489d805d00220bbc1d891210fde174c289843b0aea156c4a881bf0b2a085c412828d093a37ac6508da118ba37a42a68eca8367025c05e8011060e05a429681b3074a1a24243821d8c1e1a5416c41b382d2067c0088097060e01f41d881b3018e183c34a81c883670ec40a885d30cda17fc289843b092105a60dd8904812f01f40d9852f227606cc04b84f900fa004410e912109be067c0ce8199003a0e9420390370ba645442e98eb32006111421e85bd04c210a416381770bc6380c8af849d08b221448eb8451135a05a4192840282d330fc0b48cdc843b38640d9809700fa0ec41c0821c84530db452f820f87c627a20d9c09709f200441fa83a50452067c0cc9037041e06cc0ce813700fa08cc21e8445039e175421485bd0bc60914701849910be0fc42f8836d1cea10ac3398a5f05e21e5c52185c12359083e16d84310af6192c2ea820e846738641fa4229812e06ee27c853082ff0e941fa409780fa00440cf8905033a14b4297801d22761a241d8838107620b7475987d10ba619b40bf8587012e447c16588cd056d05fe0dd885b10c63afc14980a312ae25744b2895b02fe258a0abcc0d1a06055c67e421d8cf2174c15540c58c020b6c06241ed853e06a20e5c5b9062e165c0e38585242d02de0e580b682ef16e41198fd50536072c3be821282cb122c8ee410d8916137a07ec4af05d9032e2328492814713b43db407d80fa09e406582f4800f028c1498006819719e4153409f8b5e3f1a03ec09f04e201f417a867905cd027e17a801103da01f417a867900220e8c1d4809f060e0c448db80c72006134c30782fb0d2e19e42e98331151a16f412a91c8818f13d43b5409f80fa0bd433c801107460ea42e985e50a5a14bc00e91ef0a4e10f42228f4904ea171c48e821d0196115404f8061014203f475981a922c60bb406340fda3de174c33c83a904c60bbc0d2869701fa418c180911f22c6183c7c991790d8d03f610f810d013a0b0c39587430e1a0d241a88f8706461a8c4658c6c80fb0bd4008822904f601f40de8fd3032604a418b86010cd901f600883a305ea08a413d827102ee0c1c18686790ba60b141648b7d06620594296852f23de01f417d81a90d2e183c43580bf07d2038c2f180fd10ea019a0bbc0110276174c164887705a603243228643062e007488f809782ee3f4424e809684530bd4008822903db064c85991331d66174c8f7866d0bca3c6c30081ed0b2908a617a867900220e8c1d482ff061a0c448db83390ba62a342de82550a5e47bc296801d02a208a417d84ed013e13bc23085390b450ce600883a907460bd417f8331817a19e42e9887285ff04ec43185d310ee067434b81bb1d82216c149895f12ca1a8c4b342f580220ea41fa40cb802208740a98f9305c2032c25684e302660c5a173c43d204d032630380c905b10b4e33d8e3c81273a2c04942af8ba61f2a153c5d31f8d094e33e913b04a63f1a152cd7f1a92055c62c426d898231120a4c1491a7d08de2b48550846b30ec6af81571a5503f632b80fc82eb42945598b4902ea2bb2107c33f067107de44387a283d700040338cfb021642a40e8c3c10f3e2f6a0d8d0570361072621e851283771ae42c6899a832f0fd4294849d0fd9062e1e08bb6818f02842b18061013a16f411580c70302195c51a853905ea1ec401e818b0522115411b87bc83173af4264897082fb106c2108bd680d701ac60f415d9a9231640ae8cf082df31ec5f7815d18cd05662b280aa82ab0e1c3dd816f02b2307a0a4cd7302ae313a07ec6551a9e317c0ab8d8a81df338469b815d188d03b65aa8b3b02ae2b12049c32700f713c43f740558f5e0524014403586e208d2012ca0712d228bc50b81eb13d90046012801100f608341b080931c36022c008807b041a00941b0863d0cc6178c0088055004a01ec1068361006a024c70d863d0cc6410402e81490de6268c302837f070206740cf8361070606ea049c055006a004403d820d004a44ec1b08199030e38ec29583b502a901ee01a83ab01da01540cc8187004a38ec008852b2276386c0aa40558022009402a809300f619f40be80fd011603ba07ec011004a024c03d820d1fa618f4331824306be410402e80fd035218f417e86df013e008412f841303160e2a07ec05500220094049807b0cfa083401a81970c7a198c121835f208201740d3837907960dec07e88bb0c0a06ee17e8481096a07dc0e8419780220094049807b0cfa05f402a80ee82fb416c095873280f7015401a802500f60eac077cfd301bd01ee0088093004a)))) (q (q (q (ReplayFast.packedGroup 6 0x28d444985731129000e001818d00060014008801521663f4c30585430a920c5c140913303e100560028003030e42cc2fe86090c16180c09f81910b2d000e00180050b5616d43058011002a015c0368e9b00fa269c70c90b70b0e0c5c1658f8907be0ada03ec5b30b6a06642b1807d03b9032e02381b10176225a036c0050006004400a80570b56182c2a185490122179490b8e14802b000c00285b5002a01b413f875b019501b600280151d36000c2d985b5002201b40ee819900f9020e0908047074d01f60d1808280db011c3058587062e049403340158006001403680fd08920052036c003000a16d4008806d00fa032e0d2891680db066400140158c0601b41048201216e024a001c0050bfa004400a8003061a032c06b868881970044001830d002a032c00280d10bfa035e336819f0892158a068c1b10eb6024a065c003000a02462d5909d0bc9023602f922280fb16d414283110ac5000e00880050c1601f474d83170a9217f400a866d0a8a1e1c03b800b0bc6213c04683a50d12112485d8afd210a28d400190890a5a067c06b80ed0546130c3cf408d800a01f42f180110c163a6c18b85490bfa005433685450f0e01dc04690bb15fa42140019089109e002c296819f079e149c06b84730f3e0a8a046c0050bfa0054336806d04fe023203ec0050bfa005433685ab0c1600442f281d32446017c11e84e700fa1a2422490bb210a067c00e80ed1c32127203ec07d089200142da8285011b0f3c1d8407d800a3e8403e903d1d16028c5c28b2517560c8c4dc89b70d4626c203ec00500db00041f68908802b0014008806d002a0c3474d81030a860fd4178868900020fb42f191cd089206bc2a68d92802b001403685fd0a92151430580151342004474d8317020600041f685430bc60fd41d28689089201f485d8afd210a000c84480db011a4734178408d841e2afa03ec5e3020600041f685b30b6a150c2a48547034e067c1ec8083058e034417886a1239a21d429c8029225603b2036c00500da004203bc077168e04445874077821e046c58c406d8b56182c2f281d3213a488c7d0823d09ce0fd402b83a50d12217c22490bb073a0344034c53913ea2db41338ac4809f42a4000803117262b8428d8510800b01f4046801100fa00140c3804f00d244cc03682cb237e0ec4008818722660b2c8df852b0a5e3864079406d800a01a4027852b0a5e064c0c8818d030e01f400890b31a3201b403b817f039e0ec203bc0f7085101b609f8d191c32025c0364069800a013c0c9818d00223f4c809404f80fa0044002818700d244cc16585d5037a04a40278f1b032606440c6813f00ee3acc33688cd082e18042ff82b7062e033412b825b125e1004014407780fa0044002818700d244cc16591bf00ee0ec2034c005216600140278193032206340c3807d002202442e991331e3600747e6813f1d6619b446684170c0217fc3e58317019a17942aa8595092a1c440f3802900d212741e280ef02de146c0ea4091809e00140c9818700fa024478385311caa245a048c00522663c6c0c98191027e01f40088905012217541568ebf0852179421e825b0f02159c72583170c1a1afc22283ea812300440028187031a064c48291331e3600747e68191027e01f4065853109ea03d41d28e6b093a024207ac3b1122e0b740e583c2809f00147e9804e812303bc0ae855902b625a2027c04f21660012027c005032606340088e530c9217fc19a80f505b644cc0c3807d009e0c5c8d98e4b03ce175408381770b7a024429841078022079c0028193032204fc75f825b00523afc2dd85d50bca105c90440f7855a012432384830416096c302878d0c1e0b8420740cb9ff623d410840ab95122a4c4ec8a59154a17344ba40978bfe21147e8400580fa0014046c6771de101b61d8891705ba17b2002c06d0a5600140d3852f012e01f400880ab074a386404680cb061a1f8c079c88506da05041f88229036a2ea2065c52f1c3245bc39b80cb04520d4c74940cb8e6e14bc3f18228811b0b6c183808c80db01b426f801d00fa00148b781a3034e025c00880ab074a032c2968eb303660c3407a916f093a055c1528149064203ca07ac6451ca503ce2288458819701f404b800500ee02ae0d3806b002101b603e8005012e069c0088e1900d70ec448b82dd23022432002c09700fa004400281a500d605a425e84b70a5e041c307830700da02364828449037d01b670c83b080d7001403590b7233e025c0368689089242dc0d9406d803a025c03e83f5093a0abc0c0406b800a0694023809700fa38641d883f5122e3d7c174825f0cb20bec17688450195001604b81a900fa0874344844900fa025c0d4821d1c320564297888500221a241d282ef000a0c34183831102ca12e43fc849b1c3206a4222843d0e5201ac1ec85d5053a16f405082a90a4202ac29c822700da34746ab84a5046a32044da829680db195c20e84cd1cbd01ae39487f9093606a418e864b07a23b6c7db902102160284079808d00da01ac63d40f38a72089c0798d711a3a03d468040f38cae0d3420e8745099a3a82046c157029203dc37786e90e8e3b740798c2f1ab602346b440f39c7e1592002c52f110a126c0d48011088a10f400283d9051a228c14e85d5014201842de82a91056115410f81c50232060429c8c0b0f62) (ReplayFast.packedGroup 6 0x15c22480070bfa152417986630bc627d406c853916da243c56240d98696004c1ce88b0812711242da860b01260e2406286ff02322242062c00116922eec57d8b33157a11e420a40938892047400385fd0b5616d42a285490cc6178c1218093018a40cc15c88df1022367406c87fa823f11d423d8b04823b001c47441198bc636ba086c2091f6104266d7812b0c06112419582090069041e0be800081fb0e2437f40f3969204745dd40d181a21dbc1128b6281af035c26a8b54807b010c01e8ade819717f43018049010a0f7c4924097a18a432a049c35706aa0312009c00107da41da003c0131a32004c0498007012e01f400083ed0b6644242264097800e024c0098449012e40f406581c111f5032e0098093025a138423985450a8e10640038449012e0804005903d009200ec346800101960cf42f181df01e600740d681d081e700041f685430a8a2d645a48903239a1a1455040cb8126001c2248097207a012402f807304021a342d585b50a8a38ac6ce830f154621e441e886910e2209c28c81ff1709025e36d88a0800f004c049812d0116138424580070196024c009800701e60c3403b85450a8e022c20c90890016000409684e1091603f420d831105de193c2fe89070bc6025c11387b50ede05c455d40fd96a22b0c0b88bd8812f000401886bd0e8e0d445c48b611b21001e0098093025a022c27084730a8a151c20c800101fa40a403c903d2276080487c875b1c5e0bbc02482630746002c03b809710b20f041c78b5115be2dac5c88007178903f60498013025a022c270848b1d1611cc2fe860b0d12004418689070622252c2f180971c260bec00580770a8a151c20c80010782028c5ec4093812605d422484f10d1a041c07e87ee820f2ef45ac816b160d03f6295809302ea029c89d844909e2004c2fe89010df2080c85c80f58bc61992049c0f50d12004c04580f509e2080c0d8860b012638bc18b801081ef2d44580816d17b103d62248563033e004c04584f9058103ce81d9052802717f43338fd3002503be5a08b49156609a45ae40138bfa199c00980ef0c0604ac8c58e3b21f208241ad84f90b6a182c080871681df17f40778666812f025c06840ef802603bc03e830d002103be009860301de11241048e8b23a21fbc4cc88a081df015c2cd830d1c35004e2fe86671fa6004c0d880ef040242142fe85ab01e6419429840f38a5a18240818011033e00748f581c31ea20ddc41a8bca81df0d2c74582eb064d004e2fe85ab0892158c0cf84f90cc6199c34d8243002603b6842853081af047c08e8b4681a31dbc5c440c58bae0ed205dc6e316a902ae30585430a92485c55340a78b5a2984594815f15d9025e112821f16bd01f6860839b1566058c59440378022000c03e8e1b0ba619e400a8047033200dc296852f012e048485b80bb05f6031480187cb00ea119478291770212029a04bc047057a149c7f6807505da40743068465038e0c6201bc0df02f6031c297900305f5005600a807d0ba619e403a80371c5209cc7e34037802a01f400880031c3600dc296852f003a19e417780ab0fde149c26f80d1012e429a068c52f0ba619e40d491ef0bca0f5c3e582770a9e12741318da11ba236f465082971a9902ae00a807d0022000c01b867901560114853916f1e0a2a34221857501c20af2055c07d0cf200542e98011000600dc2978075035247bc34b84490f96111c13b900f057a3c140a888650ee2017c7c640378022000c2e982530ba619e42968859234a00dc13b913a814f0c4c18a827d01c638a42bf801f1f09027e51a80ff08ed025e8b78a8d049e027a01ac01900ba039a00ac0030022005406f817b00fa386c06380351e1a0b7434b8384806b00540018035002201f40bd80df1c36031c801852d0a4e038c7b282370a5e04340aa801d0cf2195c2f182e703da05dc1db83d70d2e15b4055860f059a27a42f58a2a806b000c00a817b01be004401a82dd070a01f434b8f0d1eba031a01ac003002a05ec06f8011006a01f42e98e1b0a4e031c0719003012e41341b24097800600540bd80df006a386c293848b02aa0044177826d046e0ff41158657146a28ac4f483510a7204e43a28d1f18221cb41ca80a9058500d6296807c802b000c008819f002a13e417c807d0cf2174c70d9121006a025c05e80c701c6123c16c900301a20b747b283130bc608e204bc2f9014e025c2678e56812f029c33c915102a6468c06490fb006e191418a911f08ae08141378e00806b01f433c85d3002a067c0018e1b22a2448427c82f90022025c05e80c701c6123c0ce82d920063c3421c852f01a20b7472b92190c8216ec20b884d00be0d9401a88790742207a04bc6790ba6000c70d9151224213e417c8011012e3c2c78a8e571c0a16ec297823b03e2459c1ff841703720514426805d06c9025e33c85d322a2448427c80030022054c8d180c9006e191418a823b223e025a047c2c900ce386c0719120806b0dd418f8035129d01f6001808e802b067c0018011111e01f406b852d0a5e034400182f9002201f42e98679111e02f48a880151a6a395c8c984cf1f62017c0fb40d78022000c03e888f033e03448f78011000601f42e9888f017a19b475986010bca005472b84eb0aaa0c4c0958ff881a34204198407d8d1a0fd2036c55d1115005633c8872800b)) (q (ReplayFast.packedGroup 6 0x2cc763800721763c7401e80b30a8615247c280070a8a2bf451a89211e9a020c8bd88bd2012237c0ff88d680f300b400980590c16150c2a4801100e20c4c7c28ec7011e01f2038c01302560164053802c8027016470d802d00b201c4003860b00260c5459890cf009f232446886a3119d004e016805900e2112478e8069000e16d430586b50696025c044912120e20e2406580c511be013c763826300f22d745aa80130ca623fa03cc105044614e45f0404f8a8a0a24077884f0122013c7c540718c16150c2a4801102ea3e1418c4059805a16ac2da805917ba06f40c389a102523d04038827f03dd01660168e9b000e000c034800100620fb42a1805900f242ec78e80d7007a02b2059c0d7000e000401883ed0a8602b657e8a3512364734004853917c213fc5b64059805a0164056819f033a17f42d5869b09f2015c74d86090c1602cc18b8930816700b42d585b5231e0adc1ef86b501d902b602c8057005a112478e8e9b000e000c03485b50c1615142a480ad062e0eac1c587870166149400385fd0c06467c7908f83124902ce00380010a8a0d2c57e800d124223fc83884791f1502b6016844900b2015c78e85fd0b5616d411f80ad0196463c33682b7016604cc3b940b38a46068202cc02d08923a6c03485fd0c12182c02c80d522420d2c35a899f0165035600083ed0b6a182c1da89170b0e02b43f54059805a01a478e8e9b058a0b242598059224206640ce8473001607aa02cc069005a3a6c0038003058a12cc2248fa90592098c78e80db007a000401880d500ce042c09381330016158402c87d70d7503561a580970a4e035400481051046016206ac007032e2d52053ce1b000e3d948f783f48113001c1a59121014e0032034c5e3005b422c01680891c36001c85d84492166001c2a1800300ae152490b88af11d201a41ce409381262dcc1158b74815716d4141800107da150c072409193ce22d41cb8922811302ac2d585e5000e182c0489223047a0c4c00880888157001c0018089800e23c4042c8ef0d4623a2016c085000e00b42d585e5244638647904085a1160214003860b0a861514911909b09ce08f40088946810b422c0039223047a15142a1909b0b6a2cd4055404f800211e421080090a720352016c5ab0bca013c3058e1b0696448400380911e3a112418a801100e200b2027c5ab0bca001c001834b001a1124027818700e1013e0038f1d244608f408381d30122025c0448121005a14e40ce819f009e2f22016c121000e025c911823d0436074c04880010062041c28e86bb005a1b74042907113ea36445b091970a7243ac5b640b3862e0eca056c23f000e17f4304860b0c063e247c18596805b182c18b81fd005902160008031001220fa03dc60b0632001c80490cf1182231445f82d7119d01e611f8f8e800f01e409f800680f3001c68c80070bfa01e433140718bfa180c0384079825e199a038c191031a2492031cb95170a0a44571400f823e0002003c007001e17f407a4007801e01e400385fd026603ca007c00f00f2001c2fe860b010a018c18a8313025a199411e880300cd018e007808500020fb40318079000e17f42da86030cca41fc1418947025a2442031c00f010a16d4224828700f2001c2fe860b0a86152470d8665242e0c4c031812d091603a47f940638c160c4c4a3400f80f200041f685fd0c06018c0078071025a24242f1827f120e2442038c00f00c601e404585fd09e2178c10186648087150c2a4828100e1003e2d585e500f2001c33080431006003a021c07900c61a2402185450a8e022c20c800700020fb4278890109c2042c484807b1d1623a405980ad0a6e2bb48778b508087018c5ca807901162d642d585e5000215142a3841917b2106c0218009000e00c43308bab02361c0a038c31103e9018e03c808b00c601e40968a7880c717f403880f50bfa01c433280790b2616ac031869b0116001c40180fd09ba019a07ec19f0892069c07e4063820617f40388665000e150c2a48063242e23a402b898880c701c403c808b01a2182c18b85450a8e106400380010a8623a447588c303fa1a7c004810911e2015c45781d916d6106c0314109822a046c57c40fd8bfa180c2708901024e2492079c803006501c603c86610a8a151c045841901b6080c239811d0266157c42780070bfa150c0428033008e2044406800b0d5e01c40cd8b0a810b01e4330908a80f301e415f403d807a021428e40938442087c5c4402d86962d545768b29002620dc01640898c160c5c1a5801320b101e6049812b0112180c086809302560224720835500f243e41878007089236bc2a28549206616ac2da85e31c360ac407988df0a8a22e447681ff11a503ce1448329231a22ca072cb41239a099449e4089812604ac2af830f0bfa198c2f18007021203940448e1b051216d430580fc81cb04ac18680e5003217f41958662811300040188bbb166603cc55e8b6517162ddc210826700820222077c2890002150c077411d80020fb42fe86090c06150c11d830b0ecd03665f1853517c1024e04981410239024e00380931c360364474409381260d2c8904093823a024c0a0c14116aa14cc5ac41418a6e1452082c009000200c41f68105020e1aec41186dd138a2ab47ec8ab0824300245a280a9156504661e78530812704740498e1b01b3) (ReplayFast.packedGroup 6 0x19b42ff902f1d663c2c38f82dd23c63d8400a80db23263d9420b83150802193200ac0170cfe052444080191006017402381bd0029006638f83b723de005c40180fd079e14b429785191092217441e88610732073200bc8791caa1a2402e805f029e200c38b80110cee006400d80470a0e04fc00a8e1b0a4a005c480853108e23dac383830100dd005e40180170022011c00a8e1b075238a401a864f0096126c045863d022e12fc08981811b320c2c04d870b1216005c71488691006012422a8061043e0114050804b0076011c20e8539099a1f0c605414f90063d74008414990f21a7c43441418c6a15aa09cc6a3136d048601183f6823f1afc01e411d9fae447a08dc43d00ed045616a86310dad043e474810d91e6042635088ee820f139404584e0820b0bbc0084103845e07ea080c883145d03fe09c850d20e9023622f808c81fb14bc04340f98cea10ba07bc18522f903d616d8f510f261382079c335051503be77a86fe81db095442b40e98876010a072c7130675036e8c98e011eca0c4a06cce010625004e1d780130761035e267806281ab08ac78b834e81a303e4014400180020722065c0011fb9032600080c8818b000415540bf80020a9a00ac001002900de00080368177000428940b7800211a205ac0010a0902ce000836680df000403740af80021972056c0010f9502ae00087fe814f0004435409f80020df204bc00104e9024e00091a281230004184408f800221da046c00109a50226000818880a70004029405b8002016a041c00105c901f6000914e80f700048a84079800236da03bc001151901d6000916480e30004786406d800201d2034c0011f6d018e000902680b3000480b405780023f1a02ac001017d01460008e5c809f0004727404d80023912021c0010b7900f6000860e806318f41e6402d881223b2004c0091171008681780548027093c162889b1e99003e0718134801b00040958ef300dd002e199917680130ef446d400580420012003cfd5016d001600d870e8003000409f80048003001468c860300260824000804d00090006000800522661602000c005001242cc0098bdf00022c1c23c8be307da24243018209000e16ac2a185490bca3e143298bc714e10026002800700790016009800700020fb42a185450a92002402f8049009602340028b5912062d7444a889d1fb607c402b88a50a322042002c009000e150c2a2802d000a203440a8573102100160048049000e023400083ed0026180c00680350412246424d800f005a15142a180051212077c23980470016012c0b981ad0006062a016c009001a00d423980470016001c046804b0092004c00083ed164e2f6c087890903be0f02007c007011a012c06d80470016012401d8013000200c45928b8517b22f8c087822307b615744df86b0801b002402e8013000e13c4272804f00b2003c05d853511110026000800d000e15142a3802d00c62d742118009025a05442728067093611cc021841316a20f6c1f9875f0ed210344818231104202aa021c00d002600041f68909001204b4033821b000e1394239802d02a2018c5ae84230062150c2a2854700863f6c1fc87650eae15f4028880b08262d4448184af07b6157c00580771dd10026000802d00c62d74211800d0026002400385450a8e13c457684e508f6042c0998127168e002c587822f0782104c07b819a80c700b4000800d000e15142a386c900da0cbc11e80d11e423f5c209847316a212bc0058077078101460038002805b004c00083ed00c62424028903d001214dc034802c80a3018c2b8801300020fb4484800d0012001c2fe86090b6a182c301854309e23c842728133024e014434683150fde1d9c745814f2216004403d4051802613c4004806300a2004c00083ed0ae224242d58e8b0eb61792031c0630a6e0022031c00d0012018c009800107da242481e8e8b00121a243db40638026001c00084f11e42139403681270d5a2c2c5938343030500260068013000e000401883ed16b2002403884f1025a018c5f184231212054481e849b00ce2cf410d84af164a00fc0878e8d10d9018e0098b590012001c00080310a861514364806d172a426c397821b047a2eac5c2811b008201e46c88ebd1c5a0a34853806280f3004c000841b20d22f62038c01316b20024006800709be3c8424d80670002004c0368be3084600c42a28549021604b40998127160e2eac59280af045e063c18e8323042a2e12036c007244501a6009800700061b6a006c013000e151430182090a8600340a0809e801b01a430180130412001c3e68b5d01b20032034c6030026082400380010a8a151c2f1909d03a6104c0a080d7012628d407f8a6b149e01a41ed83c1081200242688b5480d32f5c32b8ba0809f02d4003808d0096012402380130a8a2f8c5c28bd909d201b2009c04f027e004a027c01300ba001c02790870026001c0278e1b00060162027c0690892013a034c013000e205c40a86a3100d013e009805d00be001c2da860b000601f4080804e80b302d4003808d0096011c2a18545100a205440688110ae60a8a027c4f90e2d00f68999222805b001c48a401380b2386c016804f1f3e00440098fd300b200f485990ce809f004c7e980590c1642cc18a403d800e013a009c079005a3c7401e8007002642ec02c806900e2))) (q (q (ReplayFast.packedGroup 6 0x6ac4798e1b0ba60e341d2911111b603b4469406b807222bc00488c30492091c46d878b11720e94762404f816e23a4035804f03561adc284907c80d73954473404f9caa239c479800911863d7401c845d11b60f5c1ea88e11172234c34485071bee1e6c75780ef0f5100e6004811322d2230a016c6770c7a00f2014c30109f9009617480290715005e351802d002e00e429780250f521d4435b88ef1406287c0db82e2804b005c01281388073005c3518e72802f00b4012824d0cfe013c38f83b70a5e14b400b806b00720e6434188e111d623942e7814880d726bc51388e705aa1e3a01cc52f00d600e44d481cd11c101ae2f485cf016210ac4d98a1d01f20b5431b845d0d02166201cc52f13f100b634f83690cfe44f41468369004a1f1434f887f10f626ec351824d0cde1ea43a7874d1d5e1c8c75687e100d6291c2e481ff0c6a0f7401c879102820a6439c822b083e029408885830206185c3a2802d06a101ae1b685d1054218ec003806b1482135c2858079145d00b639d82d10b9209340ff863507ba00e4795879102821ce414c8f1104560d1405c80a5093e107c8ec4025a3de00b434f867f07ea28bc2a5850b00e2288c01288f3002203fc05783550b6e3d442b8858f090a3be47644025805a01c434f867f07ea0a341b4867f227a23cc00880f5076e0092038c69f0cfe0fd42a588f3002202bc2538f50805b1a7c146867f23de0fd431f867b11e6004416d83550b6e3d4445385890146006c18b8cd101c9002603882ef01c20bbc0088e5501a6238447380091c2e02da004c0db11e623a43cb86b7105e3ab40d5802d11ca002417e88ec801318f41db80db11e6386c04586631b3215c447587d90b4e07e44578eab1ece0022016c5cb04820bf401640db81b6395408786890a0e041446d88e705a204f447088b9049a3bd408c87970f361dd47568eaf06de0edc759852f11da0a5447241198f562382087c07105de038600888ee81b701c4177801101b30f3c38f88ee80e3036429782ef00222384472864f02b6132c038862905de0364008852d0d12141c4a988e680e30364177801100e20f3c75988ec80e30bbc03882ef01b2036c00880b681b7004416b91ef11a5036617780110c9e043a05bce1911c501c600888da8093012429340059eba000400283f480a742cc2f7402984be00a2002c00506ba3c5416e831321020194202858f03e240bc0cf8fea800b001436a801a808f24a44968945126612ec49f40218a62046438f400585ba19f40388f0b1cae3ca401085bb04be0534023812d00a63ed400280b709c6196c2ab83c30cbe0362023c0711cae16c48178f0b05ba0c5418c813301b608ec0f8910f09c612b40234071833e0f1c16e867d07123fac2dd825f02ca04b40448053025e03842468071016e3f0c20b4165862a0c6411d80a1223d0576096809a810b23cc04288d282b71fb451a815b01fa28e20adce191f55052629e814882b30d443a187f0823f00f4242866881b304b472082f9132a0362042c3bb11b500fe01f881c8093147c4738159009200040424049915e0574474816302ba141c461815900920b3c0ad8639023e140c2274049810a14941da815911a6012402c415d8a4a23c2042c52511e2057404241638d4623ba0aec15d0a5e05660ac88f282bb0564292850711ca057445b88f721621adc3ef8ffd09ae247a0aec8e508ba05743ea8e971bee23820aec6ff09ae056e02788ea82b3149447881578d3e23a20aac63f1ea2028c2fb415180a63d5209ac46d07d502ce1e78134814704b40594035806a028a0a7c25107dd05263398340816b02d447e41458636163c4b7413f89ba006a09ac1871ee5019e27e860100ce1992075c63d01d504be270863d09c901261e48049201504962378028804315bc010402d805a2382066c0cd0051047e90f8f2c80af09e402b411d8e923a9423f4113a2d20042067c0cf0785003631e800d04d503b616a836e801b117c6a9800d06c5005600a811e81d300540764021802a008206dc0150d6900c600a803081a300541e640cf802a04ba05dc0151269028e00a87528143005415c409b802a033a03dc015074d01c600a884c80df00543d1406b802a1b82033c015072500ce00a803280bf0054378405d802a1682027c0150dc9012e00a86be8093005432c4047802a184a022c0150af100ee00a8574806b00542324029802a00a200dc01500cd005e051883a80030f3c00a801b002e0e8c7ae85d31ec20b7433c871f229219b400c85ff006a019c01d84e305f601141c080011f6203a4248403b89ce161c2f2403580ca3acc20b85ff07463d8433c852d008e00d4092811d008a02ec102803a808f0e8c17d80e30076011603581a880770e3409b88e711e222bc28788e2806b17fc16e8317006a0e04000819901d2050c26f8134806b00541d182dd07160ba4035825f03e206a420080d08037005400b83a305ba174c89986c121663f4c29783cf084e0c5c75985ff030e105c25182e9080207c200cc71f0005005e00c852f002d006629780150ba6179400c8679079e19b47598f73205e17fc20b807b033a006c84d8401028a00a200dc01505ba0c54189823d0aaa019c2ca8f0f0e2203740f38029015a01ec12f88ba8033005416e86790c721c7c03883cd009e187c08c4017879e174c3f28f7300fe) (ReplayFast.packedGroup 6 0x1c0008049001a00643278039002202c405c801f0cfa0b741259181007604ec016809f01c201e4219801d0ba20054050844500c6177422a8417005601842e2866b008213840198025034e042c15d81ff08ce013a01dc00d000e064c05c40398032003401c80eb0022028400c4039802200640508011001a02c416e867d00020c5c224801900220004223843f0156177407786d30cd6050c37c401f816246fc0724019801a02c407c8038801b00040eb800d226600440008fd30289003600380110002012401c85ef0cf2174c17082df0076010a003c0010b7216c400c800d000e02b406f4007801a01ac00685b10b7202b400c8049000200342dd85b9016209641bd82dd000e1cdc22a80e5051e01842c380d6801b006400685bb0b6216e4000804d00ee021c00f827904e204ec011852d013e0f0c22280a10e7a164c09f4023800201241ec87c50e6d007e2dd85b1009a021c00c800d0b72000406f80b506ba007a00cc00d000216ec2d88019009a021c011803d1fa6019c18a403d819e346429d40238b7616c402680870b72025c13880cf1a3200a418b40198022006405885b104ba096416e913303de443c06787f480333f4c8998144801b00e407c80b280070004048801900710006859803700220004095835b00350006001852b1d0a1e14001852b000213dc33d90b3006e031c00880230b26163c2c48417088a032c00d84fd0e220374074800d0fa60c4a012c049015e1a7c4dd4023a16619ac01b40158092085c0908218801b03a4058837b0049000e00090b3006e004407680030e0e027c6a985308007000404f8037018e0c0c2a5803d010618e42984001a166000400180370a6219ec6ff8e850bfe022403a4003806e004431e854b000600c403440038a960032000c52f0ba619e40008011006e1c7c1eb806d0c72174c33c8049066e105c07a8055015a03448bb806f00f9000600890b302f60c3400180010046014a001c011216605ec18680150a6237fc07d8002802b03ac00a402380461c1a04cc5890c76047a048c16101e2059c0bc8cb480b310b422380e90509009e0c891388017009c00540519fa60302024c049041a0f1c0088091074619f416d80030c7e0d544e0809900b21e4c02881990176250403485570bed01260488011016202cc31f8048812300440488f63014502460088005012203662a580b2812302cc008863f1e9e02447a840b38072014e0518087006e000c059866d0c02014a051c0390ba602cc88840458866011200bc0a302ae23cc00b88f311d21a8c06c408f8ba618e404740fb81120ad2043c011010d015e15e805702750396023824b01c903e60008010817f19e405f40f7886e04d2079c3b701e50216042849681eb11f478f866481e30584679815f1a9501d603a82b4808f00e402381e081df028433240b38166064c01b40b381de23a2043c01711e6055c0514017802e23bc07e86a3014500c626d8030802f18e446d8087117223a400b80a28093152c0248f5105b60d540758150810f028c474869f228e23ca042c2e105be012c1f0806e808f190c0438697016618e40238641148602142968a2b1406142c10340b38c721a8c07880b3006e028a078c019014503be0b180a2810b190c50d86390c86051c3218084814f03dc78540238cf218e4053401f8b52006a00ac52f0071004e33d81250029002e00f8023001500260048012818f002406340ed8012076a072c00903c9038600489bc81b700240f140d580121a72069c0092241030600488dc8173002448b40b780122062058c009076102be00489b8815300244b340a3801223c204fc0090a4d027600489ea810b0024510407180122932035c0090769013e116906a8093098c02483551eaa013c140827b00d6042c03880850c7e0b6c07d879307a20cec38985d101e20f9404b408580120d54327831d0cf6149c3f78baf172e2b2405480d480e301ac1aa863f1ab901ae7a884e1009e07a409f40498c7e01247a8405b82520572027cf5106aa0b6c18b863f0093152c05140478012292201cc00907e900b6742802c8067011c49b402d801219f416e808322fa141c02491bf010e0bdc016800908a6281a016cffd001200b40808009036e1adc3ef8033149a29044a28617228100ce004869f077e06aa016c00914421a7c51140098012193c03540098012013c01680710c72034402d8033007204f48c9405b8cee00e403885d3015a0c14016863901a2386c3448e550e3e027c17e808505de07cc2c9805f021604f48f7821700b501c672a80710059023631e808b01a1016e004867f0cee016c330809d08aa1a941108158810b01ac016868f1caa01c629880a1022d01ae004804f8006386a016c0110013002401c88ae801300b4035804f0012239447188c311e60304046402d801223a4035804f11ca238c461845f018200b4084406b80d6013c70d838d00122394461808b074a236c124800911863d44469804f11ca18f472a88e708b60bf42978d9911da23cc475853f032901ae474810d0f4e013e72a88e7009e0edc47486890a0e01ac75988ed0c6601c447784cb12a62382038c3b70e3d01ae00488c3009e0edc7ae88e911e602140358108809f395402788e680d700e433b85b70b1e0552027c04f00d61a2428390b111c101ae0358009118623a43cd86b71d5e)) (q (ReplayFast.packedGroup 5 0x216429584f9017a000c07380870cf602cc87c83070132105c3fc80b100be012428080770f8a01cc04a8311003a067c2398fb5001a1464007cd17192a37646cf8dc91bce379408880a5005d00360058001026e01240548071013a045405740098002001c05e800301ce02cc0438049001a19ec0a5852b001e02c40048307062243e404c8417029e01ba007c001001a140427c800b0a56061c003809b1f6a1132006c001000602cc00380bd02a6020403f80d90196039c135800b0a61001e0058007016602840434007800602cc02f80070cd602ca003c001030e02cc003808b0002000c02480c30162021c00680c11f82181c300860d00ba01dc08383d9214e1d642238496801b02cc003808b001a06ec000400d800e02c40008049033e067442d8ec10f89001e0008007001a061c447400d810e0c54170860d0006000403991a50a5602142704007800e02cc26c851f0a61001e0698000800702cc043806506ba000c05881450002021c07180d30166021c1ae8003016204b4383803100b5000e00185e30166021c1ae866b010e000c059835d025a25843e3896e8007002c059808706ba01940008049000e0a842c485d10c760eb43348131025a137403c809f019211ac0018092801702cc0478000800f02cc00384db003a0194043835d009204b4466812709ba00040cf819d01a63b0407984b1001602da003c0070166021c1ae8065000201240cf819d03323b0400787c5042e034c258846b016e14ac00e800b8a32145c06a4007830e0002001c31516b62c2406089728003000400c8003000e027c00583fb08c6346424a400b8006001c04f801f00220054005804b0826407c208400b801a006400880a700020054009800b1fa6036a00ac019004e0032009c003000e027c00c8011226600043608034800f000c003800d0032004489980230002012429580790ba2085c20b9177002a03dc0de8123032213d489c8012802b1114001401380960332001c0190022008c0068003008a37fc74285d1032218342ff846d002a44e48bb801280070094008800d000e00ac0018285061600b2001c02b001a006400880a70046001c0008049017e01441ec87c500063464014402d80560064008800d014e02cc18280eb0a6100ae00680190022029c0008d1901663f4c29d4025801a006400880a700023f4c68c8025062a13f40594025803234647e9800d0022029c000827b062e00a405940238032001c2ea800d058a06440c982b2803f19f406c4019802200dc00c854b001a00042ea811b00ad00662a58019001a45f4000804900461f141ec84490239006600680070002174c0628056801b) (q (ReplayFast.packedGroup 2 0x53401040038002061c00380010012216433d80bd0006039c239800b0166021c024819f033a066429584f90a020074009809b1f6a23e403d8077003602843e2805f03d2003428c803f001d004e00380010012216427c8073017a000c073808701620c4404a801300b23bf2009c00b000206740cc80070012) (ReplayFast.packedGroup 0 0x2e004400180470006001404680030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30313 : (runProg 6 (evenMask 217) (s30313,get4 s30313 0) p30313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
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
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h102 h104 h111 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u102 Z2782 102) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30313 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z938,(R (R (R Z5603 u32 32) u96 96) u103 103),Z938,Z938⟩,⟨(R Z1762 u100 100),Z6739,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z219 65),(R (R Z4468 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,(R Z5801 u112 112),Z1119,Z1119⟩,⟨Z2161,Z6935,Z2161,Z2161⟩,(R u64 Z3169 64)⟩,⟨⟨(R u79 Z531 79),(R Z4866 u78 78),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1315,Z6142,Z1315,Z1315⟩,⟨(R u111 Z2336 111),Z7191,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3471⟩,⟨⟨(R u79 Z732 79),(R (R Z5342 u32 32) u96 96),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1481,Z6422,Z1481,Z1481⟩,⟨(R Z2691 u56 56),Z7457,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4164 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R (R Z5623 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z6775,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z335 4),Z4692,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1160,Z5855,Z1160,Z1160⟩,⟨(R Z2210 u47 47),Z7027,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u68 Z574 68),(R Z4895 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1347,Z6206,Z1347,Z1347⟩,⟨Z2380,Z7298,Z2380,Z2380⟩,Z3538⟩,⟨⟨(R u79 Z748 79),Z5411,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1520,Z6506,Z1520,Z1520⟩,⟨(R u53 Z2729 53),Z7557,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4364,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R (R Z5642 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1955 102),Z6814,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z422 65),(R Z4785 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5998,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2242,Z7070,Z2242,Z2242⟩,Z3355⟩,⟨⟨(R Z622 u15 15),(R (R Z5124 u32 32) u96 96),(R Z622 u15 15),(R Z622 u15 15)⟩,⟨Z1394,Z6294,Z1394,Z1394⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7349,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3581⟩,⟨⟨(R u1 Z814 1),Z5468,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6564,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u53 Z2760 53),Z7641,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4440 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1070,Z5758,Z1070,Z1070⟩,⟨(R u121 Z2115 121),Z6886,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3098⟩,⟨⟨Z476,(R (R (R (R Z4827 u32 32) u78 78) u96 96) u103 103),Z476,Z476⟩,⟨(R u121 Z1271 121),Z6082,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2290 u100 100) u112 112),Z7113,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3417⟩,⟨⟨Z659,(R (R Z5241 u32 32) u96 96),Z659,Z659⟩,⟨(R Z1442 u96 96),Z6354,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2635,Z7418,Z2635,Z2635⟩,Z3633⟩,⟨⟨Z892,(R (R Z5513 u32 32) u96 96),Z892,Z892⟩,⟨(R u65 Z1689 65),Z6682,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7750,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4026 u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z954,(R (R Z5608 u32 32) u96 96),Z954,Z954⟩,⟨Z1782,Z6746,Z1782,Z1782⟩,(R u121 Z2942 121)⟩,⟨⟨Z249,(R Z4564 u112 112),Z249,Z249⟩,⟨(R Z1127 u118 118),Z5814,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2173,Z6967,Z2173,Z2173⟩,(R (R (R Z3205 u118 118) u122 122) u128 128)⟩,⟨⟨Z543,(R Z4873 u78 78),Z543,Z543⟩,⟨Z1322,Z6156,Z1322,Z1322⟩,⟨Z2349,Z7217,Z2349,Z2349⟩,Z3488⟩,⟨⟨(R u79 Z736 79),(R (R Z5346 u32 32) u96 96),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1498,Z6450,Z1498,Z1498⟩,⟨(R u120 Z2697 120),Z7479,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4228 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R (R Z5627 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z6782,Z1871,Z1871⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z346 4),Z4730,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1166,Z5923,Z1166,Z1166⟩,⟨Z2217,Z7049,Z2217,Z2217⟩,(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩,⟨⟨(R u68 Z583 68),(R (R Z5060 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1367,Z6234,Z1367,Z1367⟩,⟨(R u111 Z2439 111),Z7307,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3546⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5432 u32 32) u96 96) u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1544,Z6517,Z1544,Z1544⟩,⟨(R u53 Z2736 53),Z7574,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4372 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5650 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6825,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4792 u78 78) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1221 120),Z6016,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2247,Z7077,Z2247,Z2247⟩,Z3373⟩,⟨⟨(R u79 Z639 79),(R Z5173 u112 112),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1415 u32 32),Z6310,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7365,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3589⟩,⟨⟨(R u65 Z845 65),Z5476,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1592,Z6582,Z1592,Z1592⟩,⟨(R u53 Z2819 53),Z7656,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3837⟩⟩,⟨⟨⟨Z175,(R (R (R Z4444 u32 32) u96 96) u112 112),Z175,Z175⟩,⟨Z1093,(R Z5768 u112 112),Z1093,Z1093⟩,⟨(R u121 Z2123 121),Z6897,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3102 u122 122)⟩,⟨⟨Z490,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z490,Z490⟩,⟨(R u121 Z1279 121),Z6106,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2302,Z7124,Z2302,Z2302⟩,Z3424⟩,⟨⟨Z663,(R (R Z5246 u32 32) u96 96),Z663,Z663⟩,⟨Z1447,Z6370,Z1447,Z1447⟩,⟨Z2658,Z7429,Z2658,Z2658⟩,Z3642⟩,⟨⟨Z901,(R (R Z5518 u32 32) u96 96),Z901,Z901⟩,⟨(R u65 Z1703 65),Z6718,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2916 57),Z7808,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4032 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z964,(R (R Z5612 u32 32) u96 96),Z964,Z964⟩,⟨(R (R Z1813 u100 100) u103 103),Z6764,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z254 u38 38),Z4648,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1135,Z5826,Z1135,Z1135⟩,⟨(R Z2183 u122 122),Z6992,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u64 Z3216 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z4883 u78 78) u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1331,Z6176,Z1331,Z1331⟩,⟨Z2355,Z7248,Z2355,Z2355⟩,Z3495⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z5351 u32 32) u96 96),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1506,Z6466,Z1506,Z1506⟩,⟨(R u120 Z2705 120),Z7491,(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4252,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u102 Z1903 102) 117),Z6789,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u1 Z392 1),(R Z4758 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1178,Z5966,Z1178,Z1178⟩,⟨Z2223,Z7057,Z2223,Z2223⟩,Z3327⟩,⟨⟨(R u68 Z590 68),Z5114,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1374,Z6250,Z1374,Z1374⟩,⟨(R (R u111 (R Z2448 u103 103) 111) u112 112),Z7328,(R (R u111 (R Z2448 u103 103) 111) u112 112),(R (R u111 (R Z2448 u103 103) 111) u112 112)⟩,Z3563⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z5436 u32 32) u96 96) u112 112),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6526,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u117 Z2745 117),Z7583,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4420,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1056 117),(R Z5715 u103 103),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1998 u40 40) u47 47),Z6835,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,Z3062⟩,⟨⟨Z459,(R Z4797 u78 78),Z459,Z459⟩,⟨(R u57 Z1242 57),Z6042,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2264,Z7085,Z2264,Z2264⟩,Z3380⟩,⟨⟨Z645,(R Z5215 u112 112),Z645,Z645⟩,⟨(R Z1420 u32 32),Z6322,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2582,Z7393,Z2582,Z2582⟩,Z3595⟩,⟨⟨Z859,Z5494,Z859,Z859⟩,⟨(R u79 Z1596 79),Z6610,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7678,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4452 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1104,Z5776,Z1104,Z1104⟩,⟨Z2131,Z6910,Z2131,Z2131⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1299,Z6114,Z1299,Z1299⟩,⟨Z2320,Z7140,Z2320,Z2320⟩,Z3430⟩,⟨⟨Z667,Z5282,Z667,Z667⟩,⟨Z1470,Z6394,Z1470,Z1470⟩,⟨Z2666,Z7437,Z2666,Z2666⟩,Z3682⟩,⟨⟨Z913,Z5556,Z913,Z913⟩,⟨Z1726,Z6727,Z1726,Z1726⟩,(R u57 Z2922 57),Z3889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4046 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R Z5617 u32 32) u96 96),Z969,Z969⟩,⟨(R Z1817 u103 103),Z6769,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u57 Z2952 57)⟩,⟨⟨Z291,(R Z4672 u112 112),Z291,Z291⟩,⟨Z1155,(R Z5845 u112 112),Z1155,Z1155⟩,⟨(R Z2188 u122 122),Z7011,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u111 Z3257 111)⟩,⟨⟨(R u4 Z561 4),(R (R Z4888 u78 78) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1339 u122 122),Z6190,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2364,Z7294,Z2364,Z2364⟩,Z3503⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5387,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1510,Z6486,Z1510,Z1510⟩,⟨(R u53 Z2723 53),Z7512,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4288 u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z6798,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,Z5982,Z1182,Z1182⟩,⟨(R u111 Z2232 111),Z7064,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3341⟩,⟨⟨Z609,(R (R Z5119 u32 32) u96 96),Z609,Z609⟩,⟨Z1390,Z6266,Z1390,Z1390⟩,⟨(R u64 Z2473 64),Z7339,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3574⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5441 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1564,Z6544,Z1564,Z1564⟩,⟨(R u117 Z2750 117),Z7600,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4432 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R Z5750 u103 103),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2086 57),Z6851,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3072⟩,⟨⟨Z465,(R Z4811 u78 78),Z465,Z465⟩,⟨(R u57 Z1254 57),Z6058,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2271,Z7091,Z2271,Z2271⟩,Z3386⟩,⟨⟨Z655,(R (R Z5237 u32 32) u96 96),Z655,Z655⟩,⟨Z1430,Z6334,Z1430,Z1430⟩,⟨(R (R Z2608 u118 118) u122 122),Z7401,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3613⟩,⟨⟨Z882,Z5506,Z882,Z882⟩,⟨(R Z1601 u96 96),Z6638,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u117 Z2845 117),Z7701,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4464 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1110,Z5788,Z1110,Z1110⟩,⟨Z2151,Z6923,Z2151,Z2151⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u79 Z520 79),(R Z4860 u78 78),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1310,Z6126,Z1310,Z1310⟩,⟨(R u111 Z2325 111),Z7168,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3451⟩,⟨⟨Z671,Z5317,Z671,Z671⟩,⟨Z1474,Z6412,Z1474,Z1474⟩,⟨Z2675,Z7448,Z2675,Z2675⟩,Z3708⟩,⟨⟨Z917,(R (R (R Z5599 u32 32) u96 96) u103 103),Z917,Z917⟩,⟨(R Z1738 u38 38),Z6735,(R Z1738 u38 38),(R Z1738 u38 38)⟩,(R u57 Z2929 57),(R Z3988 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,(R (R (R Z5605 u32 32) u96 96) u103 103),Z940,Z940⟩,⟨Z1765,Z6740,Z1765,Z1765⟩,(R u121 Z2939 121)⟩,⟨⟨Z225,(R (R Z4528 u103 103) u112 112),Z225,Z225⟩,⟨(R Z1124 u118 118),Z5802,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2163,Z6941,Z2163,Z2163⟩,(R u64 Z3173 64)⟩,⟨⟨(R u79 Z532 79),(R Z4867 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1317,Z6149,Z1317,Z1317⟩,⟨Z2339,Z7197,Z2339,Z2339⟩,Z3472⟩,⟨⟨(R u79 Z733 79),(R (R Z5343 u32 32) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1495,Z6430,Z1495,Z1495⟩,⟨(R Z2692 u56 56),Z7461,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4182,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R (R Z5624 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z6777,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2999⟩,⟨⟨(R u4 Z339 4),Z4702,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1161,Z5861,Z1161,Z1161⟩,⟨(R Z2212 u47 47),Z7038,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u68 Z577 68),(R Z4896 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1349,Z6214,Z1349,Z1349⟩,⟨(R u102 Z2382 102),Z7302,(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3540⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z5416,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1531,Z6513,Z1531,Z1531⟩,⟨(R u53 Z2731 53),Z7562,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4366,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5644 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u102 Z1959 102),Z6818,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1208 u32 32) u56 56),Z6002,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2243,Z7071,Z2243,Z2243⟩,Z3357⟩,⟨⟨(R Z623 u15 15),(R (R Z5125 u32 32) u96 96),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1396,Z6298,Z1396,Z1396⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7353,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3583⟩,⟨⟨Z833,Z5471,Z833,Z833⟩,⟨(R (R Z1576 u15 15) u32 32),Z6570,(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u53 Z2762 53),Z7643,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1076,Z5759,Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6888,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z482,(R (R (R Z4828 u32 32) u78 78) u96 96),Z482,Z482⟩,⟨(R u121 Z1274 121),Z6086,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2293 u100 100) u112 112),Z7114,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3418⟩,⟨⟨Z660,(R (R Z5242 u32 32) u96 96),Z660,Z660⟩,⟨(R Z1443 u96 96),Z6358,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2639,Z7419,Z2639,Z2639⟩,Z3637⟩,⟨⟨Z895,(R (R (R Z5514 u32 32) u96 96) u112 112),Z895,Z895⟩,⟨(R u65 Z1694 65),Z6694,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z7759,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4027 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z956,(R (R Z5609 u32 32) u96 96),Z956,Z956⟩,⟨Z1788,Z6749,Z1788,Z1788⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z250 u38 38),Z4604,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨(R Z1128 u118 118),(R Z5817 u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2175,Z6972,Z2175,Z2175⟩,(R (R (R Z3206 u118 118) u122 122) u128 128)⟩,⟨⟨Z546,(R (R Z4876 u78 78) u112 112),Z546,Z546⟩,⟨Z1325,Z6162,Z1325,Z1325⟩,⟨Z2351,Z7220,Z2351,Z2351⟩,Z3489⟩,⟨⟨(R u79 Z737 79),(R (R Z5347 u32 32) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1499,Z6454,Z1499,Z1499⟩,⟨(R u120 Z2699 120),Z7481,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4236,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z987 4),(R (R Z5629 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),Z6783,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u4 Z351 4),Z4732,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1172,Z5954,Z1172,Z1172⟩,⟨(R u111 Z2220 111),Z7053,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3317⟩,⟨⟨(R u68 Z586 68),(R (R Z5075 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1368,Z6238,Z1368,Z1368⟩,⟨(R u111 (R u79 Z2440 79) 111),Z7321,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3547⟩,⟨⟨Z758,(R (R Z5433 u32 32) u96 96),Z758,Z758⟩,⟨(R (R Z1547 u78 78) u96 96),Z6518,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u117 Z2742 117),Z7576,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4396 u112 112),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1036 53),(R (R Z5651 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u102 Z1968 102),Z6829,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z431 65),(R Z4793 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1229 u72 72) u96 96),Z6022,(R (R Z1229 u72 72) u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨Z2248,Z7078,Z2248,Z2248⟩,Z3375⟩,⟨⟨(R u79 Z640 79),Z5192,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1416 u32 32),Z6314,(R Z1416 u32 32),(R Z1416 u32 32)⟩,⟨Z2560,Z7366,Z2560,Z2560⟩,Z3591⟩,⟨⟨(R u65 Z849 65),Z5478,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u79 Z1593 79),Z6586,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u53 Z2820 53),Z7660,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4446 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1098,(R Z5769 u112 112),Z1098,Z1098⟩,⟨(R u121 Z2125 121),Z6902,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u121 Z1280 121),Z6109,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2316 u47 47),Z7128,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3425⟩,⟨⟨Z664,(R (R Z5261 u103 103) u112 112),Z664,Z664⟩,⟨Z1450,Z6374,Z1450,Z1450⟩,⟨Z2660,Z7430,Z2660,Z2660⟩,Z3649⟩,⟨⟨Z905,(R (R Z5519 u32 32) u96 96),Z905,Z905⟩,⟨Z1706,Z6719,Z1706,Z1706⟩,⟨(R u57 Z2917 57),Z7844,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4039 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z966,(R (R Z5614 u32 32) u96 96),Z966,Z966⟩,⟨(R (R Z1814 u100 100) u103 103),Z6766,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u102 Z264 102),(R Z4652 u112 112),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1137,Z5835,Z1137,Z1137⟩,⟨(R Z2185 u122 122),Z7004,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u4 Z555 4),(R (R Z4884 u78 78) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1336 u122 122),Z6178,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2358,Z7253,Z2358,Z2358⟩,Z3498⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z5375 u112 112),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1507,Z6474,Z1507,Z1507⟩,⟨(R u120 Z2710 120),Z7492,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4262 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 (R u102 Z1905 102) 117),Z6791,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u1 Z395 1),(R (R Z4761 u78 78) u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1179,Z5970,Z1179,Z1179⟩,⟨Z2224,Z7058,Z2224,Z2224⟩,Z3331⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1375,Z6254,Z1375,Z1375⟩,⟨(R u64 Z2466 64),Z7332,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3566⟩,⟨⟨(R Z780 u15 15),(R (R Z5437 u32 32) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1551 u78 78),Z6534,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u117 Z2747 117),Z7586,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4426 u32 32) u96 96) u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1058 117),(R (R Z5736 u103 103) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6843,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u64 Z3069 64)⟩,⟨⟨Z461,(R (R (R Z4800 u32 32) u78 78) u96 96),Z461,Z461⟩,⟨(R u57 Z1244 57),Z6046,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2266,Z7086,Z2266,Z2266⟩,Z3382⟩,⟨⟨(R Z650 u78 78),(R (R Z5222 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1423,Z6324,Z1423,Z1423⟩,⟨Z2585,Z7398,Z2585,Z2585⟩,Z3596⟩,⟨⟨Z864,Z5496,Z864,Z864⟩,⟨Z1597,Z6614,Z1597,Z1597⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7688,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4458 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1105,Z5777,Z1105,Z1105⟩,⟨Z2136,Z6913,Z2136,Z2136⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1300,Z6118,Z1300,Z1300⟩,⟨(R Z2321 u47 47),Z7141,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3441⟩,⟨⟨Z668,(R Z5297 u112 112),Z668,Z668⟩,⟨Z1471,Z6402,Z1471,Z1471⟩,⟨Z2668,Z7439,Z2668,Z2668⟩,Z3683⟩,⟨⟨Z914,(R Z5571 u112 112),Z914,Z914⟩,⟨(R Z1734 u38 38),Z6732,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u57 Z2926 57),Z3892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4048 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R (R (R Z5618 u32 32) u96 96) u112 112),Z970,Z970⟩,⟨(R u4 Z1822 4),Z6770,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z302 u15 15),Z4674,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1156,(R Z5846 u112 112),Z1156,Z1156⟩,⟨Z2189,Z7014,Z2189,Z2189⟩,(R Z3259 u128 128)⟩,⟨⟨(R u4 Z563 4),(R Z4891 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1340 u122 122),Z6194,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2367,Z7295,Z2367,Z2367⟩,Z3505⟩,⟨⟨(R u79 Z745 79),(R Z5398 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1517,Z6494,Z1517,Z1517⟩,⟨(R u53 Z2724 53),Z7518,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3741⟩⟩,⟨⟨⟨Z88,(R (R Z4318 u32 32) u96 96),Z88,Z88⟩,⟨(R u68 Z1010 68),(R (R Z5638 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6807,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4777 u78 78) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1185,Z5986,Z1185,Z1185⟩,⟨(R u111 Z2233 111),Z7066,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3351⟩,⟨⟨Z619,(R (R (R Z5120 u32 32) u96 96) u112 112),Z619,Z619⟩,⟨Z1391,Z6274,Z1391,Z1391⟩,⟨Z2507,Z7343,Z2507,Z2507⟩,Z3575⟩,⟨⟨(R Z784 u32 32),(R (R Z5442 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1566,Z6550,Z1566,Z1566⟩,⟨(R u117 Z2751 117),Z7601,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4434 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1065 117),(R Z5754 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2089 57),Z6852,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3086⟩,⟨⟨Z466,(R (R (R Z4813 u32 32) u78 78) u96 96),Z466,Z466⟩,⟨(R u121 Z1265 121),Z6062,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2278,Z7098,Z2278,Z2278⟩,Z3412⟩,⟨⟨Z656,(R (R Z5238 u32 32) u96 96),Z656,Z656⟩,⟨Z1435,Z6336,Z1435,Z1435⟩,⟨(R (R Z2611 u118 118) u122 122),Z7406,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3620⟩,⟨⟨Z885,(R (R (R Z5510 u32 32) u96 96) u103 103),Z885,Z885⟩,⟨(R u1 Z1663 1),Z6646,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2847 117),Z7723,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4465 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1113,Z5793,Z1113,Z1113⟩,⟨Z2154,Z6927,Z2154,Z2154⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u79 Z525 79),(R (R Z4861 u78 78) u112 112),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1311,Z6130,Z1311,Z1311⟩,⟨Z2328,Z7173,Z2328,Z2328⟩,Z3458⟩,⟨⟨Z672,Z5322,Z672,Z672⟩,⟨Z1475,Z6414,Z1475,Z1475⟩,⟨Z2680,Z7449,Z2680,Z2680⟩,Z3710⟩,⟨⟨Z926,(R (R (R Z5600 u32 32) u96 96) u103 103),Z926,Z926⟩,⟨(R u102 Z1743 102),Z6736,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u121 Z2935 121),(R Z3992 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4016 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z941,(R (R (R Z5606 u32 32) u96 96) u103 103),Z941,Z941⟩,⟨Z1768,Z6743,Z1768,Z1768⟩,(R u121 Z2940 121)⟩,⟨⟨Z228,(R Z4546 u103 103),Z228,Z228⟩,⟨(R Z1125 u118 118),Z5804,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2166,Z6942,Z2166,Z2166⟩,(R u64 Z3174 64)⟩,⟨⟨Z535,(R (R Z4869 u78 78) u112 112),Z535,Z535⟩,⟨Z1319,Z6150,Z1319,Z1319⟩,⟨Z2346,Z7198,Z2346,Z2346⟩,Z3475⟩,⟨⟨(R u79 Z734 79),(R (R Z5344 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1496,Z6434,Z1496,Z1496⟩,⟨(R u120 Z2693 120),Z7463,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4202 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),Z6780,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z340 4),Z4704,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1163,Z5866,Z1163,Z1163⟩,⟨(R Z2215 u47 47),Z7042,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩,⟨⟨(R u68 Z580 68),(R Z4901 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1358,Z6218,Z1358,Z1358⟩,⟨(R u102 Z2391 102),Z7303,(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3542⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R Z5418 u32 32) u96 96),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1533,Z6514,Z1533,Z1533⟩,⟨(R u53 Z2732 53),Z7567,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4368,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R Z5645 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6819,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u65 Z427 65),(R Z4789 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u120 Z1212 120),Z6010,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2245,Z7072,Z2245,Z2245⟩,Z3359⟩,⟨⟨(R u79 Z637 79),(R (R Z5126 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1397,Z6302,Z1397,Z1397⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7357,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3585⟩,⟨⟨(R u65 Z840 65),Z5472,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1590,Z6574,Z1590,Z1590⟩,⟨(R u53 Z2817 53),Z7648,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1087,(R Z5761 u112 112),Z1087,Z1087⟩,⟨(R u121 Z2119 121),Z6892,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4829 u32 32) u78 78) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1276 121),Z6094,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2294 u100 100) u112 112),Z7119,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3420⟩,⟨⟨Z661,(R (R Z5244 u32 32) u96 96),Z661,Z661⟩,⟨(R Z1445 u96 96),Z6362,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2646,Z7423,Z2646,Z2646⟩,Z3639⟩,⟨⟨Z897,(R (R Z5515 u32 32) u96 96),Z897,Z897⟩,⟨(R u65 Z1698 65),Z6713,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z7772,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4028 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R (R (R Z5610 u32 32) u96 96) u112 112),Z958,Z958⟩,⟨Z1789,Z6759,Z1789,Z1789⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z251 u38 38),(R Z4624 u112 112),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1129,(R Z5821 u112 112),Z1129,Z1129⟩,⟨Z2177,Z6977,Z2177,Z2177⟩,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨(R u4 Z548 4),(R Z4877 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1326,Z6170,Z1326,Z1326⟩,⟨Z2352,Z7223,Z2352,Z2352⟩,Z3491⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z5349 u32 32) u96 96),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1500,Z6458,Z1500,Z1500⟩,⟨Z2701,Z7484,Z2701,Z2701⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4246,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5630 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1888 53),Z6784,(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z3010 57)⟩,⟨⟨Z387,(R Z4752 u78 78),Z387,Z387⟩,⟨Z1176,Z5958,Z1176,Z1176⟩,⟨(R u111 Z2221 111),Z7055,(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3319⟩,⟨⟨(R u68 Z587 68),(R (R Z5089 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1372,Z6242,Z1372,Z1372⟩,⟨(R u111 (R u79 Z2443 79) 111),Z7323,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3548⟩,⟨⟨Z771,(R (R Z5434 u32 32) u96 96),Z771,Z771⟩,⟨(R Z1548 u96 96),Z6519,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u117 Z2743 117),Z7578,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4414,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u53 Z1038 53),(R (R Z5652 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6830,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3050⟩,⟨⟨Z436,(R Z4794 u78 78),Z436,Z436⟩,⟨Z1235,Z6030,Z1235,Z1235⟩,⟨Z2253,Z7080,Z2253,Z2253⟩,Z3376⟩,⟨⟨(R u79 Z641 79),(R (R Z5195 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1418,Z6318,Z1418,Z1418⟩,⟨Z2576,Z7388,Z2576,Z2576⟩,Z3593⟩,⟨⟨(R u65 Z851 65),(R Z5492 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1594,Z6594,Z1594,Z1594⟩,⟨(R u53 Z2821 53),Z7665,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4448 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1101,(R Z5772 u112 112),Z1101,Z1101⟩,⟨(R u121 Z2126 121),Z6903,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3105⟩,⟨⟨(R Z492 u78 78),(R (R (R Z4833 u32 32) u78 78) u96 96),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1282,Z6110,Z1282,Z1282⟩,⟨(R Z2318 u47 47),Z7133,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3427⟩,⟨⟨Z665,(R Z5266 u103 103),Z665,Z665⟩,⟨Z1458,Z6382,Z1458,Z1458⟩,⟨Z2661,Z7434,Z2661,Z2661⟩,Z3651⟩,⟨⟨Z908,(R (R Z5520 u32 32) u96 96),Z908,Z908⟩,⟨Z1712,Z6722,Z1712,Z1712⟩,(R u57 Z2920 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4040 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z967,(R (R Z5615 u32 32) u96 96),Z967,Z967⟩,⟨(R Z1815 u100 100),Z6767,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z2950 57)⟩,⟨⟨(R (R Z275 u72 72) u78 78),(R Z4656 u112 112),(R (R Z275 u72 72) u78 78),(R (R Z275 u72 72) u78 78)⟩,⟨Z1146,Z5837,Z1146,Z1146⟩,⟨(R Z2186 u122 122),Z7005,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u111 Z3254 111)⟩,⟨⟨(R u4 Z557 4),(R (R Z4886 u78 78) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1337 u122 122),Z6182,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2360,Z7260,Z2360,Z2360⟩,Z3500⟩,⟨⟨(R u79 Z742 79),Z5380,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1508,Z6478,Z1508,Z1508⟩,⟨(R Z2716 u100 100),Z7499,(R Z2716 u100 100),(R Z2716 u100 100)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4264 u32 32) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 (R u102 Z1907 102) 117),Z6793,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z396 1),(R Z4763 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1180,Z5974,Z1180,Z1180⟩,⟨(R u111 Z2226 111),Z7059,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3335⟩,⟨⟨Z595,(R (R Z5117 u32 32) u96 96),Z595,Z595⟩,⟨Z1388,Z6258,Z1388,Z1388⟩,⟨Z2467,Z7333,Z2467,Z2467⟩,Z3568⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z5438 u32 32) u96 96),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6538,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u117 Z2748 117),Z7588,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1059 117),(R Z5740 u103 103),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2003 u47 47),Z6844,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u64 Z3070 64)⟩,⟨⟨Z462,(R (R Z4806 u78 78) u112 112),Z462,Z462⟩,⟨(R u57 Z1248 57),Z6050,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2267,Z7087,Z2267,Z2267⟩,Z3384⟩,⟨⟨Z653,(R Z5228 u112 112),Z653,Z653⟩,⟨Z1424,Z6330,Z1424,Z1424⟩,⟨Z2602,Z7399,Z2602,Z2602⟩,Z3606⟩,⟨⟨Z871,Z5500,Z871,Z871⟩,⟨(R u79 Z1598 79),Z6622,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7693,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4460 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1107,Z5781,Z1107,Z1107⟩,⟨Z2147,Z6917,Z2147,Z2147⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z517,(R (R (R Z4852 u78 78) u103 103) u112 112),Z517,Z517⟩,⟨Z1302,Z6122,Z1302,Z1302⟩,⟨(R u111 Z2322 111),Z7147,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3443⟩,⟨⟨Z669,Z5310,Z669,Z669⟩,⟨Z1472,Z6406,Z1472,Z1472⟩,⟨Z2669,Z7440,Z2669,Z2669⟩,Z3684⟩,⟨⟨Z915,Z5586,Z915,Z915⟩,⟨(R Z1735 u38 38),Z6733,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u57 Z2927 57),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4138 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R Z5619 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z6771,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u79 Z321 79),Z4676,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1157,(R Z5852 u112 112),Z1157,Z1157⟩,⟨Z2198,Z7017,Z2198,Z2198⟩,(R u64 Z3265 64)⟩,⟨⟨(R u4 Z564 4),(R Z4892 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1341,Z6198,Z1341,Z1341⟩,⟨(R Z2374 u38 38),Z7296,(R Z2374 u38 38),(R Z2374 u38 38)⟩,Z3527⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z5402 u112 112),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1518,Z6498,Z1518,Z1518⟩,⟨(R u53 Z2725 53),Z7522,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3749⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4320 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5640 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6809,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z418 65),(R Z4781 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1203 u32 32),Z5990,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2234 111),Z7068,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3352⟩,⟨⟨(R Z620 u15 15),(R (R Z5121 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1392,Z6278,Z1392,Z1392⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7344,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3577⟩,⟨⟨(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R Z5466 u112 112),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112)⟩,⟨Z1568,Z6554,Z1568,Z1568⟩,⟨(R (R u117 Z2752 117) u118 118),Z7623,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4436 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),Z5755,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2095 57),Z6874,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3087⟩,⟨⟨Z469,(R Z4820 u78 78),Z469,Z469⟩,⟨(R u121 Z1268 121),Z6070,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2284,Z7102,Z2284,Z2284⟩,Z3413⟩,⟨⟨Z657,(R (R Z5239 u32 32) u96 96),Z657,Z657⟩,⟨Z1436,Z6342,Z1436,Z1436⟩,⟨Z2623,Z7407,Z2623,Z2623⟩,Z3621⟩,⟨⟨Z888,(R (R Z5511 u32 32) u96 96),Z888,Z888⟩,⟨(R u1 Z1674 1),Z6673,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7728,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z4466 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1114,(R Z5797 u112 112),Z1114,Z1114⟩,⟨Z2157,Z6928,Z2157,Z2157⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u79 Z526 79),(R Z4862 u78 78),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1313,Z6134,Z1313,Z1313⟩,⟨Z2330,Z7183,Z2330,Z2330⟩,Z3469⟩,⟨⟨Z675,(R (R Z5327 u32 32) u96 96),Z675,Z675⟩,⟨Z1476,Z6416,Z1476,Z1476⟩,⟨(R Z2689 u56 56),Z7451,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3713⟩,⟨⟨Z930,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z930,Z930⟩,⟨(R u102 Z1744 102),Z6737,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u121 Z2936 121),(R (R (R Z3997 u32 32) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4024 u78 78) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z950,(R (R (R Z5607 u32 32) u96 96) u103 103),Z950,Z950⟩,⟨Z1770,Z6744,Z1770,Z1770⟩,(R u121 Z2941 121)⟩,⟨⟨Z242,(R Z4552 u103 103),Z242,Z242⟩,⟨(R Z1126 u118 118),Z5809,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2169,Z6961,Z2169,Z2169⟩,Z3183⟩,⟨⟨(R u79 Z538 79),(R Z4871 u78 78),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1320,Z6154,Z1320,Z1320⟩,⟨Z2348,Z7205,Z2348,Z2348⟩,Z3486⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1497,Z6442,Z1497,Z1497⟩,⟨Z2694,Z7464,Z2694,Z2694⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4204 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R (R Z5626 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1839 u40 40),Z6781,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z345 4),Z4708,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1164,Z5903,Z1164,Z1164⟩,⟨(R u111 Z2216 111),Z7048,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u64 (R Z3287 u32 32) 64)⟩,⟨⟨(R u68 Z581 68),(R Z4903 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1363,Z6226,Z1363,Z1363⟩,⟨(R (R Z2397 u78 78) u112 112),Z7305,(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,Z3545⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z5424 u112 112),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1535,Z6515,Z1535,Z1535⟩,⟨(R u53 Z2735 53),Z7568,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4370 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R Z5646 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6824,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u65 Z428 65),(R Z4791 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u120 Z1215 120),Z6014,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2246,Z7073,Z2246,Z2246⟩,Z3372⟩,⟨⟨(R u79 Z638 79),(R (R Z5141 u103 103) u112 112),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1398,Z6306,Z1398,Z1398⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7358,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3586⟩,⟨⟨(R u65 Z843 65),(R Z5474 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u79 Z1591 79),Z6581,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u53 Z2818 53),Z7655,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3835⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),(R (R (R Z4443 u32 32) u96 96) u112 112),(R (R (R u68 Z174 68) u72 72) u100 100),(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨Z1088,Z5766,Z1088,Z1088⟩,⟨(R u121 Z2121 121),Z6896,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R Z488 u78 78),(R (R (R Z4830 u32 32) u78 78) u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u121 Z1277 121),Z6102,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,Z7123,Z2295,Z2295⟩,Z3422⟩,⟨⟨Z662,(R (R Z5245 u32 32) u96 96),Z662,Z662⟩,⟨(R Z1446 u96 96),Z6366,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2649,Z7424,Z2649,Z2649⟩,Z3641⟩,⟨⟨Z899,(R (R Z5516 u32 32) u96 96),Z899,Z899⟩,⟨(R u65 Z1700 65),Z6716,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2914 57),Z7792,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4031 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R (R Z5611 u32 32) u96 96),Z961,Z961⟩,⟨Z1805,Z6760,Z1805,Z1805⟩,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z253 u38 38),Z4642,(R Z253 u38 38),(R Z253 u38 38)⟩,⟨Z1134,Z5823,Z1134,Z1134⟩,⟨Z2180,Z6978,Z2180,Z2180⟩,Z3211⟩,⟨⟨(R u4 Z551 4),(R Z4881 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1328,Z6174,Z1328,Z1328⟩,⟨Z2354,Z7238,Z2354,Z2354⟩,Z3493⟩,⟨⟨(R u79 Z739 79),(R (R Z5350 u32 32) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1505,Z6462,Z1505,Z1505⟩,⟨(R u120 Z2703 120),Z7489,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4248,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z5631 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1891 53),Z6788,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1177,Z5962,Z1177,Z1177⟩,⟨(R u111 Z2222 111),Z7056,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3323⟩,⟨⟨(R u68 Z589 68),(R (R Z5102 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1373,Z6246,Z1373,Z1373⟩,⟨(R u111 (R u79 Z2446 79) 111),Z7327,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3550⟩,⟨⟨Z773,(R (R Z5435 u32 32) u96 96),Z773,Z773⟩,⟨(R (R Z1549 u78 78) u96 96),Z6520,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u117 Z2744 117),Z7579,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4416,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1053 117),(R (R Z5710 u103 103) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1990,Z6834,Z1990,Z1990⟩,Z3052⟩,⟨⟨Z440,(R Z4796 u78 78),Z440,Z440⟩,⟨(R u57 Z1239 57),Z6034,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z7082,Z2254,Z2254⟩,Z3378⟩,⟨⟨Z644,(R (R Z5209 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1419 u32 32),Z6320,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2581,Z7390,Z2581,Z2581⟩,Z3594⟩,⟨⟨(R u65 Z854 65),(R Z5493 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u79 Z1595 79),Z6602,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u53 Z2822 53),Z7671,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4450 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1103,(R Z5773 u112 112),Z1103,Z1103⟩,⟨(R u121 Z2128 121),Z6904,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z493,(R (R (R Z4835 u32 32) u78 78) u96 96),Z493,Z493⟩,⟨Z1288,Z6112,Z1288,Z1288⟩,⟨(R Z2319 u47 47),Z7135,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3428⟩,⟨⟨Z666,Z5275,Z666,Z666⟩,⟨Z1469,Z6386,Z1469,Z1469⟩,⟨Z2665,Z7435,Z2665,Z2665⟩,Z3652⟩,⟨⟨Z911,Z5550,Z911,Z911⟩,⟨Z1720,Z6726,Z1720,Z1720⟩,(R u57 Z2921 57),Z3887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4044 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z968,(R (R Z5616 u32 32) u96 96),Z968,Z968⟩,⟨(R (R Z1816 u100 100) u103 103),Z6768,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,(R u57 Z2951 57)⟩,⟨⟨Z281,(R Z4668 u112 112),Z281,Z281⟩,⟨Z1151,(R Z5841 u112 112),Z1151,Z1151⟩,⟨(R Z2187 u122 122),Z7009,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u111 Z3256 111)⟩,⟨⟨(R u4 Z560 4),(R (R Z4887 u78 78) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1338 u122 122),Z6186,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2361,Z7261,Z2361,Z2361⟩,Z3501⟩,⟨⟨(R u79 Z743 79),Z5381,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1509,Z6480,Z1509,Z1509⟩,⟨(R u53 Z2722 53),Z7508,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4275,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),Z6796,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u1 Z398 1),(R Z4767 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1181,Z5978,Z1181,Z1181⟩,⟨(R u111 Z2228 111),Z7063,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3337⟩,⟨⟨Z599,(R (R Z5118 u32 32) u96 96),Z599,Z599⟩,⟨Z1389,Z6262,Z1389,Z1389⟩,⟨(R u64 Z2470 64),Z7338,(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3569⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z5440 u32 32) u96 96),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1553,Z6542,Z1553,Z1553⟩,⟨(R u117 Z2749 117),Z7597,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4430 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R Z5745 u103 103),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2083,Z6846,Z2083,Z2083⟩,(R u64 Z3071 64)⟩,⟨⟨Z464,(R Z4810 u78 78),Z464,Z464⟩,⟨(R u57 Z1253 57),Z6054,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2268,Z7090,Z2268,Z2268⟩,Z3385⟩,⟨⟨Z654,(R (R (R Z5236 u32 32) u96 96) u103 103),Z654,Z654⟩,⟨Z1429,Z6332,Z1429,Z1429⟩,⟨(R (R Z2607 u118 118) u122 122),Z7400,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3611⟩,⟨⟨Z873,Z5501,Z873,Z873⟩,⟨(R u79 Z1599 79),Z6634,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u117 Z2843 117),Z7700,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4462 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1108,Z5787,Z1108,Z1108⟩,⟨Z2149,Z6919,Z2149,Z2149⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z518 u15 15),(R (R Z4858 u78 78) u103 103),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1305,Z6125,Z1305,Z1305⟩,⟨(R u111 Z2323 111),Z7163,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3445⟩,⟨⟨Z670,(R (R Z5314 u32 32) u96 96),Z670,Z670⟩,⟨Z1473,Z6410,Z1473,Z1473⟩,⟨Z2670,Z7446,Z2670,Z2670⟩,Z3707⟩,⟨⟨Z916,(R (R (R Z5598 u32 32) u96 96) u103 103),Z916,Z916⟩,⟨Z1736,Z6734,Z1736,Z1736⟩,(R u57 Z2928 57),(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4140 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R (R Z5622 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z6774,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z330 u72 72) u103 103),Z4690,(R (R Z330 u72 72) u103 103),(R (R Z330 u72 72) u103 103)⟩,⟨Z1158,Z5854,Z1158,Z1158⟩,⟨Z2204,Z7020,Z2204,Z2204⟩,(R u64 Z3267 64)⟩,⟨⟨(R u4 Z566 4),(R Z4893 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1346,Z6202,Z1346,Z1346⟩,⟨(R u102 Z2379 102),Z7297,(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3531⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z5407,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1519,Z6502,Z1519,Z1519⟩,⟨(R u53 Z2728 53),Z7535,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4344 u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5641 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6813,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u121 Z3029 121)⟩,⟨⟨(R u65 Z421 65),(R Z4784 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1204 u32 32) u56 56),Z5994,(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2239,Z7069,Z2239,Z2239⟩,Z3353⟩,⟨⟨(R Z621 u15 15),(R (R Z5122 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1393,Z6286,Z1393,Z1393⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7348,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3578⟩,⟨⟨Z811,Z5467,Z811,Z811⟩,⟨Z1571,Z6562,Z1571,Z1571⟩,⟨(R u53 Z2758 53),Z7639,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4438 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z5756,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2112 121),Z6876,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3088⟩,⟨⟨Z470,(R Z4825 u78 78),Z470,Z470⟩,⟨(R u121 Z1270 121),Z6074,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2289 u100 100) u112 112),Z7103,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3415⟩,⟨⟨Z658,(R (R (R Z5240 u32 32) u96 96) u112 112),Z658,Z658⟩,⟨(R Z1441 u96 96),Z6350,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2634,Z7412,Z2634,Z2634⟩,Z3632⟩,⟨⟨Z890,(R (R Z5512 u32 32) u96 96),Z890,Z890⟩,⟨Z1680,Z6674,Z1680,Z1680⟩,⟨(R u120 Z2892 120),Z7737,(R u120 Z2892 120),(R u120 Z2892 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z4467 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1116,(R Z5800 u112 112),Z1116,Z1116⟩,⟨Z2159,Z6934,Z2159,Z2159⟩,Z3158⟩,⟨⟨Z529,(R Z4865 u78 78),Z529,Z529⟩,⟨Z1314,Z6138,Z1314,Z1314⟩,⟨(R u111 Z2334 111),Z7184,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3470⟩,⟨⟨Z677,(R (R (R Z5341 u32 32) u96 96) u103 103),Z677,Z677⟩,⟨Z1479,Z6418,Z1479,Z1479⟩,⟨Z2690,Z7456,Z2690,Z2690⟩,Z3716⟩,⟨⟨Z935,(R (R (R Z5602 u32 32) u96 96) u103 103),Z935,Z935⟩,⟨(R u102 Z1755 102),Z6738,(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u121 Z2937 121),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30313 ok30313)
