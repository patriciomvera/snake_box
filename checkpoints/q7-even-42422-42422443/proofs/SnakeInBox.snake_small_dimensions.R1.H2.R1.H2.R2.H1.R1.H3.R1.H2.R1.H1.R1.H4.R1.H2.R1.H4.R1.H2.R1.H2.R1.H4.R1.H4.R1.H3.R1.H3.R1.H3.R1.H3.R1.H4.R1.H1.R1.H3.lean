import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s33607 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457327) (lf 5903633720499123699724) (lf 90117)) (node (lf 30239724216359) (lf 1117004866700378188) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758980235) (lf 6715425586424339398702) (lf 13758980235) (lf 13758980235)) (node (lf 131407277777095) (lf 1008926169741606996) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812045835) (lf 3440987) (lf 8191327224318187470862) (lf 1812045835)) (node (lf 97318524477583) (lf 1035951066443415557) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206733) (lf 9150503893848021368884) (lf 15101206733) (lf 15101206733)) (node (lf 8523735087) (lf 9298276032309361573990) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403111059) (lf 102263641554972) (lf 84666556547098) (lf 10403111059)) (node (lf 100617260679318) (lf 1116991671687872540) (lf 100617260679318) (lf 100617260679318)) (node (lf 123709622509721) (lf 9371927874227233570870) (lf 123709622509721) (lf 123709622509721)) (node (lf 8121147479) (lf 1022408384944848918) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378261) (lf 918833288956182580) (lf 1044957166320730168) (lf 1946378261)) (node (lf 1613893) (lf 1117015860944044060) (lf 1613893) (lf 1613893)) (node (lf 122610245099727) (lf 9298086866831360507980) (lf 122610245099727) (lf 122610245099727)) (node (lf 8523849825) (lf 103360737280056) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1335435) (lf 3211577) (lf 8560009903114404757516) (lf 1335435)) (node (lf 8486322021408760414342) (lf 1135020364721520718) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724082885) (lf 9298077843139431333934) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016103) (lf 1135043453861691476) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000833945388945089052676) (lf 3506535) (lf 8560009907512451268628) (lf 81000833945388945089052676)) (node (lf 1450129) (lf 1117019160351539302) (lf 1450129) (lf 1450129)) (node (lf 5704933445) (lf 8265105214304626065460) (lf 5704933445) (lf 5704933445)) (node (lf 15638077617) (lf 846753702403866636) (lf 15638077617) (lf 15638077617))) (node (node (lf 98966248267908) (lf 125353386082332) (lf 7969930276531855818784) (lf 98966248267908)) (node (lf 94905178124558541550665770) (lf 102260219002908) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066907) (lf 7600977394952135344186) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577781943) (lf 1022420479841370138) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966595735) (lf 100064484294710) (lf 8191327254005001420868) (lf 14966595735)) (node (lf 98530627489893313900199942) (lf 837768490630152236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690018337) (lf 9298140910026889052236) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260681) (lf 1022424880169648188) (lf 3260681) (lf 3260681)))) (node (node (node (lf 319495) (lf 3195205) (lf 882782497342472204) (lf 319495)) (node (lf 15637749927) (lf 139646903238740) (lf 15637749927) (lf 15637749927)) (node (lf 44535523106831) (lf 9298122879135705120814) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 9298276023513268551766) (lf 1958125) (lf 1958125))) (node (node (lf 1187857) (lf 3391859) (lf 81368021663764) (lf 1187857)) (node (lf 12550824083) (lf 113254932512796) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 9298194940028278063156) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007219) (lf 1022413881966198798) (lf 2007219) (lf 2007219))) (node (node (lf 3825410071) (lf 112159112134700) (lf 8191201135623248773156) (lf 3825410071)) (node (lf 33539064438813) (lf 1135019264605519900) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389353501) (lf 981886979388637242) (lf 8389353501) (lf 8389353501)) (node (lf 1121531563521933528) (lf 1130517866417356832) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1297089471455658000) (lf 1144014369970962486) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1646665) (lf 1008918473160097836) (lf 1646665) (lf 1646665)) (node (lf 123710025113761) (lf 1035941170838667342) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277077) (lf 1022425980218163268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253511) (lf 3178833) (lf 6125012664882062114830) (lf 1253511)) (node (lf 26941055082509) (lf 1144031962022789206) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609439662223) (lf 9372062977818008420398) (lf 122609439662223) (lf 122609439662223)) (node (lf 8389501029) (lf 9372063002007264231514) (lf 8389501029) (lf 8389501029))) (node (node (lf 11879456909) (lf 3383707) (lf 846759197478977558) (lf 11879456909)) (node (lf 1098977826827436180) (lf 1008901980485435420) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061571222) (lf 927841584434233398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389566565) (lf 1022408384810631188) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437539397651) (lf 819750798753185838) (lf 999890383050096678) (lf 32437539397651)) (node (lf 1432213954964668462) (lf 138546787287068) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 69825498701911) (lf 9371927876426256826426) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105000128748) (lf 1022413883576811558) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12013887651) (lf 1135009369605242938) (lf 12013887651) (lf 12013887651)) (node (lf 14027399365) (lf 1135024762163740716) (lf 14027399365) (lf 14027399365)) (node (lf 1876069) (lf 9298167932724164952142) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 639588117061419020) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286731) (lf 3309875) (lf 693631312187310092) (lf 286731)) (node (lf 88859811120682653817520134) (lf 113258623828046) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698504387) (lf 9371756733043346669614) (lf 14698504387) (lf 14698504387)) (node (lf 9076870068535266394278) (lf 1144034160575987796) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10403029131) (lf 3318163) (lf 693635710233821204) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 1117015861950873696) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8265082710607389065360) (lf 8043708256622689763380) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1958095) (lf 138001326563388) (lf 1958095) (lf 1958095))) (node (node (lf 14161240211) (lf 113258757996572) (lf 738678303980027936) (lf 14161240211)) (node (lf 135252212498582) (lf 927841584031383580) (lf 135252212498582) (lf 135252212498582)) (node (lf 136904298930329) (lf 9298167919530025418806) (lf 136904298930329) (lf 136904298930329)) (node (lf 8523800631) (lf 137998776074262) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214830101) (lf 981883683739484212) (lf 7969930291925018607676) (lf 2214830101)) (node (lf 97926681079912863791333380) (lf 1135032458745249820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699579599) (lf 1008918473160163404) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195139) (lf 15234220088) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3326265) (lf 7231862344203410636812) (lf 1597603)) (node (lf 2751782949) (lf 117656670355540) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 8043708253324154880046) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 8412697199984778100822) (lf 15638241481) (lf 15638241481))) (node (node (lf 112159649513604) (lf 3260777) (lf 738671706910261268) (lf 112159649513604)) (node (lf 3959873587) (lf 1144040758115811430) (lf 3959873587) (lf 3959873587)) (node (lf 5973385237) (lf 8265123228703135580212) (lf 5973385237) (lf 5973385237)) (node (lf 130857723101360) (lf 1022424876948422668) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 84023517546404981246148614) (lf 136347495137285) (lf 747687701855387684) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 1026922976333217820) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1126021967331803290) (lf 8265060181606887161914) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 8121131113) (lf 1022407286104293408) (lf 8121131113) (lf 8121131113))) (node (node (lf 14966546575) (lf 981884783385329718) (lf 8560289168072744091736) (lf 14966546575)) (node (lf 118211393167559) (lf 1116991671687872556) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510288977) (lf 9298167931624653324364) (lf 6510288977) (lf 6510288977)) (node (lf 3195149) (lf 1022435875286089788) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3342661) (lf 7305793435686459179020) (lf 1368199)) (node (lf 1400875) (lf 981902375571374166) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 9298140893534214635566) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941675) (lf 8486511200076538052698) (lf 1941675) (lf 1941675))) (node (node (lf 5435957263) (lf 3539315) (lf 7969840197942238478356) (lf 5435957263)) (node (lf 33538930286613) (lf 123151745122332) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 9372080995515052818484) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023603) (lf 137998239252494) (lf 2023603) (lf 2023603))) (node (node (lf 5972893717) (lf 5637505031) (lf 7674728330355460833316) (lf 5972893717)) (node (lf 68723570810925) (lf 981897974504865820) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389402701) (lf 1116994970223018042) (lf 8389402701) (lf 8389402701)) (node (lf 1024123) (lf 1022408385884373028) (lf 1024123) (lf 1024123))) (node (node (lf 15100813465) (lf 927843786880041018) (lf 15100813465) (lf 15100813465)) (node (lf 7047028807) (lf 981897974504865836) (lf 7047028807) (lf 7047028807)) (node (lf 123709957996704) (lf 8043744299713359953998) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211543) (lf 1044959921273897028) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1253509) (lf 3490133) (lf 6493974567954688507918) (lf 1253509)) (node (lf 90673421238057828838834188) (lf 1026940570734198874) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8781650092566125297806) (lf 8486322028001467220020) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8389500973) (lf 9298185957018279116896) (lf 8389500973) (lf 8389500973))) (node (node (lf 14027202705) (lf 3506559) (lf 6125039693076896153626) (lf 14027202705)) (node (lf 31339772796951) (lf 1135002771930857500) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 963870381587464246) (lf 1777753) (lf 1777753)) (node (lf 7852564533) (lf 1022420479438716948) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111123) (lf 95666437783598) (lf 999895880608186416) (lf 14698111123)) (node (lf 1540256) (lf 1026938369496236060) (lf 1540256) (lf 1540256)) (node (lf 69825364451407) (lf 9298167921729048674362) (lf 69825364451407) (lf 69825364451407)) (node (lf 2089087) (lf 137999849865254) (lf 2089087) (lf 2089087))) (node (node (lf 55528894341157) (lf 927853682350473292) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 1117012562409111596) (lf 15638077641) (lf 15638077641)) (node (lf 107598678076771388835266596) (lf 9298185947122674466894) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 5903624713299868942348) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 6125039685380314759180) (lf 1138821)) (node (lf 127005338443943) (lf 981897977524863054) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388921925) (lf 9297978763947629002798) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500755045) (lf 1135030259721961556) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476787339) (lf 3424613) (lf 6125039689778361270292) (lf 11476787339)) (node (lf 1450033) (lf 1144037459715145824) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 963869282075836468) (lf 6107619411) (lf 6107619411)) (node (lf 16040911023) (lf 1022398488668962828) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 117656804573212) (lf 7674692299359418548256) (lf 46732801187861)) (node (lf 11511025036863824265240) (lf 1008906378532012060) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1117012018962432152) (lf 9298185933928534933558) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114800375) (lf 137998776123414) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537050976269) (lf 1116991672560844852) (lf 972885277557686334) (lf 33537050976269)) (node (lf 918844288368394372) (lf 1144040757645852700) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9371954918371161194702) (lf 1135019264605585484) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326211) (lf 138001997414456) (lf 3326211) (lf 3326211)))) (node (node (node (lf 303109) (lf 3473723) (lf 792710504392294412) (lf 303109)) (node (lf 3288670245) (lf 125353251864660) (lf 3288670245) (lf 3288670245)) (node (lf 936861435992506508) (lf 963865983540953134) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9150634525732254580904) (lf 9371927891819419615318) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961593089371192508422) (lf 3391851) (lf 7969732111551181389844) (lf 9961593089371192508422)) (node (lf 12282405043) (lf 1144050653720461432) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 9298140896832749518900) (lf 1761367) (lf 1761367)) (node (lf 811091) (lf 1022439170599796748) (lf 811091) (lf 811091))) (node (node (lf 118209782161559) (lf 138547391594524) (lf 8191102056431446442020) (lf 118209782161559)) (node (lf 1126003273486450842) (lf 1144016568389681180) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510305357) (lf 9298077849736501100602) (lf 6510305357) (lf 6510305357)) (node (lf 8120901689) (lf 137999447162912) (lf 8120901689) (lf 8120901689))) (node (node (lf 122056529363094) (lf 1008906381149601846) (lf 122056529363094) (lf 122056529363094)) (node (lf 127007486173379) (lf 1008906378532012076) (lf 127007486173379) (lf 127007486173379)) (node (lf 6510223393) (lf 9298194953222417596492) (lf 6510223393) (lf 6510223393)) (node (lf 3162383) (lf 107758783856702) (lf 3162383) (lf 3162383)))) (node (node (node (lf 335889) (lf 3260743) (lf 8191327223218675843084) (lf 335889)) (node (lf 11745452195) (lf 1035945570965700694) (lf 11745452195) (lf 11745452195)) (node (lf 100949364644899552838074382) (lf 9150593962542034059310) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958059) (lf 8486529214475047567450) (lf 1958059) (lf 1958059))) (node (node (lf 3288604689) (lf 3424633) (lf 7969876226739257507860) (lf 3288604689)) (node (lf 93091568025198314593337364) (lf 810743593928343580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 9371783759039157452854) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 1022431474152505358) (lf 1859795) (lf 1859795))) (node (node (lf 10268893333) (lf 123151745122311) (lf 91263626313766) (lf 10268893333)) (node (lf 16980091067) (lf 1135020364117164060) (lf 16980091067) (lf 16980091067)) (node (lf 5704884253) (lf 8265105217603160948794) (lf 5704884253) (lf 5704884253)) (node (lf 2072827) (lf 1022420480512458788) (lf 2072827) (lf 2072827))) (node (node (lf 15100813465) (lf 981886982274367546) (lf 15100813465) (lf 15100813465)) (node (lf 5973352521) (lf 119852807913516) (lf 5973352521) (lf 5973352521)) (node (lf 827491) (lf 9371909873022863589454) (lf 827491) (lf 827491)) (node (lf 3326231) (lf 1022435876628267088) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384593) (lf 3473751) (lf 6936723447322287325198) (lf 1384593)) (node (lf 34637904994319) (lf 1117012563281772634) (lf 34637904994319) (lf 34637904994319)) (node (lf 101553310987325458780586000) (lf 8264979113515059462196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941709) (lf 9371981940512506298464) (lf 1941709) (lf 1941709))) (node (node (lf 3422724115) (lf 95666437472284) (lf 7969714100451206758426) (lf 3422724115)) (node (lf 34638307680279) (lf 918833285130780700) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769429) (lf 1144014369366638646) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114357) (lf 1130511268542185492) (lf 16712114357) (lf 16712114357))) (node (node (lf 120409073868947) (lf 1026916381478387758) (lf 103358254252088) (lf 120409073868947)) (node (lf 4765294659) (lf 1008926169741606940) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 9150620990736868098106) (lf 123710025195727) (lf 123710025195727)) (node (lf 8523604031) (lf 1130525563401519142) (lf 8523604031) (lf 8523604031))) (node (node (lf 125906229436579) (lf 981896877879017548) (lf 125906229436579) (lf 125906229436579)) (node (lf 6107537483) (lf 1035951066443415596) (lf 6107537483) (lf 6107537483)) (node (lf 9003074085041039229124) (lf 9372062995410194464846) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309863) (lf 666609714423037964) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 720652910354235404) (lf 1138823)) (node (lf 127005875298467) (lf 1008919575289135182) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448837) (lf 9297996778346138517550) (lf 5436448837) (lf 5436448837)) (node (lf 108807751456828358694338600) (lf 1144039658134208596) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7453250302387237781643) (lf 3359079) (lf 720657308400746516) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 1135032459349426276) (lf 11879702697) (lf 11879702697)) (node (lf 14698569923) (lf 1116991671688134708) (lf 14698569923) (lf 14698569923)) (node (lf 16040927409) (lf 1022407284762116108) (lf 16040927409) (lf 16040927409))) (node (node (lf 83418980840616371656237060) (lf 123154228576284) (lf 972865486348337184) (lf 83418980840616371656237060)) (node (lf 11511308765289616048152) (lf 1135007169977434140) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6376087579) (lf 9371981917422762115126) (lf 6376087579) (lf 6376087579)) (node (lf 17114783975) (lf 1130525562327777302) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805797015) (lf 837769595174993974) (lf 972891874627551294) (lf 10805797015)) (node (lf 1630279) (lf 981880382318559276) (lf 1630279) (lf 1630279)) (node (lf 794719) (lf 9150548943038434689100) (lf 794719) (lf 794719)) (node (lf 3383707) (lf 127558583386168) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1351813) (lf 3350935) (lf 7231970430594467725324) (lf 1351813)) (node (lf 7046832169) (lf 136348368306260) (lf 7046832169) (lf 7046832169)) (node (lf 1062963875027648652) (lf 1135002771931168814) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 909411) (lf 9371954913417183887446) (lf 909411) (lf 909411))) (node (node (lf 11745222795) (lf 3539307) (lf 8560036929110215540756) (lf 11745222795)) (node (lf 12550856883) (lf 95660598984732) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 9150593965840568942644) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023669) (lf 1130485979371716622) (lf 2023669) (lf 2023669))) (node (node (lf 7896026202252887867526) (lf 95666437472300) (lf 90164114685988) (lf 7896026202252887867526)) (node (lf 1548349) (lf 1008918473160097820) (lf 1548349) (lf 1548349)) (node (lf 8389353557) (lf 8265069188806141919290) (lf 8389353557) (lf 8389353557)) (node (lf 136905641238745) (lf 137999447212064) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1318945) (lf 1116992772072472630) (lf 1318945) (lf 1318945)) (node (lf 8486430125394151096454) (lf 1008908577555300396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6510288929) (lf 963883575726997582) (lf 6510288929) (lf 6510288929)) (node (lf 3326223) (lf 118753900298302) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598057) (lf 3408207) (lf 666610814337318926) (lf 598057)) (node (lf 12550758539) (lf 1135024762163740677) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 9298185929530488422446) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056363) (lf 9150621008329054142554) (lf 2056363) (lf 2056363))) (node (node (lf 10805715087) (lf 3187075) (lf 6125057705276382412822) (lf 10805715087)) (node (lf 103915996881045) (lf 927837185984806940) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 8412634131997808754742) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007157) (lf 1044959917650018318) (lf 2007157) (lf 2007157))) (node (node (lf 14563877013) (lf 138547525812268) (lf 8191201136722760400934) (lf 14563877013)) (node (lf 34638576148527) (lf 123151745450012) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 8412697184591615311930) (lf 53332690034775) (lf 53332690034775)) (node (lf 2072701) (lf 1130512369127571492) (lf 2072701) (lf 2072701))) (node (node (lf 11208532131) (lf 1026922978548154426) (lf 11208532131) (lf 11208532131)) (node (lf 13490512069) (lf 139646433132588) (lf 13490512069) (lf 13490512069)) (node (lf 1876195) (lf 9150566958536455831630) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 5460875833932270125068) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646761) (lf 3277145) (lf 78069486780430) (lf 1646761)) (node (lf 91277957943850287122137102) (lf 1144034161046044762) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448521) (lf 7896125296833490157620) (lf 14027448521) (lf 14027448521)) (node (lf 8523735143) (lf 9150621013826612281444) (lf 8523735143) (lf 8523735143))) (node (node (lf 10134659219) (lf 98965106622492) (lf 747682204699901978) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 981883680853491740) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297584074776) (lf 9298122883533751631926) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1135043461982748852) (lf 1022435872601735188) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 18143888236557) (lf 1144009971790233646) (lf 118753161887800) (lf 18143888236557)) (node (lf 14161584323) (lf 1135026961187029020) (lf 14161584323) (lf 14161584323)) (node (lf 140202833862871) (lf 9372062984415078187066) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204511772894) (lf 138000520953904) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 8412526037914533249156) (lf 1008918475777507404) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107521091) (lf 1144040757645852716) (lf 6107521091) (lf 6107521091)) (node (lf 57731273252903) (lf 1026938369496236116) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 7674512144379207122956) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90119) (lf 3178801) (lf 5903651734897633214476) (lf 90119)) (node (lf 56628540203047) (lf 1135019265209892940) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198019) (lf 810743596075876398) (lf 13893198019) (lf 13893198019)) (node (lf 135805324288167) (lf 1026940568519524436) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812062219) (lf 3473755) (lf 6051207677487115059220) (lf 1812062219)) (node (lf 131403384938639) (lf 1035951068523839584) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027432081) (lf 9298077846437966217268) (lf 14027432081) (lf 14027432081)) (node (lf 7449731119) (lf 9372063008604333998182) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013723795) (lf 112159112134684) (lf 972862187813453850) (lf 12013723795)) (node (lf 135252212596902) (lf 1135006070465789980) (lf 135252212596902) (lf 135252212596902)) (node (lf 136903762043081) (lf 8412724203990356328502) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147447) (lf 1130494776001740822) (lf 8121147447) (lf 8121147447))) (node (node (lf 1946378253) (lf 927840488210939956) (lf 972880879511126076) (lf 1946378253)) (node (lf 55531042054213) (lf 1135030259721961500) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070935) (lf 9371873843126332932172) (lf 14967070935) (lf 14967070935)) (node (lf 8523817057) (lf 124807186710584) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1597579) (lf 3227961) (lf 6125057699778824273932) (lf 1597579)) (node (lf 8486322024707362447494) (lf 1135020364855738446) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 114912724082829) (lf 9371864819434403758126) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257865) (lf 1144050653250650196) (lf 15638257865) (lf 15638257865))) (node (node (lf 81000834017446539126980612) (lf 3178857) (lf 6125057704176870785044) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1135033558256893957) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 9150548929844295155764) (lf 46734814781461) (lf 46734814781461)) (node (lf 130857723298000) (lf 1022420478901846028) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1237015) (lf 126450682527749) (lf 8191291205416773091360) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 963872580610506780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 918836584202731578) (lf 122610245001371) (lf 122610245001371)) (node (lf 16577650871) (lf 1022424877887946778) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966595727) (lf 963870384741597238) (lf 8560262135479863541828) (lf 14966595727)) (node (lf 98531217785703672605851654) (lf 98961684070444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338129) (lf 9371927886321861476428) (lf 6510338129) (lf 6510338129)) (node (lf 3293449) (lf 891816086956720188) (lf 3293449) (lf 3293449)))) (node (node (node (lf 581639) (lf 3227973) (lf 936825693676224524) (lf 581639)) (node (lf 11879653541) (lf 139646433132551) (lf 11879653541) (lf 11879653541)) (node (lf 52232238784527) (lf 9371909855430677545006) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941731) (lf 9372062999808240975958) (lf 1941731) (lf 1941731))) (node (node (lf 1140973581) (lf 3424627) (lf 882786895388934164) (lf 1140973581)) (node (lf 6863008549520194945170) (lf 5637505052) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151126) (lf 9371981916323250487348) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056439) (lf 124804099670030) (lf 2056439) (lf 2056439))) (node (node (lf 5972893719) (lf 113258623778860) (lf 882795691482005540) (lf 5972893719)) (node (lf 68723570860077) (lf 1144026463994478620) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510256205) (lf 1008908577555513402) (lf 6510256205) (lf 6510256205)) (node (lf 136905708339416) (lf 1022435873407041568) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1297089471455625232) (lf 918836587491065914) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4899528773) (lf 1135019264605519916) (lf 4899528773) (lf 4899528773)) (node (lf 123709622460577) (lf 1117005965339295822) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293461) (lf 1022431477776384068) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384583) (lf 3244369) (lf 6493947546356924235790) (lf 1384583)) (node (lf 33538124849165) (lf 1144031962157006934) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 9372080992216517935150) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693645) (lf 9372081016405773746266) (lf 7315693645) (lf 7315693645))) (node (node (lf 14026940557) (lf 3408255) (lf 972859988790198294) (lf 14026940557)) (node (lf 9002857884217955877012) (lf 1026916379263352860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 8043708257722201391158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566549) (lf 81370504691732) (lf 8389566549) (lf 8389566549))) (node (node (lf 50031738724379) (lf 837765197128482862) (lf 1044926379994890278) (lf 50031738724379)) (node (lf 12685025441) (lf 139646433132572) (lf 12685025441) (lf 12685025441)) (node (lf 69825498701903) (lf 8412724206189379584058) (lf 69825498701903) (lf 69825498701903)) (node (lf 1139548161054703804) (lf 124805710282790) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8338730055520019054755) (lf 1135009369739460666) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 1144031961552699436) (lf 14564270277) (lf 14564270277)) (node (lf 57731139018789) (lf 9371954909019137376334) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195173) (lf 8190993956846249820172) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 693631312589963276) (lf 286739)) (node (lf 96218610196643) (lf 963883578881130574) (lf 96218610196643) (lf 96218610196643)) (node (lf 14698504331) (lf 8043600166933097791534) (lf 14698504331) (lf 14698504331)) (node (lf 8781695141208057757862) (lf 1026943867054456916) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476770955) (lf 3342687) (lf 6936669407425293664276) (lf 11476770955)) (node (lf 1071953480082866318) (lf 1135030260326170720) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1728595) (lf 8265069185507607035956) (lf 1728595) (lf 1728595)) (node (lf 1958063) (lf 124807724097604) (lf 1958063) (lf 1958063))) (node (node (lf 7748434236364146507923) (lf 8926167068) (lf 7674584212968361459744) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 100061195714588) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1117015867454570696) (lf 9371954895824997842998) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7986798679) (lf 846759199962005526) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477261) (lf 1008905281503756340) (lf 8191291220809935880252) (lf 33537319477261)) (node (lf 97926681115941660810297348) (lf 1144039658134208540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038159) (lf 1026932871938080844) (lf 14967038159) (lf 14967038159)) (node (lf 3227907) (lf 16844832824) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 8191093036038052151308) (lf 7158066364012550996100)) (node (lf 3288670247) (lf 119855693643860) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323533) (lf 8265069182209072152622) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899561) (lf 8486484176279750525014) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112159850864772) (lf 3309929) (lf 7231862348601457147924) (lf 112159850864772)) (node (lf 3959840803) (lf 1144040758250029158) (lf 3959840803) (lf 3959840803)) (node (lf 48933972254741) (lf 8412697181293080428596) (lf 48933972254741) (lf 48933972254741)) (node (lf 130857454665904) (lf 1022425976460066828) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10256777044238889312262) (lf 136348368306204) (lf 747687702258040868) (lf 10256777044238889312262)) (node (lf 103916399648923) (lf 1035930175722176540) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126020317460381850) (lf 8412634134196832010298) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8121131097) (lf 1130493677161185312) (lf 8121131097) (lf 8121131097))) (node (node (lf 14966513807) (lf 1008906378532012037) (lf 14966513807) (lf 14966513807)) (node (lf 127007486189767) (lf 1135006070465789996) (lf 127007486189767) (lf 127007486189767)) (node (lf 794713) (lf 9371954907919625748556) (lf 794713) (lf 794713)) (node (lf 3244301) (lf 999902478013808700) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1630343) (lf 3162439) (lf 7969876222341210996748) (lf 1630343)) (node (lf 3154485291) (lf 1008923973201428566) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 9371927869829187059758) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958115) (lf 9150593986731289870426) (lf 1958115) (lf 1958115))) (node (node (lf 2214731789) (lf 3252619) (lf 936830091722735636) (lf 2214731789)) (node (lf 31339638464533) (lf 136347495268380) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610110881991) (lf 8264979114614571089974) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 1022424877082640398) (lf 2056419) (lf 2056419))) (node (node (lf 3825475609) (lf 117656670355500) (lf 6936768496512700645414) (lf 3825475609)) (node (lf 68723570810909) (lf 1008919572671741980) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510190621) (lf 1135009369000935482) (lf 6510190621) (lf 6510190621)) (node (lf 1040507) (lf 747687706351681572) (lf 1040507) (lf 1040507))) (node (node (lf 1319057) (lf 102263507550266) (lf 1319057) (lf 1319057)) (node (lf 5436416069) (lf 1008919572671741996) (lf 5436416069) (lf 5436416069)) (node (lf 1013431976446263456) (lf 8265105228598277226574) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227927) (lf 1022435875957178438) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1384581) (lf 3359063) (lf 6125057700878335901710) (lf 1384581)) (node (lf 1433647) (lf 1026940570868416602) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 9150404814656219037748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315497005) (lf 9371972933313251541088) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 3539327) (lf 720660606532976666) (lf 1204243)) (node (lf 34638441930791) (lf 1144009971319816220) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348821) (lf 981884780365381686) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852433461) (lf 81370504740884) (lf 7852433461) (lf 7852433461))) (node (node (lf 12550627467) (lf 981880385204600878) (lf 8191201142220318539824) (lf 12550627467)) (node (lf 12617908384) (lf 1117010363385823260) (lf 12617908384) (lf 12617908384)) (node (lf 69825364418639) (lf 9371954898024021098554) (lf 69825364418639) (lf 69825364418639)) (node (lf 8523800639) (lf 1022424878693253158) (lf 8523800639) (lf 8523800639))) (node (node (lf 88253503491431971867082756) (lf 112159112200268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 1135026961187029036) (lf 15638143177) (lf 15638143177)) (node (lf 130307766132933) (lf 9371972923417646891086) (lf 130307766132933) (lf 130307766132933)) (node (lf 3211559) (lf 6051198665889813790732) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 6493974566855176880140) (lf 1204357)) (node (lf 127005875314855) (lf 1008919572671741957) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921869) (lf 9371765740242601426990) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738633) (lf 1144037459110920276) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13624270987) (lf 3457381) (lf 6493974571253223391252) (lf 13624270987)) (node (lf 26941189365801) (lf 1035953267547095140) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698602707) (lf 981883680853753908) (lf 14698602707) (lf 14698602707)) (node (lf 17114718415) (lf 1022399588180606988) (lf 17114718415) (lf 17114718415))) (node (node (lf 83417800140907063963435012) (lf 119855693643804) (lf 7969840204539308245024) (lf 83417800140907063963435012)) (node (lf 11511308765289750364184) (lf 1026920777309929500) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9150593986187843141784) (lf 9371972910223507357750) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16712130791) (lf 1022424877619511318) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946329101) (lf 1135006071070359604) (lf 999906875724562494) (lf 1946329101)) (node (lf 8412634141899923931268) (lf 1135043453861691420) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843297) (lf 1144026463994544204) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 138002668585016) (lf 3416479) (lf 3416479)))) (node (node (node (lf 565253) (lf 3506491) (lf 8191147079233580695564) (lf 565253)) (node (lf 3825541157) (lf 125353386082388) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 981880382318870574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893027) (lf 8412724221582542372950) (lf 893027) (lf 893027))) (node (node (lf 9961593105863934074886) (lf 3441003) (lf 8560027921910960783380) (lf 9961593105863934074886)) (node (lf 12550840499) (lf 1144050653854679160) (lf 12550840499) (lf 12550840499)) (node (lf 52232775721043) (lf 9371927873127721943092) (lf 52232775721043) (lf 52232775721043)) (node (lf 811059) (lf 1044959917515800588) (lf 811059) (lf 811059))) (node (node (lf 12282159251) (lf 138547525812252) (lf 792723698531827748) (lf 12282159251)) (node (lf 1126003273486385306) (lf 112155823800348) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 8389402715) (lf 9371864826031473524794) (lf 8389402715) (lf 8389402715)) (node (lf 66527500640313) (lf 846764697520144416) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122056529363086) (lf 1026920779524898870) (lf 122056529363086) (lf 122056529363086)) (node (lf 127008023044291) (lf 1135007169977434156) (lf 127008023044291) (lf 127008023044291)) (node (lf 794657) (lf 9298276018015710412876) (lf 794657) (lf 794657)) (node (lf 3211535) (lf 124807723647038) (lf 3211535) (lf 3211535)))) (node (node (node (lf 598033) (lf 3293511) (lf 5903624714399380570126) (lf 598033)) (node (lf 12550791339) (lf 1117010363385823237) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300615) (lf 9298167915131978907694) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859787) (lf 9150612001129799385178) (lf 1859787) (lf 1859787))) (node (node (lf 5436088337) (lf 3449251) (lf 8191246162823429537812) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 819750793317302300) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 918834385179476022) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 1022435872199081998) (lf 1859763) (lf 1859763))) (node (node (lf 10805780631) (lf 125353251864620) (lf 882796790993584166) (lf 10805780631)) (node (lf 139100906021045) (lf 1144027563506122780) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389304349) (lf 9298122885732774887482) (lf 8389304349) (lf 8389304349)) (node (lf 2089211) (lf 124805576114212) (lf 2089211) (lf 2089211))) (node (node (lf 15100813457) (lf 981886982408585274) (lf 15100813457) (lf 15100813457)) (node (lf 7047094345) (lf 123151745450028) (lf 7047094345) (lf 7047094345)) (node (lf 843875) (lf 8265123242996786741326) (lf 843875) (lf 843875)) (node (lf 3244315) (lf 1130525566220091472) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1646737) (lf 3490135) (lf 8191102044336818536462) (lf 1646737)) (node (lf 34637770711055) (lf 1117012563415990362) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632502259728) (lf 9297996781644673400884) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16980484325) (lf 9298276029010826690656) (lf 16980484325) (lf 16980484325))) (node (node (lf 5570207763) (lf 95666571690012) (lf 8191075029336124031002) (lf 5570207763)) (node (lf 30239992635415) (lf 927840484519739420) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865737) (lf 8043744286519220420662) (lf 66526426865737) (lf 66526426865737)) (node (lf 16980549861) (lf 1130512368053829652) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073868939) (lf 1116988374025961518) (lf 882808885621522488) (lf 120409073868939)) (node (lf 97322144410151951708749891) (lf 1026940568519524380) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202833862875) (lf 9298194943326812946490) (lf 140202833862875) (lf 140202833862875)) (node (lf 115457101795695841518534718) (lf 1044959919260631078) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125906229469349) (lf 1008918473160097797) (lf 125906229469349) (lf 125906229469349)) (node (lf 5302214723) (lf 1117015860944044076) (lf 5302214723) (lf 5302214723)) (node (lf 9003074085041039229092) (lf 9372081009808703979598) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326247) (lf 6936642381429482881036) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 7674566187574735667212) (lf 1204359)) (node (lf 127005875364007) (lf 1026933973664432206) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 9371783754641110941742) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257893) (lf 1117019159478976596) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155085) (lf 3408231) (lf 7674566191972782178324) (lf 1155085)) (node (lf 11879702673) (lf 1135032459483644004) (lf 11879702673) (lf 11879702673)) (node (lf 14698569875) (lf 1135006070466052148) (lf 14698569875) (lf 14698569875)) (node (lf 16040730801) (lf 1022408384273760268) (lf 16040730801) (lf 16040730801))) (node (node (lf 83572884127876) (lf 123151744991239) (lf 999887084515213344) (lf 83572884127876)) (node (lf 1531963) (lf 1144014369366392860) (lf 1531963) (lf 1531963)) (node (lf 6107586635) (lf 9298276005921082507318) (lf 6107586635) (lf 6107586635)) (node (lf 17114783959) (lf 1044959918186889238) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805797007) (lf 918834388467810358) (lf 999917870841004094) (lf 10805797007)) (node (lf 56629748359235) (lf 1008901980485435436) (lf 56629748359235) (lf 56629748359235)) (node (lf 6510338081) (lf 9298122895628379537484) (lf 6510338081) (lf 6510338081)) (node (lf 3178761) (lf 103360737296444) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1613957) (lf 3547567) (lf 7674692288364302270476) (lf 1613957)) (node (lf 7046897705) (lf 138547391594580) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 1144009971320127534) (lf 1695823) (lf 1695823)) (node (lf 909387) (lf 9150611998930776129622) (lf 909387) (lf 909387))) (node (node (lf 13892706443) (lf 3285391) (lf 792714902438805524) (lf 13892706443)) (node (lf 12282388643) (lf 98959536521244) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470487) (lf 9298167918430513791028) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056437) (lf 1022407284896333838) (lf 2056437) (lf 2056437))) (node (node (lf 1253401) (lf 98964972404780) (lf 882795691481956388) (lf 1253401)) (node (lf 33539064504365) (lf 1026932871938015260) (lf 33539064504365) (lf 33539064504365)) (node (lf 6107602973) (lf 9298086856935755857978) (lf 6107602973) (lf 6107602973)) (node (lf 1121531563521933528) (lf 1022424878290599968) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1297054836503805968) (lf 1135007170581987382) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 8486466154191170060422) (lf 1135009369000722476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510223393) (lf 981897974504915022) (lf 6510223393) (lf 6510223393)) (node (lf 3178773) (lf 124809065988158) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869320014184452) (lf 3440975) (lf 7231790287708884205582) (lf 79791760605869320014184452)) (node (lf 837765199679471754) (lf 1135024762768031830) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 122609439695047) (lf 9371972905825460846638) (lf 122609439695047) (lf 122609439695047)) (node (lf 1663147) (lf 9298194960918998990938) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 3219847) (lf 6936723451720333836310) (lf 11879456911)) (node (lf 846776247694688404) (lf 95663149137948) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122609976533143) (lf 8486421108292781178934) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 1022405086275698708) (lf 8121131109) (lf 8121131109))) (node (node (lf 14563942553) (lf 139646903238700) (lf 8560136018197622521894) (lf 14563942553)) (node (lf 69823216705591) (lf 125351037141020) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690034767) (lf 8486484160886587736122) (lf 53332690034767) (lf 53332690034767)) (node (lf 1024117) (lf 1130517866685792292) (lf 1024117) (lf 1024117))) (node (node (lf 11476967587) (lf 1035930177802911802) (lf 11476967587) (lf 11476967587)) (node (lf 14027399367) (lf 981902372551442476) (lf 14027399367) (lf 14027399367)) (node (lf 1892579) (lf 9298140911126400680014) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 5903597691702104670220) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7379454317793767374980) (lf 3293529) (lf 999877188910514190) (lf 7379454317793767374980)) (node (lf 91277957943849737030778894) (lf 1144034161180262490) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15101206735) (lf 8043699249423435006004) (lf 15101206735) (lf 15101206735)) (node (lf 7449927759) (lf 9371981942711529554020) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403094675) (lf 100064484048924) (lf 792718200973688858) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 1008905279020367900) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103972048137830297449857048) (lf 8265123229802647207990) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023543) (lf 1044959918052671508) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477275) (lf 1144009971924451374) (lf 122052099424312) (lf 33537319477275)) (node (lf 13624729795) (lf 1144034160575987740) (lf 13624729795) (lf 13624729795)) (node (lf 15101321431) (lf 9372080998813587701818) (lf 15101321431) (lf 15101321431)) (node (lf 140204511707358) (lf 1022424879364341808) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 1026919682161262724) (lf 1026932874152804428) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13893214411) (lf 1135043453861691436) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118798918) (lf 1117010363385823316) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 7969660049559096819724) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 155655) (lf 3244337) (lf 6051225687487578062860) (lf 155655)) (node (lf 88858040197222780681601030) (lf 1135019265344110668) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698537163) (lf 8264952088618760306734) (lf 14698537163) (lf 14698537163)) (node (lf 128108608413863) (lf 1117012562409111636) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5033385995) (lf 3490139) (lf 5903651739295679725588) (lf 5033385995)) (node (lf 792729753094504590) (lf 1035951068658057312) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 15101206729) (lf 9371864822732938641460) (lf 15101206729) (lf 15101206729)) (node (lf 1958119) (lf 9372081023002843512934) (lf 1958119) (lf 1958119))) (node (node (lf 14161207443) (lf 112159246352412) (lf 999883785980330010) (lf 14161207443)) (node (lf 135252212596886) (lf 1144013269854748700) (lf 135252212596886) (lf 135252212596886)) (node (lf 136903762043033) (lf 8486511180285328752694) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800679) (lf 1130500273559961622) (lf 8523800679) (lf 8523800679))) (node (node (lf 4093878299) (lf 98964972666932) (lf 999902477678002236) (lf 4093878299)) (node (lf 55531042086981) (lf 1144037459110920220) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070927) (lf 963882476215369804) (lf 14967070927) (lf 14967070927)) (node (lf 8389599329) (lf 138001326243896) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1335443) (lf 3277113) (lf 6936714439023520940044) (lf 1335443)) (node (lf 8486322024707295297670) (lf 1144027563976278094) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 927837186387722286) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257833) (lf 1144052852273938516) (lf 15638257833) (lf 15638257833))) (node (node (lf 79174300680324) (lf 3211625) (lf 738671706507608084) (lf 79174300680324)) (node (lf 3691421747) (lf 1135033558861054054) (lf 3691421747) (lf 3691421747)) (node (lf 5973385285) (lf 9298122882434240004148) (lf 5973385285) (lf 5973385285)) (node (lf 130857723297968) (lf 76972458229772) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10256632912558071889926) (lf 126452763508764) (lf 8560226086891635212320) (lf 10256632912558071889926)) (node (lf 94905178124558541550600218) (lf 981886979388424220) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126021967331868874) (lf 7896125300132025040954) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 9372063017957162926262) (lf 1022435873004388378) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10403111055) (lf 963870384875814966) (lf 8191327255104513048646) (lf 10403111055)) (node (lf 98531217821732469624815622) (lf 981883680853491756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332689952801) (lf 8412724216084984234060) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326217) (lf 936852083230507068) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1171591) (lf 3260741) (lf 972854491232059404) (lf 1171591)) (node (lf 15637749925) (lf 139647037456468) (lf 15637749925) (lf 15637749925)) (node (lf 52232104534087) (lf 8265123225404600696878) (lf 52232104534087) (lf 52232104534087)) (node (lf 2056429) (lf 9372081014206750490710) (lf 2056429) (lf 2056429))) (node (node (lf 2214731791) (lf 3473779) (lf 972858889278521364) (lf 2214731791)) (node (lf 1482805) (lf 117653515894812) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 9298276004821570879540) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023651) (lf 137998239203342) (lf 2023651) (lf 2023651))) (node (node (lf 2214797333) (lf 5637505029) (lf 972867685371592740) (lf 2214797333)) (node (lf 68723570860061) (lf 113255335444508) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389402709) (lf 1026922976333430842) (lf 8389402709) (lf 8389402709)) (node (lf 136905574121688) (lf 1130525562998865952) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10625756950164750401552) (lf 918836587625283642) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416071) (lf 1144026463994478636) (lf 5436416071) (lf 5436416071)) (node (lf 1013431976446263456) (lf 1135020364117213262) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326229) (lf 1022435875822960708) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646727) (lf 3260753) (lf 693632412101591054) (lf 1646727)) (node (lf 90673421238059478307651620) (lf 1008926172224684122) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8191291231262545068174) (lf 8043600170231632674868) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7315693613) (lf 8486529217773582450784) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879587985) (lf 3441023) (lf 999881586957074454) (lf 11879587985)) (node (lf 1098981675319459988) (lf 1035923578652311580) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798002144061472918) (lf 8265069186607118663734) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 124804502323220) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404368996933625331722) (lf 918829990421299246) (lf 7969885243834116915238) (lf 10404368996933625331722)) (node (lf 12617908384) (lf 981902372551442460) (lf 12617908384) (lf 12617908384)) (node (lf 52232909938767) (lf 8486511182484352008250) (lf 52232909938767) (lf 52232909938767)) (node (lf 139105000128700) (lf 846767996055027750) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1351717) (lf 1144016568860000314) (lf 1351717) (lf 1351717)) (node (lf 15638012101) (lf 1008926169741606956) (lf 15638012101) (lf 15638012101)) (node (lf 107598678076773038304280644) (lf 8486529207877977800782) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 5534689831825006821388) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 7969687071156861091852) (lf 548883)) (node (lf 100616656707747) (lf 963883579015348302) (lf 100616656707747) (lf 100616656707747)) (node (lf 8043708269824413548682) (lf 8264961095818015064110) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 1035951066443415636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624254603) (lf 3514795) (lf 693635710636474388) (lf 13624254603)) (node (lf 1071953480082833550) (lf 1135030260460388448) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167571) (lf 8412643138097551884340) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 1022395190134030348) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 9060384796) (lf 846764694902865952) (lf 1220629)) (node (lf 66524279136309) (lf 963870381587218460) (lf 66524279136309) (lf 66524279136309)) (node (lf 1008925627905540248) (lf 8486529194683838267446) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986798647) (lf 1022420479572934678) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214830093) (lf 1026919680013271092) (lf 8191327249606954909756) (lf 2214830093)) (node (lf 125907840311491) (lf 1117019159478976540) (lf 125907840311491) (lf 125907840311491)) (node (lf 17114587351) (lf 1035940071327039564) (lf 17114587351) (lf 17114587351)) (node (lf 3260675) (lf 124807723647032) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106501) (lf 3391803) (lf 6936723446222775697420) (lf 106501)) (node (lf 3825541159) (lf 123154228576340) (lf 3825541159) (lf 3825541159)) (node (lf 130305886822541) (lf 9298086850338686091310) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712016073) (lf 9150566962934502342742) (lf 16712016073) (lf 16712016073))) (node (node (lf 1171471) (lf 3342697) (lf 7305649324896429572116) (lf 1171471)) (node (lf 3959840787) (lf 1135043454465704056) (lf 3959840787) (lf 3959840787)) (node (lf 5704818709) (lf 8486484157588052852788) (lf 5704818709) (lf 5704818709)) (node (lf 129757943038128) (lf 1022431474018287628) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 12282175639) (lf 136347495137287) (lf 7231871364596804927524) (lf 12282175639)) (node (lf 103916399583387) (lf 1116994970222805020) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 8486421110491804434490) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8121032793) (lf 1022408385615937568) (lf 8121032793) (lf 8121032793))) (node (node (lf 87971266216078) (lf 1008906381015384118) (lf 87971266216078) (lf 87971266216078)) (node (lf 127008023060679) (lf 1144013269854748716) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510288929) (lf 9298185946023162839116) (lf 6510288929) (lf 6510288929)) (node (lf 3260685) (lf 1044938474623098940) (lf 3260685) (lf 3260685)))) (node (node (node (lf 139271) (lf 3211591) (lf 8191237151226128269324) (lf 139271)) (node (lf 3959791659) (lf 1008923973335646294) (lf 3959791659) (lf 3959791659)) (node (lf 100949364644900102929465358) (lf 8412724199592309817390) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056431) (lf 9298167939321234718810) (lf 2056431) (lf 2056431))) (node (node (lf 3288473613) (lf 3375481) (lf 972858889278570516) (lf 3288473613)) (node (lf 33538661720085) (lf 138546786959388) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804653084887) (lf 9150422830154240180278) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056403) (lf 1022425976594284558) (lf 2056403) (lf 2056403))) (node (node (lf 5972959257) (lf 119855693643820) (lf 8191147093527231856678) (lf 5972959257)) (node (lf 68723570745373) (lf 1026933971449659420) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389402653) (lf 1144016568389894202) (lf 8389402653) (lf 8389402653)) (node (lf 1007707) (lf 124805576065060) (lf 1007707) (lf 1007707))) (node (node (lf 15100813457) (lf 102263641767994) (lf 15100813457) (lf 15100813457)) (node (lf 5973286981) (lf 1135020364117164076) (lf 5973286981) (lf 5973286981)) (node (lf 123709555343520) (lf 8412679181188222074958) (lf 123709555343520) (lf 123709555343520)) (node (lf 3277079) (lf 1130525565549002822) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1646725) (lf 3408215) (lf 738668408375377934) (lf 1646725)) (node (lf 34637904994343) (lf 1035947767908483077) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092016033906830) (lf 9297978767246163886132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941733) (lf 9150621011627589025888) (lf 1941733) (lf 1941733))) (node (node (lf 1543675923) (lf 138547525812229) (lf 6936696432321592819738) (lf 1543675923)) (node (lf 34638441930775) (lf 819754091852234780) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426882133) (lf 1008906378532257846) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980582645) (lf 124804502372372) (lf 16980582645) (lf 16980582645))) (node (node (lf 14698111115) (lf 1008901982968873006) (lf 972874282441359408) (lf 14698111115)) (node (lf 1441952) (lf 1135024762163740700) (lf 1441952) (lf 1441952)) (node (lf 12913153249393756520526) (lf 9298185936127558189114) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 8523735135) (lf 1130512369261789222) (lf 8523735135) (lf 8523735135))) (node (node (lf 88255274378863047984037892) (lf 112159246417996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 1144034160575987756) (lf 1663051) (lf 1663051)) (node (lf 134705812644005) (lf 9371981930616901648462) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227943) (lf 6124985642184786214924) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 720652909951582220) (lf 1335429)) (node (lf 100617059360931) (lf 1008919575154917454) (lf 100617059360931) (lf 100617059360931)) (node (lf 5167996997) (lf 8264979110216524578862) (lf 5167996997) (lf 5167996997)) (node (lf 66527500738601) (lf 1117018059967332436) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476885643) (lf 3506533) (lf 720657307998093332) (lf 11476885643)) (node (lf 26941189365777) (lf 1035953267681312868) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134467) (lf 1008905279020630068) (lf 14430134467) (lf 14430134467)) (node (lf 17114718383) (lf 1022401787203895308) (lf 17114718383) (lf 17114718383))) (node (node (lf 83418980732527781374738436) (lf 119855827861532) (lf 8191201133424225517600) (lf 83418980732527781374738436)) (node (lf 94300641405253634983526424) (lf 1035927976698888220) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1117015867454455960) (lf 9150620988537844842550) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712130775) (lf 1130512368188047382) (lf 16712130775) (lf 16712130775))) (node (node (lf 4093878293) (lf 1135006071204577332) (lf 972886377069330494) (lf 4093878293)) (node (lf 1026930679425286276) (lf 1144050653250650140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510338137) (lf 8043744298613848326220) (lf 6510338137) (lf 6510338137)) (node (lf 3482023) (lf 124809065988152) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155205) (lf 3522875) (lf 846753699786588172) (lf 1155205)) (node (lf 7046766629) (lf 126450682986501) (lf 7046766629) (lf 7046766629)) (node (lf 1062963875027697804) (lf 1008901980485746734) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1007725) (lf 8486511197877514797142) (lf 1007725) (lf 1007725))) (node (node (lf 11745239183) (lf 3457387) (lf 747678906165018644) (lf 11745239183)) (node (lf 12148170915) (lf 1144052852743716988) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 8412724202890844700724) (lf 52232775721031) (lf 52232775721031)) (node (lf 679987) (lf 1022398488803180558) (lf 679987) (lf 679987))) (node (node (lf 14429642899) (lf 139646903238684) (lf 7231916400593078714404) (lf 14429642899)) (node (lf 9224218816401005428890) (lf 963882476215304220) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510305309) (lf 927843783457488954) (lf 6510305309) (lf 6510305309)) (node (lf 113643491687329514818043960) (lf 1022420480244023328) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 122056529330318) (lf 1035927978779656246) (lf 122056529330318) (lf 122056529330318)) (node (lf 127008023109831) (lf 1144014369366392876) (lf 127008023109831) (lf 127008023109831)) (node (lf 6510288977) (lf 9372062994310682837068) (lf 6510288977) (lf 6510288977)) (node (lf 3244303) (lf 124808529051710) (lf 3244303) (lf 3244303)))) (node (node (node (lf 335897) (lf 3342663) (lf 6051198666989325418510) (lf 335897)) (node (lf 11745452171) (lf 1117010364258517078) (lf 11745452171) (lf 11745452171)) (node (lf 122609573945543) (lf 9371954891426951331886) (lf 122609573945543) (lf 122609573945543)) (node (lf 1859755) (lf 9298185953719744233562) (lf 1859755) (lf 1859755))) (node (node (lf 5436219409) (lf 3473785) (lf 8191291198819703324692) (lf 5436219409)) (node (lf 103915996995733) (lf 837765192095219740) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415255) (lf 7896125297933001785398) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 1022439170734014478) (lf 1728691) (lf 1728691))) (node (node (lf 14563877015) (lf 126452763508780) (lf 1044926379994841126) (lf 14563877015)) (node (lf 16980091061) (lf 117653516222492) (lf 16980091061) (lf 16980091061)) (node (lf 8389238813) (lf 9371909862027747311674) (lf 8389238813) (lf 8389238813)) (node (lf 2056411) (lf 1022424878559035428) (lf 2056411) (lf 2056411))) (node (node (lf 2617548835) (lf 1008908580038639674) (lf 2617548835) (lf 2617548835)) (node (lf 7047159881) (lf 136347495596076) (lf 7047159881) (lf 7047159881)) (node (lf 811075) (lf 8412697195586731589710) (lf 811075) (lf 811075)) (node (lf 3277083) (lf 1044959922079203408) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1384601) (lf 3178841) (lf 6936768483318561112078) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 1135026961791287386) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 123709085573325) (lf 9371783757939645825076) (lf 123709085573325) (lf 123709085573325)) (node (lf 15906676941) (lf 9372063005305799114848) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 98964972404764) (lf 6125057707475405668378) (lf 1812127763)) (node (lf 34638307581975) (lf 98961684070428) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 8265105215404137693238) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980549813) (lf 1130517865612050452) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983751221386) (lf 1135002772535476270) (lf 107756703432760) (lf 981886983751221386)) (node (lf 13356277955) (lf 1035947767908483100) (lf 13356277955) (lf 13356277955)) (node (lf 15101321435) (lf 9371981919621785370682) (lf 15101321435) (lf 15101321435)) (node (lf 1148555360443678942) (lf 124806381371440) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 810740302977712260) (lf 1008918475643289676) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6107553867) (lf 1135030259721961516) (lf 6107553867) (lf 6107553867)) (node (lf 9003074083391570215076) (lf 981902372551442516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375405) (lf 666609714825691148) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 7969714092754625363980) (lf 1335431)) (node (lf 6715398561535624495238) (lf 1035941172919189582) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 5436448781) (lf 918829987132964910) (lf 5436448781) (lf 5436448781)) (node (lf 136904835916005) (lf 1135033558256894036) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 42334217805837) (lf 3424615) (lf 7969714097152671875092) (lf 42334217805837)) (node (lf 1450159) (lf 1144039658604183652) (lf 1450159) (lf 1450159)) (node (lf 981902380672499858) (lf 1144013269855010868) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 15906709681) (lf 1022413881831981068) (lf 15906709681) (lf 15906709681))) (node (node (lf 810731505810817156) (lf 123154362794012) (lf 7674728328156437577760) (lf 810731505810817156)) (node (lf 34638710399003) (lf 918836583665713180) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107586587) (lf 9372062982216054931510) (lf 6107586587) (lf 6107586587)) (node (lf 17114783927) (lf 1022405086678351898) (lf 17114783927) (lf 17114783927))) (node (node (lf 14966595739) (lf 927841587722567734) (lf 1044953867785797694) (lf 14966595739)) (node (lf 47834058006599) (lf 1135002771930857516) (lf 47834058006599) (lf 47834058006599)) (node (lf 53332690018385) (lf 9371909871923351961676) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211529) (lf 124807186726972) (lf 3211529) (lf 3211529)))) (node (node (node (lf 122887) (lf 3359043) (lf 7969840193544191967244) (lf 122887)) (node (lf 11342766245) (lf 138547525812308) (lf 11342766245) (lf 11342766245)) (node (lf 44535523139599) (lf 8043744282121173909550) (lf 44535523139599) (lf 44535523139599)) (node (lf 811051) (lf 9298185951520720978006) (lf 811051) (lf 811051))) (node (node (lf 13892968591) (lf 3482023) (lf 8191147083631627206676) (lf 13892968591)) (node (lf 12282388627) (lf 102258474057756) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 9371954894725486215220) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007267) (lf 1022408384407977998) (lf 2007267) (lf 2007267))) (node (node (lf 1677910037) (lf 100064484048940) (lf 846766894060372004) (lf 1677910037)) (node (lf 33539064504349) (lf 1035940071326973980) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389353549) (lf 9371873833230728282170) (lf 8389353549) (lf 8389353549)) (node (lf 136905708437736) (lf 1022425977802244128) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10625756950164750401552) (lf 1135007170716205110) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466157489772093574) (lf 1144016568389681196) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025179345) (lf 1008919572671791182) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195157) (lf 138003608223806) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1106053) (lf 3457359) (lf 8191020979543525720078) (lf 1106053)) (node (lf 26941055131661) (lf 1135024762163740679) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813078204559) (lf 9298194936729743179822) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224444023323630321834) (lf 9371981937213971415130) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940559) (lf 3416479) (lf 8560036930209727168534) (lf 14026940559)) (node (lf 1098981675319574692) (lf 963865983540641820) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9076798002144061571270) (lf 9298077847537477845046) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121131093) (lf 1130491477332590612) (lf 8121131093) (lf 8121131093))) (node (node (lf 972865490711134356) (lf 810743599364210734) (lf 882796790993633318) (lf 972865490711134356)) (node (lf 69823216705583) (lf 126450682986524) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701915) (lf 9150566947541339553850) (lf 69825498701915) (lf 69825498701915)) (node (lf 1024061) (lf 1022435873675477028) (lf 1024061) (lf 1024061))) (node (node (lf 12013838499) (lf 1116994971095728186) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 1008923970718318636) (lf 14564270279) (lf 14564270279)) (node (lf 1859779) (lf 9371927887421373104206) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 6124958620587021942796) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1138699) (lf 3342681) (lf 972855590743687182) (lf 1138699)) (node (lf 97318524510375) (lf 1026943869269082208) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448465) (lf 8265060178308352278580) (lf 14027448465) (lf 14027448465)) (node (lf 7449927727) (lf 9298276031209849946212) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013707411) (lf 100064618266652) (lf 8191147086930162090010) (lf 12013707411)) (node (lf 100617327796375) (lf 1026919677798285340) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622509769) (lf 9150566945342316298294) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523817079) (lf 1022405086409916438) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214830107) (lf 819754097153851444) (lf 972885277557686328) (lf 2214830107)) (node (lf 14161600707) (lf 1026943867054456860) (lf 14161600707) (lf 14161600707)) (node (lf 15101321423) (lf 927853679062138956) (lf 15101321423) (lf 15101321423)) (node (lf 1148555360443678942) (lf 1130512369932877872) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1026919682362613892) (lf 1035940071326973957) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13758980291) (lf 1144050653250650156) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798886) (lf 1135024762163740756) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408175) (lf 8191020978444014092300) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155659) (lf 3309873) (lf 6125012663782550487052) (lf 155659)) (node (lf 88859811084653856798556166) (lf 1144026464464650316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197963) (lf 9297969756748374245422) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266394310) (lf 1135026961187029076) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9597722763) (lf 3539291) (lf 6125012668180596998164) (lf 9597722763)) (node (lf 1071953480082866342) (lf 1117015861816655968) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 15101206673) (lf 927840484922605620) (lf 15101206673) (lf 15101206673)) (node (lf 2089199) (lf 9372081032898448162936) (lf 2089199) (lf 2089199))) (node (node (lf 12013756563) (lf 113258623778844) (lf 6125057710773940551712) (lf 12013756563)) (node (lf 1107986125593821334) (lf 837769590141796380) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930377) (lf 9150593966940080570422) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523800663) (lf 124804636540950) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888187405) (lf 963869285229969460) (lf 7969885255928744820796) (lf 18143888187405)) (node (lf 97926090784102505085681668) (lf 1117018059967332380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587355) (lf 981896874993287244) (lf 17114587355) (lf 17114587355)) (node (lf 3162371) (lf 6644285496) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3309881) (lf 738667308863750156) (lf 1597587)) (node (lf 1384489) (lf 1144027564110495822) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 7896134300734210031662) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712016101) (lf 8265123247394833252438) (lf 16712016101) (lf 16712016101))) (node (node (lf 918813498284261508) (lf 3228009) (lf 6936714443421567451156) (lf 918813498284261508)) (node (lf 3959857203) (lf 1135033558995271782) (lf 3959857203) (lf 3959857203)) (node (lf 7852466261) (lf 9371909858729212428340) (lf 7852466261) (lf 7852466261)) (node (lf 1071986469257216176) (lf 124803965501452) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 10256777027746147745798) (lf 126452897726492) (lf 8191327234213792120864) (lf 10256777027746147745798)) (node (lf 94905178115550791936065562) (lf 1008908577555300380) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1126021967331868826) (lf 8043699252721969889338) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2039929) (lf 1044959918455324698) (lf 2039929) (lf 2039929))) (node (node (lf 14966546583) (lf 981884783251111990) (lf 8191327260602071187536) (lf 14966546583)) (node (lf 98531217821735768159698950) (lf 1008905279020367916) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510338081) (lf 9150593979034708475980) (lf 6510338081) (lf 6510338081)) (node (lf 3178765) (lf 972880880249536572) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1237127) (lf 3293509) (lf 999876089398935564) (lf 1237127)) (node (lf 15637815465) (lf 981902375437156438) (lf 15637815465) (lf 15637815465)) (node (lf 43435743043599) (lf 9150566940944269787182) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941707) (lf 8412724223781565628506) (lf 1941707) (lf 1941707))) (node (node (lf 3288473615) (lf 3506547) (lf 846758097967349780) (lf 3288473615)) (node (lf 33538930286629) (lf 119852807585820) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610110882003) (lf 9372062981116543303732) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 846754801915494414) (lf 2023635) (lf 2023635))) (node (node (lf 3825410069) (lf 8926167084) (lf 999889283538468900) (lf 3825410069)) (node (lf 33538661785629) (lf 963883575726948380) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510256157) (lf 1035930175722389562) (lf 6510256157) (lf 6510256157)) (node (lf 2056315) (lf 1044959918857977888) (lf 2056315) (lf 2056315))) (node (node (lf 1319065) (lf 927843786745823290) (lf 1319065) (lf 1319065)) (node (lf 5973286983) (lf 113255335444524) (lf 5973286983) (lf 5973286983)) (node (lf 123709958062240) (lf 1144027563506171982) (lf 123709958062240) (lf 123709958062240)) (node (lf 3162391) (lf 1022439174357893188) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1187973) (lf 3342673) (lf 8191048001141289992206) (lf 1187973)) (node (lf 90673421238059478307651596) (lf 1008926172358901850) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781587041621250719886) (lf 8264961099116549947444) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501005) (lf 9150612004428334268512) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027071633) (lf 3473791) (lf 7969885235038023893014) (lf 14027071633)) (node (lf 1499191) (lf 1116988373152940060) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 9298086854736732602422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 846758100450377748) (lf 7852564565) (lf 7852564565))) (node (node (lf 12550627475) (lf 927837189810274350) (lf 96761184452656) (lf 12550627475)) (node (lf 1540272) (lf 1008923970718318620) (lf 1540272) (lf 1540272)) (node (lf 69825364451415) (lf 9150593969139103825978) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105000063164) (lf 124805710331942) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 55528357404707) (lf 1144016568994218042) (lf 55528357404707) (lf 55528357404707)) (node (lf 14564335817) (lf 1035947767908483116) (lf 14564335817) (lf 14564335817)) (node (lf 107598678076773038304280612) (lf 9150611994532729618510) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 5682263784414951669772) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 8191048000041778364428) (lf 77978150488493595035746308)) (node (lf 100617059377319) (lf 981897977390645326) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679437) (lf 9150404811357684154414) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1117015860944044116) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3375461) (lf 8191048004439824875540) (lf 10403045515)) (node (lf 1071952929991475342) (lf 1144037459580928096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6107603027) (lf 9298086853637220974644) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 666609717308719116) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801155093) (lf 117653515763717) (lf 87965091430432) (lf 46732801155093)) (node (lf 66524279119897) (lf 981884780365135900) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117015867454570648) (lf 9150611981338590085174) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 7986667575) (lf 124804636590102) (lf 7986667575) (lf 7986667575))) (node (node (lf 4093911069) (lf 1035926879268028468) (lf 891820483057057854) (lf 4093911069)) (node (lf 125907840344261) (lf 1135033558256893980) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587343) (lf 1117004865827668044) (lf 17114587343) (lf 17114587343)) (node (lf 3293443) (lf 124807857881144) (lf 3293443) (lf 3293443)))) (node (node (node (lf 172037) (lf 3440955) (lf 747674508118507532) (lf 172037)) (node (lf 7046766631) (lf 123154362794068) (lf 7046766631) (lf 7046766631)) (node (lf 1062963875027697860) (lf 9371873826633658515502) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16712016041) (lf 9298140915524447191126) (lf 16712016041) (lf 16712016041))) (node (node (lf 9961448974183116652550) (lf 3359083) (lf 7674584206371291693076) (lf 9961448974183116652550)) (node (lf 92484965266054652776169490) (lf 1135043454599921784) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974708232082422267924) (lf 9150566944242804670516) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974931) (lf 1022435872064864268) (lf 974931) (lf 974931))) (node (node (lf 14429659287) (lf 136348502523932) (lf 7305658340891777351716) (lf 14429659287)) (node (lf 1126003273486450858) (lf 1135009369000722460) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 6510305365) (lf 9150503897146556252218) (lf 6510305365) (lf 6510305365)) (node (lf 8121032761) (lf 124805307629600) (lf 8121032761) (lf 8121032761))) (node (node (lf 999887088542466190) (lf 1008906378532012039) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 118211393151171) (lf 981884780365135916) (lf 118211393151171) (lf 118211393151171)) (node (lf 794705) (lf 9371972922318135263308) (lf 794705) (lf 794705)) (node (lf 3326221) (lf 1044959920737026108) (lf 3326221) (lf 3326221)))) (node (node (node (lf 204817) (lf 3227975) (lf 8191291194421656813580) (lf 204817)) (node (lf 3959808043) (lf 1026938371710943318) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929432590) (lf 8486511175887282241582) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958091) (lf 9371954915616207143002) (lf 1958091) (lf 1958091))) (node (node (lf 5435957261) (lf 3408249) (lf 999880487445446676) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 139646432804892) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110881943) (lf 9297996782744185028662) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056371) (lf 1130512367651176462) (lf 2056371) (lf 2056371))) (node (node (lf 5973155865) (lf 123154228576300) (lf 846767993437749286) (lf 5973155865)) (node (lf 12685107381) (lf 1117005965339246620) (lf 12685107381) (lf 12685107381)) (node (lf 8389304397) (lf 8043744288718243676218) (lf 8389304397) (lf 8389304397)) (node (lf 1007675) (lf 846766896543399972) (lf 1007675) (lf 1007675))) (node (node (lf 1843361) (lf 963872583764852794) (lf 1843361) (lf 1843361)) (node (lf 7047028805) (lf 1144027563506122796) (lf 7047028805) (lf 7047028805)) (node (lf 1859683) (lf 9298122896727891165262) (lf 1859683) (lf 1859683)) (node (lf 3293463) (lf 1044959921408114758) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253521) (lf 3424599) (lf 8191093037137563779086) (lf 1253521)) (node (lf 26941189316623) (lf 1035947770123173978) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 9371765743541136310324) (lf 1712209) (lf 1712209)) (node (lf 2072813) (lf 9298194964217533874272) (lf 2072813) (lf 2072813))) (node (node (lf 1812111379) (lf 8925839388) (lf 720660606935629850) (lf 1812111379)) (node (lf 31339772698647) (lf 837768490630152220) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769431) (lf 1135007169977679926) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712114405) (lf 1022424877485293588) (lf 16712114405) (lf 16712114405))) (node (node (lf 14698373275) (lf 1008901983103090734) (lf 999895880608235568) (lf 14698373275)) (node (lf 12617908384) (lf 1144031961552699420) (lf 12617908384) (lf 12617908384)) (node (lf 123710025195735) (lf 9371972912422530613306) (lf 123710025195735) (lf 123710025195735)) (node (lf 8523735103) (lf 1130517866820010022) (lf 8523735103) (lf 8523735103))) (node (node (lf 88255274414891845003001860) (lf 963882479369502796) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302231115) (lf 1026943867054456876) (lf 5302231115) (lf 5302231115)) (node (lf 128108474179749) (lf 9298276019115222040654) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260711) (lf 6493920523659648335884) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 6936696424625011425292) (lf 1597573)) (node (lf 127005338427555) (lf 1008919572671741959) (lf 127005338427555) (lf 127005338427555)) (node (lf 5167996941) (lf 9150422825756193669166) (lf 5167996941) (lf 5167996941)) (node (lf 13282128667113555558440) (lf 1135032458745249876) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13624369291) (lf 3539301) (lf 6936696429023057936404) (lf 13624369291)) (node (lf 1369121227842846736) (lf 1117018060839911524) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14430134419) (lf 1026919677798547508) (lf 14430134419) (lf 14430134419)) (node (lf 16040714415) (lf 1022405085738827788) (lf 16040714415) (lf 16040714415))) (node (node (lf 83418980840614172431630340) (lf 123151744991237) (lf 936836688792502304) (lf 83418980840614172431630340)) (node (lf 11511308765289750265880) (lf 1116992771199516700) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1794139) (lf 9298194941127789690934) (lf 1794139) (lf 1794139)) (node (lf 16712130743) (lf 1130517865746268182) (lf 16712130743) (lf 16712130743))) (node (node (lf 4093878285) (lf 1144013270325116980) (lf 999907975236206654) (lf 4093878285)) (node (lf 1026932878649892996) (lf 1144052852273938460) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510338129) (lf 8265105227498765598796) (lf 6510338129) (lf 6510338129)) (node (lf 3514795) (lf 138003608223800) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 3162431) (lf 999876089398886412) (lf 1220741)) (node (lf 3825606697) (lf 126452763508820) (lf 3825606697) (lf 3825606697)) (node (lf 1062962225558880396) (lf 1116988373153251374) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 892971) (lf 9298167937122211463254) (lf 892971) (lf 892971))) (node (node (lf 13892722831) (lf 3506539) (lf 7231871355800711905300) (lf 13892722831)) (node (lf 12148170899) (lf 1144052852877934716) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 8486511179185817124916) (lf 52232775720983) (lf 52232775720983)) (node (lf 111830139851395718072385586) (lf 1022399588314824718) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14429905047) (lf 139647037456412) (lf 8191147092427720228900) (lf 14429905047)) (node (lf 1126002723126591642) (lf 981896874993221660) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6107603021) (lf 8043708259921224646714) (lf 6107603021) (lf 6107603021)) (node (lf 136905775456473) (lf 124805307678752) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 122056126677134) (lf 1035927978913873974) (lf 122056126677134) (lf 122056126677134)) (node (lf 7896134315035445444742) (lf 927843783054671916) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332287299617) (lf 9372081008709192351820) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293455) (lf 138002668585022) (lf 3293455) (lf 3293455)))) (node (node (node (lf 598041) (lf 3375433) (lf 6124985643284297842702) (lf 598041)) (node (lf 12550758563) (lf 1117010364392734806) (lf 12550758563) (lf 12550758563)) (node (lf 131405666967751) (lf 8486529190285791756334) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056395) (lf 9371972930014716657754) (lf 2056395) (lf 2056395))) (node (node (lf 9731956877) (lf 3539321) (lf 6051225692985136201750) (lf 9731956877)) (node (lf 99517816152213) (lf 918829986595848220) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976631495) (lf 8265060179407863906358) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 1130525561790906382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780629) (lf 138547391594540) (lf 846767993571999782) (lf 10805780629)) (node (lf 138551150198964) (lf 119852807913500) (lf 138551150198964) (lf 138551150198964)) (node (lf 1826911) (lf 8265123232001670463546) (lf 1826911) (lf 1826911)) (node (lf 2056379) (lf 1130511269615927332) (lf 2056379) (lf 2056379))) (node (node (lf 3422904355) (lf 1008908580172857402) (lf 3422904355) (lf 3422904355)) (node (lf 99135754527527676485877828) (lf 138546787287084) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 811043) (lf 8486484171881704013902) (lf 811043) (lf 811043)) (node (lf 3178785) (lf 1044959922616074328) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646745) (lf 3227993) (lf 8191147080333092323342) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 1135026961925505114) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027448525) (lf 918833285667848244) (lf 14027448525) (lf 14027448525)) (node (lf 16980484301) (lf 9372081019704308629600) (lf 16980484301) (lf 16980484301))) (node (node (lf 3422740499) (lf 98959536390151) (lf 6494001596149522546714) (lf 3422740499)) (node (lf 93696104730989123407855654) (lf 963869282075574300) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103971162662587912732344344) (lf 8486466144289054965814) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443547829) (lf 972858890016981012) (lf 16443547829) (lf 16443547829))) (node (node (lf 18143888236565) (lf 1135002772669693998) (lf 114354578505784) (lf 18143888236565)) (node (lf 13624713411) (lf 1117012562409111580) (lf 13624713411) (lf 13624713411)) (node (lf 123710025162959) (lf 9298276008120105762874) (lf 123710025162959) (lf 123710025162959)) (node (lf 140204511772910) (lf 846773493613166640) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1026913085091496068) (lf 1008918473160097799) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302214667) (lf 1144037459110920236) (lf 5302214667) (lf 5302214667)) (node (lf 1892455) (lf 1008923970718318676) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 7305577262904345001996) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 8191075021639542636556) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1117005966212005966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5167947789) (lf 8043699246124900122670) (lf 5167947789) (lf 5167947789)) (node (lf 128108608659625) (lf 1144040757645852756) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 80999653353768227677749252) (lf 3457383) (lf 8191075026037589147668) (lf 80999653353768227677749252)) (node (lf 1450153) (lf 1144039658738401380) (lf 1450153) (lf 1450153)) (node (lf 48933972369429) (lf 8043744285419708792884) (lf 48933972369429) (lf 48933972369429)) (node (lf 15906513073) (lf 124803965452300) (lf 15906513073) (lf 15906513073))) (node (node (lf 98966046916740) (lf 125353251864604) (lf 7969885240535582031904) (lf 98966046916740)) (node (lf 34638576115755) (lf 927843783054671900) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825607806998102042) (lf 9372080996614564446262) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781975) (lf 846761398985261082) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805764239) (lf 927841587856785462) (lf 1044957166320730174) (lf 10805764239)) (node (lf 56630687948871) (lf 1144009971319816236) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510338137) (lf 8265123241897275113548) (lf 6510338137) (lf 6510338137)) (node (lf 3227913) (lf 882808887701962812) (lf 3227913) (lf 3227913)))) (node (node (node (lf 188423) (lf 3178821) (lf 8191201122429109239820) (lf 188423)) (node (lf 11879653543) (lf 139646433132549) (lf 11879653543) (lf 11879653543)) (node (lf 52232238784583) (lf 8265105211006091182126) (lf 52232238784583) (lf 52232238784583)) (node (lf 109412288176133264657432618) (lf 9298194958719975735382) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842263877932630150) (lf 3359091) (lf 846758097833099284) (lf 7600842263877932630150)) (node (lf 12550824099) (lf 112155286667292) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 9371972909123995729972) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 1130494775464869902) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 102263507337260) (lf 7305757420083579682852) (lf 2214797335)) (node (lf 68723570860085) (lf 1117004865827602460) (lf 68723570860085) (lf 68723570860085)) (node (lf 6107537437) (lf 963872580610719802) (lf 6107537437) (lf 6107537437)) (node (lf 136905708437720) (lf 1022431475360464928) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1297089471455658008) (lf 1144014369836744758) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 8486466157489704943750) (lf 981896874993221676) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025179297) (lf 1026933971449708622) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227925) (lf 127558583386174) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1187975) (lf 3490127) (lf 7305586271203111387150) (lf 1187975)) (node (lf 33538393350181) (lf 1135024762902249558) (lf 33538393350181) (lf 33538393350181)) (node (lf 131406606491847) (lf 9298276001523035996206) (lf 131406606491847) (lf 131406606491847)) (node (lf 1941613) (lf 9298276025712291807322) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 3359103) (lf 846759197344727062) (lf 10805715085)) (node (lf 1098981675319574676) (lf 981880382318559260) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8191327264458147414166) (lf 9371864823832450269238) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131061) (lf 1022407285298987028) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 819750798618968110) (lf 972868784883220518) (lf 1269787)) (node (lf 69823216672815) (lf 136347495596060) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690001999) (lf 9298140900131284402234) (lf 53332690001999) (lf 53332690001999)) (node (lf 139104664527037) (lf 1044959919126413348) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11476983971) (lf 1116994971229945914) (lf 11476983971) (lf 11476983971)) (node (lf 15638012103) (lf 1117010363385823276) (lf 15638012103) (lf 15638012103)) (node (lf 1859747) (lf 8412724217184495861838) (lf 1859747) (lf 1859747)) (node (lf 3326241) (lf 6493893502061884063756) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1006739467) (lf 3391835) (lf 999877188910563342) (lf 1006739467)) (node (lf 97318524510351) (lf 1026943869403299936) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432137) (lf 8412634130898297126964) (lf 14027432137) (lf 14027432137)) (node (lf 8523735119) (lf 9372081021903331885156) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161191059) (lf 102263507337244) (lf 846761396367982618) (lf 14161191059)) (node (lf 135801968320663) (lf 1035926877187244060) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 9298140897932261146678) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147495) (lf 1130491477466808342) (lf 8121147495) (lf 8121147495))) (node (node (lf 15944730714125) (lf 837768495663366196) (lf 999917870841004088) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 1035951066443415580) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114603743) (lf 8043708269816829296716) (lf 17114603743) (lf 17114603743)) (node (lf 8523849849) (lf 1130525564072607792) (lf 8523849849) (lf 8523849849))) (node (node (lf 1368103) (lf 1035940073407561804) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 1144052852273938476) (lf 14698520779) (lf 14698520779)) (node (lf 108203214782563297027211302) (lf 1144031961552699476) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440943) (lf 8559955859918876213260) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p33607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc1c68452d3951a4aa2963d2ab258e4aa454f86a1258e4b44955862f259a05543ab829d18323ce436786c30eae0d7c1828ccea5a32a7c95586210d9e1b0c96892a902aa0c1414e91fca5a318bc96686a125963ce2967c2ef244d4b360ad80e500f54b2e36786c306b60d74181829d18213ede1ad835d18213ce67db85bb1e714b1e2978a3ca5870cec4ab52b986860cfc49d52ab8d86193435d862d0d460f9c39d4f4181ce01ea54fc6c30d761cf2535c6c30d764ae4955873d153e29ac7a086a10d861aec39f8f4582b60db27a0c6c30d761cfc0ad85090e7a18b43a9864d0d523d047a285af1cd529ae54f86bb0d861cf4316862f0e7e4ae495587530c9a29ac35482a125763d163c092c294d71aec361873d0c5a18bc39f86a114d63736073836c94d71d543a992bb14d61e0453f84ff0b8616f47a2847b1b994b1601f87c9024d2a7e0dc86bb0d861cf4316862f0e7e4ae49558753258a4b1c73585bb153e4b26350836c953f1d5c3a98d6f153e2a7436786c30c9a1aa414e92a91f6e316c0aa8359060a344a963c753153e2a74326850925764aa424386a8a58b06e435d86c30e7a18b439f878125860db2535ca6b14d201ea6e6c5670ad23732961c7552586142472385391c1529fe53e8a7f00f54b0e3aa92c50a724b0a962ca6b14d24aa2961ca3314624aa2960d1c7102d4afe3cf88cb10c54af6022828e8fcb232c3f252bb953a2a7c03d52b98d861aec95bc6270e794ad606e807aa5670dd41dd52b191ce4a5c94752ad853a0db2955c7551caa2e2495585351cd14aae54d8a9925564ab2957c5691b9d4ab63aa8e55171214fc6d652ab8d86195c32686bb09021aa43518435048e18b4070807b0a121cfa954c2a1053e01ea953c68b05154a8619292a10a3d4a96249837d076d4a8e16082bf249547e63a991f8a54320d441d8886a53f1d4c38c868d0eed49ee93d877690df234c437485f911a217a94ec0e900f54a6e41d8834a533206c94bc8bd113d4a562bf91baa5270a7414552338e9e0d6c91952398ba648e2948c6530da214aa947c39f0bf5499e1299266a51b06a414752498eae4922945c47708cd4a261f2807aa50f1f743d0c7a100b546ce3ab865b04ae09648d952858fb64a0e4658822904f222441352818922130a3ccc7990fe949fe33886a2a4fb1d5c3bd527b8d920cba93cc68b0d5122161a88884a4ef22d431f47758d0e1dd2442c7570ece1d943248884a4eb1d9435f8524a49b1d5c36a82bf0582493429652738952466a19bc7570a4e1b5419b527185724902199c75704a60cca937c2530cb949b605e8468880f101c437526b8cde1a24351477b8d0e1dea934c66f0cb9499e1a88757065e1b043378762a4cb1d5c15c832ea4c713ac261450f8eae0ae4198450b8a1601dc28752618eae0cda92fc75702de4912272c47b08d5137e27286c709bd4976344865c880f234c4724403880e100c01545ff8ba617fa92dc71b0ee94966120823d0be5495e2ed85df043d22be3cc88af0c7d495631f8275116223743fe52538eae0cca928c29d06d52216360832e8f2f1e5c442524f91ba21fa926c4090055492e20083fd005548f691e88e4a4930ae419b52478bba177c01552458926160c29652418e4604dc18247938ba618fc45887930ffa226c471827b0bfe11243b947958ba620b441887930f2a1ff444d88b504f649042ff5243860a1b542735241888e18fa91fc5fd0fff1ffc91ec8d3113948ee1278274a37b46f431f5239873e17fa91bc89f117a21c2914c773245209d291ac6510c9a0cba8efd1df0ee548ce1548320a463093c1548328a45f1234260522d89261c8c2c1813709cd48ae45e8800a453200445e88e6a44f0c5c02d88250f4322ec3d0522586ea0ee2911c039047a07640fc42db85b61b0417252218f7a487e46d87d8a43b124c29340fd81fe03f436b521b85660cba90cc2b1060946be39091aea42f131c26686d689b318141ef84d8a42b07640fb81f50dee0b7a909c1d903ed48461228630a41f012c1bd83fb076d116e22d837b076d482e905920d077a0eec22a8375085d48361ec83db085d482e22d91aca4131a3c1fd865c89b3012426c5207846e0c42902c3ff0cb9136611080290775135e26c84d70dad480e02583df00f5029601a80a48fc7236c3f151ff809247fa900c23d0092076411051ff8442005403d51fd809208fc111484b91b2212a8fdc7530e2247e634a8776a3ef1d4433986f30ec518de1f4807a8c6718cc31b91f58d6e0c848f9c8c311a620ba8f8c0f9023d47363aa8571239947be037850ca3db123427584c0a3d71a5c23651e982d205b401551bf89261d548df852d08120ee28f3c8e11055479615d820d0605478e0e3812d0369478609b81b6a36346c429651c58cd647128efd1c9064947062e886e90cca47028eec2b305c5476e2ec85f0a3b31f2c46587b4a3af07941488264a3ab1d541ff852aa3a719dc3b351d1868e07a408890a6a39f1d542498581239b101429251cb8eaa124c2c084050a59472647191c791ba20b28e2c09d04d1470e1538320a38307a42f448618f62236443051bf880a124c29651bd91ba22c28ddc7530ef546e61548326a36f0ae415f8220a36b0dd41ec86ef0729237e47088dea36714ac8d8c499093600aa8d7c5db0d22086c30651ad86f60efa8d5c71d0ef9) (ReplayFast.packedGroup 6 0x1ac00a82e7043a0a94384868106be3bd417b881b103a22f441d880111d63b1454f86a50ac61a245104ef5806e00e401d8ef5225a0b2c85b4ef5806e00e489585e3059642e2779c039007644a48aa85e322a53bc6342860884bf04ec12f8ab51dbb1c4476bc6870eed3b1633c829114d625d44ab835f0406092c13a4a9f8e961dcc1af8a6b12e9097e12f8a210d121a8c23b847b14062a2c2a18a3a84bf097c2b1856b1516296c38a84ff0e75097e12f8a6b8d160a74352425f807617c454c895704be2a94389873c84bf1994008843b00ba019c05f8975002a01ac2fb821f14d6097c4cf89ba84bf01b400b843b00ba17dc1dc8705049619fc3a5803500720d7c1018a232452097c130902c94d701ac02e80150bee087c036801708760ee4382866512ea092c0088067017e19fc3a580390672267c4dd835f0406288c3ca81e92466264c1a789e094471c1433f874b06be080c835912f088e1e4a4cfc7170e79253e01b8039216642b42fc90a28be317642f8489d913a234c42d474785720c0a2f8c6ef0c4e17c209dc13b006a00ec32b84370eaa253c3a38a750a6e28ea3a3c7550a9e1d1a4a8c8bd1125253e50189f10a721d1a3dec95b0f02253a3aec9970f02262a3a3c9eb0a7a28aa09dca9f0c5e29ac95586c30c9a1aec3938a230e8e1aa44cf8a270eba4aa409d873f1e62055428481591dfe3b744a8802f01da1ef479549a98cf217ea3cfc8cb0f3e016a3efc867037a20e43ef482388e64afc02d475d935229ac54f8a230e8e267c32686a90c4218bc30792ab0d9e1b0c35d8727255204ec39f84e90a0a0554284815912a20b84411875706ae1d747c249518bc2195c0fb8029072a10bc97548238d9e1aec17088231e2e3bd47ad80ed005e1ef616582330632208446d87bd022e154c08948238b76034c411895108e6219445d87dd038525461e283cb1eb24acc7ab48238bc217443aa875310460f141e589510596328465e8ca9196e124433c8567256125467788ef306ea0e52411c233006211cc43188cb10461e7c18c805b03d225424d4c43b14d62a7c5118747133e193435486210bc24aac3aa87530d86195c35d829d05424aa439f85050a120ef42c892e513523f4c2208ed7017e008c043839508664baa75fc1c3259613e2513d2cd0e7d283643a87c791b21f1a4e4c50900f526a63aa87531419267e310860f0ba2267a4d2c8dd11821ada4cfc657008a193402584670092011c3aa87530d9e1b0c35d873f060e267c4d28f091e060bac78849a58cae0114326804b08ce1d4c3ab89a5144e27241ad89a905de3e2a4d4c0491ed126964d28049008a26a41778f6f08823afa4d4cf9308823b124d2c04b00923e441778f6c933f13a44e089a9136e267c33c856925de13fc4d28491073e4ac2782c441133d1d1e5358a23153e4aac36186bb0e8e1cfa767c1bd255e1f2a75cc8db0f79298e3ed81c2941b16449728fcc92cf2eb419f8bbc92c31f6c0e247478e8e121c24192ea8e8f1a84310862f0cb219343a385090b7a11ec27f92df2406011c022804905123dc44b08f051e323ae478a826f0892259a4b0c04512c23b3c5068ed692c33dc402386c30d9e0124183864d0cb201141448a63141a3e5c4b08f7e941b12fc5064a63808e1b0c3678049060e193432c804505123df44b08f90941b1d543a98a0d14c615a45244f71809201140238ebf1e063db47b884bf08922832977c9b10f0227023a3c6610e8e4bae7a2875525d64bb6700854f1b3d4bae3aa87530a921e046d14f458a6614f429c8d888e8f1d543a987470d9e1b0c32c864d0eae11dc7a28047008a0124183828925d6299c3c08a7a92c30bbc1378960a5d74bac2998a91150a28644eb89b106ba1a0438283f5049e080c3c952eb92f61e044b752e981da049a972c75325ca374697485590ab615746e852e9a5d2378c2b28e38a5d3159c2b48dcaa5cb1d543a992e51c9e4b9e6e9856b1c4d4b963aa87531d923776718855f1bb93b262b085631b91288e54f862f255619345118ec90d514b8697092e3a5c636a429b8e10a5c714bc2988d90a5c339346d085431c0d487e14b8317250620123d4d21f0f514b7e2848f79890e01ea764c6c30d761cfc96f86590c9a3de41b6815b01ce01ec022804905163b247b4826f12ed4b7e96f8dcd1e8b3d1403d52df8ea61b3c3618757008e012455b89e306160d6c4de52dd8e0a1c3468f52db854e0aa4636481991a6206296cc6e925af234c46186b6901b23744064877919621da96ac7d70f6323643d852d1837a4b2e43b92af91961f6a79ccf39255e38ba79cc5670ad6376a511c6c30d76288c39f4a5fa52e20c2511ca9f0c5e1a8451192ab0ea62adc9668a5f1cee1d5c6bd86cf0d860a8403d8155053a318c79c8305258f0d6468f52b18e16130491b85fa94bf4aac3a98a23156e14249544a23953e1a84310862f0c1e29ac2e892ab0eaa195c32692c70a1213fc9688a5f25521c1c3a386570c9a1d5c02280490096278c55392cb08ce19e43b992b114454b4e46d87a894bf297c95452d18aae4b442b3856914be373c03d80db08d14b462ab8a771c5e01ec2b580db08d2376a963c7550eae4b1c7268d5f14ee4b42963ca9f0c424aac9638e6f25a614140aa8e370ace1c1433c87571ad20a443a386cf0d860a745fa8c53049a0d7491481ff0406)) (q (ReplayFast.packedGroup 6 0x9347c9876f0ed61e044b681cf06da0a4413287f70ff61fd4469883b11c2230c45c882b0d6e18fc193848b0a360fb40af852b12d521760f4825f0cd204ec76e889304963e5c7e982a706ba2174132829120230d5c1b3485d8ba21b943fb88d31122203c42e4fd3849607a42e886690dca1d2401a803b13ca1a043c089d5039e0db414882650fee1fec469883b112222e42f48fcd8c7e0fb420a843713853e5e0f4825f11263e4e01c835722793e2e76e87bc9f0b073c1b64f71840617f2541c78113a9224e95c897f069224fa416c147244d1e663cc882a84c7098c37882b305c9098e02e806b002a01b400b80691ee2087477f8039006a00ec2f88edd1f0a20b4449834912ba265c4c7835f040644ac131902e912700dc01c893912b624ec4aa835f040644ac16690b4905b01740358015043a00d401c803b1f163e4c384882d12ba26344c7868104960d7c2e8820322ba44ac81785e304c217f43ff8274905b01740358015043a00dc01c882d12e22a4c1af8203225642d41659150905b19a40f482a50dca1c2402e806b002a08740348013007220b41af8893059e0bac17690d90ee21e0409c91310af625b2449c5d10e92204440988bd1076224c46485e90d6e12844b4482d807244ac3c08a83040625b441688f095072a0c41689249f2700dc01a803912f2265c54e8aa903d2080c89590a3204624d40bf818721ea441c0cc90d905da44a27c5c037006a24e44ad895506be080c81790b5032623ba7c2c9b312fa26fc4af893d0cc207a4340824b06923e2c7c282649f2344ac137906c9f0b257c02e806b002a0874033801100723e14136827120d61dc43c080bf226215f44d64f8b83d21b8433085d10e921fdc3fd88d31076224445c85e90c7e1e0420a89ad1eda266a7c2c781135a23ec416c1cf10593dfe51887810a9e29f47b689fa8ebb26143ae854f1eda26027bec5d1111e179c307873c8f7b251c3de854f1eda250277fc5db1dfd3dc638b82b906060c1492b821f0c421a1435187430c0e134c286847b076d3dbe40887f9917a1fe27b6c0350076120421c44e58d1213927acc24f23853d2e874901102fe424277fc6210e263bc2762c68908f61aa2511c62111831a14352485d8bd20b4c2568a40905b00dc01a80391eb1200645e885c85cb00dc01c82e084bf097c3108aa50c1e00ec2f88a9900d2019c01b8035007201ac0368ec510021a2c4ab829d23f61aa455a88c1105a264c3788eff05ca26ec8ff834f051a2784498835b225642a4813913902fe0bbc0cd819f21ad20b633c87050e9619942e886e90bce223c448889311c2234c45e882b11321fdc40885fd03fe0a1c124825313c20a9c19d882c91832a948fd8ab50cf21c143a5806900ce00dc01c806b00da07a44c986f11dfe0b6c17089bb23fe0ce41a786c9050e0a344f0873f049248cc1ad85c3106a2a2c41d80bd11d628842b187729003097c3108aa50c1e00ec2f88a990ba200dc02e8015007201ac4ba821f0cfa200451189bb0e1a080c7a5912d214617f444d88dd11823db437882e1056627841ac912a9edb188455289bb0e1a00ec2f88a990ba2264c37482a50d6e128c51d4a239446264c7b4c6f11dfd288e38b897500d6017412f8621002a087c400860f007617c454c85d10dd20c0c15182b913c21d3c12789570cca0cec2f3888f1122224c47088d3117a20ac3fb8811105b0c9c13482d302fe24c2400c25f0c422a9433e860f007617c454c85d1006e00e451189bb0e1a080c2fe889b11ba20b440089930de20b6c17082b306720a8c4f08f5b8e9e093c1ac8320944700ec2f88a990e2e0c0c1588a229d8b4ab47624f59a15244240c390269eaf0b3c78ac893117a2042762c25f0c422a9401b803500ba005401c806b12ea087c78a8ec5007617c454c825f0c1e0db437485d10522255c332824b0bce224446987f704ca3cc619c83689d8b264c3788eff1376080c85190231d8a441a795c2651e33224446987f69e2b097c3108aa512ea19f4307803b0be22a642e8803700723c644c986f11dfe0b6c17089bb06720d3c151870d0406255c4f085fd04961d3c1ac8f149e3300ec2f8880115313c5e2fe8f1594be0c82788c6510d513c2691588309e0747cc35b4eff806e00e415882e084f319f43868203247e09e277ac1e91ea1097e54f825e9d8b061c4984a9f8d7a1b1439e494f84523dca3bac68908f61a8a2fbc1111261097e3ba85f7154a097c3788993147600ec2f88a99006e017400b803900da24c40888a232156253c1c283b914061a2423b86a29447264c400c1e912ad1dd62fb805d002a01ac535821e8bef097c51d86b9007617c454c806900da04ec34286070d4617dc22a847708f60ed43ba8a031516296c2868ab5070a158427591a08bef17dc4dd825f0d721a1430386c100ba005c03683b70e86134c18245f784be1ae402e801500d60b9c4008a8b0bee2a943428ef10d4a0a7410e45f78d7204ec2fb8ab50afe1dd22fbc6f1132600ec2f88a9900ce01ac03482e700da17dc8ff801100ba005c01c8a6b12ea2a7c351847b14452a7e4ba806700d601a4173806d0bee47fc008805d002e00e43448a2394420ee405f8957049619940f48a2290030b9c12f86f113261ae401d85f11532017400a806b027629ac10e8ef1154a200476b8ab4900329ac4ba820300ba) (ReplayFast.packedGroup 6 0x22de01f92e89167174c4d448a986b248c2192c74f064917962e885e4822700bc08945fb8ba617ea0f6c03103d907be01881ee83d700c40f5438980660e221c3c033070d0e2e019838a814700b4051409f805a027a050c02d014104a601f8128824f00fc093412b807e04aa092c03f0249045e0178116815f00f405740b1807a02c2059c03d0165081e02082068413010410442058082081208cc02f023104560178114914f1d3c8dc43a380860e8a1d2c04307490e8602183a0874f010c1d3480991c220221b9c8e106e52266470889890d72384435481591c220523c6c8bb0f19211645d88448fdf22ec3f747ad91761eb2446c8bb1151219645d886490a322ec428478b91961e2a427c8cb114d210e46588428fdb232c3f647cb91961f2a3dfc8cb0f7d20ee465884e903b20ec40e48139076204a3fdc83b0ff521ce446887290d3223443448ad917a49da448c8d311a1203e469880e9117234c44848399072222a424c8391091222641c88ac90fb20e443e48679072219a42ac83910a90abe44482ae9157222445548079112201a3f8c8890fe11f9e44487e68f13236c3c4484191b621023c3c8d90f0d20de46c88368fd323643f446b791921ada42bc8c70d6d20f646286b6901322fc35b463f917218fa3d2c8b70c7d1e8e459863e87af215c1eb4373907a0dca157c809055d016e3d2805a8f3b1e8c02d479b8f3a016a3c8c79b00b5003e3c8800e8f1b1e34007478f8f1e003a3c5c78b001d1e263c4800e91bb0d74340874b02c6093c8ef4835906a20ec475877290ff238c46e887f0a3d0c863a7832086531d3c19443238e9e0c8a193c74f064d1dce3a587728a3f1d3428f45e78ba2179a2f4c5d10bd10dee025837a9dbb1d4c76e4ed78ea63b5a85cc6f105c93bc62ed8ef0918711dc46144a18ce212827b6c6711ed904ee3a8813aa16f012c952477b8ea61dea859c75324b542b607080a4a157176492c509180964892836c75123a541ae3aa9244a0cf1d5490e502d8eae486a22dc04b08b5409e11e921289b3090426c50238112029210ec0490439087e024821e844301241104225809208921ddc04b07750efe02583be8773012c1dc43b780960eda1dec04b0779404602591ac8ef31d4c3bc47778ea61dda3bec7530ef93f8e3a991aa8447012411141f7807207da294c7550a51149e3aa85268a5b1d5429645258eaa1492295c7550a551d963a88764815300d405441e38bbe078a1bfc5dd06fd047e01b811e823700dc08d40bf808a02fa306c5db0c193f4e01b91f08273011c09c40a7806a029a055c0350155047601b811c824300dc09045f38bb217ca305c5db0c1518262ed86088c0f176c30341f5807207d20fec03903f907e601c81f883f700e40fd439380760e4a1c8c03b07210e5601d8394872f00ec1cb432f8eae0cba198c75706610cd63ab83348beb17642fa47678ea21d9a3b1c7510ec51d863a887609ee31d247b845f18cda17c27e6c75525213e5e02492569f2700ec8da47878f0e003a049c0930cb90df61dd85dd06fa1b5a2fec5fd222216d488945fd8b7616e48c440998caa194c04c924688a719e42fe437b88a60dec1dc4f8b808a01241444f7f8cca07a41324f718e9a1d2c7314f178cfa1c143b94a838e0a1c1c71f4a7d94fa158c2b08dce94fb37842b58e3693931c5427087458d7e1cfa3a1c7430d721d124d3c5071391146e28d8b411b2214ec6d0499982aa1cfa4afc5090b95230e34483fb08d122d60c4818d1ff9224e80c8193213120ae28385cc8f7b435482e844121a51dbe023804906151d76833905d02fe3f8a28dc51b0aa214fc703451b96c214dc5bc44a18d1211dc35444458d1211f435442a38e2e098e096830484bf01b4035803900ba00dc033806904be098c53586210a360a8c19c82db11250a8e09d806d00d60174033806904c60a7434586a914d6188428d860f23f6097c3a4803b0be21d7437882e51ed20a8c36486d50e7e1ef433484450cd2019c035806900da47fc8fd829d0d161d243b7824d12aa1284919832711f6057c0b1828d050e0db445a89a689431b842e88749105620bc47088d3111e230c2f2878110ba1c2435b84a1121628b42aa848113d5255644f8934916b196c0d1852c913f154c520476f80da01ac02e806700d2146c8fd829d13ca0db42e18a82888b27644d98a93153a09341ad870d2466174c33c8831106a22f441d8781113e22d44758a7d135218fc3b9847b088a286a3aec06d00d60174033806904c60a7453586212022146e14e868b04a60a1c8ff91b70e2e4924182819906d9098e12f803b0be200dc02e8015007201ac09d82630a361bc41728f6905b60a8c364821d06721cf477f860f0eba3b744aa876f1332257c1ad897893330d741ac89be92ab24f449c8359127d1d763a4875d0ede09341908831117a227c4aa88f10aa625a24aac95513662a4c458c5d3116125562e8885d116224942a98a36916319f43868f7090bb23ec2a989a08edf19a43a48035007627644b1899913b61744370824b040619f438685fd1132226c47088dd111e22c47e685e48ebb255449e8939127e174c33e870d0406093c78b451b8276097c76e851b0eb91dae38b83028a3704ec76e825f007617c428d8f7f1539146e09d825f04c6224c7c581e90ba219a43728edd0e9221744b18979054e))) (q (q (ReplayFast.packedGroup 6 0xdb29f1d3bf27b6141c47988f10a124aa42e1836ca7b723c447993e1090e12149ee81d10b8d2b5e24093db15ad4f862e581d103a64f7e9ee862d0e854f7603d862f0e854f6e2a78adaa43b0fec23b921ca7b31dfc57353d78d0a188435152358e363b5a1a9c66f06a648d29dfd3bf15d615fc2c38ae115be14cc4628ae8a77f4f5c2ba8adf277e2b6a9ebd3d315c11ab695486ab8d5a190435553d58ce2120435148c98ba623229e9c7830f022b9c57493d186a24f3e3768764a79b1b5429091b324c14936296840b249925863cf8960a797497c0b7865b24c14f260b78330a4cb0d4493252098bb648229e3c3ff20d54f162b79066a787101423153c18ade48929dfc5390a5e2b849d8c75f15d14eb6158872306091d7e3af8ab98cde1d9a3afd3bd0de62b8c2e886ed15ce1bd45688adb0d7e4e3c19c875f27620d449d68ab915aa199412681e9277e223c3fa85e704ca183c308829111822b929dfc74f271e479c4048327091e12340af8adf15ba15bc29353bd8cde1d829ddc61b0d0a1a8a9dccaeb276f1a1c94a53b5839214042e550b38d0e42ca9d8c6ff27622b929d9c8af0fe94ec638086fd15ba2bac2bc868ca75f22b441e53ad86aa0d4456882a715a94eae2b9877ca75309140fe53a787ca0e5a9cdc2a510114e3e9c7939aa74b0d543b253a1873e465a9c7d3a115d219cc9c753a38c3a1d029d0c6e315b54e7e3138742a73b048c17c539b95c61b9c56d538fa71e4b945685399873e234a9cbc7530e3a4e5615886d6a727093419053918cee4b929c7c6eb15b54e361268ab8a717076410e5389870210da9c3c6c905b94e1615982dca7071c5c90c538182b214329bfc62f04be01ea9bec62107794dee081810526f54d1e9a38390a6f71ce439b86d6a6f303f49b553778272041408186d6a6eb0e843dcc8550f714dce3488286a6e303b408b44398c82193c21944318872191c21847df81a61f7c238536f857e095c19a536d82260c4441387c2a6d7055c08d53698f8e04929b3c02d019e1e422f5c5eb084e0e4a9b2c6490cb610d29b1d2d109ed4d8637b85f4a69321543e84f17821a0b2c25582e1192d11ae78b846a8fc34d243f0535f870e21243d7535d80ea144a9adc06f0a254d66092800b04094d5e320864f08694d560ad8512a6a70ac43b553518e3a1de2211c7210d22086c3044309884610ac32e430186121b241804149829203b425c8128a69f28242b48a2aa69b116405f534ba52e20f29a4c7e9040d1efe3df87b4a68f143423a83b6a68b00a40fb4107820e1b5a9a1c0ed022907760ee81f8a68317b40fc533f8e6e1344288533d81f6046a99dc5ef0729136e22a84db076d4ce604480a6a66f1f9c3e1533585de0754104533386ea26a430e8394a6634b4c3d9532f86ea0e423e9c0f502ca049c3e587d2a65b1b4c3628306a65710142c2852ca653090c0fc528980764a22993c3d10b6e034c41153258bde0e5a991c55d18794c86248848d1c0d462638084ef0ab21302889d18d231216948894e618e9a1d2c730531f81ea049298ec08301614c6e248848d1c114c6698c8cc70dd6388a98cc6dd0dbe327298bc6d509c1042e085802aa62b093c13b49a987b226a2989c15902414c461608334a61f094c924530d81be02aa985ceb90f914c2606b80aaa60f1a043b9530586a2143a981c25323f21b2493053018cc64afa97fc71725414bf610d830aa5f71c743bb52f98ca2498246cc68111b14bde347871f076a181a97ac1e90dd2179a979c2a525ad4bc61a78368a46b1bd43b148c586a248d44628762a5d71c748fc52e98dfe4b5a972c6f506aa1d8a96fc2bb043d4b2e0f482cea57f0e142f4445187ea1a0c22844038806197290ec68f24394ae637b91daa567183c45852b18e221de2905c6ef24154abe38992a0a5571c5495052a589da130a950c6f10e7d4a6638f8608a5234a6417b528f8ba61c3496b528785660cc27acc6831eb149ee12c9252a4ef094c90d5275a50e06ea931c07900ea145292dc1ff0c1949662469262a4af1bc416f524585520c8a91fc2cf10261ada462c6410c92231291ac6b90d8248d43bb523185660b7a8dfc48d237d48a633a8394a44f022c052522587fe149290ec3b508c5486e1a7902ca42b0de41c8468d8e321a343be521380420b0a905c7130c3a1cf28f9c375076d47c64398856a3bf0fac30351d3848208728e1c3871092016a8dfc4ed098146e633991b78de61d828dac89911990e3e33a838f23b546c64d288e2a2ab19cc8aa51ad804e0ee28d5c28b051a094411051a984a60cba403c79d100e0a5a8c0c61121ab198c86a517f8e621cb48c05107a20e45fa8d0c4750b9145763c487b2a2ab1bcc8ed51538c8e1d82898c70b11ce44c4472429b85360a6403d5131a52e21bc45984c10c1e13a43a1512f8d2a46ea896c6770ec144a638d91f8a2131a4c85951078e5e46a287ac4cb0a2543a6376873ca1b315bc86bc4930a4943561c285e4a1a7093c1944f7d90b621bc2604f59849622b278bc64f08c926a61ba83ba91c31ba47be47938d061e4a3cac6830f29236e3a792a091b31d2c91448d38ba64ac2468c48525bd232e3aa91b08c6b00e490a46338c6a18ca13cc5d304f12326385928e918f1d5493a48c58ea649ea45fc04b241522f602591be88a7174c22948bb8e963c5a45cc74f1eb1) (ReplayFast.packedGroup 6 0x1df423480a51cee37842188a7d07b21ef40c984a920a145660e781c703964f7c2a5854d0a8e381c51d8a3d1b221d541ff90d71bfa530435f86d50d8e1b4424d849926f251dc29493db02da00ac8ac94c38a1a0f9c1f19185814a10c28acc19b0a8e152c2a68d9122b2230c6e251598a8e152c2a68d910abe4564a5e8e2109de441a8acc55f0d8e1b5435f8a3d1476071c0e5915900f64a24a6283e91c4a10bc320877ca2b3352c123824504820b840f18c9b04a20cf461c835722b24612a3bc75507fe530436886c70d7e4de436a90d71bfa28f451d81cf038e072c2ab81a30342161c2c293cd1c4a37146a587070cfe52e4a62807b2986183c123824504820c141708cef19360d6c19e877311ce238c94b91c7119222e470e94771871531e3428606a98b28f40e381cb00f219c423f842f2512530ea5e87831c4152f636386bf0e7552e633894bca7bf52e42a2854316f22d041ff93df0d8e5306295819d0a4952fe1cf861111a54f7e2a2854316820ffc86b89331262073c0e381cb29762e5c3c18b930ce24f7ca5ec50d07ce0f8c21750d78b06435aa5dc5870ef152e65ab8b610a922ccc1ff94bb0b0e52e2a5dc5250d8e1de4a5cc78116c551060769440a96f52dc5c1853916b152de2a0853b1c2152d61e58371087e520a9a1c13d2685135e26b91f2a9671e8443cc87909f152c623589a9292a483c3478468a95f01e403a850ca95b184418c546d8a322d929b4d369103d04261db946d0775041e0848106a91f10fca47456d8b2e14642b654ab879e1e82a54c01b002605641f3807aa94f0f7403d54638106518a3d4c7a9014152961ed8459076d528e42a805aa9434d241d248458e4218c20a4c4ab06e20524422838aa213056c884549f803e02929fcd3f909ed52763028220a93705fca48549987ca0e52a4bc0df014952561ba83d90721524e1f1850ca9230204050548f878a0e82a46c13f1d9e049aa27c8270f9d510609e944f2881522e03f80c301615226313866d0d494a160dd9285062d521e1ee83b6a90b10a40535483897e0e82a40c245240551fe1f385c30a25514e07d9452a8fb004c00d807aa8f7004400c807a81fb03f408d535f878a10fc238400d801a001c20f935f014151e603780730a2951de348828ca8eb269444d85fea8e70f9c22a84cb076d51c600380a0a8df1c5438983baa387010c1b891c2a8db1a3c304546b86ea0e4426889a9076e1c4c23a850a8117022c046865ca8d30f9c0aa84cf0a190e4e2f78392a8cf110c058533b87ca4ceaa32c273015d45ae11e916aa8c71104058546180e201e4053802307213c860178f20a8bf0dc42fc83a2a8bb035c0525109806a037c03d45898b124422970d45d25c14bb63368774a5c34b8497685450a92361aa2ecf4525c1146e28d945d28be154c2a78b36a8bf51745ab85551b0d51762a085390a7a2ccaa2dc5850a49516607782cb0225028e13080a2a87b08b4a1e536389524d8a2f6c5ed2445515e3ce88270621515609f80f51d9e0492a29c159023547be03991eea8a308a40ea81eea89f4c2c08a4a6381a2298aa26c48904ff19c421b4091812209fc05f5221831206f49108114a8970f6423091f28c6f03a431b54498502087c01080be9d4700cc1e687a08317020c057417b9d46062c0bd8e94a88f12e478d5445811e491a967c04700924cb2772cfbf1d4e3e247b38f0f047600b4065814b259d0b1e1638f4d1f060b347724ed1818a3b42a21c13d288303b4092543d85d60c42994d43d1f920f2c7ea494fa882253c7af4f218f421f0408a4ea39e4205e47514f518bb2177c9944ee982b21452164c15101f2046a163c2c91dd20b1c76f42c985920b2c7a85441846a08bc7a4543f806600c47aa543d87a60f3c7e1543b8196034c7565439967a184459d54378032017c0535435810e02fa7e8c3dd1fa150ce1ee8514a8633cec0bb8f22a85f22b44188326a85b055c0904d8d9b1e36343088d8aa857049c50684f6a85303ec08f54278f6202ba3d4c7a9037950968f3880aa847007c05354218bc63ceaa0fc13f024d211642287cca83b007c08e541b96ba18445ad54198d8a1b442ed85dd09c6138422a83b89e7f3cfc396872f1f293cfe7cc87311fad23e647c8f3ea82f17642ef824503f150562ec85dd07293cfe79f85b51e853f462ed85dd09960eea47cc5b90b763f4247ac8f511f201ea478c8f111e601eaa05c0372815504e36286d306093bee7af8efb05963e62a08c189031a3a42793c17d1e4d298e3cf8a62a81f18b435152e78ed23744973540d9e5e3ca41658eda9e4f3c9c0c4818d1df63acca05c0fb0112491aa04c6bd0ec1501e2b3855d1aa150166a785611aad500e3208649051550060aa84d302714ffe0aa84d327fb0f7428853fb86ea0e529fcc84510f14fde2028468a2d707640fa5159a2b209c48a5c273229545668ac826d20ea06a48b55159a2b206a48385189892246229fac1f924460914304432f857e095c19751d38c1a474c30353f38bea09148ed53f1a4be04e29f7c7110eed4fb681f914104c245aa9f5c69f0d3619729f4c047008a06da9f3c16f27cb49349ed53e387fe14a29edc16f27a64982926c6d524994f4e32d825704b2232a9dfd3bf24fa2bac9e98ae10ebe4f6c9ec8ae8a7b74efc47888f327b6141c28492a927c61aac317807b03a6)) (q (ReplayFast.packedGroup 6 0x19ec457554f8aea4f8aaa6c57b026e06c2aa5c029071a4fcaaa4c2bd0055551e0af83268dff1b7437f55458d2e101432e5543872a10c2aa0c21b060554fe0838174aa7b15d4a7d553b8aea4f8ca7d91e89dc73b8c40455398e164b5a8bec88b0f451bfe2e986ff2a1943168be90c488eb0fec23a4fe38d2a3f8a9b0d3612a7217ca952c701254954e61f28390aa6f0fec21a52058ce24812a9acf8729cd4bce38192f2a1f702743358266a06342ec87d817f206154ce33588aca2fb12a4256917ca18b430c25290c4aa63080c660552f87ea147a23ac47508d154b628885c4aa574984328865b0efa1b1c2964425884a10b432e408b8116029aa94c0e10155549e32091018c9e10ba860d10103024302a92c7130c11548e0f8802aaa43022c8564893912606240c68ff48767012c1d9802aa3bf14449fe91deaa3f193c296551d81c6408a9b9c21b26e54bf639092fcaa37025c0448434aa33154429d8da2aa2f011c02281b4aa2b0b7c1649218866f0cdc32d8528aa2745ac30185f2aa2314440aa8300aa1f42ac10f550d8e9a123c4d253e582de15d49f254758e1e174c1cf947510ae0bd443984c4a7e717d49f981f4aa171bf43838dfaaa1319c434483fb1186118ca2e93fb086549b634b926caa0f094c930550587f619c4461945d08694e1e04480a8a70b0acc9c280fb05bd4e16159938503ee01d408d82de9037093c154820305ee09d4915881aa16f1ae49c3502d84a640b222dc423235e0f7c85b845b0a55540e5af8d8f013a2f52a80c60f05221aaa330c6610dc2179aa7fc5270a52126ca7ec40b005553ee24c84090a4953e6344857108d150be3a7942ea523080c94894f78c2222c2a7ad1af08460f7c1db53c189264f02463c7670c8e231aa46c33b2919409604e834720493de62428f78a9e7073c1b55393854e0cec9c954d58dd220c44178951101e179c39782cea91b0a9c126832110621fe47bf829106cd1e4e3a58792a8eb174ca3a537f8c5a4dfa9bec5bd26f90e1e1e6838689af0f6426b51c38786470a910c14524414d1e1ed9346a6db051c9b65327829a4c9a1bec04b06f9501e1ea94d4a80b03d4a464149878e0522997d407280945fe1f0932ea20f45fc8834635847a18d2a77c2a929dd53861e394e08233051c08c4f41808e3d02a2cc14728b1518e06494628147033405154678192519aa2fc3cf28bd51ae1f3946aa893036ca2453b58af64ed2999c3e526654cfe1f5933e86e717541b954db87be536aa6bc24529ad17ae1f485ea88af0f7c22b5341848a4d02a3fc15b28fd51a62de946887270f941c9549d84825272a2dc40528b5232633d88c8a77719b49dd44db87b6136aa13c24303ed114e3828452916f04f445b48b38e0a22ca3a3c7170e8d22a63a788a89007031c14b942710052b569df8ad4a8bb021ca2e538b847a4e2aa78c1572679024606d8090a7f70f649fd543581ae50d28f9c3e3282919161ec91f286f70f6c1bd413b8c8a04ea848c3d92121409e01c9026a9df09341ad8320871f18a41c751b7a92a181a32fc65f29de382c5e98669236e3842a77c66517a553b631386ef133d53ae1f58514a9d3090c0fa54e7934a205c17b53f98b524fe2a72c0e30155538e1f38510a9c312d421f83a0a57307d495c81f6a9bf1bbc2f954dd81b602fc0488092850709541418092a9b718141dc54d9888602ca992c3e52649535e2f781f8a9ab08ec0a7879ea93f527c08d54d381c2408a430c86108e15346328865b08d904661658118a99f393c3bf8e4ca6fb1154265937d0a2552a60ac94a902352d5e8ac8b7116ae15145bc54cd8e2a139aa65c4292929532606e80be8c6f091c31b4095812e025432e4601881e525222bc60108ae0ee2a42c0e32909531606e8488a9871a241fd86710cb94b06a1282d09e83054c7a042fb85520bec9608320a7f30f2c2528419070f4fe41c354bd8dda44b29adc3db07710a36039935a850b0a343288284a9730acc1a7925688571d5421580891f9a022aa5bc6210e8551de1a18b26a45348a421a53df85720c129edc2b923514de614e92a681ff055c08d933d01fe14aa939c6c10609469606f902288cb073c2329159a96e14bc29a853316c111960e7915908ca440e5b88e01094f154c7264465839e071c2328eeb07fe530436384a7234a154ca5d9102a34b0ffca6086c7039e4694a5d8e12a34b073c8d2877f1c1d479633882470d424a2421751a587fe1d14a605103839e2e143a2877f17011d163638744894f3bac1ff84a69dd73bac866cb592103153c59c4eeb8aaa154c6c444a7a1ae129c5ac855529723622253c5530a9e52e459c44658eaa073c0e38a8b1706384454685511b520ffc86b94c11c6e1afc24586d50d8e1b449bc84650aae06740d085870b0a4f3473b8de11ad219fca5c8707094e0c1468444a78e960aa41ad877311ca420477590cd094e4b5a840c1810952440a232c755039e2e0c70885511b520ffca6086d10d8e1afc9bc849909361b5486b8a8d1516071c0e5852927b6066c0b68d690056530c232807b23ca342476b90811cee0d6c93990cea1033b5c46187bd94fa39da232c1cf170615446d4847f00f21b1c0e78e37170615446d48a8d038e072c3de920d085e11949448de1297a39cc276908114fa1de473b5081a102469c22091a48f7b2e0c2a88da90c82) (q (ReplayFast.packedGroup 6 0x42c24f9c68908ee13d49fd842e84330af433792e515721d8419c86bf257e0864a1289f30aa22f024f9c1110dba154497e89f713e6057c1878527091a160c6cb5425857a19bc972855118f9086615e866f0ec21b0435f86b915720ce437e874b0ba21b741ff852b0a4a057c2ab821902220a9c97e90d717ba123427689a510da130c0918304a5fb0a9c12681e9064e50941694219857a19bc3b086bf07fe14942ab852b0d821af435c92e506361d4486b8ca1091a13b4a2d816d034e322c185867f297e32dc34292fd0432096c90252bf8e96174436e891712362b2457d9199049a19940f4848d16ce473c5a5867f21ae0fb41ff88af1672223c95f53059b4a178415e8b710cde4b9465481112b5a355c932930506a2095ca148be52be307ecaf6c1e9068e429aad6cb71057a19bc9728ca90222369436e833d2a8f2f94153824d0cca07a4169881112a21fe42f395e91efe183c7248291118146ce6d282bd2b5a46ccad288851ad546ce15e86dd2b4a19bc5c292e5197a044419e82a717ee09340f495cb05a60ffc896880b0d7e479caa3852a9b4b46ccaf68da52be1580e379912c9b4b0af41a88da52c0346e46b15279853a49e26d2c2bd06aa0ce46d24ef7ab42238c3b94da5857a19bc8dc876116fa2fbc35f8ef707fe15446d24ef7996a0a9c5be8111049a1bf43a586dd0e4e14ac0af9429064e4a6c86b850b1c6612342768ef70d6d57c615e91b91c8d57b615e95a5237239aaad6d5a51c9d566e0b79304a3672ae415e519986760c3a8c1c665100d446605e869724da196c1454807854e0cec9c981e929a918563a585d30cf24eba187c2a7049a1bf43a585d10cca07a441e86b712a21fe4409929b25ea3dfc13482cf0642185430980cd061e0d7440350c98dea1d92239d1e7111d116e1588302857b129cad68a8d15160af46b4957302de46ca15ec4a72b5a569473b86fd0e961b74393831b17060af42858e37091a13b42398cbb054e0cf422d8c5306ba093c8fa445b970632ec0888e37091a1d2c8648de114fa566c260886d134a174c77b8e6f2852116a239c72706360af471b850b17061bf417382c52bda314c1ae91790e5e4674239846506d911ce127835d05221a845fa91990682460c1b191190296034c0e187db0fba4a0c432831100b208b4239856b11b157b61588e37151a2a2c14e868b2be20db46f08a7d038e072caf6867f2b3629ac354860f07d2234c03d86251cdd57fe33f8772abfb0cec8fa55fb8c361a92afcc68307de22baad6c77f094e56b4afbc553170957b63239403034657b215ec723026e486415e51f59f7247d2ab5c3f52ad557d61589240a193161405e91e302420d5c86455f3853a0a12af8c4050b0a57b2af7c66d23b557b6a7d85290a4a05b40b486c70056085610a8302a9fb1b54aa484090a59512615c9553069e49dc90d86b90e420cbc19893850c920b7ca8782c906010ecea7d94fd0a490af691685832bba04dc920804b07ba0c0415d82bd0a2a01d403491e3038e06c40b6954907660ebca24835706c957ae3088452aaa3174caa855e98c224bd2af3c6790bfd554e15c834f24320c0c1649552abcb093c19341f38dee07cc17055e38dba123427687011f4e4b5aaf0c0b50509577e11f9448abbb1c8c24981370b061382aa4c2bb2a91576ea7295290d51575e20295d6abb32ce41c28b7cabaf161429455d58b06419a9b0d52326c1574e8e3957f2379574677595cf9b5257362a88b82ab9736ac2a88b8485c700e401b82e2a36f1a148db52558ba619f41019254ab93183c30d90d51ac507ce0f981f1043d46de30d91b723b5571e05e8284ab8b4e9c1cb83e10d45570e2e88f02ab8305bca8355bf840617faad0c74f238e5682adec0bd118556767e6959d0a5556ee3908ef089eb11dc27a9536ab7308f410f55b58d0256d2128c9d50aae15a469c83fb0d2e0942adbc1b50362023c05f55b58cfe30aaad9cca9197a15a4645526f8d1649ba253d159094e2d5aad8c3e30a29125e35f84e6892b174c1fa955084a3138426f86cd0da2125c24a804b04a156be0888b2682e705cc0b89246ab5b1c74a5d52f398e24bcc66555ab89da2f7246dc16311b556a645c8c52ab4f1af43b155a58e3a3b5aa95c58702de54aaad1c32d0cb9541623b9504ab4355fc4d2559f8c361a9aacec49909360946128865caa6f19c423b9536ab370e641cf91af1cdd566623b83fb086554fe04a953eab2f0ecc8e9538981364e22466c8cd27371c0c9cd52c58f1204f496255958b1e1a32a91c03b007217d29b0d52326c1564e1cf84c0a54b123495255918902563e338958d87fe10d2ac5c54f0aa62d0aac4c3f51159561e3908302ab0b186c21152e98ba64ba28ebd1d70be513d6a2e846689e713cc27a8960ab0752548ed554f82de553aac0c6e30e921234a9c445ba9ea116ca7d557f8c7a1acc190557d880a14a2abdd02705c155e629c855316f555de35f852aaaeb04444cb557382de4922ab8c48d16dd55be1e98470aadb1c4c303556b8d0622b23f7c7ef0fb955a63078422aacf0124025860caacb08143f787ccaac7076410f47a98102032c0bc87a8aac319d48ed486390c6210c1c455398ba654e2aafc7f10f1d094612a825100555576202926caab715d429455598dee0e3aaabc6650bc955562e9867b1159554e31a82daaaa3) (ReplayFast.packedGroup 6 0x44b49028ab90d7e092419c85252466155c417929b2b5a23acaff8dca89bb09441ad82a90dfa1a140e0866f25ca1d3c36e871f101a285c97b83b50b16183c306921d03fe29fc18682f7103a235c39a84e909ba122ca9a4a7f995214dc63e4a17838246e453f4a138dfa070433782510dba233469c8a13142e2f2a53fc6dd0382094433792e5253e1bf4406898b1aa2123c6b1498b86b60aa4ad98c8b2b3632a2406c80d0d0a1c7cab3825106b6070433792e50e4e5854af88583076a0eb4a4a91b71b9a0a7c1509199255229fc4c589f5061a45d28ccc12f038e56da7d8c74f0ba2202435b888f253643549c98bc09bbf1d3c6028ba7196a31f412786650ba20fbc9d74dcd8d0a1a9435486231b9a1222406c685038219bc97282510dba1c9c14e95fb10e620346a8848f1952358e7238b71067a0444aa34d518dfa070433792e504a21b744668d391426285c6458bcb9bbe46645e54d3986b60aa42b4959a919b094415486fd038219bc972874f0dba32a47238b71061a174419e81111012581a439c66f0d0a29ac311880d2c2a57c443942518382094442dced70d724ef2128c21903821b746b58251119a216c6b18d51091a359433c8ccb06be30543a5866f053a275497284a118e234e4152856b28e9216e6b588cd0432332c128835f182a070436e8d57091e359433c85d30e9619bc14e868b13aa1a9435492e508ee584c23792f31a7202b442d856907ea11326b1cccb06be3054af889d58cde0a7434586a50d5202d4b0983e9017a1222466c9d51aae35ac2478219199609441af8c150d221d2c0e086dd0cde0a7446686a525ca57ec3078c711ac617449cd888f094a555c5dc49d58432332c6b5825106be30543a581c10dba27546a8848d09da233634887030cde0a7435292e52bf6183c6388d63061a1744466873493ab08646658d6b04a20d7c60a869103821c9c40696152be20eb4439c66f10e520362c580bd252509466b5874b0432332c38181c10dba19bc9728c71061a0a944ea8d57091e3ec41288d650ba619e440694e72b5e30540ff8d39053a571a7d8cd6b13aa355c10c8ccb038219bc9728c71054a1d2c38187270a16354499795ad09da23948cd85370ee61644694868109420a7460a4251838219bc97289d51aae123c638874b04321b7438f8251182a1a04ad78d390b164bdc90e86230c3634a41cb8d632b920e147d855af8e96332c38185690ee6239497985d12c01094638f868513aa355c24782191996070433792e518e20a94186874b0e061b7414e8a6b2bf61aa43078d6308de1744a8694e72b92205c42c88cf03fe34a417c8735050a1834250812309d202b41cc8d3904a219fc22749d5838219bc10c89d513ae1d44aea8d65101a305414e868b14d61aa41f4961301ba02f424483ff225a567435f81a90a4902d603880b52355203610c8ccb0cde4b9463882a5061a1c0c36e820325220bdc6b1881723ee203419c95af05a1575610c8ccb038219bc9728c71061a1c9caea850b1aa213b48bc55d58d0a086466581c10cde4b94638830d0e4e1c7caf896151a5252548db8d6322eb0e148ba51b78cde1bcc8db55c98432332c152830d0e061b749cd94e7111e07fcae48ef090e71a1414e8a6b0d521814af0848883830864aea96092c3a0704684821910af14e467d41c1abaa5824154960b2c3a1d3c42b853910e506fe0df804f0381587e3368a6aac3b583cb05560d8cf651d2b05c2192c1a0d6c73b835b2bed5826b05960f2c11586e23b927eac17582c6b452938d2e0ed4a689292ac2b1c7c2c1849309ce1374303812f29d5575625395d52c1f161c3bd55d5ac2a0864aea961b2c1e3422b0dc7270a161d3c38182a92c322e0c73b8e372b5a20bcb0e94ef17e9575610c95d52c1b583468455d5ac2a129c15496191cee5754b0d8e6f0ba619e4b1083231062473c6f095f12c3e36a2b0bc7032c2d5886b0e8b82ac37129cb0a96191cee0aa4381961aac3f58145fa561d86822fd2b0dc6850bb6124c3aa95d1239e57541ff92051bc21494124867f0aae20d419456198efe57dab0bc20311621cbc17b55d582be5752b0acd690aa62c9ab09c285048246aaafdc66d2bf558461f48488ac1f0864b0655ad8dba56b2b06c77f1a155826b048d56ac171dfc6b556098a7235a2439c48f253e39bc37f886d253e39bc38192350ef638dc2ab84ed09820e7c2c78de090af4a7c38186dd1c9248d43bd85d31c4e155c24684ed10ae21cc2c784c1073e374ab03c80b05a158163a7824d2a6557c61ff90d6aa670fbca9955ad891a13b47dc92d6ab37123c33f877311c6568419c8766a3031b748c047ff8ffe09ea9e5c241044549360b78583249a4f2aa8ac58727cd0af6349858f2375086615e853b04314e9637a83552a29245e198832f285257c215ec917057a22145934917843214ec48b47a58cca1e9248dc29d0941245e15e8219091e56945c293a515f61b7448d8917157246e419c8b7d061e2b22a84c09502e9509623b9508a74b0af4982c6f527494afe78c8f7ea3670a441b64da586aa47da4fbc1fb23a10c2e0f492f51e2a0b4a10ccda523664c1410c82bd061627dcacd85511a5127deacd8b268617086415e83ff0cee17843938ab925ca44b41a88c710d721afc3608b27177204440f4852b0a4a50a486b81a71aa2142c18584ed2446))))) (q (q (q (ReplayFast.packedGroup 6 0x2fbc3bf887298fb1204355487399620c341ad82a90dba2e6c624887316f12fbe05a877f06b61d2c5f78b7917360fc671782e718920fc42e885d31caa396c33686f70c364bb42f9868523b64e2c322860a989b174c9a588b097df073c5f74bf7a4f219c45f8c5511b412fbe53b8a7517970dbc2bd8bc10a02171a5e0c29f1ef22ec62bd93b50b9613f495443ad8c461c7c34283ad0c0d2e9e24085c897370a74a794a7f86b609449c98b0294271964145438d8cea492c1c6802a93e7154c2a78b1c93ab01bc8cc49af82b20b7a4d6c15102710e361c6842e931719b437b9360922f0c34088833d217d233e1fd89f290e7044419e92c111710c3e187876090af186c3034815861a1bfe088833d05a10fc612782a90e061b7424692d7105e22a40c2832084331a14afd41f995221dfc54641c1823a01d40fc4171901e0b3a05ac219038202d41f88d0916220d443b2835323ee2ec43608c6702e2340a1f8c0b503820864b0c8857136226b4a8a40b5838202d493e81c1016a23142538587016b070444280b482e704441a390c682e3044448b40b5a2b2533c4678219038221cc05a86ff0e061b743bf8a8d151632ec5c18c53061a0a94088835f0d0205c419c82d11022202c94b88df102a1dccb0b82f70aae39bc0ff86850c363bc40b986b907e105ce34285d90eae05bc9e9920482e31dfc629835f19762e0c0b8811f218e0d1c5fa4171858205c419840b584a617643ab866d053a1a2c0b98a6b2a8a57ec3548629016a1222439d4cf0dfe21cc467d5f71ced21ce38181c104321dfc7348cbb061a0a944398c5306be4a4473785db0d0a574465d8e690eae48145fa825703d207ec89c4873970605cc2a88da882e70a740b946ff838218561a782b327911376023804503590fc6336861b179505ce33883ff0eae094c3458f8b050e49bc2ef85db0da60884930806b02e50c3e35f852484a30d04a7741c1838219bc1288ed70d721d82128c251061e233a128c2510dba070418783f12c1e572a1f8d12d10e60ca635c8ed6861f08640e082510dba137418781c1237209441ad82a909ba1bf410c81c1065219bc97286dd0dfe2f0465b8ca9196a31f45d3848f0cca0fc412686148dff09441ad84dd0dfa0704194866f25ca1bfc18689af053a29ac25093a91426123c7238be503d244e237fc2a90dfa1da433792e50dba32dc654898b196a1bfc250889b053a53dc60244dd84320704194866f25ca094436e84dd18ce34145d882a706762c4408889ab2372340a4d5c6110cca0c2a26ec6fd04320704194866f25ca094436e82a906b613744d58a7f23ee0ce44ea87270a161d3c36e8ca1174e1234276824d23e929fe128821903820ca433792e517821c9c2858ca1196e32d453f84ed0c224e9c8ce49ab8e4e1374285825106b60aa437e832903821d3c1ff912d15721afc19c852b0a4a057c2ab8323105e4a6cad688eb1c6a19e43b944dd84a20d6c15486fd0432070419486dd2be226ac8fb833909ba275618689d517de20bc9c988b917352fbe407881905a20bdc0888b7f04062b8226ed1f7067257c41ad82a90cde4b9465b8ba729de20c441792971032585c26e49ab8382094437e95f106b6086419489ab178327544d7c30d055226bc7328bef189a4e4c50bc203105e206417b49af861a0aa48c18bf125222e6a4d5c1c12be20ca433792e5043232dc65a8c7d0c2246044478899116213764ea8c0486534a7c19484dd119f393c29d8b8489bb08640e0929f0652342c38186850cde4b9412886dd0e4e13742858e39091a13b44398c8b1b560aa43a78e6b2b8a17441c288092322223c1ac90d518aa23363078a6a90e719bc9728cbd07fe44b455c91b90d7e0ce4735852b170a2fdc0af860d82224bf226ed29f2be2572a194c1c104a2086436e832909ba0c3e67d848f061d1376128821903820ca436e84dd19ea1234187c66f25ca319c4d589af157246e419c8d03061e2ec226ec66f25ca319c393871f10e630341ae95f1236e2ec48c18d02865307048dc84dd0652358c0e0929f0c1a09441ad82a90dfa1a1433792e50e9e1b746a888cd25ae20bc50b9393119e11dc29b8bc0919f358c0e0866f0d46183c4674a17942e14dc14e84a118f9358e247848d1c4d233e128835b1aa20c3415486fd119e23326a8c7270a1617447dc84ed1c65233e3a786dd2a1a4b5c467882f0e6a4e4cad54a178e4e142c37e8ca119523014ad685670d0223943b9460d8e4e142c128835b0dfa070433786dd0b224b9c8cd84ed1c4e34e46e5432989ba1a142ed81c10cde4b943a8860d080a19741248a170652322e379861b236e544c5e5d5830c150ca6393850b04a20d6c15486fd038219bc3a786dd2b8a0ca4418882f12a256b46cb8e33070a43543969190865309441ad82a9038248cc194833902be1d9435f932a94ff1c9c2858ca118fa32d427683852321285e250881daa6e203615092268c1b137434281c10cde4b94128860d1b9a0a8440686f30c3646dc9dd9513103920366e6829d2b6a0a841ad82a90dfa1b744068a17091a365c7198bdd0cc6201a50bc30d0e4e142c154874f0dba285c7198c4d17de13b412795fc942f0aa4342874f0ba23ec4a73860f03fe1a8c40ec60b07b61222406cca1191612346ef460d8e4e1374285825106b60aa437e86850bb607043a7875107fe) (ReplayFast.packedGroup 6 0xd8c8d088731b15205e8dc8e028ffb19bc1aa833906b62bd45d18c9329de124494d8c9111d6205c762857705220d8c8d0887318ed18ce168878306aa1ff464a870306720aa41ad86330f060b445e98807900e32da3fec35505a20ce41ad870305521d3c3378a3308f63b1493c829117e20c347c392d7105e53bc3fe8ac297e32bd45d18bf110e61bcc8968c7694670ce4154835b0e065684471835505a2205c519849f23722fda519c30d0e060ce4154835b05a21d3c5198bd0902f321c24f8c928d63205c24586b106aa1e0c1688339055232d464a8bd329de2cf465bd1b91c1532d61aa82d106720d6c8e691b9196a2fdc65b8ac3039e15d42e385c9244a4c4ca728892996f19fc168833906b61c0c15494ef167a20c494d960511d6362c64593c11bf132d63a78ba3190e0934a77867f106254cc63b8c97839e31fe2ba8ba6902f0d543c182d106720d6c38182a90e9e19bc40b8c9517a60c34519d4ef105e3e1c96b481786720aa41ad87032b42238c40b835505a21d3c8dc953d0ec21afc36091cd17e20c3417b81ff17ee19fc3b9855714fe0c3c0af865b064620bc40792d7059e17440f28a311466078c8f44bf785a20ce41548bc71b7e2cf4a774bf185521d3c5d18c972b8653ba5b9c3b509cd2cf60f4866529a90b4616886398f0602d21f8c6892c350ece3378a6a85a30b441d983390dba1dfc1ad870305521d3c1f88b79159a2cf424794ef11c620bc96b92e90ba218e45c78b890ee64eec2b4847b16a10fc616883b306722dcc29d87030efe32d463f847b105e2064418929706b60aa43a78bf707e231242bb96171cb648745f84cb586b64914a77816317d531fe29d929b11d60d6c6ed867f0ee6155c0e785c91733120428d4b7385a2245a59ec35b0552471cad094ef091e2b1a24fc67f0ad21dca168c3550dba0ce41ad87030cde0b4423d8ec50eea49e414883630c1e127c3af8681049e48cc418882f253625449159297112223ac98a88b10ee602b42ab88c30b9613a465a873527760c3457f449fa37219bc1ad849e8ffb0d6c92294ef2466058c1278b98893f1a2423d85cd119e4c4caed889285a319bc1aa83b30dba0ce438182a90e9e31fc3fe94ef105e203c4488cb7061a0b4416781e503d22dcc379912d0be6183c30d8735093e4ba459e853716e92dce5a68d3916e532de5798d3915f131fe19c83b306aa0d6c63f924529de48cc0b1824f1732323614e8f8498ff46e433786dd06b61c0c154874f105e4a6c40788eb102a31fc2408c8d0ba24b5c2478c890cfe1dcc2ab8cab839e1722646ccab1a72323263fc2a90e9e31fc96b848f0aa231ea63fc5d1195614dc63f47fd958e34e456043b38efe0ecc3fe4a7f8a4e14a435f915287670aa41ad833906aa0ecc9e2815f064620bc448881910622544a1493c1270e15bc33787610d7e47348dc8703039e171c2e484e9090e29fc65a860f14d656dc397939c996b1b743818735061a2bc486a8afc94ff0d6c44943b38cde1d8435f91cd0d8246e436e835b0e061c9c154874f0aea073c18792250a4e2f0432d815f02d201d4034806106460ecc0fe882f2536078c40c88eb03fe0bdc1868a7f15ee154463c4a7f891a4b5c2e8863914fe3232645c67f14ff15ac3b947fd8ffa3e1240dc9310aa2280a3fec70306721b7440d8a7f10da1ff41ad829106c60a742ba8ba7196e12342768c8b080a11ec34494f908c602b41cc84c10eda4c545ce8ae910e63082645ccb714fe238c1ad82a90d3e322c3b9856b196932de65e8be0996b2f344398d8099172db45a8848d0ad63bda53fc35b0552471cad094ef091a2f8240ac6dd0552205248bc31b06ad206e0e7881a90e709346ef825090374f042b78f852a2e0a7414f82a110e611ec2429199103601ea439d3b51762206e6b189568d3f1a0464542678efe21cc05a82670d3e073ca7982910aea2e9ca94881b061a1c0c36e8a7f122e0cf4a149035221a05e487f4a7f85521d2c5b68acd091a29fc19d882f1f024b5a40dccb716051a7e1338873016a32d41ad829d05224f042b784930e061b7440d869f196f320c5d5866b013a093465b8a7e90370a74148835b0e062c0c6a88ae9061a140409786811036138438f8b8e8d3f0c3448b869f024122f6323864f0d491a7e2b78493055201dc280812f09be138438f88bd02be1a7c41788a906461bfe19e8c068d3f0aa4407881905ee1bfca988c0684cf21cc05a87270d3e32d42ba81cf135e099c5e185511599099e39381cf0aea2f0414887270aea073c4d78cbd091a2e6c126835b05521d2c38186dd1cca09441a08831105e18cc3fc95e325ae099c0ac8f33030e3b9a732c077052232f4126835b0e960b9c5748b410cd639940ac82db271654f42e4847b0d421a6c5a883b707de182c92a8b8e9ccb172c23d86a116a215ac8834cbd849a2db465e8d9a9bbf1e6487d49afa44a2f042e386bf0daa26ba6e6c67124f12f062e394e30b911a7e43980b5092615bc9e08cb51b9a073c14f895912ae1a7c5e04dcda78215bc249829f0d3e358e0e7824d05223544128834110621fe487d8a0514062f026a8c1cf126224cc5e0469f80ee140409793b509c2137c23d86a10d3e1ae438f90b7292a476c9a283b8997b19ac04e8251196f0d043cc8266996b53cc05a4c8b8cfe30b2439c87317df1dfc6af4873816a)) (q (ReplayFast.packedGroup 6 0x57c53f4ad18e3247e2439cdcd10e64edc5684dcd90b62b4263fc6b9189b15fc3bc4ad182e2099c5688da30aa22dea568c53702e2099ca8c8b4291af007c05f487382e24b8240ac3e7091105c60b88df902e221cc40a80b50ef6161c6e6885b02e121ce40a8c4c90db093c9c64815a76e05c663f81709017120421a843126ae0ff4a4c93d482e321b418686dd04ce1c0c5688171016a13c44398b97067a2054338880b1026479c46b88b30e6a2334631487390da0c3436e82670e060aa43a7854716f657c4ab8887282e32b44436830d0dba099c381872705521d3c0e78171172e398c0888815278215d44058bc11c8a171c0ac848d1dc505c643682671cca46e472b8bed02e20d6417b8c4a9ccb15d47784873a37221cc55c4ad18e9e21b4381853b091e0c3436e826705522e5c83691b910e70ce45c58acf0ba221ca436cad11bf221b2568c86d135e099c2a98b0490db26bc36e870305521d3c5688e651cd602d427892352c1e21b2778c3ff0cee0c3a436d29f195a327c2e9848d0ef626942ab858f10da564c6444e6b8afe1de435c86c7225a48946584e6595a226bc36e82670e060aa43a78cc9196641b4af8912d23720ce465386bf197e12348ea85d102be1adc94d88a7049a2eb2568cad1189b14bc05a4ad19cca123c4d7857f0d1a44bc29d86dd0e060aa43a78aff15a2174c1018c4d06b21cbca734e65935e099c29d8b049c07120435449af935e1e1405a93b718fd37e63c28ddfa76e02d263fc785016a099c0e78c7f2af1362e1a18ace8c7b220444392d7253618f419349af935e02d46c593910a5e1dec2c38dcd8a8e2de26c5c9af016a099c9c88d638a8e2e5a4d7d3b727221b7413387030e4e0aa43a78b97156a2adc0e7853b1cc64f042ba953b27c648944d78bc10b8e0ad40af86bf09160ce40ac82e117fe07c41268e7f2b86229a6a8c6710d4647943544d3988ee118a65eccbd0aa2153c5814cbd95e2154c6414c7b98f614dc2a88af898f731ec29d8af0996f32dc2a9854f166932de5b685511b3532d62b9922499570554adb4c7786762ffa5fbce2f0a762db25f8cb970a76398a5ebc69525292f160af955a974719cca9147998f3247125cdc06f091118366d78bc50c1a32125b9c0bd23d528ce30783b292930d6460447ff84061ffca7b494581061f4a3c7c8ab0f1d22ce1548f5a90e707a491f45798af242ca419c24f0641206638f8b72902f13bc6fe48078cfe54ca3fec6852b3d100e34484028fc3050ca15476d83b2535a358c5d10cc6197e3a78681049e22b20b8c6db05520c340f49393067605c441744118a220c8e338848107d60f8c88093d485a3011c0978f7884cf197c3bf878304ce09e605a8e1084cf197c3bf835b0646099c20884810ce249e457482d10d1212843ba82910c1e15f423a80ad04f2509430d8b8e85a3093c340877f0cbe2de41ad870305521d3c1688b5111ce239447183f5252e2064b0b8b8f27762e2456685d10cca46f2208c77f0cbe0c8c1338b79168214dc5b042778db6198c2f342678646197c3bf878304ee0c6c28b826716c10c8e19183410cbe1dfc35884110a762f5a358c3230682197c3bf878304ee0c6c28b826717ad0c8e191865f0efe1e0c13b835b0e060aa418d8b610dba099c24785172b42238c0e782d10aef11ec2be85c886471db4240867124f209dc3bf865f06461ac494d88eb06b61c0c208853b0aed1ac61ad92452466058c12786b08edb0c8c32f851a8823197c3bf878304ee0c6c1338e0686471e0c32f82770636145c133877f06b61c0c19193c1090219c46fe927918721a041279233253623ac64587731b8a155ca8243238efe197c3c182770636145c133870317ae36443a7824d29de0c8c3358873013a20c46e282910ff210142b8868908f64714a7c846303ca5174a4a93ed1d4240ec81c876d082222b22bbce071872127c46e8dc50aae15da358cb9b1891197e55c82778f0609da31dd29b11d620cc3cb84910ace1dcc31d851e85ef12046e642d196a2127c5bc427785ee0b4419c835b0e061dfc7088bd729de4a6c47582771c0e127c6e286338afa15de23d8caa84ef0ce4168877f05ee2f5ca778831252e2d8438183231b8a1a242b8847b080a118c1cc82770db61ca470b88b32776387213bc2f70efe0b44381833917ae2d841918dc508f61a242b893f729de20bc4488831245609341ad8577015a11ec0e780bd0b9630e4274868104ee540439a45778efe0bdc1688689080a118c1cc833917ae53bc4189297105e1c0c154874f0e5e22cc70e93bb1c2e174496b848b0a490c8ea77929b11d620c41ad867f191637f49e08d912c0a21cc2e885d30522385c10c8e1c85f307543f081ee85ef0bdc36c93bc85ef0b443c183550d620bdc64a835b17a6197c40342f78c660b4419c835b0e060aa433787fd061a0be45e88ac3128a25240b18323105e4a6c4078819112223ac16782f7093e08a45e3847b1d8a1dd41b1860f22ee443c993873485f31c0c16886330ffa0c34337848b06aa1d4419c835b0ed21c9c154831b05ce53bc417929b167a203c40c889111d60b3c17c81e50246205c248849f1466176437985f30bea44b4307861b0c52525439a839109d2009c01482c30dae1c9426f85570aee1dcc33c8dc094670aa419c94ef167a19bc1688bf716b637e476285770522) (q (ReplayFast.packedGroup 6 0x35946b95177a52e2544a7b918119b935ce0e78d73154a2a9c5e54d65a41215ec91581cf0dea1ae434295671aca280c5e58d309acb1a1413d86fd0d021dcc47389510c1a1bdc35c83851eae183c8bb860698ff1a0437e85d104ce0d7466e8cf90ee6198c47389510cbe46047ab83ef1a2e183c97b8ce6965748ac9048c8d04f61bf437a86c10d724904a24845b1f0a07fc14886f1246e2cac63f8d5296571bd4306827b2412323491586c128921ae490c81230de248dc340845b03fe1dbc37e92a510e221bc94b88e52bd61dcc1ae89e11aca35b4595523798421544574522ba412323413d86f524561dfc61c522ba41209ec37e86f50d7248aca24845b1f0a07fc148877f1a9631fe1ae8c7ea45709ec37a86c124552f2e1a78bcaa4571dfc67782671a96487681c851aa41347d413d86f50de248163c18e1099d3099c67451f58c7209ea8f5c4f10169476e6108537189147163328f58a3631a149ea4fb1a7822c8a63fc24f11b11bc63bf827a880f31042118cf884f709ec20387810de20ca47118c7f04f5101e3788fb1080e385c13d50c78dee15f4a1244078d7e475c20386f11c0a09ec2a98b76982f1b04920440784f61bc42034c0f981e0d6c60b4fb184f61bc470a4e81849646f270ace1516be15546c74e179c1e154c5c04d1b8cb611741474447849e55aa203c5390a822d7a13dc6f50de209ec1948e8684f71bc437a86b9080e317c13d835f06ba346caa98d7684f71bc437a8e2104f6385c72f427b8de21bd471091c50dee09ec2c2942484f70ffc37886f51f6235dc2038c5f0d02431c3a58e210c1a174435c8def2a9e497c7398e4114fa2fec2758707091a322c33288e711ca22b4915886f09820e641cf84471d0209ec342925a9f631bd4378840718be431c71086c10d7e1ae47d88d1b248248641818e41024607fc8d885670ad6476c72f51b18e0e1a043b988d911ca0a444378f8524b239ca7d8c6f50de2388435f8fb11bde46c4247945b1cbd46c615487090dea1bc42038c5f0e9618342e886d90d7e4b5c41788a902be4cac72f816317253ec615487090e961bd43788e210c1a174436c8fb11c8212348d88c8a9f631c2437a86f1080e317c3408e210c1a1b647d88773093e158c72f8e73278247166d9855117253ec615487090ba2239c47191c72a1a22a472f815f20d60fb41ff86b11b65101e37a86f11c421b0435f91c523d637bc33f91f51cbe475c7398563080e3ec464587731c821c249208d1a9f631bc437a91eb1bde1afc8e286b91c4249dc6bb91f51cbe475c73985630d820d6c68d8d7108b6490490c8e8103fe39045418123073e496491b8fb0880f1bd437886b924ee35dc8f58def0cfe1b0447388e3252e471c203835b1a3635c422d92411d0207fc7208a832471101e37a86f124ee35dc5fd84071a3609445c951f58a5e0bdc73951eb923647128f2c47b1ded471637886f51b66388464691c4a3b7516c6f744078dea1bc471086c10d7235c49209219191a3a047208a83024639cc33c856124b2101c3b951c58a8639ca863c6f50de22fec126824b1aee49dc62f4f038e960aa47819232a0730d3c9e44e7d89d6390270bc53b172538562a78553167d31fe2a98b948c1b183437b8c7f0de22e1c2a98e1498ff31fc37b860d06521dfc70c4ddf8d16431a6b8c6c10d7255026b6c6850de21b0435c81cf0aea49041b68263053e4aa47bc86231ae2172a63fcc7f0c1a1bdc6b68553171531fe63f8dde9bd30d3c1984d758d0e4eaa6b6c77f0c1931fe3c2860c9537133c285460d8dee1bd435c860d1dae39fa306c6f70de21bd473e8e170c721bd437b86f11cfa385c63f8a9b1ada18346888e7f17121b0435f86b908b6486492081ff024638f429d8e551aea15ac6f484052656069481c4d75a54a21c49158f8505220a7462c868106ba48ea54dc6f50dee2e2454d8a991c2e4f9429d8e549ae34ff43034d659abe352c29b8d309ab7118c1ee83ba9a8f10145b94d2d9656356c8e28d46965735d46b28d711cca34b459585511a8d35d66a38547165535c66b991db1aca35d46b991db1aca1e1476e8d70a3b7351c8ed85391ab5476e6a38575039e2e9c2a78d2c83e707cc18151d78aea48928e2c53b165535d63c08d74934b0a9437589a4a36f056c03d83dd07ce11aa8d0c021004a05d28cec68f0d721aec3049209233308fc0ef827d0439464e3e587ed26b1464603f80aea2ef4fec8c951758cde44e63768760a21f40540c99094a21b0fec23b842ea1ff19c4a8386d3254643fa883c66d0432186c8eb4e038ce2380a17cc22905f1440633295e8892b1d3424a50ff8eae49ba86ac6752a95431e3aa9204a07311eca7c5035819253623fec66d0ff9322e3838c8a9f731b9c9804fb18e0a579a7adc6712b313d5e37390d49def1614aae4ee38cca4bd26fcc66525ea07a47ab48738ce21a920b8c8731bf205c4133958a9cd7310462e839f185937e659e8873ac1e21ca6e6d5b701b606d259ec60d167a151c05a4b3d84ce05c405a854316851836133860d172e05c42a88db68c1b21cc9828ab906722cf48dc81710dba099c2ba8a7f02be154430648b5916a427c0c9901e967b21cc8dc826705522e2c5828acf167a09342ba8dcd064d285e1548a17116515ce2b98df90ec20c3c35c864f275537e62b986410c8e4eac36385249b9b) (ReplayFast.packedGroup 6 0x2c270bd15321b11bd60b7952b0d921b5437a4e0f8b1606c26f4c2ef0411377602594a685670acc6f443af892610141d7482d846e487a2f4c8e3238e239440788e70ff22544332824d054e0cec37481e91dc648cc13282cf0c720b4c2f483cf047220b26d3c67d04e918ee383863a9acf07fc1804cb9813a40fa5f9c4912a5d2e06822859f208d05ce70b8e731b4e44b46ee8e4b1b4e385c7398b8102e6359c35f86d904f61bcc8ea8cb91cce383c0af833d02224bf45f94da79702369c2a88e0e9ceb0f6c1dd4e6d8e1639d26b6d1e71165341e3828772942f1c3450b4c51a72647246454a898bb6176431849f792a23b8a3d2c71d27490cce2e8874f049a1e9213ac3591166080c784827482e705cc6b692870665143e360833086672a2465c81731ada0ccc628850f1a0e39b4101936f044a27dc5f98f5922ad40b612281f695132a2473381731ada4dbc4fb8bf30662494c36482b30ca24fd465c81e9227a3d661a38b80951305cc6b6850f06662a24543833105664dbc19892530d821b2416086490ca209649f991d306ea00aa6b6c3511ad920d615f825724c105ce0b988349bbb37745c0417382e62e026b9c1e91ea505ce2a08e731ae627dc5f98351272232e4707942902e539d633d92389adb385c73949f7970227dc6b68e7293ef0d444628e7513ee31441af8d0705724f245c08e4b1bbb14ec70749f786a20cbc5448a8704a640b48d483330d820b040b5816f170200ac72589f71ae714fc6d349f7970232e45f990d51c1e35cc4fb8e669ae7047ca1493109adb154c7074089811200aa41ac16f1c951abe35a86af06ba20d48694d65a3d639d42758e429ac706c404781b485cb09ec1724d3b9ba237720f9c2b104f6486422d82c903e655ea69cc67b297d184e1fd8d388bcb33e40b88d5287070e0c30985e48edf1a1c93f46f5aa3e1df2174c54d16ad09ee194876f05d21bd4712827b1a76364c3c28e1316c61afc2a091d71c1134ee17486f50ede2cf659e8e2499cf1a148e94ccf8ba2471263fc1db04b5305e338848107fe10ba3b7c27b0ede02d43c2827b0ede02d417486f51ac51dbe17486f50d7e305c63f8e6323ae1dbc6db4c7f8dea305c174853b172d305e60b86bf23ae0ba4abc4c1785d2562a3b7c2e90dea153c3b74b3d8aaa2d8a40cc55f16a51ffe6bd8b3d1a3d1dbe2a88b968c1b191c32786a2875f1a3c1da8819034a11b2174c7ff075e0ba42ab827b0dea1afc60b877f244a18346c0855116a1183613d83af0f0602d43ff86bf05d2155c91287710efe1b0481c86f50c1a34c42a88b2e8c1b3234174856b0ffe1afc2ab9225075e09ec37e860d0dea1b0435c826718fe490422d876f1b36296c62081ff0cc60fbc6b6824f0f2638fa63fcb190aa2337260bc7ff0d7e516a5f7cd5f04ce33fa3ffc27b0efe09ec1d782e917de157405a85690ffe099c37a8c7f182e18cc6734c7f84f60ebc1748bef0aba02d437a86331e712fbe13d87ff04ce0ebc17486f50d8233fc9208e2f0ac215ac63f80b48fff0ba413d86f50ffe48240e78bef0ad21dfc2bb8d3a98ff073c2bb8dda8fff0d3c90486f1839e0da21d7c27b0f0609ec3bf86f104f61bd43608c7f19de099c6a583af2072381a1d7c6f504f633bc1338d4b069e30e41af8681147a28ec17485570c1a1b0435c85690ace37146fe8de924360cbc0b3816b04921944acb802b1c3a0ebc3ff80ad29a131fe37a82e90d8231fc7038567248237f263fc6f505d21b0435f92411bfa15aca2d8dc48de31bd43788c8d1c2123566a1826719d90ba613d877f05d11bde0b791d48c7309a4066826485d31bdc27486390dea0ba413d87831c22073c24085cc8def18e437a88d51c0e1bdc6e282e904f61bf436086b90f06384417b8c391656352c133835d19de127c920921911ca37f4091886f25012cae0e792f091ab18e4174827b0dea1afc8eb92048def0ba431c827b0dea431c902463985d209ec37a86f711aa2cac6ed90c70c71233e33888ce979734ec1338ce696571afc17491d723e9235637b827b0c720ba437a86bf23ae073c2408a7514ee23545958e2e91ab1afc17491d70dea0bdc6248a7714ea120433f867104f61bf43a5860d0db21b0435c84ed091a52fc72d86852362188c701860f17d60a849548bcb10e2235447392a50e6a1dcc176826319fd2f2e33285d10db21af435d89511eb2555c1f683810cba489c2194b2b97623e1237bc2e90dee09ec37a853b0a5e02d48638b508def145c174827b0dea1bdc232852f016a12042e4857b17ed1bde306827b09da123c33f94bf05d21bdc37a86bd0d7614ec29780b5171e1a1433888919c065484405465f8a86151c5a042e984f61dfc595922b2412323413d86f50d820ba46088267183240e48ed42e9965648ac904827b0dfa18342e886f50d7e1a04174826706ba33743b986630a6e239c67f865f0aea0fb429242e9a4562f2c246827b09da1a0459586fd0e9618342e886f50db21b0435c8c7f06be1dcc47388e522ee21bc44892d7098646fc17483990e6a183c66794c71a59333e37a86c1243931fe6678cdd207214dc67f4bcb965648ac90481cf04f6183437a8c7f1aca0d7c66789bb137a2f2c67c4d658dea183413d922b165631fc3608d651b36354c29b90391c5d359637a860d04f648ac59586fd0d021dcc47391772412)))) (q (q (ReplayFast.packedGroup 6 0x34724ccc64b0c860db44cc86a90d8a1af439f815b0e7a49bc4df89c101ce27324ccd26f06da0d9c32586431a3a1a9435483e922ee01d412289991d0625ec68f8785039e342a741cf4d0e623d724ccc5c30a290cd6937864b0caa190c1438c770d4909d693785d904ea344c36286bd066a266439e860f1d063bb41aa8351176a31bc92f8cd09ddb09d419a89990d8a1af439f873d24de26fc4e0864b0c86347c354862f11a2342c2a28cf09d071b1435e873d0e7e49bc4e086430ec60dbc0ad864b0c861aa4073937e93330cd493785d904ea344c32586d30c861af44cc87631a3e1a943549177048a0b745da8ef518dd266693782751a3a0cd4325864313321aa24bdd26f0bb225ec68949999332347c3c28d0b0902337c2a78cf0933349bc2ec82751a260d541a88bb518de460c668497b86aa2ed40f48c6e866b09d493783351332347219ac275058e0d8c79b926f137e270436286bd0e7a1cfc350824705423ed44d385bb1a150b1e93789bf13821b1436985d90bbe1af419a873d0e7e091c31682a100f607dc0ac82dd058e31ba19ad26f0d7a190c3b18d1f0bb634642ec8d130da6177c68e86111f520a7c5da81f706920b74637427584ea0cd44bd8999053a31824cccf890e5e3eba4bdd26f066a397413a86c50d7a3a0c4bd89791f123d9c39e82ef0c5a4aa44cc8f0e9d070a7419a4e5d8bb6177c11f82209b17362c024864b0caa4af46c5c6d325d1306e1728996866b0cd493788cd183532fe01b85df0bba023c07d802a9837192c32a828718ee3efa466c64311990cd613a833518c6306c62a854d15d5306e13a8aeb04ea0cd4631897912f6177c2a08555189654ec6114c09939a48aa19ac33506aa30225cfcb9f18b530267c482751836302493786c50c96195465f90e9198731dc9454cbfa4de192c32a85d90bb632fc6638fbf1f5e31dc1434c1b8bbe17640fd926f0bb63bb47e98f0f05de3d9c1128c1b18ef176c2ef82410441306e3218a6a866b3e7419a82750da6487c60d91a912cd306e6318c0906962baa4b3c9671af631dc664433584ea1af43218cc3066a0d141a0876317fd0cd66c583351835362e35e86d30c8646a45de87632501330e3698cc3166246a45754d738c964a42661cd8b0d7a190c3b18b96955707a47a6427584ea09ac66182031555330e2ed85df24de4bb213ac2750bb6177c937826b044a4c547b34bf9a816017c8114aab8bb6176473d86550bbe486c6618bf903f635ca13ace830552176c2ef926f04d6089413a8339106620c494b88b11cba3a145558f669cbb190c97293449557176c5548aab0bbe177472e91e91f99397693785db1cba14e4949427586ce1af432187631d06093c18d85db0bbe49bc13582250da6176414891f505ba4d1433e820304ea48747a453458bb2176c73d8bf924be330a7d7cf891f7e1cc492a83eb1f753ea67c18faf0e6249541f58fa8a5db08947b34e838bb6177c937826b044a3d9c36286bd0c1e1cf4135926f0bb63a0c0b892eca64f0d6498acd2d0406306a79ed281159d1ffe3ff8e249d073a0c68e820318c13cb679e8f2d0bf23d1a980d30116c62e5c2a28b84a6034c04988ce130aa639da980c54d25ef151c71252f587723f02979cea91d5e12ac74852ed8bb2176c9128e18a5d34ad4a8343358caa1b4c2ec85df0d7a4e1419a52c193822aac101897aa56b059c0b592469293252463a52939c3e080c67852918caa0a1a945c29d050d4a1e62d8c09173f07a45cf5281a50235ec1a68b30a5030d0c1a08b96a4df49bc36286d3246e0db418191d3240949fe3fd8268a4df192c32192370d49497e77184732725496e070947b014949661f59255848e2a22929c6430c961a8a20ecea9083a3f0a90ec967243a33224b3c96706920d0c63a524b8482087a922c3eb15113d4e2ed85df053e0a7410f4eed9ea63e241658eeca47f192c32186a8a4771b1435e873ea473176c2ee84d3077548de36286d3053e0a747cb8302a457192c32186a49deb0d2477a52259c3e18447114f29a8423ca290fc6432b4d487673f81e917fd4826165936c859f0a9c19f82cea40b09047cb51f58bb2177ca1351d38c9619548e99412a3b70a9c374824d03d23dfc7b782cea3af0404a2251d3833e0a2a725ce4b02e54716aba893493af275c4ad51bf95622ad43c28a8ea2ef0fa45444cbf998e32fc3088cc2a2a72e545c586111721431e1f386aaa0731e0c05a877f1c21392e05a8e1284b309640b5924896af0f9c95a42e985d245645ab8e178a8e381a4f3c0b502e5277e3c189d293af01a40338037007201b449a89972576474452049d3816a28b24e6c62d0c5e01ea4e2c9e713be275c81c90c71c96271470b89d2938b279c81c90c71c9644b44e289cc9c971ae435f8e4a938b14dc4e249e793c624042a989cc93bf454c4f387810f06278c8ba89dea2bb124c91251538b2640e403080652562145289ec06500c2143286ac689009601141fd928aa07340e44eb806100ca14344e685830a5e274a81cd03913a615bc863c06100ca14444e6917513c6154c4805039939a14ec4804f5987ba0f9c2314b73a4da39d45b94f09a9f647a4a7f4e818c4255b2395c6691d011ca6394872b2c191ca633d839f11a61ca4b064e7380725202733c3dd2802134c01383b6918f0d444634e4b808e012c27340b1a2ba) (ReplayFast.packedGroup 6 0x26479180ef1f1a051c07881130f86209c08c8bb483cf026479180ef1f1a051c07881130f86209c08c81e708c63dac72e82e70621079e2e78f5501323c8c0778f8d028e03c408987c10f5a3dec0f38ea904c20e0a0f3cf7b0b9e3d5407380991e4603bc7c6814701e2044c3e188270f821eec08c846f005e192c2ec85db157623dc57f8afd29ca5174052866103ce3b2c03e842b0f0e031c57c83f915ea1e8428e84a907360dcc1eb46619f1a051ca5645cf81323c8c0778f8d028e03c408987c3104e0464a0b8fc90e5e0c621c1c081019a027a078c0f11f1902667c6809901e70b14078c2cb01e63d5204cc0f11e760e0c75485cf1f1a051c36286d30e063b2c0cc83051f66198404c470381e2066c79d45cf8186066c765438381e23cec073902281e303c406880cb122e3dea078cf8d028e03c40dd4119847608dc47c40f19f1a051c0178e8b0b9e17642ed87d90fb63ae494180f11eaa47d47bd823701e60b140898319000a1c9c397879f1f920f0490840f38bb2177c0fd40f18fb64a0c3ec87e31d72051c01782330596046408983190622001400580f301e21c0c36e879f03d607bc4048665111e0e0a4e0c5d90bbe40b24dbc6c50c963ecc0ce88cc922f534c75444f389e652ca47ccf7b0d423f22365cfc301aa03240678bbd1ef50a3e1e086c50da61b2c2ed86bd1f8a0f1ca0c828e9047034c0de47bf9eaa47d47bd422f808208bc3cd40999d9602648c887bf0225081677782e71cba3dac36985db0d7a08148fa82031eaa0b841658afe88c7270447c81ff0d8a1b4c35e91f508c6208c39e891706063f2432586430bb626e468a85f91f821a8c1ed92a890473d5436286d30d7a056c0ab81530e823bbc170932d059631aa231c2470d8a1af4231807700d201845138a8888c7192c329846318b61a84022804b259e3f0c76584671e0a3f02231cc6f23ea3d540ea943f01ca0814135822d0c96194c03683e907be0fac7e18fc11f8a16d44db8ea9104603247658087017e068c231482380821e74a5988230fe231d24dbc04126ce26dc3f494b3104631d61cf820898b7091c07286430d7a316c5444c6f848e039436286430d7a0f04544873f0d42056c7e183c51f82012c62dd37f06c61d8a4dbc0cf01863f0c76580450c6d08164db89c118b623e411685d90bbe0c5c40f87e9040a0754a138f5498b7052c0a08f3b1e26304e07c936a977b3aa43fb8eca936f47d44e089b6976b23e418c4b9f8c223f22555d2391f8127061758fb2936f3bbc0a3822d1eaa075416582050fd2266640f831092f70d8c7d048f991f22526393925507d61cc47e249178bb6019402592cf136e49547e085f91f9123e63978fc88fef021c856428f86fa3f0204cc64b0caa02641478e5d051502667658fb30cc201fc06187f70f6a1fb400585db0bbe08947b580991e260bd4102822d1f190266075809b008e23e4791809901de00dc77748f99f661b1432581a7119b3f1c3be877104e919862ed85df04d609cc33047f78bb6177c057946504d619861128f6a86cb03140688ec0858f192c3218f53058e481435242c7858e190c5359279066b09048bb42c7853a1b1435e873d18ee474c1b642758bb6177c937894906ca09d44e0822118ee01ac6c5897a84eb0d944a48335058e09d432586550da607fc17a82eb051e23e478381a524c10d964a482c704ea49bc1b281ff133223343fb4365866a198418d8275058e259c93789c11cba192c4a486550516245c1b28f83033e0bb478649178cc20cd448b49c1929249bc4cc88cd1ee525262ef83350bb207ec163827524de176c1128aab1e92270418d8359173e2522555c5df066a17640fd82c704ea0bac7a692870bb649bc96082c704ea195436993270406498455492b49383176c2ef926f044a0cd42ec81fb058e09d432a86d31ec63d241768f01008e27049308fd3256a3b841658996938325244e081e9177927066b7835918b525ee9378275066a25ec1638c75119a2aaa4bdc64b0caa176c9008f51050d0cd619a91f50c96190c35285df066a1764816433584ea176c2ef926f066a089436982c70d7a0b844bd8f6305ea0b24783497b8d7a1b4c17085db0bbe49bc19a8225058e09d417682eb05923c0219ac29d0669198632192e504ea0b1c4bd866106b249bc2ec85db0bbe07ec4e0822512922e7c7a682eb1e9127064e085df0bb207ec163827524de23344cc8aab9f323bec1768fd31e352706163897b0cc21af493786c513321cf46638171193926663258655198525ee35e864306a21d8a330c6bd0c861d8c163827524de17642ed85df1ade2ef44bd82eb06aa07ec63a81e90cc23d24466822492f7190c97288f9977a17646b785df03f62aac63a47f79f320bac7b946619e9a3d7c1758c771e910b1e93785d91a260b1c5da86651dda266414886430d7a1d8c972833906a225ec6378cd11dc6093479542c7933249bc4df89c10da61af48fa82a10cc231bc17082c70d8a1af439e873f02b22732163d26f13320b1c3308c6f23ea1b4c35e82e1053e0a841b18d1d0fee1a8492a83eb11f2173468547f78c96190c35194a91e7d19869378ef51826266468f8bb504960b1c19c82910bb634642ec8d130d8a1af40f48f7f0fee222c33091010c1e3a0a77ac29d13313bb693785db1a32176468986c50d7a183c3088e838e7a)) (q (ReplayFast.packedGroup 6 0x11b44879469006a23342ef83650bb2509c0628ebb08ea243c023843b1d9a00143508ed90bc6014c06086d30d7a3b4c23c884d1d7a08fc03d8ec302a23c5c75a484d800a0dc42f1945f109a1f8c420945107160b142558fd31d69243e21d80c51d9a03141b286a11db2031475b800506ca014447b8ebd28be17e442987f1266a3b0a47bd4131cb911d600283650d4203144668ed90bbe1764a138ebb0bc6030447b84551daa243c2d38474921f03141b288cd000a1a8476c85df0bb2509c75d85e307b623dc22a8ed524723b4c2d08ed3000a243c25582c91d69243e2ec847b1c1511d60dc864b0bb23adca098ec31cba3af41778d03035e11d499c48f988b223de2ed85dd26b50e861b883a0919b1fdc1b247bfaaca04921b2c7bf28ba0d92433c3c90f4120de0bc9490903f2e3c5ae853916e91f860c48ef88fa700f44b043d7808e0f5a3dfc0d101963a723ddc14b1f291ebe0698ed08f5b38343088e0a8f533f5ca238fce8e072c341338b228d972fdc2a9853916c919863c18b668b9f24bc13388fc8b830d6c13a44f38fe21eda20ec519097e1f4a085c53502150dce1b98dd30a8237821b9c54d0a6a376a147c28f1b0215046bf428f8a7e15546ed41198c96190c92a86a881ff0d7413a40999d924b9a002c00501320f84a0a409f9db6064c74b4099800a50541f2925281134cc404f400581120264791800528a63bba04cc1191d9602242e7859301fe16fc2de8fd11e763f0c7e0817d0132518a07fc1191d9602242e785930bb617747e380ff1e7605f414783e706e610ec22492f486e7031498e80998f620262147c0ff0b92173a07fc0890b9e170c07f41198112173c2c980051dde011465f8f2302320a3c78983731f8e16fc79d813f09e63aa420e87a889e704643218653085e4c221b9c4f30c86194c08c842f008a00147778cbf1e46060c1b944f3808a00147778cbf1e4614643218653023210bc368852b2612107459b428f82323f0c02280051dde32fc79180890b9e164c01b80f90356491c7e3807d010e3aa420e8183019e02843d7886726be3f041ee9238823302242e786c50c9616f43be8fc704ea1dc47d940998fae06fa044c0051dde1b2c044801f01f63c8c04c817d03063cec75480e7014902667e286d1000a3bbc1648f130d960264329808901f614ac791801f0b9e1b1408c8f3b0b823f1c270946c813312c425c80988233173c2c994050182032c7548481014d022636880051dde0b24365828f1e263f142e785930ca64dac08d811f1e7601dca0c80891f8212e408c8f230a5603d40be8b650fc214dc29c8b3527222fda08ccfc5000a3bbc1648f130d96046c03b941901123f0425c8f8d02324dac79d828f028600fc2e7859301e219847658b55121e031427946cb81fe17342e740ff8c86194c21780051dde1af407f87610a351a9e36286d1008e012c27145cf8b9e3cec2d980051dde079c36886530a561a9c01b85df0bba24748f445cf800a173c77746a783ce194c368852b0cc2530479d4661800a3bbc0c68bf91d51173e0f3865301fd1476138880288c70f9c77443f98f0602d45ac43d781f2491a1cdc7830efe2e0a1b0cf4525c508162ec85db2871079e0f386430d7a1d848ac41e7821a079c88141eb8a9615346d041e785d2043632194088217389c5b2854d1c5d03ce2cd818d027e06f2078c045197d02667e080898bb6177473a400b89ee47ac27c40058016001404481891e7502260e78fb3011202647bd8f8d028e1b1436980f305ce0c0c182920701e2067c40f8f231d961ec40638271031503ce0798ea9006a0264086864b0da2195436985db0bbe17740f3804901e208941458087033e042a0f3c0991ef63e347d98089028e043436986bd1ed635cc13682eb287a3034600881f05be0d5441b8c110f020d82079c00b000a05fc7918187136e3cea078c6c50c96195436985db0bbe066c0cc828b060a089204cc00b000a02647548187032225ec79d40999f1a051c362864b0bb6177c04c84631ed608fc1108fb328260684466409980160014a69943080173e3411b82330f7d001604c8f8d028e001478980ed0112044c365800a811303cc7c6400b81da00fc7e18f8d028e00bc2ed85dd0f761f043e387a107824ca41e28fc1077612c409482e705de31dc7b5400581323f0c7c68147021a00bc36985db0d7a011c07881e7104a1f041cd80051d9600f43cd87e307ae3d5417082cb28b2044c79180eb001607ac0f780891d5209847bd8aff040a0c544a48b9e8113177c2ee803501110f5e04c864b0bb2190c2ef91f5205a1a9a002c1e70f82011c7c681470bb2177c0028f550072475c79180ef02260b140fd400583ce1f041eb8f7b01323f0c1cd80f1008e3e340a3802f059651640898f23000a002c8eb879b006a1f8c754826103d50f5e7c691f51eaa51640d28f22873703240698ecb033e3cea0f3c0990d96079a1c1c23f05023e5a0f3c02f01323f0c0788f8d028e079c3d04373a6123aa20f3c0411ed600147c685d903ce488c7aa82cb11ed079e08686d30bb61af416282e126da0b9c90040f187820f441e28aab1f89026604c8f2301de3e340a380f1058a044c3e18827021a1b4c35e82e10232176c9b682e724023daca1e8fb281e3026479180ef1f1a051c07881131d721f640f38f3b06e63dec06881ba86e7) (q (ReplayFast.packedGroup 6 0x29942b18a0e8f5f155c09b9271039e06c43d7817489cf0ee427347af802e1df691683b921ae196c14e93728ef309243a0c557017a4784938947b28fa1d0486b81748e8310140ba45f984360c02272c55d0ad22852124c3d700f600d401d85571fc6092427287411eb617e43bc8a2514f2157c60b8a8e8ef300d401d8f5b0ac215ac5078c1714291d0650385610ace15ac4fa89f123ca27a2272c5571fc613944f746bb9dc60cec95f44e594c200d401d8f5b0bf2282c5238563182e292a124c3d700f6005c2ab947b28fa092427286bb080a56145b946bb890e00ec2ab8fe30d76298452d85f10efe295235dc017076e53d420785571fc61aec5128aa9073e121c55a80170076256c33685f11316548c2888ab1132e1b0427683492b820d5c8c346bb890e00ec2b58a210be21dfc50f44e58aae3f8c27285f914f2291c2b58a0e8bf317e42b38565144917e63bc8a6089cb155c7f185f914c2291c2ae84e5149517e62ab8fe30bf229e42ac84e5151d17e62ab85610ace2994272d585017a005c1dd84e484930f5c03d80170aae3f8c2fc83bb0d7609243a080bd0efa15842b384e514c91df62ab8a470aba139452547418492155c7f183d700f617e435d8741148e1de62b48a0a8493155c7f183d700f617e435d874b002e0eec6a387411416293c52883ef070a198c4a582492aa2223c8c091c114aa3da44c3424984920934ab989ce8e83155c7f183d700f617e435d856b14360e1450e8017077600ec4a18741096a1de42888a1f0c6218448d14779807200ec7b4898303d21dc48a14741870a00ec3b8918e8d77005c1dd80350076155c5308aa9153a0e1435d8a791a8e28941cf904912b6027449a46bb8aae15942ac8a25151e02f427245f9802e155c2118691235e086ca7a8d1b017a49b42e0c6a1050915c61c291c0892b1dfc51c44878de62e8a23ac2b105c90b8e13d82b105c50f5e024804706010e0e0388075283a02921b2d31304f603f2194c9e716b10ba61338b1883ab0754593832916620ba459686ed0f022cba174c2e903ab1ae40ea8c4d166107560ea8b2d0dda2cbc59083650a722c921b2cabd03aa2cb41c18365163e09ec57786ed165e2c843778b2908ea2c8c0f4834906ae0f5c24386210c5a4ea469683bd073e44fa243c6ab053e07f42ba914086cb1bb45978b21120223fc23d8539164a15c41b2447589fe240447f83d70af64f821c1c1d5165a1bb45978b21120223fc2ab8383164613fc9f083d7890227ca1c1c55703aa2cb448088ff0ad62c7c23d8365839e172c415895f0e721ab20eac1d50efe2cba12ed5211c0507563798b290ba21bb4596827b15de2c840ea80b506ca2cc43a58abd0cca0974344868b0d0a2c7c3af8d2d04961844880888f113257e424a88c9163a3ec4592425d8de62ca455e866504f62bbc0f4874b0cde174459083830d521a947628e03090e183c9d48b1f163a57140558f570cfe0fbc1c2888f205244d412e88ae87071bcc5948abd0cca09ec57781e90cde1d9c19c8b210d7a1aec1489521053a202c3af8b1d04963cac7dc436596421bb459681d5016a19bc37986bd0d761ae46ba8687164a14dc4488b1c83ab1bb40ea8b2c85d32c9c0eac6b90f063b5c59840ff8c861af407f41498a4a146a07fc76108c903c61749159220502e636286d109c60f6ca0c400f80a6001406580c506ca0524a1d8e8d0d420e0c7598e9b11f23aac1b885f9001e3a4c05c8e9501ea03c407f83a52692507a07fc8f91d5612c425f84b91d623abc2de83e7270103c60a480cb001e3a4ca1d80c51d1a0d941c18e9b0d423acc47c8eab0bf21b4c2ed86bd1d2247d474f82e128263a6416582ef18d102e600288f91d560dc407881a91d223ac425f804da94222da007c0cb02920d94a1d86a11d66031474683831d3623e475585f9009a01148eb800e809b00142ec85db00722a4c2f18e98801f003c01b83d70292032c1b280c51d1a0e0c74d943b0d423acc47c8eab0bf200148fa8e990bc61b1432586550da617642ed8ea724c234b40d580b90efa03fc62b400f8196052474a8365018a3a341c18e9b28761a8475988f91d5617e402280050d8a192c32a86d30bb2176c8fa8e990bc6003c54992471d4e498469681ab02661df42e08d0c801f05240658365018a3a341c18e9b1d320754002943b0d423acc74880ef02ee23e475585f906e20134029803300fa003c3c688550faa06aca2f83a502ca1594758414982920d943fb87ae8293177c1b285d9284e031400286c50d7a1a844668ed91d76178c23a8ecd109a1de476989170092397417381490e823b0c47b87331bce0e7c09b8e3a82933b4c76681b9000a3adc0a48eb5281606b248bc0c5119a1de476984751d9a00141b286a11db2177c2ec94271d76178c36285db0d7a3af42fc89170e7639e248bc6a10e5a3b6247bced31db21b142ec85db0d7a1d0476187331cf11de606288cd08ea3b3400283650d423b642ef85d9284e3aec2f185db0ef23adc47b8ebd0bf2504c76182ef1a191de61f3884d000a031446684751d9a0dc41b286a11db2177c2ec94271d76178c01a805301821b142ed804702aa01ec761823f1d7a17e46f2890f28d21de44298ed504ea15ac1d2490f83aa014c02887f10fce22ac1049451061a1862426c0c5119a11d41b285df0bb2509c75d864b0ca6) (ReplayFast.packedGroup 6 0x1740098011002e262a2fac6851d0112561668495059a1d6412f867113d50b362fa877f0eb200ec166854f0f5d0b3647b8c170599213601b803904f60d3c8ee47af8eb2097c3388553120517d63ac877f0a7229c412f86710a9e27c2171c90302222602124c2491276153c2a2855312060bdc48c424985c617d40b785f50f5e092454c82e312ae24ec4989277132607a42a88a0307fe00dc01c8111215201a4009930f13764fc484182ed214917d63d7893b14ea14ec49842498f5e092437785f5140624ec2a889308f5f0b8c9e8824888e700dc01c89811282474448142e385c62784124893b11fe1544a5e89c285c724ec12482e308e626ec7b488f9132624c408889571262264c01b803500720d5caf68ff31532027437785f51405128e09b830088e745d412442e38492213417193cf12ad0b8e49d87af0dce17444a482e30e1200dc01c824d127a264c19d81e91e0611cc25190a6927b4f3c12447af84924f3c3d7484d849224f442689430f5d213619c82e329de20c44a8882f05520d6c384893b04921d2c2e886e725ae1234247884d14b61c5412f867114060e147ab84730c1e226613d873c909b24ec44c884d084628cc4a5cee31eae2602426c899131221341d94949806e00e416d494392760924243891f297a15444fd493f92ae121c4a9447392ae264ca778473238117d601c803b0cea17d249ec24922ea255a44cc0370072226249dc249127645d451d493b85c61e0451682f713d6245e2aa890a91f309247b4899306724f6c96189e08f5f00ec2f88a988adf1c4c310873a84930b8c124877f0add1b6e51889b302e227622b7c24914720b8c3ac88f705ee0b362a78a00849315bc16682490d2b25044a38423129a14ec477456f92ae0b3612482e3059a2ab42b78a028bef1c2478144238cee00d401d8422859b121c124803500760b3451889fb0cee247c29d8a6908470ffc21b42cd95720b3417185f7084615bc48145f786aa0b340f485f688470d5416684230bef26042b782e288470d4416682e30846270c2b7c2f713bd108e19c86db0cca0b8c13382a70ade27ac4cd8111061626ac307842313fd15be1a883390db600d40098011007200ec33b856f086e0ffc0c9818102ea40122b7c037006a00e42b742cd806e00d401c8a3914021b9c9c8899103d20b3419c835112562774088856fa5fa060c7f542cda7222644166834712550b3651c8037007215bc853424984921ebc34a82cd0aa224aa166c7af070a17dc01b8039007623e449e8171127e49dc1a8893b061a430c89d82cd22e523e63d785f711f2154447d48f9a60a1ebc0b8838511f2499c4bf48f9807200ec18688f88d2b09243d785f7090e2a5c4d9869524ee26344a9830d123e00dc01a809d02223fc247cc1e922751ebe2fb8a3913420b8c1339267139517de243806b00da19bc1d987611ae218c22b7c1111255092612488f912ad092655682e3207201ac034806700da17dc1248aad147600dc01a803b0ade13b452d857b1ffa12ac826456f80d601a4033806d0bee092451d803500761ebc825904d0a6e14442b78a748f5f01ac034806700da17dc1248a3b006e00d429b84ad14ea3fec7fe856f0a2117de51d8aad006e00d43d79277132617e448b85f71fe1245e51d8aad0f5e49dc2fc8993006e00ec20f85f7218523e604e893091ef23dc3bf8783151523de0b987811559233633685f491330d5416d47298ba24b62171c2e323f61ca2448d10b224a178c88e484d8c1e497a394c2e30e5220ae52089350aa252f450347f5868e058c97e4729926a2904171825f0ce21b762a88a068b83255455a42e38b821ca427282e3058a20aa171c72914822ac42e084e505c627944cb82a706ae265c19c86dd090e2a748e2895b0cca26ac185956915510b8e39485c109ca0b8c4f287f500d6256c5208037006a24d48e289d71fe6121c04e91bf05ee281a415c9970562306a3fac33905c6265c19d895a8e531704034801700da4bac3fa8a39139626843a782a917ae14545169129225e161c514929f0aae163c51584ef146e0eec5048491073e1ca48ca47f58fea20ac5eb817290571fd45eb80b48feb4bac034806d0b261454415884d0fea22640b8899d11222b444da48918abe123427888909133123427892eb138e157c94f89db112334e43c286948feb1fd489489ce8feb4bac0b887f4909b163c897482ba5d626e403480670026005c035806d225e47e494f871b23fe2a841dd813914aa13ac2c78a1f073e459487382f523291fde1cf922e8feb44a44d147af937605c44f046958d2a05c43bec9d9090e278234ac9b3090e26ea2e0c5c12606170497582530d2a01a4033806b00da4a7c8dd91ff251917e64dd8993061a2ab22e0ca410bf2094c93285c08bf326fc5588a4124ee265c1868037006a47147f889350bf2065c85f45f986a2170655a8553126913964df8a41156205c44f242498aae3f8c1eb807b04922904272824907ae01ec2fc85c11456159c5144779a80649e23a0c5d1115e1fd47bf45c1817a005c2ab8ef71a8e0eec211821b0b8117e63a084e584920f5c03d84e5269e0f5c03d80170efa139412483d700f628242b58a2889cb09241eb807b0aae3f8c520424987ae01ec00b85571fc651eca3e8249026e1de43d785f9077248b42728a25151e156c53c44e589ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48943428e250c1e07a437482e5082b0cec12681e90cca20444a887f9238209941348291083e21cc6c942e58e5e0b3a124c60f067638641248e23244a19bc34286a505221cbc8ed42498ea2183c19d824d054e1d3c70c81e90cca1bb44cf8cf104920b9437d87150e2637fc70f83b3187622cc1ac92930cfa20c441782fb252e1ca425e85fe85cb0a9c3a786e90ba209d4470873b0dae479c24588b3101230ec386870f1c3e37fc34884c90c0d0926307899f19e20cec70c81e90cca1b2412488e11ada30ea124c60f0766092459e8d928493183c3388a6a8167008c013817480db03749a6406b8286049a034c01100f6091c39e4067802218dc39e405d8cda189ca6f403981921104059403785da510a00bc6710d0a11fc009c6230d4500460088012802b4a7c696401380ba23fc00b85531395004600982e50d9211d400a801700ba0044272885d006e28e448587850a8228b46ba8a2a806f005400b855302e224aa00ac011049200540348978802b01ac124801500263da410e827b21721b2439e8eff0072004c01b82db0672019c7b4860f00da249447d825f9162297c459406d802e004444f8069802642e43648ed680cf005c02e88ff00d219c42aa89c280bb213400940178026213400b824912ea278421e89bb00da22cc418929700ce004455a801300ba2a6412f87190e222a94a7b8aac84bf005c0088ed7156901b600b89e112ae0d044984069802e097a033c017002619c40088ab5109a56944f0825f13762ab44d78a3a807741e413791508027005c008842304be19c400995a5156a281c2a78a408027108c00b825f0ce2190401d85f100260044124806900ce0054035806d043a3bfc9f78979156a256c95d8a07082a2aa2211c0170022170421e9235276e108c226801714721e1451d444d80da01a42888017006e00ec86285450bf110f600895a514820044ad28935002e154c55a400d801a3c82009c06b00d200444cb95a5089a26444be8249002a08744ae8013087a4a7c91a898f0272080c239898d0cda548a239c06b00da1784308863121ba3bcc1769162889b004476e8996882b1d24125867d082910f635c80111dae265a211c9d3150d105e1278da6806b1ba4965401790b6121c0088a9d260a265c01a8ab1002e2a3c4ad81e900d200dc01c806d1482145427891c5216100d6008882a802f45d42438759002201a40338013002e01ac036841725762a5c48f85731eda15e44fd8a31149e127428884ed006a027449f4035890e28c4008806b00d2019c03692bb006e00d401d92f31ff604444c6827b06a64e5c36d4417849201a4033806b00da105c47882490bc5105e0088417156215cc5388f6d140214dc51c4417882e00447b68a41121627ac46295a51396251c4d0824f06b21df220bc011082e24d47b686dc882f4c1421183850a6e15cc20b8912884715cc7b689030a7627c220bc41700d200dc01d806d0ae615e44c48511148e044427690d0882f004452085731455104e33786a8859b19943a0401180220b3451d8011059a206c008867104be3db447b42e386ba093c46d401180221a5400888ef0aa2251a008c48708261d7c00889fb1462108c29d8a68802318fc209875f04961a043a5803500761744332801113d64c142118f5b130a28ac504834707ea15a4ab591bd0f461d04473885911160a44771860f10e61aac342846f146e113413888ba802318fc209875f0dce1d441248037006a004400a8039007619bc98284170d123d6c171898108e607a41a88edf1386096c3fa865d080a27c220bd3050dce00dc01c8417130627a408884232bda283c1a887f5138d105e98286e70d021d2c40389df082e204429d843d08460b8c4c0847303d20d1c1a887ae887b4c14373898914e207a41a38111279e0b4c1a882a713a1105e0088067049202fc98286650ba2092c01b8015007201ac4a887f9115a55ac20b8423131229c40f4834702223b8c37690551efe183c137899f043a428a20bc01100ce092405f8037007201b417189810912252c0f490af087a105a403d3050cde19942e8824b0d021d2c0348037007201b44038951115a55ac1f691391eda28041718981129627c40f4872d21b21444858480790224c143738f6d15720b8c4c0833906a207a43d7c2d3054e270a3afc9031216108c489852f1eda2462209c63f04961a0424387510e9609240348067006a004400a8039007601ac036866b0ebe247c485866f260a17441c288f5000a47040f4888f205222bcafc83ed0826241c8a4868908f619744ef825b27a224aa3afc66b0c7e092c34084870ea21d2c1248037006a004400a809d0ebe0c6c1ae825b0efa28c43379305131a4e4c08888311d223a3c40388ad14360fb492e477d8f324c143be4799868207a43cc93928efb027401a803b130a0e14820475f813a0b34982875f0efa15444c2477d806a00e40f48551204a0d444e5475f890e00dc01a8a310efa26340888351068e3fca31fc24900d2019c035806d260a257449c863f12da1e0c4b993cf06a223c44b18969090e09244b886e9022215443fa8965084625aa31fc2490ebe178e4b485511eda259224ac6ed0ec5105e01b8039007641542f1905a859b12541668916882b0d2433385d103d2105c8e08415083e49fc31f44178692199c4478897115e1fec20b826880bb) (ReplayFast.packedGroup 6 0x3eca8449e982aa2402188c281047e087201bc13d05da00dca27831093cb49ec01549e18e3e138a4efd1b30b010026137800893bb15745b249db825e26aa4ecc97906d9275e33d939893a71e145ca49738dde4ada42ec97310ba0a7c1b64913808a244a4e8c3c52905273e0ed81f490c71104a3187b9074511c61e5886308e127362f790269397056c28641e183c219724e3c5511b39270e0f48f7f1e323ee214dc50905363e124dfd08d21de061c805499b8ba6266a4ddc359163526e65b3856716e126de38487050e0e33da4dac35906ba337a4d9cd550ab235824d7c17f02f242624d5c1c702b9269e06d807a9347358c0ba49a19ffa40dc165902a85870b0c7fe8181201d0b0e0c18193211d06de9f481b70362036403d41e183c2096c00f82c2933b0124120807a933712342fb45c1829617024cbd3a90e85264e08386d7242605d24c8c5670ad22d1a373c5bb0b72469a2f3c6e70bcd263e85b82db04924a824c6c35f15a900d601a8f152381262e05e9402931333941ad8de2930f34141ad8e70801b32745ec800d1a9926164c28d6b1a160d6462a4985930a30541af8cca930b0d741ad8c0c9307497c3078742930305540d640999ba202624bfd47b28fa05d23c9c67f0ee6322c4a3870919ed026604c87931c9d25f629c8ac292f71a249fb46ad85921ab24bcc1c70396240a4bad43503591ab69a9902712e1074e15a81f683a3074c0e889751206141c2e186ac92eb074c0e889030e8525ce96487428edf183c3b74325849e0d74192497185620b824b6c2c102ce0cc24b5c67d2b7d143e1a8850f0ec917fe17d84bf0bfd25a63c28e4292cb0a9c3944963926a0db24afc3e506f20e5227cc0ef24110e4621483908287050c27c8a0d00d50ebe1d791ca92bb151c4f347bf85620b72004c22b23261ed4057800700121efa4adc1592925255e07a84b7024d25561ae93068c3b1874377873c92a70f6c22c94c4929b1e04710473b8e2617d431083990e7613a4260494b95962c049c98b2c92931c2468b49478cf2341a4a1c14f28ad250611e9562927f1d443429268927b098c8f180bb11e124ee6b188f09273084c31295ba926b098c42649318c064802495d42d261a3fea492c1cb038e01ea0e6c6270d4507260e481cd00f5248e33c839f0ad6234a403c5570b910e3e377862718fa0e3c42685090e851d6e38b873f0d821d0c0e7836d04c618dc2e542f3ac1a12442b5839f0e0a1d24645880711ca1d6c437928f05e6131240dc35f10351a4e34992949233248c48c89fc9247248c2a88a34923324945368919154624ac7328a809257248c2a38a34924b28d429d8922923f0b4c7b78268923328d42a989228e8309c43a049178e160e7c33d856507ea12447be844a86c30d840f58e4c80230044604491380222d5a485c0111b15241e00892b4920700444e649018022377247fc0111e111ab600886ac91f7004487f48f9802246da201c01108050b4600882d091ef00445d8438d80220e3247ac01127cd23c6008954891df00448f448e18022493246dc01129f92356008959c91a300447bc48cb80223d02460c01127c118de0088636917700449ee48ad80223c9a44fc01127990a6e008829a913b00444d3488b80224b3242ec01111a1216600892a2909b004495448378022232a415c011240500ae008802a80f7004403d48278d921cfa40dc203100d20465db8bcd068a2b02405cc0f06be0d74666440d812e1032403ce6d0feb48f464547c1844609043a147af8392257a24cc49909260efa3d2c01107ce4a723d1c141024908c62149460814708c40514799849a1e62079c0cb01e51cae3a4872a8f27164c69d477d816a2352223c74d088d1aeeabc8bf089eb1a2427a46af8d9a09222c0c24d0d7507ae29a81ea875f16041d7465f8d021aba2a2c5450cbd1d7e1ac8a168bf30cec2fc4113827a044a1d0c3c307411d06062818a8e1b0ac43d246f981864642374c27b24610b7613d82dc85bf09ec16f46dd84f61be236dc27b26810a6614c820f05091a5638287928c7f19c440544f587f613d2303c6e91bf117e637492fc8be30fa49be45ed8066470a2f1c375268d173e00883eb048e4b322e0c23714c5044e07681128af313942b9c60506f9139613d85ec84cb106c13244bd8b9e240224ec04b008e124ca66448b8b52448a170c27b05c112260bb9458890f4b4400544758ce217d477f85db0276288c9eb80172332483c9f544738c4a2302051c261014600240f6410987c64ffc9fd949506ea51bc2698f930c5619d48558108889b051c1658310887b0dc41e1838a88470f2c01980d302961e6a20ac02d01861e421b2c39f23110c2e2fd889d08950b9618092df06090b3e0a585a7038509960658836849305641b2400d9c3207a43748665054e093419d800d1dc60c2c447889723ce1fec193826902fe2d8a006c249067609341538e1903d21ba43328a431c4a0b9413282cf05a6108c11d8147064e20c44a887f9238218e413483cf03260032132c6650c1e0cec12681e9102225443fc91c104ca09a41c082910136107c6c984150d56128463e847f0c9e120ca2644238cca3894521833b049a0a9c0f486e9147e0b3c169823b028e03bc0c081150f821f0c4138423106225443fc91c10c7252aa211c72706760c5c4598c3b08ca4ab2172ce191c46)) (q (ReplayFast.packedGroup 6 0x2d842a48b328dcf16bc2d985ab2241166e35087428b2f16645f7448b8dce122c89345958b2a166c2cb912090ff21fc24f4bef8b5616cc8934bd9873e396a5e6ce4f0a822e12292c5251ad12ef6867917b0596451a5dbcc5f06ba35da5a2cb451729241e32a86d3120e498210bc5350a9a085a5dacc63258e35ea5d8d105219e05fc82344458d4a11144ce4469a8ba02a4a72808d08d12e8e45a902315152e7e37e88d896eb2d7c2978b7685d30ba45cb45258a4a39da5b9c71f19cd2d965c28b1104ce2c9a209c68908252a065b28a8104da09c47ee4a8195023f825b2ca0102fe2d5e5ab826d04e241825abd06504de43e2500ca01216a09bc82c49b5984626d46994b45968a2d8a1cdc39b17092d265a487850f062e5a5a4cb930f022e525a2cb3102e22c6a4a6c94d0f061e14712494d929a388a59ec005083e106475641198c96190c08c86a2964356a465d4b1f8d16584c3524a7ba072384a236c68908d9085e72f8bef1cc5082e142868b042e082c8d54a6782b256c2522c3eb218d0b5e1f182d68fff00141e783c31f9d14961338d08893b1e143ff42b7856e149428285030b06127215bd175056e1494282850314ce213224ec3632a2e213215bd1750a4a141428182b7093a213215bc5250a0a1c5428182b6887310e435142b79dae213415b8781147a14bc53b42b794f62adc29c8a44856b0ad415b825b080524ee49d830494db191c32786a893f31b9464a49d988fa01ea292d2350a4a27645a28b210f022d642aa8d888a4b2d148ba852513b22d1459085050f022c7c4fc49d9968a45d44ec8525917a4b84249852b14da14924ecd17513b22d1459e49d9947a27625a2d17501e24f1c536915c967b45d4ae791750a8927e6481854f13f12cde8e4895496531e0448e4949a5b60d74419929b11d6251c4a48954964b0a9c382835d12aa47244194b21a2ea4c0258fc05f13b112762c1849c961b45d41ab4609a9a651740d643fd87fa10d2273c60909cd0ff61fe95428ddb1bb428a4b09a3b21be2026c3c50099218e1e2886295a305cc05a8d8895832d4c5a78b1f04ce2c2255ad06b2396102c05f4ab186e20f0c1d24aad8b4a06f246dc40b11b52aae42583a495531f5c3ec87c725a651c40934aa5827e06ea551c0f5283d078636781e095434e4498948f191e20c1254ec0c50379290e0be8a42941f15fc5074957829a255a20ac03d08291136119844c845308a499a4a99827a4dc253ac0df14e90e461f08390927f176c49f46138d12184a357c6c70d5d1bd62c386f4861719ec18548d58eaa2352546c7c7116d18ae377862b0e79299e5178a8d0a72299a54bc1ad099e06ca24bc6b9092d1df60b9877d1c95135629a854b0a8e361a266c4cd09aa06d2549c7570656241c36b4a8f9fb6064c829455b951e156c5a9855d1691156e2ad856316f52a3e5c28b4b0ad22dc2540c26f205d208e2d8882294e30fac39b8510947739bc2a08e4893f728ec53885530a8236ea405c80b13f635e41ac8d1c93f7202c63049dd83122a0225ec4bd126d26464ee8991169215ac5b249dd96de2dec2b28b52937317742ed86530c96356a320c6410c920a1a0cac8f12b0d05160a28114831f063c5c289fb16dd063e4dc89fb13b906165478195031e06148424a8f832a063c84b4a8b951643cc0c0909e951705f40c4908e950f534c0cb48ad915a3d1a540c18d1fed298e5318a432006064c8424a43830606047f44a419482290c84d4a41831229020fec1d303f929e62a5854d184226d46984a75a8464daa538ca3b1b8a14ec6ed4a3b968a2d4429c8b48946f28ec51b90a0941f31348dd86c925f1274621f89d0940f281c5074a5194a205e40bb8ff085af0f9c21841dd85ae09140ee4a6d833a0db2534d4d306d9273e4e79116832b06540c7818121d929963658b5494c706240be818d1fcd281e0688a0694c308b48ad406981c201a24b0c5b112c1297e9059200831f06240c7817d2115273e8218187219519d633a85f32ac2273c21240098282002251cd1f3086d27962188023080248a24b6ca39031a06247f744378c86194c21743618c86194c21b41d383a60b7a16dc32f12da27920e9c1d305b507ae0f583610aaa15046cf49ad81f226b2004c2ef0011282601f8a0894b70ad4170407380e601bc2884a5582aa280a528d009030e4222527c07926b9292e12389a6948f2bec5c1833f164d290e0c9901a82f705ec79a81851e3929060c68ff8947328e484940a7a30a029a0cbca43148206540cb8fe89487063c0c4818d1fe5290680b8193212d28fe1ee83bc947706240c68ffe9473064c8094a378326408251ac24d285d28ce2e885d31cf528c686f917105ea453a516c025044928ae0a292749453052c9424a0980862822513c3dd21e928963f181ee9443012411f807a943f01fca334a1d87960e2a4d3c045134d286e024807a941f283c83480c32025285e38b8898942b011406b807a941f032c0628fde85130fac289409384aa024c144439388520e4a506c04b07b201ea505c1450375282601e905e940f031c0668fda81130224a4548678086219a501c10102712806136827120ad27fe338910c93fb29ac14e940293f715842ac8b7a93eb22dc9859342874312c41d049f38c86194c21943a18882518c3dc83a093e309ec16b86d693df06ec96a80ae93d7) (ReplayFast.packedGroup 6 0xa640db917502e6392c4f383491bee38046688163092219bc9828c95067a0a9c36f869d0ade30d429f851f24f236241fa84771b790a660db805d22ea05cc3be8e4b016a0d245178df70cde12cc61a868b0766183c14c8dbd0ad60c2c1ff912d1de2235435c86c1034e0c12185d27908de362410d83ef1c1a0e7c18544b3a2ea05cc05a9305192a1b7c153833d0e9e0d7434e88b90aae15ac94d8ef11b7a36243448bd308d20274752904509661ada33cc17d0a3d086e14e9279235e086c4a982848c7b0a9c36f856f8e9e18f225dc16317e506de02e8bb914f605cc0db8e371ad238442468e770f7a34241ad84bb296e19e225dce771c6e1c1c629856f116609ec377882f1976259473441b7836e154c6a141b780ba29ec0b9894909764c0414e94b713161a2ca4486e1036e2fe43fa8cf5194238cc1ad898317b91fd63a487f506b6261c4c48ced18ce174c47886408feb22c42a98dbd0fea190225dcbb914f605cc4a489852602017425d92af0e86183c4588553186a097c67648b18aa6383225dcbf9296e12ec67a8c3f116620c494b87430c1e22c225dc8bf0976154c64a44bb8aa630d467684bb1c19252602e87bd8e2e1cfc3a183d70d8218b44bc89628533161414c47058e5a1cbc8bc46799cee38dc737829d13161ef46f08947247a19022b7c56f1cde314c33c92ff1a1222cc4188743252e4aca33cce7718a60d742b78e6f0e0a19e471b89490e2e1cfa458ccf5187e22c471a498b817a262c58f4641853a39b446481ff0c1e190453544bb849e1a742e982030bee12ec17d41b7a55e06da4d7c68b053a52220dbc29d0d161d0c1b6862d0c5e584c0e3819f0346066c0db4299853a02f488c829923c627624a4ce6f1a12314c590824f0406252441892970bfd23c624682a7269522fe37189f88dc31b8c3708e0a8a271c4c37793a280bb0174285417f94a205fa046c0ab014a0c242128671011a10ba201c5db012a23c21a4c6fd19990b3614487a50d4506162c880991515041e16b81590a25017676e9175030a2e145b387070e96247420181070aae2a145c191ef295e2d649568ae115921a0412588bf106a0acc1b68afb069207d4148805d16fa420416688cf07da26ba45fcac9123a2c9c62a89550d3a238c57d91c7137253bc588469990362dfa27ac70f05524b5a0c2c18508062a148f794af09ea298c4ad94a908621a6227ac403030a52bc8f7913d020e02ac052867111f600840468259043a3bfc45f84f5135f205c2c84185a2ea03c48ba8a85080606148f78cc30ce20ffc8ea89af0daa2a0453182e10c4e31a405249b984f6267c15882a3120506169898357030926bea5791ef12b652a4217469d86ba2cdc45c4699856602ac9898a6288071a642018b2702de1a72201c699170a2d9c3838107034e057c2ab8a85135e100c9568ae0935f0a9c1548afb27062c4234cc6990d3b45d40784699a8a6041c0d38a8502de45d41b6829d150e534c1ab88932706261215fc2bf1915100e4aa91c918d50df6a948a62865726fc4d7901902ee3fd20bfd095202a05fc87542bfa3920c9215ac3ff04fd078e6848ce71bc1041e8ba8a852a2e343415f87390e6e0fac1238369053a1a8409d86270c421a7434c884d02aa06c46b18dcd044626e408382b525e20cb419593a903c6100a15ac357056a54fc1be93c291eb0fac28642bfa2ea23d41f88cc284af095c15f81e291eb343454288f51a2a06c40d981550272036c00f829d017d345647a8d0d150a295414e8dcc91eb2a14a8b917506d2285c1ab88f501e13436542836c9277545c49d4ca3a0fe45ec8b790e522c200260638008993309c4139914c992343f4819817f21792a16285917508c90b7e13d82df0d921cf2540c6bf0d8e1cf2526c3eb139528661ee89ca936329144e5496f950a29344d88a911432206c4b749f3950240c2045c7550c8e193c1ff808a91e30f5c478489f800a0e044f94817913e14aa278c81709e239f240bc8171c41088e172822289d7324427884eb1945324664884ef19312ff66868bff0f0a2ff2686c7830f022fea0edc1db284d342e1f092149a0f0f944ce4d0585620b7a13ec1df04fa096a67bcc9b09d632923d1c2ed0f45022603f808899cf206c7374b6596ca05ca672d2d5038533466fb8e130ace3802638c17314f702d453d4c5599a22ee662a834d068a2ee262acbf5068235a2523ca47068a0d2c6384bcd98aa1dfc6294b6596ca14945e685411aae099c67d4cd79a5236ac1338cd699a32e0ca3b8ac8999b1c0471c4349999a0d241a6855317a50d2657d8349159133365fa8b83068e32ea665c71727bd330e7758da92b9a384265fc4eb16d531de5af84ef16a90c26071830888cf0a842334309a9ca489c1844c758d861b3c1824c6f8f021e0c72049b3a65e26ca233c3fb0d1227fc14f8a0d08cd276623c89d898d70d748694c69804240b262dcb2f16060cec5664c5788560292626d4dd0359308e13d93949837038c99c4c1984a64de21bfc3e107b60dfa60acdc5187237f4677881b1c392e861a68ba0981f0d0c1a48aee981334c4600cdb304ce3372174cb2f05d22e4a37fcae90dfe30625fcc7070e1233d24b2c74f12c92fde642854319392fc63c18ca297df35946ff84ef09d6388a2cac54b1b35122e2ca848a8907120c23f807a973701dc5cd45498a8a))) (q (q (ReplayFast.packedGroup 6 0x33520f9c1f3042718cc02e4195816e02ec39083b1075624f40ca821300f507ce02e93b700ba32340f942e38bd22f820f9c05d03e60d241718d5f0a76352a199c3f50922322c471924f0a3e19e40af8181030642641b9901885c70d2402e81f305c6318c7228df31cc6073c79881630976221c94d88a91a3e0a6c7438701039e220c94b8ab70966579466486b3088e0db45ff866b0cca36dc73f84812ab24eec4268e85025a359c73642e380ba3ce424c816305c60ccc6e78c411c820fd41ae865f0dfa21fa199c2e31e721a7c383849106fe0fd425d888311021e5c94b886f11d2322c4aa8bb706b213141998c070dfe12ca199c721127225dc1588263173a234419993bb18b113167358c5d09821cb42fd42e382c63ce42628dcf18820fd432f869505c51316383837f09761e5c4748c8b12aa0d6c14d8c1086ff30b41bf88dc89333ce402e8e2f1bb63124383856f0932131419c86f0898b397c1338cff0e0e255447191c711ca21bc1ae824f10661ad43838f8505222e7c0ff830108b6048c3908bd9098912666ed849906822faa24cc70712aa238c8e388e510de239c94b827b06ba093c919883319fe1ad450b873b0c1e232472d434980ba12641a444519cda09cc22843498a82172c0f983488b9715040f985530efe381224cc05d093207cc2a085531a8112660f984990a820d2224cc29b03e6073c34c85cb093211d44db863d0aae2e9a34cc70713f615ac31e85410d1f154c619463d868a23744aa88e3238e22cc2f2c55319d5172e2a08c3c8537073c3de836d0a12141c1eb884c83e732340f9829b192e36dc2a88e248537325c0f9829b1a6215446a5429b8d3e325c347829b0d3230042e5863d0bca39022e5c3590b960d045d9826717f5172e2b5870712aa238c8e388e706ba55fcb0285ca86b330441338c5e85371a3c34f874b192e073c2ba83590536373c6208d9b1c7e174c79883ef049e3e145f082910cd64ecc87d429b839e15d434783590536325c35686b70dde3cc437046ef86ba154461c46e18ad6446c8cb8e6b02fa0afa35bc56b184236c41ae93a08d5b325c6e285511b011a665e58dee8d2b0d045f045cb91662eca0f9cc9703e6172c2a98d4c8b97172c347c5750bff073ca8b885d11821ebc283884d1f09172e2aa877f1a5d07ce64681f30aea073c5d384998aaa154c6c241f383e615d40e78ba70aaa154c60e42bf86ba0afa0f9c1f30aea073c5d384990d310d660e7835900de04b4adb43598d0a1c84ab3893906b112662ba81cf174e1dfc70a4359a3be23442e5433780f6213423941f3868a15d40e78ba7066e07cc24c85ff0aa6093c3a48cf11c3e364c38783591166080c33387948bff0d141ae856b1916238c8e388b310661ad42aa8cdb073e44c224cc68f068a154c1ae86810e0e093c6e08ce1040648cc418929b252e23ac2ff8954866f0cdc24c86950d33154c2aa8d928d2b0d141ae8c8b11c6471c45985530aaa334a347cd830a9e371a24cc5530aaa35f21ded20d07790dfe1a08810853728fc1df9011077a12641bf85ca83e71c5c2ba81cf06d2545c3ad8507053607cc1ab463d99d237ea25dc565097515be79c8cb107363122259c49102c6159431e84ba87f7331462f839b867a1a721b9cfd312e90d262a98e08866f073c1b4920b06ae0cb6356938280bb06dc02e8edd065106de02e885b036d09e6153856e836f06dc02e8edd04f205ca179cf5b1352184a0dbc05d05e61c440b9960f0a8206da179ced700b906de05a8e0080bb01740db81e3a2ea0ca20edc68f2a4901760db805d03c60bcc1cd8173069e076c90d42f3836e2c9c564824d18aa078c5c18b67170a01741cd8173255e4e7c3de8b7f16b21b844cd8b1083c706dc5c18b85123a017457d81e305e62b241968b710a7a2ce447d8ae10efe05cc3de939f296e2c445be899716fe1f0419b432d836e2e0c0f182f3170a2d9c48e805d2bae2d2c3bf81730f7a2c4419688fb08ea1a64570432da19a2e0a179c1e3036e2e0c57d8b8516ce1c1c5938a4715920bccaeb818f16e21a7429e8ae112362ce2179c1b7170a2d9c02e8b4b18a21dfc1ad81730f7a2c420f1c1b717062bec66181e3073605cc0db8b6702de2dc4248818f0dca2e143a5805d296e1ef41968b7f16220bcc5a541e382be06dc5c18afb16ce01745938a47054e2b241268327073620bc0b994b716fe56045ac41b7836e221498881b7110a0d240db81e3056612cc1f88c7100ba4e7c1b943f184a61a2c14e8f8b11f50dce02e87bd0dde265ca5b87c106e632ec6298d091cde0cdc734437386e6150462243738dde150451d8ca919f6391c19bc20306be07a489541e380ba06dc0f1834f243631c40edd2a1273e0d9c0ed90b683c706dc0f18c19053a066c1b641e398e20d2402e81b709661adc37783370e9652dc19681e3187e31146028c531856303462784910dca0bce15282f2865b19c43ab868921aa0fec1f889070cba25e4196836883c7092ca5b81e31c6e389c6e58cf51c6a19a41fa835f04061a520f1d4b703c652dc2a083731476206c67d46ef97ea15045f246b780ba1ef463844b3a5c20d260db816f0a1e06dc02e8cc3207205cc18594b70f7a0a642c283ff02de25bc40b43378aae541404c430b9216094c6ef43058192218498e429982de0cda0dbc1b70532350c8ba89e68533) (ReplayFast.packedGroup 6 0xd3420884690f06221423685610e0e0e6c29a866f14e6311c1d9829d24f2571c23c8241124a0db2236c5351ab911a60cb81950ea209d42368197069a12ec208c195069a164c20285851de2142c24c834708d21e0c2b0866f0822084c25985472a0512ce3449051207e16d42dc904f203e11e41b1942d124a1a9412289a089330d3423487830a8e2f52234c5851de207320cac34d05e606541fdcc6f12d23912179c4b30f021e0c6624195869a0654179891b08a20fec1d8445189420a8486a8757120e11a4a6142f3832a11441a64195869a2ff41a3858501760a641098357032a1e043c18561197236ca0cac34d017616141098bfd068e12642778785098a36dc2d385a3013a405c81d947f2079042e2c9810a81771614109840508221a2414c87550ce211dc30988c32b7a227c17994250cba02ec0ca8c7f0c361ff48ce85f28a83153429a8cb08a3f0d145d044c58b0a0d342c9850b231912ee2a585351b450fee3c087831c8235dc383856107f512ce6648785198d12666da85551d0d07362a3854b1b25065e0cb868908ee07344674447a2d244dc16590bc839b19b40e64197a2ea0d34223819708a3164c9704197a2ea575c0b781970f020d661a5835918e50d2e1a3833d06962eea223c44722ea1142236c4a1103a530a234d2272a6d11461d8834c888f0d342c291750532259c0cbd1750b0a0a641ab82130d12161420295d7032e11e47ac897b033617f20cbc593032d10064268366832f575ca2d94290802065a208c045009611b2200c9cb0e890ec62a685351cc50eae2ba88c686ff0dfc0c6817d20110dfe1bf90ea871f443c0c4818d1fe10dfe0c19014869b07cc199c88500e50a3e8828183208d084e344945d118611a20f9c213015301749db80a9191a0172054c07300ba2cac1c781f30a2e02a435d8e2481530e3c0f9851701521b2c6fe40a9871e07cc28b8f3900e6017429d8c39039e145c4fd83330a761c1c1af80a919de073c24085cd09d20fd424882b9069a21c444184c10a3e0e7c0af84dd051d0d36400929706fe28f4147c34d1c3902a628b89fb07ea073c29f849119ba0964054828f1106147c0af8a4324923f4c3248651035a0244a6486a8851f0fd43a68801252e0dfc66e8bc3140a36c415c8ccf051e36b21c7c54103e50dfe1cf845083e701cc02e81f3165609741bf82f71b421544703437f84ba32c47318e2f0e0e376c7b88c4906fe33fc1af82a51036322c72d88e511c6381c9908729134a39549058e5f061a3e1a1bfc25d1c5e146c7318ddb0cfe3ce453b82b904b2381c990829b090219c472f84ed069a396c1cf88d30c1e1aac30690ad08690d3639080170d0a24d4701428f8e4224e49dd826311a1092e2408671086907ce0f98073165601720f9c07300ba07cc12e86bb1c1107ce039805d04ba0a3c0f9837f05ee1a3a0f9c25d039e0dfc3bf81f317b62924716824b10ba17fc338829b0aae4f5c67989b71c560d7c101834c83e709740f9877f07560e3c6328caf103611d4656438f89020e3c67e8be910360d7c72c8c8b23624eec473860f13ee394a1c7c6e508ea0ec4334824b0bca0a9440d835f14de322c1c788e711ca39443fc880f03d209a40c982d287632ebc40d8be6875709743bf829b0aa638121bfc25d0a350a3e02e807304ba0a3c6468c28851f0174039825d1b921c1c0e78bc91422092c147877f1bb22174338829b27ae338c6eb835f040617fc2ab834d91b20a447c2428f851e09762ba829883e70d341a58ba480e7084c03941638afa1014337830e80e701749db816303e601740398d4d04ba14ec6b0425d9a9a15d477885511a6501ce0b181f300ba45d412e853b04ba34fc69a8d490ace12441bf91b91a8a46e431f8481039e173427480731a7202949138d2d080224fa1bfc53f1a45097612e8d3f1a9e15d477885511a4909761bf87510ad60ec4246866f075639948dc810d1aba18fc6ac84ed1a7234b4342825c875715ac98283ab0aa2349a1d5c57514fe50a41d543b19a8215d453f8ef1277a05a413d811f0757073c9c388b486ff34d469b85751de21544690416380ba4edc0f9805d191a058a13ccc9d1c4638246e3833d06fd058e259816304f2312c29d8c3a84f309e429d9175039e311c1338c0b075644b424086b90d821734131841084f330cc8ba930518060cf424c41638966111c0b18279297a4e4483691b926320ce4127853b1966395c5f6863f054e04440f486650136247a13cd51902c7371c6ff8e092636058c25d83b11b2652f4896939120da388c36c8c9d06721c0413c4447896617a4a5e835d272241b48dc83390ade131429d84470b9641b419c81cf06ba0afc0be81810902173455090988adf0d742b781630a760c9431d8db88b972f6c71491830b9515be1ae856f1bb237548c18bc88bd312cc8dc835d22ea4c142f485fb098a0ce455c45fb8a7631ec2a88d9518a22efa262c35d2a1613140b18df5192631445e845e98bd214ec2a88d7e8bd3321c6df8bc70f3235f22e5d305193d15be9828c88898b0d7419282bf253637d4475849e896715d40e791750b8e2f040398caa8933309461b950b186212cc60144479c5a37645f48c51195d0ec629f8e0887570eac29f855118650eae60f853b18390dfe38084b2859f1f5c16743739f6e2ed21acc33d06822eaa1a4cd8502e2)) (q (ReplayFast.packedGroup 6 0xa8414e801706fa1d44337817f058e147c70795df0d0a53720bfc37d0a1e45d404e81af002e0a741508ab528ba48d425184510a760cf40bf832b05d60eba228c017013a0a741508451035d14ee00b84a3278e1df4228833d02fe0cac175880b0f0633c429d8d0088a33f4c08f8e0f11ad0df600b809d035e0da4022835711c207ac02289070eae517414e867108a2537434d9356835f02740d78363157211940d7c09d053e005c1be857b035e15be02382d111ed0df604e82a1053a005c1be81ad0a3f04dc09791fd075a28821bec09d0a3e06b47e9837c875f113c4058783075d147e04e829f002e48d426e81ad152e128c09784830a3e45d428785678dce1df228fc017278e03c204ec01706da073c0e3851f0cde02740d1819f0a7f15043b043af99be14fc680409d802e0db428f850f22ea073c0e58499246a02740cbd3bd0d82490426a877c813b005c1b6851f0cde072c0e3809d0ace4ef48dc86c124820ebc0cb8029004211fca4b899d072a22f413f456787661de423f899c813b0db428f80170a1e45d40e781cb093248d4251809d0ef915061ac8a450dd9147e00b836d039e072c24c80f0875f0ebc10e44eb8c923c42262c1cf0e2a0adc3a284e30e86012c4bc41f983f205ca236c4c508da317a262c7830f0a318a259d04522da09848a2449ba176459c165913289334f1c83591cb08eb29b4b0888bc88db1e0463044698b8e165c3be444fa2ea1df20cbc6a90d561a149e5409d832e1e0c04e43af88e608921a5c23b14c10b9609b872324e20d2c1728dcd075e02ca208ca3105da0bac86d44078c0a492a1f8c18d03123f6210bc21716c90ef69b2843510b2498210dc26d0435073639182e48217444c0e6810a87371d5cad140379dfa3b6c7978f37281a00da045c65301150cf619e8f4a86b31ae435f84e0869b19dc9c3434b826e1c8c49d434784c207b219ec33d1fda05e4843433d830e05dc80343338752269a185c3590696147a171c72305c50bce282850300f50b8e09b9317248109e60a68ebe843709c483841cd8b4216748884111a29641d205dc1e90cca09a2056c54d0b2902a638587f6813b14d42a38e08802f005c199801710b6005c8ba809d015237ec2c9895c815302743c1834c813b005c0549175013a02b405d8017015a0274054811122ea152c64040ad813a02a405681112c1e02a404e878317ed0656126874f2aa102b629a85471925027600b885b002e221400b9175015202740568195032f14d42a38e04832b1e0c24c854704f102b600b866f22ea02a4056855f032a04442c9854b039a151c6c78d230e0e099c171821b19a5044600b91750152164c28583ff022244b435f91d529821b9ca8e85ab0b6640740c9909c832b005c8ba80a9032a151c70d87831c3d065600b9175015202b41cf8547032a065a171cd93073630720cbc54b039a1e0c6c74195802e45d405485930a1619bc04e83ff022244b41de86bf23aa5304373951d13ba16ac88f40ad815a02a404e85350ef6161c2a38dba815b0274054801722ea151c0564111a852047c24d91d4815b371c3c18dc281530ccc00bc0ad002e0274054960f0a81042e8c585b7222902b600b809d015a02a4b07810a815b005c04e80a9015a065c29a929f0152044417182f30dbe13bcb0795a51cb6357c67f833d061a06543af860f0c223124b0f8e5485e7583c72f42e38dea385a0cac701119246d439a41118e2252ec70b40ad813a02a42348017013a02a43c2960f1dba14d46ec4017813a02a40568017194a1e046534017815a027405484111992323c4ca8195022231cc1798671002e33041cf85610e0e33dc64d848d23da248c437860f11ca29ac4aa8c06802f19c4389862108ea288c00b899f0d8224d2088ccc90b260bcc2a08995022233040b7830b106a301c1a3881b18d9065604e80ad082202a42a58c82815b02b404e80a90a8e2532056c09d0152164c1f88195015a104453e8dcf1aa6101c541839b18820a74259868b053a522471e8a5914ba1c9c67c835b05c61e4a203cd530e2618844b98be106ae38f4227840706b65232227c35d291902b604e80a907e206543c085610e0e164c262867f09d60e6c227846d0ce2151c70e8c39073e190414e868b14d649e445084b32c2611bc42f80ac88db02a43c0846d0a8e02a2227c0a90b260d5c2a385f5187252dc50c9250815b02b422744eb8152151c6a544c5813a02a40ca878108d112ce68687bc8933151c6a643f1813a0fc40ca4411813a10440ca43f181520fc42c980f087e312cc20880a90b2605bc41a849907e20d1c2a38c148933126405444bb87b65132259c713082202a43429567022212662a3846d8a963642234c5471b8910463c080a8869b151c6ff43478f7a1d1ca57821e832b0274054819525ed065e04e81958a9a02a2088c7130d0a188400b887308ea0ae449a409d857a0d340cb8111013a2fc4653409d869a06541a387830ac2027405dc535195d02762c985850176084c28584eb190202748284347869a0d1c29a8cb2868f02ec64e8551190906565d48783175904460cb834d082204440ca87830a6a38b20cac5351c6104461a68469068e06542c985851de2142c236878314ae36646fd809d022219bc10984b30b3e169c495901c88db06542c28ef1138e37fa234cbdf0f062f8a208c197032a) (q (ReplayFast.packedGroup 6 0x1ca110c6c50d7a514c39f41f9869a1d8a0f5c173016a1eb20c2c01b0309078690c87bf06021c84adc416983f205a43c28781156505a655b8783155d03f604a8368817301ec1d68220812b05a40d0800d06aa025432a8643001a05a40ce81e106c61b1490c86d324c2192c76b82c70d520a1c23180b903e601b407e8fba83c30d8c32586d30c860b844e086a482f301940318a8882d300341aa832b012a1b4c006816906da48dc8fa816b935a0b820b4c0950d8a3b5c0b581b70b2200341a783550da648641b691f5053a0b840b481ad28ba142c0bc85b900da3cda0b4c5df0bba23bc0b4818580c2046a0b5c00d06aa1614078415da8062c7a083c3ff08e903f65f7878109e1025604a800d06aa1192059c0250235025605980fd012a195c326800d020e011c0a8836d05ca0a846a841078eaa1d4c361834f06aa486410b409581660db407e815d012a48d42c78671053a569434389ad189902560ae800d016603f404a8355020e51740b541078656530c0db81070b220ffc12940fd801a0d540c2800d06aa02cc0ae836d001a09ec14e81eb0b0616140db80fd0c8e193ca6e816a81fb14ac36386af01fa2e6c373415d801a02cc04a834f051a05740f0836d0ea60a22146c0b3001a0d3c04a835502ba069c146875518ea085a172c29f09050a361b68a69051303ec338828902ea542434d951a8513148c9f5958e82bb00341aa80b305b202540ae81858eaa07aa0aec1eb06da003413d85230b064fac0db825314ce056446682890b5e16cc2a5854d112236b2059c0b3030a1d4c2c682e5015653940ae41e18b1a408ca8e815c830b02cca2e800d069e0d541b694d32a5242b414f81ad09ba078414682172bea04b42338184851b160c0db8a9b0dcd078634d8477090610ac097818482bb0a340db40b3812a003453181a9034e07842c3858d0b1e0d3c53181e11dae1b2434391a101661d4c1b682e1053e07dc336865d2a12103400d95590a16057442641e186aa224c1a7838f03c20a7414f82d580da0ac418092190e42558c17042cd8f06127213ec27b0d920ac49bb40958cb2192432880952a420c24275416b859206b204ac6510cb21924006834f02d6161c2c6858f06da024497d87770d9202544d689eb0359025632886590c92298c1708095053a31fa0b5c00d04f60d6416a827d06fe0db426e829f02d6194432c864902b2485c166427d801a0d6416a865b0ca21964324834f04f602540d380fb2a12160c2c28521036e1b5c1b6827d06021c941cd86e701d21a8430584d709750e6e0ac8a270512182a1acc6510cb21924006834f06aa298c04a81a9034e224c1ac829d04fa0c040364359871e078610e889312da09c40f08237000e147212dcc7f14b6096a14bc7851af107864b682371126281c10e82970a3a201403f87cb0f460784800428d851a1b9a19ec00507024e1ca8e843686673f3407842e58d0e19c418495210d51027ea08809e84a70db49f586e6843b0fc4547421baaee1d820fdcc091b6d07860c48fe4832f0914af781fa82f33d0c79281791d5d05ae0b587310b5605ca0b5c16b201a0634878416b82fa060c80e4135948a0cf426f411985b605ac01541118436044204ec271012f11b45e6817280db261440587830f0a2ed201bc253254d005e2088a3121c20bbc8ab400d813a01b40cc8369002e48d401b8a6906da0a7c14e8047025e213408c819706a245d47e98137012e3bc43be84690f4a53ac1f19155026a202c3c1800d0aa226d209ac9cf0b76168c88d4097813a01b40cc8369002e48d401b8a6906da0a7c023812f109a04640cb83510cde04d409b8175012e087426a848308660f8c245419786ae05be0b780f082330a7c2b7406d806e005c0cb839b053e0a8403681c706c61d941ac8901092d01b61cd829d053e065c01b809d002e0da40da8d631b9a0b941a8942906660ea434491750cde1d4426884c907ba01b422e83b5023249ac0f086310de61b5a1d4c197002e00dc33784970ec10cce26f89ab06650e6e0cb866f006e005c1b68f85038e14fa1becca30b3e438c83e917922be00248b6433d8096072c0e3882b124a0f6c3554197806e027400b819706fa012c26884c907ba0cf414f829d0542213444582f313aa0da40da868908b211741ab811907362a4c33686dc86fb0cf404e829d006e0df40cd83691b9a0d5c309816f0a350df601b846503690cf600b819706da3e141b38a45038e131428a4197806e027400b84df285226ac232804b06da0a746e683a9109900de04e8017246a160c2bd819d06d20cf48ba8351006e065a10ec36906a2113a01bc0170b0602740ce8369067a0d4405991a10cde1d441b6829d053e06a40d383af099a00dc10e821f0d0a100a01bc017013a06a40ce83af099a131c0d38a6906da0a7c150833d28520df4504858306d20d448d094e922ea1d4414e857b246a128c3be8b73006e264c3798893071e0b5c318880b0e5e28da01bc275113e1a843ff894f006e1e0c4058ee4875f02740d38017033a0db414f82a1067a50a42c1836906a245d414e857b246a26ac4bf83ad08fe07342b3437d8ce2012c26589ab141a20ac2418438867b005c2bd832b8b0603c2168c4ff139105fe15b89c8813b02740bf81af86c62ae4232417f813a06bc022829f002e05fc2bd88f705a206c20bfc09d035e) (ReplayFast.packedGroup 6 0xadc4e54411856e14521f4c3e91339103622a864483931a842e6406988221034316862f0392142439b8739082e01a47c241c98902105c0e485cc882f006402f80a4865f19c4344832f0941104620686270c7d103620681d118fa1204306824b00c2018c032925a881b31f4240860d049617342848507081a018c92d440d98fa12042e685070c1a092c338842f01c2227412194df072a008c8564403895213da17ac0f505ea049207fc27101fd0c2e34b8691212107d618581f4816b05cc05a81d2822b03b4256811486a7163402e41d383a6384c16ed23500b9074e3b483530eb231c402e813b05ba325413d87150e7a1cfc3178627056e09240e943539c220b749828c9485bb0b140068b58815b0b746cd80ad0b26100c63c8b3506a601ca201cb3506930b1400642dd815a164c3ac81f3166902b659a8d97015a365c8ba8d9905ba45d46cc8b35118a34941a4870d00190b763c18d9c8563025416e42a385624bfc50b82a311e90c3689684811c061bcc31f95270d561a14a4c83e5004618c403880a485a319bc3a8912d1c061bcc197863e802b0c34ad29175002a4a7c1684015861a231400a430d8d0e45d4186929506510c36462830d03aa4ef2186d175061a2d7c29783f1ac1e2dda186d5a5061a2c2cb07852f161d0c360b882a9260a2bd41868ab923720ce45618b5b0c22181a168cb8d162a05c45ae427d84fa2bac1688ae10f021e0c1f88ae88803140c15b8505080109f6ad2827c87e345d4573427d84fa0b4457092b10b0e2b7c2978ada84fb09f457342d1a7620b4456e923507b64f6457543db839e15ec1ed42d1a7724ec49ec829b0e0e2b543a793bf271e2b4c16882a904ce2b9c1f885750afa2b7c56c8491093e239496b95390ba22b949058ae287e34ec40e78ad70b910f6e27f85c6862705049b48312868b35dc3c18d7a85bb0da423290c9001905ee0068367053a0a7c14881cb038e4e0c76e93cf0c5a25e43108627133a00740fb82dd02f627141a0801725de0cf21a0c345068225621ddc00d04a60d4c14443b589e61be21d7c19716de1c045ca43a9ab2a16241dd439b84f61c54950873d0a0a240a0fac1f518b50e3e213842106010e1e27e850110990dfe1688aeb13762cc2168c2d1160e0d745694373a60a0032047c08f299109f656d8ad502e22b4a002c00504f90236002808c86e300144f84361800a308a1acc0050ce90d36002937681270014049433f800a263a19ac00508490cce00286ae84930014124432f800a5482141c00505050cae00294dc861300149f54307800a4dea180c0050cb90b9600286d685a30d6c4c642c78dfa1c2458b428d8c92194435142898b2615ec0f94275911a21e2110c0230052102441b42058cd2199c55f41f5981e2af419f8aba82330cbc08c41eb85620c1a0f3cb2d06b62c5a0cbc6fd0e0e2daa0bfc8db0a5905ee360882682f3065c0fa414d85a205fa0a4c31b06e502260618088821b053424340ff818a27ba033c3df0af1004611984f8800b03fc002400f95a2363c3c28d90800b004400283810bb2176c2ef800f00c60124025817900ce3cb47a38a9503ee3ca2033c00f030a019a04fcaab0f21019e007806100ca05240088515013e0a3414485ad145d003e007814903ce00141c0843706c2038c3258c56801f052400780110bb2176c0f580670a96150c0bd810c801f003c0a480110a1651e493182051e8e08847ea8815239e0b92110c011000a10642d88ad0840b0044922417b8bb2176ca0d410d80222d7a033c2750a8e08140088b3e801f052400885db0bb2003c18481ea801f003c0a48011115a3d1c1958328801f052400880050702176c2ee810d081e10dc23f89ff0d420cd41dc830902f6019c0b980b51c1a36f411083710bda0e7c00783871e8508867e587311f1d04360a4810d0612330a0a4c10d058e088424085bd02910b1e92982210022192c32192590d5109d600885d90bb63632110c5c70b9a15d45cc40a7925e1e1448e409f8d4e00440bc804b008e17642ed8911125e248449386110f51019e1998f61046e3d8a008d23b044200442e18066802300141c084370022017c00c809f014e2cf448240678022027c362864b123a45d43bb82751265004611082c72476056c07386c50d7a019c00842758f0209d2163d23b04421b1435e923f0b9e1cf2146c301000908861b6923b0d8a1af414682211471052632986d102910a3636286bd0e7a0a34321913906da027c35082c72a52151459e8b32851b48ec1b6850705190ade27f82b6851b027c00285d90a120a34426433d92ee2a9c20b89bc866708b41158f74865716b47eb43098b6616ac7a14301894a12b477c42e5821a4b82163c0050bb257645ac428d924224341c28904850f15ec4d6417b858e1eec7a1409f813e0034369817b24ae1b1435e873d030a25e20bdc09f05ca0a3415b86c50d7a293439e409f82f61b1435e809f04431a8439e409f86de0b9404f815902f60f9c14682b70a19027e086828d013e0cf4199417b953e0c04172828d050e0c2415b822102f50c26172830102b20fac146850c850f0b940ac83eb0d8a192c32186bd030a0a1a180c64b0da6190c00682e123ea1aa2172c6c52542003208bc4ab022d0b1e0a7814d1e5d0a3691d84ff0b26190c89c81f285131f847a1428780d21aa2129c5930af6))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc0d58fab047e3e941f3850d0b2606fa11fc0d31559050617385d70ba600447b282090fd6010402a8ee7005e17540cc8f1f01de0e6c3c4401180aa3b9c1738f811a0a050479981991e3e0034008814fa2d63d3a0a5c23f0089051e2698fa30086013c09e83c92945050602a8d051f023b9c0aa82e7029e0ef40a58f9f07c6051c50587d70fb6212c941844d1e9e04f40a0414782aa051c288414b82aa0ef40a78f8100aa3b9c01782e7026e28a40a5872700864ffc7d1414b877a013c0a59275079e3eb21dec0d301a23e947bb823f0291053e02a8d050019052e1f5899d0a2203040a3c727145105063b68fac827b17542e984b109a63e8c1e483a480af05542ea85d10716287421e83c1079e3e947d18fad0b86039c269807b26a9015602a8f811d1208b402b40559fa60b9c74485d70ba601543f4820900af3d9417f824880ab0b147c082e71332013e0278f3302963e02027c04f03323c2c09e94f11dcd013e02a804f00ae175478f8f81029e051c0a08fa71dce3c2c0d089ad1f56067c25884d31d8e3e8c22484268737020c1c6c19f1d8d0d7e2e985d10c2d015602a8fa7029e3e0202ac0551e1605047c0405585ce013c02a85d70ba606640cf8f1f1f363b1c041835f1eca0824279946486bf3a2417f8f81028e092477341e383a60d7c0f184a686bf01742c1915d03a642041af4387844257721b1c1cf0442171a1afc1e317050d4e28c817d16e10cde254819326850ca65c582df16f50a46148878506510a460b9853307e1023e047829116ce0cdc5b5408f811e3b745b74291811e4edc5b7408f9646023c5b6877f16d61e045b38069196e2d52047c08f0cde45d49828b6b15ee1e0c5b38ec50eea0a443078ac50b0246e45b4408fa60a2bdc047917516d5023e5a38769011e09f46468660840719fcac4408f96de45d45b5866106362dbc8ba8b6b0e060ebc21d826b011e26441018ac4811f073c8ba857514fe2f042e4808f23c50cde3c1878516de00545b642df801a0cdc16f91750a722e5a16fc35316622c1419b82df159e145c35d85e10a5e392c0e7843322a6277a1a9c00d110a2e5c29c8336868304dc70742df866e14dc16f433d849a0a9c2fc83271062254425691c0866f00345b143318af6171a090d3910019047e16482490242047c271807723590c6635c927285e702d42278c7685bf00345a142db801a063a007c00f260a0b7a007cd9105e6363c16d93b7001d0bce00783db0b2607cc599400f9b22003c0e987811dba364a16fc00d1665004e342848500250b6e3bf8d92857315fc2e342b18e3a116a14dc6850c4a084494c4293968200545a142218a0213f40158f84827f04fc767812a82df332c3a3816f04420a4c1b6823f04a2166a149c0e702a60fa43a183e70b86105a110c16f0e8e0d9c350823f044105be665816f05720664930833106c613aa0b7c74722ea0db411f829305361d0c95682a1008e24042fa821f02de20d214dc36d05260a56150807a85271c5c15c826284a305540a442218e860f9c022836884070cec34e4019803210020f5c0190735078600c838682ff00640bf41d18032088208cc019023102e600c80b8836f00641de41b580320bca0c8c0191249061600c833682f7006416d4175803207420b4c01912f1052600c87a4814f0064884408b8032173a03dc0191205019600c88fe80c7006447c406180320e3202fc0190c6d012e00c88ba80930064944404780322272022c019111500ae00c884c803b0064015401b80f6006600c81cf0039006600d80190eb205a405380190eb201140f9800d2556061415b94b9014e0074006804702f60b7a022c0a70a9a006200ec0a709ba0074006805f00c2018c03292f112fd007600c80a70a9a154c2aa804503a627b400e824a808b029c00c85550aa60ffc4f6401d80be022c00e943700c2019486c848100d254b200ec0a70776029c00e8583036d007600e80a700360064022854d152101160538045008e0eec0da401d8f02006200dd3b70ef60064053854d06a500660538373029205d400c927d014e0034159857f033a03f200cc0a700be00640528045029230644bb804b003a011c55b800d0c2a0d3c53b81e1137a0d7c00d820316e614d40f9401b814e0184024801b205e455c0c8811b216905d60a480a700c2006c006811b29710526053804b053605d439391750bea23b44f18977154e093c4ac834108ce0b140f58edd137a080c96e8149067a2adc128845505f60a54149883102820c6494b882512d6219c229417588c6006c00c82b102ea583c55b83d708b90ac605384dd27d2073c1584467801a029a231c373014d11764de89e304ce2aba22ac9e30ebe2a9a0f5c71703d5080e4bb8aa7040626f2228c565092213020f5c049008e07aa14dc049008a57ca053c29b014e24cc00a917507ae12f214dc0a7110a24ca053c0a7126e2ca40e7951708ba15ec2be85751222242448a845108aa0a6c4974451814e24dc025846308a2249a231c8fd014e24dc40d88f30a7a0bdc482445d923a029c3c0893688ab029c3bf893688a317d43bf892e814f1a1c76e9295014d06c64d181b0889f47ac65f44398f0a10de0068b0088671a1416843718bde257c1b8442f82fa5012215c3c512c1109e9ba931c884b4d24551441d85de106609f931e830702040c1841c882f) (ReplayFast.packedGroup 6 0x3e9c26785a71f55014602a80511f46010c0228f7701a200047d381550022013c0178189037a1f5c42587e928d23eac0a081391406051c0138f1f07220204750414182aa17542e984b1027a0e941d38fad00b211240a78ec71eca0904489405180023e9c0aa84d30bc500061f0814b00a2000204fc5d50ba60f1c04f4051805e00b47738ea102a2038c00d400180023eb41ea80451eee08e40a580511e6603441f081bf1f460dd426d8fab0b420504097801b01ba3b1c01e85c11f010506008804f135a52947738ec703121f4a000c0511e6601147bb80111d1205040008f6502a63e8c0c581bf038b08dc7c0418b9d12174c01780311232062c7738f4f0c0600a41b894d6837f010c0688011009e17542e987a10f221f7442583a5096226b477381bb8312282a0c5c031005a3d3c1c98ea082a70dd422b85eb02a500061158000828301147bb80511e660344008804f1d1201641e38fa306ea136c22b85eb1f5616840a98f650282053a0a9d49d0c0a077c1bd8300829f175c2e98152829701147bb80511e66034402785d70ba601c403a8227029e3eb41f48f6500020f1c7d1837509b6052a0a9c20704da3e6a0a7c22701a2013c2eb85d107aa00047b2823d1f023d3c06288a5109e1f8c3ed81ef069206ea000c0d1009e175c2e980011d8e06ac0a5cfab1f361684136820702831fbc0e140018082175c2e9826f040e1fa43f687910f6a0004057407381061e1a028c3e11196039c0cc8f1f044e054c0228f770bae174c0cf8f9b1d8e031c138818b0f6a1fb442782071eca341c7c080c51f5901162eb85d3008a0f840748f8100a23ccc0a988cb00be28841138fad1eca01cc7d380c511461fa410482eb1f3501ce039810d8b86272a028c0451f02004402889ad1dce06240868fa704a2295411382431e3e3d3ca2c9337026104360228f81002201444d68ee7031206e42dc84a903c613a402785c70e6210347d183c709f621ec45580c50d423eb2028c0451f020f840398fa70b720142039c0e902aa094402f8a21044e090c7d68f65037e3d3a028c04507c201cc77384b100a201dc1ea8fad025e017a03bc04f08050146274804507c201cc0a084b1009e21ec43a88770fce22ac42587db018a3eb40288053038901467738141037201142ea85d300ee0e9402880cb1f4604c4750837507263d3a039c4b101d2013c0a8805f003628847c08fad044e090c7b28f4f037e3e9c024c73307aa09d40624045808a3ccc0248073096204340a0c2c903123b9a086cf331f4a3e9c2db83d101a6004403b810d050e171203bcfa71e66013c9b18ee680e701dc763803d002226b4773802f008a3ccc7d280491f4e16dc1e880d31f02013c0a087db037a003437480728283013ca03879f1f5a08cc1168f4f023327347b24077802226b477380451e663e940248fa70b6e0f440698f811f36052c09c8077028206ac7d185c506ea19141d48119017a26120a5c02f0022009408083111e3e3d940bb8041045a28aa0a3c5d70baa04e407587870fae06f2024c0451e663e047d280111d1205541f181471f5a091c52580491d8e0384750814b02720c1c288414b8baa12c426784d31f563e8c50f87b9291d051e0aa80d30022013c2eb85d504760f4c0a58f4f0486006c4d380e11d8e3a8401e802d26ce01fc0a3878701d604e20a5c23b002200c40a38a55135a3c7c7738131266e1222022cf810022174c2e8814f1f4e0f8c045804502963eb41a582431eca3d3c0df89ad033e3b9c7cd8ec7059609cc17c41bf8062174c2e8813d028e243c429414f81ca054c7c08fa5009e0f440a78a2100363d941138247048601047d68f4f018a00c4444805b01920e320a7c5d507ca0f647d68fa3018a228c42594e103423eaa0a0cfa71f4a16dc06981b9035606947d585c51e3e12d40bb810c80ab0b24773401180aa3d940088fa705ce175c2e98f81045a08243f5884105923b9c0a08f9f00cf0f34033414185ce3e0402a8f65045a175c2e982090fd600447d387f3111203147d682c91dce34143f181311e9e0f942f794d700520e52098c5d70ba20b2c0f7412d87ca1efc1b882450bde1c5c42240c58ba61744399823b07aa186202acf8100223e9c173804f0ba6174402a8fad0e6608ec1ea8619111220a418b40678baa1744255838a80ab04dc02a8f8105fe0bf41738e890bae174403382e506c213947e98f4f1dce0b2c0f787e310421132033c2ff05fa3a2435f80c500ce3e8c1ef8572818b03147d280d301920e3479940c5818204b41f4406780223e9c1e3804300aa3e0402785d70ba2019c7cf89cd0f7e3d3c7e980311dce1e6c1658a2480cf00447d383c700860b9c02785d50ba617440198ea300b6209442a8849074a0e2c27684ab062a3b9c1628fd280ab09047c082ff05fa00447d38e8900a208cc11b8f4f1eee07644e68f9f018a019c7d1863503ee05443148054818b00447d3804f0baa12c4098805f27f23e9202ac5d50ba2017c525801b1f4a3b1c07280e108823ccc75085b7083611c2008c055002203147b28f811a0a08cc0a740c5802208b47c0401180aa3b9c017815505ce013c2eb85d300223d9402082090fd21f5c0a08f33026e06fc76380c50f220f042868593009e062454e41bf826e050479982e70bae174c0088f6504121fa43eb80551dce055402781a51e3e)) (q (ReplayFast.packedGroup 6 0x6340be8ea11e3e50a413d81f90511001e2db80d307a2074c8f5817304f213a40018f9f00023c2c25884b91f4626a428993fa800717542e8800700163e9c1e680028017001c2ea85d100163b9c00884ad071500460088fa507ce00cc799815b01ce006c113800b1dce0f3c1e180451f5a3e8c3f58e730fc6014e7c081311e9d00ce7c0800b1dce062400380011e1617542e884ad071610f4a2089f5079e3e8c17382ef09623eb426c8f648023002c77380070baa17442568a1c80173e040058fad0476004479985d10baa001c1e78389081e056401980011e1600fc74485d728a6046c199931304923c7c07580531f4a106c2118ea10f124c240418ec680a70f9c02985bd0a4e432428d40538a1a1c5428a40118ba21754003800b1f5a0f3c1c4840f14ea107c750400b82b23a240088fa300163e94124805f1eee013c2e98a710e6e12c4a758ab10b26170c4258f330fae03440e1400b80223e8c2e885d5000e002c1c4840f02b23a2420d8ea1267a3c7c98482491d8e0e84538401182b23a2499f824880170fac0ac85d70ba2016402983cb07863e947d1805f1eee0024799804501ce1fac00d8e730fc63d3c0f781ed058a09841c18ea0801305641f580091d8e03747c080510be21fa41678faa8013056402f8f7707d60004785800b133a3e040048f648017175c2e980e31d42002c7b2826f076a081a005c0e31d420004785804f08fa1814a6d8a3f005212c4a4e840705ce09ac584812a800f211c41f88410fe21ec43ec800b1e66001c1e0805900a60f341e583cf07863e9c7d28fad1f4600447bb81bb1dce014406e80e31d8e3a8437c948b04d609bc21d8f6529b600a4203405180023c2c2eb85d302b226747c08de91ec9004600383cf1f5a0f2c3508fa4800f002c799883f0f8e000478580071f4e0044773815900a203041de80551eca3c7c20e8f8080a300cc42480011e1600fc027805b00860004785803f009e2124019805b044e001c7d380111dce05640058f33107e1f1c425884102923e940288ec701b6269c48083eb1f463eb4a5a822f046a3eac7b28f4f03520a049c58f1f05ce1062028c0071f4e0044773815900163ccc42187ab107e212c01980391f4601440708ea104ca514c78f40398baa174c22083a28023002c79988490f8a0004785804f03120452003c00b1e6621243e280011e16013c0038ee701da045c25583490289001e2e980011e1620fc42580571f4600cc424800b1e66004478f87c70f62211c455803f009e00e40378f81018a3eb402a805b046608b411b8f4f1eca3ddc0ec840704d60a047cd8ec70f46001c057405789722ac202ac0cb20463a8201cc033107e21240058f3300224cf478f40118f8e0004785803f009e175c2ea8aa301ea255c25884b9024a1e1c7d58fa305ce01f404180811d8e3a8423080d7017e3e6c17a8f65050213647bb8fad01a208e402d400b806600e40058fa709563b9c0ab933d00223c7a005c8470fe20114424803300023c2c01f804f00160304072805b008707147bb400b80863e940ad88470fe2011441f884b0066000478580511f4652d40058faa80a3212442380011e1600fc02785d30ba20f74480822700b6032406a8ec71eee292c51082431f5a3d947c0890f1e9d010e0ad88470fe2011441f884b1156000478585d30ba2039c1f385c3003614544e582270e4e12c430c8ab11f5a3e8c4ce8042808b000478585d3079a0f2c1e783c31f4e3e947d68fa302b6039c1f480439ce601067b28f8104523d3a01cc8490f8a000478580391dce4d0c1a48a98807320fc3e380011e16013c9b580eb024a3e6c1768f80802320fc0008f0b007e175c2ea80f50f0e020c0408ec728ba3a82005c0011e1600fc2eb85d5033a068c78f8ec701ea01ca000c3690002304c773400186d2066478f80011f3e00cc2eb85d501de067c763803d01061e1c41f80671f4e12b402b4003894a0e2a000c0451eee00047d280d5009e000c0058199034a069c7998ec71f363eac085827119ca40d2005c0031f4e01147bb80011f4a03540278f1f00163eac0d081ab1e663b1c7cd85b719ca1d02005cf1f00023e940018fa707a2167401c8fa30016067c76384430c020c12005cf1f00723e8c0008fa500063e9c2ce8557008a004479985c506ea0f647d283d11eee03540278f9b02f6070c3ed8877001612c432291190752261201cc0011f4a000c7d3859d0aae0f440228f7701aa013c2ea94e1087e12d4425842710ea3b1c005819f0b89000e01c8f1f0006015201cc0011f4a01147bb80110baa069c0808a55034a3eaca008f9b09623b1c7d18271291e1ee401c4003805e014479983e302aa01147bb80011f4a035402781770082000c04180811d8e3a8450a822724ea0f140848fa2808303bc0288f3302ee00bc1f1815500023e94008804f0bae175407c8ec703563eac11f87d70f0e010c0208fa31eca399c08480b7143503e60bb80451eee013c07f8f9a80a300047d280451eee00442eb85d50ba606640d0819f1e3e3e6c7d58ec710c609c401e80831f4640d4a0087b301d603e43c4802f1dcd00060228f7700220f840008fa700a23ccc4658199044e3c7c0cf8f9b1d8e09c40638083015e1ed441d87e50fda053c7b2823d04823e047a78fad026204f44d68ee680a300047d3815507c201442c9850d0002) (q (ReplayFast.packedGroup 6 0xb6016801102b2000c7cf800707c2175c2e880410f6e00cc00d8051048a1fac7a787e3068d010601680031f3e00440ac800b000e0f840008f0b007e175c2ea87f100a20374763807f00661ed43c580eb023500ce00380dd1d8e1be41388f9a801300b4008800b00063e7c00383e100023c2c01f804f0baa174c019884b0f621fa401c8f77019a1e7445580411f5a014407380dd1e663b1c004948b1f4611241d28fab096216f44ad4041805a0d7a01cc01102b2000c7cf800707c2000478585d301d205245108243008100ce01680110016001c0018f9f00023c2c01f804f0ba617444518791019603347998f770b86022c5338fad0e4e1862016c01102b2001c1138149008500467d38011005a3a82008c017000e000c7cf80011e1610a4a658a7518363e8c7998f1f078e1094008402d805a3d3c01980031f3e00047858e890bae174c7c08039008a3eb499d85ef00520de41ba81dd03821b6c7d182e5025a0f1c008893110a63d943f88de8808b005c02780490b5a4dac79940398016000c7cf80011e1600fc2eb85d5004e03ac07d933b1e3e3eb4040878f018900ce0018f9f1f0208ec11681191f5900b6016802f84663e02016c02f0b5a3ccca78802d1e3d00be00b804f005e3eb40248f80805f002c00380031f3e0004785803f0bae17542e98f81005e3ccc073815729e2341c78f8f6501ea0204aaf8228805f005c005800700063e7c0008f0b007e013c74480cb031a027c09f8fa305ce0bbc0a98f64805b005c00580011e1600fc2eb85d501ea02043c487c900d5005e258800700063e7c0008f0b096e12e47d5840d1f45002e0018f9f000e00bc77380311e9e00b4750800b1f4e10a42e9891907c2000478594cb1a160e5c9928fa313c23eb425c8f810a261ccc529400b81c60f840ac82310035001e0018f9f1d12174c0038fa707c6002c01789191dce056412487130e3e1442005cfa500163ccc06980031f3e0004785804f0baa005c75080391f5616940198ee701da061c0de87d70fb21f7442587c70fc621944e8941f1f4612c40264033808a00ca01cc039035200ca00bcfa500163ccc01980031f3e00e42d880071f4e514c773818900023c2c07680d3009e208c3eb87d90fba1f1c3f18865283e510c25880171f4601361ba8645292a10ec20787df2ade01647d6933b00a500e6019800b1e663e940008f0b1d8e011477380ed00b601fc750818900023c2c076800b1e663b1c7d280031f3e001c7d383e3009e3a2441187d70fb2212c3e38eb9283e044c25882c500723e8c322804d296215f42854039878a00e2026c645135252549fd8f93266652c422f81db085a42ac1ac4045800e514c7d340339f4a00047858f1f01ea00cc763808300b500ce0058f3300023c2c78f8fa501a6000c7cf803301023a840be85b1085e515425880171f46512c3228fab2afa17241a940179f4a002c799804f10461f5c42580d300023c2c01f85d50ba60f1421583a3038a10ec7bb94350502005a019c00b1e66000478580f5007e175c2ea87890fb205f40058f3300023c2c7d280d31549002e0018f9f000e3e9c1f18fa500023c2c01f804f0bae17540ad80331e3e03d40228ea1005a033c04087890f0e1e9c02b8ec701b2006c113804d0f363b9c1e2800b2935015e0008f0b01ea016a026c5d50bae000478580331e3e03d40228ea1005a00fc04087890fd63e9406780031f3e001c7d383e3009e01c4113879b00a20f4c7d64045800e3e9c0ad80df008a527c773404580063e7c0038fa707c6029ca3080031f3e001c7d383e3014e00cc78f815b085a013402285bf139614549e3849501e101160c080031f3e001c7d383e31f4a0004785804f1f56146445b8045128a1f447d18ec710720dd49fd856d0876521ca1a909109921344185861f0422139a026c15b00063e7c1f180011e1612c44e585110b7e3eac25f8fa306ea4feca37862a8067000c7cf80071f4e0f8c0008f0b006612c44e585bf1f5612fc7d18645033652c2019c0011e1653c477380ed005e00fc2eb85d5116e1f243e68789009a015c750807f0065015e0018f9f000e3e9ca788ee7005e0f8c7d280011e1600fc02780a70336089c76380c90f4101360018f9f00023c2c7d280071f4e53c477380451f4652542078375116e1f2496987cf0fce17441e98fad01164cec7bb8f4f0146469475040458baa174c026403383363b1a005c40f292a3e8a003c0071e663e940198ee700023c2c00580f50089002e7d280071e660f440018f9f00023c2c02b8ec7001601ac3e6885100223e8c9fd91f708c9002e0008f0b096e002c7d540579f4a001c79980331dce055c02b805b005a3a8406f949e80b703240018f9f00023c2c01f804f0bae17543c480550f9210ec22081271f4612c4322405780663b9c0418045a9e23c7a019c0031f3e0004785803f005e03b40198fab008a12c425c800b1f463b1c32280c908760154041819d1e3d01562eb85d5016101160008f0b07a222dc3e8887d0b5201da019c0011e1603b41e884b70b3a050c3988f80800f3e9406985b7000e3b9c25480011e1603b4910400b80063e7c0008f0b096212e4a258fa2800f3e940dc84e9000e171400385b701a60f440018f9f00023c2c027800b037a1f5c42580111f46525420787df087615ec32240118baa174c25c83a48017) (ReplayFast.packedGroup 6 0x85a02ac1af050a017404a8339001a4c140e580930122084c046846d07f600fc00682c5076216ac3c180548127024c99584a125c1024e046809881231d745d8809d19210236083852c81170234688808b01221e046894091811a34440458edd0f0a343a045cd0301160eec589408b9a06022c0398d0e81171dec689808b011b4c140068b1281171dfc6884087848a1a92040cc9920e609b483b407580ea1584991407b80f61aaa03fc00d002501f612a809305060a2a03bc2bb0429016603b800d260a01f42c9805880fb02040d78009001a4bc403e877b260a01fc03b829d053e0a8404389e904a20694235808b043a224c5d18a4108861dc42cc8de2811701dca298080810f0034adb8087066603eca2d81b0810f0b544494081835e002400692f100fa4c1403f8077053e298c0ac8333005605241f582d70c1a14ac2e492e080ff00240d794d328ba003415981b300fb094c07e4077801206bc03b83bb01f901de00481af0b8e165c05a405983c207ca02bc58320ce124c2c1805900ad01d66258559188501ce0048f8480df562c5cb406b826e4eb400640698e46490a033c32f2a6d017e31c80a104d1012e3c28b7680272bd402f806715de01ac582801315f2012c579856907ea1d2c29c8c7b160601a416891b9086e1a2c57e86fd04fa25544738ccf1575019e44280731605012e344801315f201d40f1806f16060b44578853715e9004e0358b0500961dfc0098b0302c6017e0358b0507f2012e21b804b22ea2c0a025c06b160a10dc3ac805f15e9004e0398b03009601ac58283f900e62c0c0338af10cde01ac58293bd0d721b643798af515fa01dc204801300fa2bbc133838715d901f603983ab1605004e1c286630ba201ac58286fd15e60fbc33f874b15ee15ac24684ed1a722bfc00983b7298e183c7ab888f112a237c43588af101221a464592a5063e0bc407b81d7055e12bc3e1811280ef01cc581866f0aea0c3a033c073160652f421b83ff0cee4ef4033821a80eb01cc581804b00d61e0c582407380d62c1402d806f95ea1d6465e806b160a01a43bf843680d701ac343929503c501ae00a8b031dba10e2033c06b00ce2c0a035c72707fe0054582878303c6092ca69830c80cf1afc3bf8b05196a1e140f1405f96061e040f180691979016e3c081e280b30adc38a84e10332171c005800d0b2e078a02bc7150926160c00480570032138202bc19906d5012e8ba8436800f00cc004800700961ef45228190809700241b64007801201e403880750c5e012c355800706d9014e029800906de05d40b481cb0e8607ac4d8405380120db400480530d561d0c522800680ab0d7434085610ee62394471886f238e0c94419815f02c21ad486083130985014e004816906d901465988b1b04be2e42004cedd0011013e3a784f4809b1b540bf40058d9e0012019c03306cd011e344844480130024019c1af06d10026004805500a60a8414f81af009a011c027829d22ea01742a4800d11260d3c53c400980aa014c150829f00a206bc023804f02760a748ba867105ae54dc0198155001206b46e685910a421bdc15a816d2b1a0d5c12d869b071d002633880bf06561a6c004405580a206bc534952928ba2604019c671053e00ac01983e32a4e503a029c051035e0a8414f8047009e45d40ac895b052a00cc540860d28a6527c13f852b25c101460d787430d421b9c150829f008e013c02e4047808e07243a1404f853e0a840da874300f652dc3a2871503d604ec027858b023e276a027c12f13910136a76832d035e0da40b78b0c80932c6c5888781163101163c28b1680870034020cb4903c500fe1a28781052d00e652f90268067017c0a48742805f0ba43c089d2805b16640f1401ba44e023200bc70f05f5004638a82b70e7d002e15b92aa8013021c4f240078006170c0ad841080070f9c086400180223e9c00b80011e16002477380ed0016001c0018f9f007e175c2ea806b0f921e2400d807d290a3a8200dc0111f4e000478580091dce3ae419b4011805e0024773800700363ccc0c480111d42032c0168fa300023c2c02785930b7a06f47d587d7097e2a32017c0091dce006c79981890b66078a00dc01b1d8e00b47d180111d420004785804f03363c7c0d181831f55006e2ea85d700023c2c0048ee701da002c01f80111d4201fc3c487c90f661e1c0168fa3009e006c45b94430df20e74173826b082a08047b2938b005e3d3a00dc0011e16002477380ed001600fc008801b1d4100b60088ea100023c2c0048ee701da002c0018f9f007e175c2ea8375005a521c25880331d8e01fc96240338072000c7cf837500223a8400394731f5600b4a4384b122fe103c019403980223a8400380031f3e00b474480cd018645fc7bb8ec708420244184403380123b9c0c980011e16013c45b8aa90f9203cc9698f332936066c78f402d80023c2c0048ee701da002c003803f08761164763801b818601fc02a401180063e7c00383910046001c00194851f3d00260018f9f000e0f84008815900123a8421480e328c2006a004c0031f3e00440ac800707c20004785804f0ba200240168f7701d2017c0a48a21048600e47c08fad1eca3d3c3f587f107920bbc3f187cf1f4651442f182c5096204740758128805b00240018f9f0022001c744802d1f5a0f247d1946b0491)))) (q (q (ReplayFast.packedGroup 6 0x545ca8b5f002219ac126831b086e0a9c19d86eb23722e1c2b8838503d2270c4478897006a479c3fd8813129653bc31c82d306ba043c4164011a2ea2cfc1a48010802f45d45654011a60a10da002d175000a22145964005a2ea00145a78015172a19fc5af892d12524c1421b82a700222cfc836912d06721afc37991d515962e1c0af824d0ba207a433283270bf228d4418810f07ee25443fc805f0bce47047bf86390f560f3c11c879e802345d42a18b5e800b45d45ba40038066000c15b81690e85000e0e7800503c648d45a4801b0322005c0d18557039e001491a8339000606bc0e381cb06aa0d4403f81e3002229141d6827d039a00641bf80510e0a2e5200dc0170346160c2ab81cf000a078c91a8339000606bc0e381cb002209f45a4835506a219bc03f847300322d1419484a306320834a8740198f062cb45928b8c802f073c0028003035e071c0a6801706aa0d4400c866f003a01e42399263246a150403f81e309be007c00d898b0942104c1bf895306f9007e26f8ac1077242440138029023a05e45a287830ac6079c5de401d800606bc09a819080330b8ca198068802f000c0a681cf000a078c91a8b48800b073c006800b012a0d541a7806b246a001410b854b0a9a45740fd4011850a00ec4fe4005839e0034005809506aa0d3c035923502e6149410b855522ba335a001c1cf035e06640cf800300220a140028137002e00cc91a802d001a0acc1aa800b00d9005e0198199033e06bc00882850342000c040827d001a0acc0028137039e0d54005923500d900160cf81af00220a1400181a1038e007400b808104fa0034002816b038e067c0d78011050a06840018017010209f40068005003a073c3b582b100461efa00bc019005e005a00cc01f003a06640d081cf038e0064006800502d6073c0d08199003e006400681af003a072c3df83550125007e00881c70d7e1b3436a86c706060d3200ec1cf002206640d0801f004a0074017818f003201343638302805f06849a8401980ba063c14c932b00310076012801f02660b9c0e7805d033e06bc0088285000606640d0800d05660ac422d93530d8e1bec390802f003a26cc018831d02220b6402a403196ae43dc1399062803b00340f281d10a5a4cac1f6840b07fe00740f880310a9602b2018c5610abe28cc6f58ded1a7a37c46c18bcf0cca19f4308874f049e45f413b402f80ea4cac0178c430abe30ba017c5610ac6309a012c19f035e004414280030342020413e800d004a0b640194025803e00440cf81af050a0684001808104fa00349a982b1039e3414011c355012d007e0cf81af00220a1400181990342071c0e58017010209f409c801f135a02941614017838e04e408281cf000606640d08017001a1dc43bd802f16dd005e0cc81c70272040c4d681cf033e06bc00880030342005c92b877b056609ec02e82850046202a00bc1990566071c09c8105039e067c0d78011000606840e58355002e4ac404940178ef60a140364011835e071c0088031002e26b409c8005004a0b8411e80392401005e019803106aa066415981c70342004400b8003033e073c0d781cb001601b410580b905360572017c00d005e078a00bd12f0d1a42cc00b403183421dec0088033033e06bc0e381cb0062500c01b815d0766188c0c24037806e0d5a018c1cf001a3f4c03f80110066000c0cf8199034206bc9c5837f04fa011c1a88299106a010c16d8225056e52da008c0330006067c0d081cf035e071c09b935100ba00c4006807f1fa600f413e916b007e0d44047801b0022011e0238271088d011e83d905d059641ba01fc007008500f6018803305fa067c0cc81af038e072ca838357076600ee1f48778806300c40d782fd00760b24170403b83b208f44a08039843207da018c2ff0266067c0d79403041e01dc018819106c21a2c03e801d06f20b244b881f70c524ae2018c64d142500be16d85610abe4cac5a940238eca0b3200cc08f0023158440c40038066067c0cc81a1039e06bc0e381cb002200347e9800300460a1400c827c804745d4006801500fe0d440f1916b177a167c00d855b27c6126428580ab011e2e0483e84b30abe022200dc66f082611e40234019800645d40e78011001a00540d7819f00fe3f4c33781990342072c00d801909363e4450082cb0075006e24c82f30a16457c8b6826f20f900660f1801b004609bc83f859f0ab6006483e402383c645bc2cf855b003245b200dc1e322c2167c2ad915f00331a240438062800706843bd8002802f28b409c40038396071c0d781cf0022010c0b4807b0e8600640014011839e06bc0e58011002e1014083401783420664294801183421dec0e7801100ba0d5400b80531691005e0e38011000a073c02e819f033206840d78017054626b409c82e1003e00e4a4b828513e601d45d84017839e004402e835503320acc1628339033e068409181af03962ff401f83fb049a00bc7de907f220a45bc8bd803d018e020c11b880304d609bc00b9161011a0244a4b801b0046008434283bf2496087c4a09197233e293c8a383c9233600c44a1409183320684147408d86aa067c0d081cf11864b82017c1cf0022166402e401186aa0664159827b039e04dc91a801116ca09ec0089235026e0d540cc82b3005e073c91a813706aa09ec00881990566) (ReplayFast.packedGroup 6 0x226c395804c801f01640d7803700020974023400d80160a7414f81af08f616f41288dcc801701640d78037000209742e68481008d001e0aa81a70045001691a800d0003023c008800b0002078c00380748003002c008800116c600142589579002a0bdc2ba8007039e15dc02085c917820084a6491e2801700440008b4500020044567806d0016004458d801d049a00145b1804f00de20bcabc88a707fe2f12005c00100220142000c011003a00040f187810ac201d401d800b000e1c4c024803106b6251c47191c729de0ce40194001800205d4004836f00a600a2000c6330e0e004400e801308de1204007867f0ad6007c3bf820515962cfc1a1800111ce005a000c3ef003a2b2c126874f0ff254ccaaa85d100022e345c3802904f6441a00fc56b0cfe1c1c008801d0e9e00ec035802d049a005c33583ef11ce2004a999555089617440188399004e1a143908856802700443198707003a1d3c009800f0cfe15ac00f803b005a093433583ef002e239ca9995550ba200c49dd8026802f00744aa8016803f1dfc59f854f16bd004e3a782f704fa21b41ae868100261dfc496892915962d3c1a1866919160afc47191c72ba60c841fa808507e60ab4155878d0faa0592009c2f704fa0d74383803b005e00fc2b58c8b11ce23944378013007a1d54ac88c17004a007c19a84ed01521a1401840138e9e0fd46678027039e4eec2e6803109d20e7c22840118d0e004400992950521004e15e802f253e00c41cf867b276e078c2af80112c1e00fc01e84ef0922245c29888d308de1dbc01640118e22002e039803500220074021808f0016004c4d780271dba0014003803906b600ec014948c801726bc09d800a80873b74002800700720d6c0f185610086004c44c860f0c4200c44a388e7252e2324032802e80873b74002800700720d6c032802f18a200ea008cedd000a001c01c870903c6007413e805300260044047856100d21a72008c057007a14bc012400ba542002c0f5850500e2004419f403580e600d476e8050806b01cc02d401d806a007403981e2806f08841984035965a00740f180350efe4edc598401d806e2cb400e8edd166100de3c28034803b1e0401a4019958e25f401d401580de2d8a006ced7001a283c00c800d0d261c7438d857f002a073c52a8dcd06d900665eb800dac1e1c4400e800d05ba00640258019003a003401e40198e22007400682dd0a6600fc16e801d001a0114299874d006e1c643a9804300621b7c1528531003200b4033802e808b1c4400e800d05ba1c74022871d003a003401c4037806e1c6c9db805c806f1c4400e800d006e1c6c3c28b6a806f1c6c00e800d006d013e58d82a916c6123400286e300ee013cac085d1172218745c54077800a1c4c38b8b9116360aa4ac04065801202f44c5862113f901062ba80648007000c020406f800601ba03ac003169101b60018f3c8093000c024406b80060ba2034c00303e9018e00189fa80bf000c53240558006207a028c003260101360019320808f000c28d404380062c0a01fc003172500f60018b788077000c566403980062c6201bc00316d900d60018b2e8063000c5c7402f80062d42016c003168100a60018356804f000c5c4402580062d82011c5c70292172200fc80d09d500761a780328037000c232401989221c042e991f106c9000e9828002801f2d3c5a9877f001e2d42002c005172d00560e782b8802307dc05981fc80070034007801104fa000c00286fd260a004c442801520da3bc489683390aae1a740ea400f802209f40078003000a4c140098abf110a2c741ae918323722cea008c003000a32341fc400f8006001437e93bd04f6004c00788851572075419c8019000600149de800f002a22140ea826715720ce4008866f04f6004c379855714fe0c3c0af83ed002e0d7445c88310d622d3404582bf070e2da200acab9000600149de888503aa0044007827b00261bf43b48339002a006634e8017991a09f200ac55706c62642008c00f0cde000c9de827b0026001437e8ec508f6221414e81af03aa09f455c8339100e1a72007c00307f20016982837310b600144429175168a2d8c8dc83291716003c2a181e2801f001433185d1110a0dcc42d8b31260a004c3a793bd159e1afc1268571239a223c5a983ef032a57e45c88d7104f900164428011000a005400680031b4a4e443868cd91a5605c40074005802e00446d786730eb24b94002401780220484b018b8a80232214008885b1a6622140908b308023216c9828011001a4c1416f866f00262dec153906d07fe0ce410d8acf02be0934193883112a21fe48e080bb0702026c15a4011a60a1d64002c00d0525000e00886770ece005c008888522ea4e4421b8339003200545af8acb165a2ddc5ca8e610dd6123c153824d0036057c00181e3225a073c35c86c10de62e1c2e886650bee2c5c131954d17820ebc2be883d04062d3a001c019002e45d45bb8011110a2cb49c88437067200545ca801b02be001400e819700060b1a00ec55d0d3a246c13e400380060d0200dcb2d15962d7c89686f3067a2e1a00cc1210021005e008888522ea4e4421b867720da44b41ff83390d7e1bcc8ea815f001a07545658b87049a0a9c193883112a21fe48e09389017500460089175110a0dcc596401186e6005c982917506e6)) (q (ReplayFast.packedGroup 2 0x34005829d00120a7c0078013008e0c8c0084013835e1822008c671086210d40db89e50c7e0ddc30681672776018499d87250446095a007c1af053a01640028037000209744c8800d001613a413e800904b242b4007867105ae10d41fe951107da18349dd81ff0c1e018c02a801900be1a0c2e98e6d13ae) (q (ReplayFast.packedGroup 1 0x1640048005000606bc0008577001d0006006800b00b206bc01b8001053e055401583eb051a001c9249261058204e2007c059000a06bc01b800104ba) (ReplayFast.packedGroup 0 0x1b06da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33607 : (runProg 6 (evenMask 217) (s33607,get4 s33607 0) p33607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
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
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4527 := (m.poolC true [38, 47] [2] 0 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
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
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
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
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6569 := (m.poolC false [30, 33] [48] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h46 h64 h78 h79 h86 h92 h95 h96 h106 h120
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33607 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,Z6749,(R u1 Z4 1)⟩,⟨Z922,Z4502,Z922,Z922⟩,⟨(R u117 Z1907 117),Z5193,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2645,(R Z5761 u106 106),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z180 1),Z3737,Z7028,(R u1 Z180 1)⟩,⟨Z1161,Z4653,Z1161,Z1161⟩,⟨(R u120 Z2070 120),Z5360,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u53 Z2821 53),Z5866,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z3996 u78 78),(R (R Z7344 u92 92) u95 95),(R u65 Z424 65)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z4796 u78 78),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2275,Z5487,Z2275,Z2275⟩,⟨(R u57 Z3002 57),Z6182,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u46 Z659 46),Z4266,(R Z7730 u92 92),(R u46 Z659 46)⟩,⟨Z1712,(R Z4886 u78 78),Z1712,Z1712⟩,⟨Z2438,Z5661,Z2438,Z2438⟩,⟨(R u64 Z3267 64),(R Z6493 u92 92),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,Z6791,(R u65 Z29 65)⟩,⟨Z967,Z4546,Z967,Z967⟩,⟨Z1951,Z5256,Z1951,Z1951⟩,⟨(R u120 Z2697 120),(R Z5786 u106 106),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨Z250,Z3791,Z7080,Z250⟩,⟨(R u120 (R u96 Z1228 96) 120),Z4698,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u46 Z2141 46),Z5383,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u120 Z2904 120),Z5989,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4028 u78 78),Z7474,(R (R Z492 u78 78) u106 106)⟩,⟨Z1469,(R (R Z4816 u78 78) u106 106),Z1469,Z1469⟩,⟨Z2334,Z5521,Z2334,Z2334⟩,⟨(R u121 Z3040 121),Z6254,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4330 u106 106),Z7809,(R u79 Z738 79)⟩,⟨Z1787,(R Z5074 u86 86),Z1787,Z1787⟩,⟨Z2461,Z5685,Z2461,Z2461⟩,⟨Z3355,Z6538,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3633,(R Z6848 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4586 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1984,Z5283,Z1984,Z1984⟩,⟨(R u117 Z2737 117),Z5814,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z334,Z3835,(R (R Z7119 u92 92) u95 95),Z334⟩,⟨(R u121 Z1280 121),(R (R Z4757 u78 78) u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z5410,Z2210,Z2210⟩,⟨(R u121 Z2934 121),Z6054,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4142 u86 86),Z7528,(R u4 Z554 4)⟩,⟨Z1508,(R Z4847 u78 78),Z1508,Z1508⟩,⟨(R u46 Z2358 46),(R Z5543 u106 106),(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R Z3102 u92 92),Z6328,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4368,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1818,(R Z5131 u86 86),Z1818,Z1818⟩,⟨Z2489,(R Z5712 u106 106),Z2489,Z2489⟩,⟨Z3417,Z6602,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3689,Z6919,(R u68 Z161 68)⟩,⟨Z1088,Z4618,Z1088,Z1088⟩,⟨Z2021,Z5311,Z2021,Z2021⟩,⟨(R u53 Z2758 53),Z5836,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,(R Z7248 u95 95),(R u68 Z372 68)⟩,⟨(R Z1338 u92 92),(R Z4777 u78 78),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2238,(R Z5454 u106 106),Z2238,Z2238⟩,⟨(R u57 Z2951 57),Z6118,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z605,Z4196,(R Z7602 u95 95),Z605⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z4866 u78 78) u106 106),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2407,Z5565,Z2407,Z2407⟩,⟨(R (R Z3205 u110 110) u128 128),Z6402,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4414,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1857 68),(R Z5163 u86 86),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2560,Z5736,Z2560,Z2560⟩,⟨Z3488,(R Z6722 u95 95),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3560,(R Z6768 u92 92),(R u1 Z13 1)⟩,⟨Z941,(R Z4514 u106 106),Z941,Z941⟩,⟨(R u117 Z1914 117),Z5207,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2661,(R Z5767 u106 106),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z206 65),Z3756,(R Z7057 u92 92),(R u65 Z206 65)⟩,⟨Z1178,Z4664,Z1178,Z1178⟩,⟨Z2078,Z5365,Z2078,Z2078⟩,⟨(R u120 (R u117 Z2835 117) 120),Z5914,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4008 u78 78),(R Z7402 u95 95),(R u65 Z431 65)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z4802 u78 78),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2287,Z5492,Z2287,Z2287⟩,⟨(R u57 Z3012 57),(R Z6192 u92 92),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u46 Z665 46),Z4282,Z7754,(R u46 Z665 46)⟩,⟨Z1735,(R Z4892 u78 78),Z1735,Z1735⟩,⟨Z2444,(R Z5665 u106 106),Z2444,Z2444⟩,⟨Z3319,(R (R Z6498 u92 92) u95 95),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3587,Z6798,(R u65 Z33 65)⟩,⟨(R u4 Z973 4),(R Z4554 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1963,Z5260,Z1963,Z1963⟩,⟨(R u120 Z2704 120),Z5790,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3797,(R Z7086 u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),Z4706,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2149 46),Z5390,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R u120 Z2909 120) u128 128),Z5998,(R (R u120 Z2909 120) u128 128),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨Z517,(R Z4037 u78 78),(R Z7490 u92 92),Z517⟩,⟨Z1473,(R Z4820 u78 78),Z1473,Z1473⟩,⟨(R Z2345 u110 110),Z5525,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u64 Z3063 64),Z6294,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4340,Z7846,(R u79 Z746 79)⟩,⟨Z1796,(R Z5085 u86 86),Z1796,Z1796⟩,⟨(R u46 Z2465 46),Z5691,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3373,Z6550,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3641,Z6856,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z4592,Z1023,Z1023⟩,⟨Z1995,Z5290,Z1995,Z1995⟩,⟨(R u117 Z2741 117),Z5818,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3841,Z7132,(R u4 Z341 4)⟩,⟨Z1300,(R (R Z4761 u78 78) u86 86),Z1300,Z1300⟩,⟨Z2217,Z5417,Z2217,Z2217⟩,⟨(R u121 Z2938 121),(R Z6068 u95 95),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4151 u86 86) u106 106),Z7540,(R u4 Z561 4)⟩,⟨Z1518,(R Z4851 u78 78),Z1518,Z1518⟩,⟨(R u46 Z2362 46),(R Z5548 u106 106),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6350,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z791 79),Z4380,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u4 Z1828 4),(R Z5140 u86 86),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5717,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3424,Z6622,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3713,Z6934,(R u68 Z165 68)⟩,⟨Z1101,Z4626,Z1101,Z1101⟩,⟨Z2027,Z5322,Z2027,Z2027⟩,⟨(R u53 Z2762 53),Z5841,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3885,Z7294,(R u68 Z379 68)⟩,⟨Z1344,(R Z4782 u78 78),Z1344,Z1344⟩,⟨Z2242,(R Z5464 u106 106),Z2242,Z2242⟩,⟨(R u57 Z2955 57),Z6130,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4214 u106 106),(R Z7640 u92 92),(R u79 Z638 79)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R Z4870 u78 78),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128)⟩,⟨Z2415,Z5570,Z2415,Z2415⟩,⟨Z3211,(R Z6416 u95 95),Z3211,Z3211⟩⟩,⟨⟨Z882,Z4470,Z882,Z882⟩,⟨(R u68 Z1863 68),(R Z5169 u86 86),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2585,Z5741,Z2585,Z2585⟩,⟨Z3498,Z6733,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,Z6780,(R u65 Z20 65)⟩,⟨Z950,Z4524,Z950,Z950⟩,⟨Z1925,Z5220,Z1925,Z1925⟩,⟨Z2668,(R Z5772 u106 106),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z213 65),Z3778,Z7069,(R u65 Z213 65)⟩,⟨Z1182,Z4672,Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R Z5373 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2845 117),Z5958,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z459,(R Z4016 u78 78),Z7447,Z459⟩,⟨(R Z1415 u32 32),(R Z4806 u78 78),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2292 u106 106),Z5497,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3026 121),(R Z6200 u95 95),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z669,Z4302,(R Z7771 u95 95),Z669⟩,⟨(R Z1760 u106 106),(R Z4897 u78 78),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2448,(R Z5670 u106 106),Z2448,Z2448⟩,⟨Z3327,(R Z6508 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,(R Z6820 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R Z4566 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1972 u110 110),(R Z5268 u106 106),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2716,Z5795,Z2716,Z2716⟩⟩,⟨⟨(R Z303 u15 15),Z3803,Z7090,(R Z303 u15 15)⟩,⟨(R u121 Z1265 121),Z4726,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z5395,Z2189,Z2189⟩,⟨(R u57 Z2926 57),Z6018,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z529,(R Z4042 u78 78),Z7498,Z529⟩,⟨(R Z1496 u95 95),(R Z4825 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u46 Z2350 46),Z5530,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u64 Z3071 64),(R Z6308 u92 92),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4344,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1803,(R Z5095 u86 86),Z1803,Z1803⟩,⟨(R u46 Z2469 46),Z5700,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3382,(R Z6569 u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,Z6875,(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),Z4602,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2003,Z5295,Z2003,Z2003⟩,⟨(R u117 Z2745 117),Z5823,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3860,Z7147,(R u4 Z351 4)⟩,⟨Z1311,(R Z4768 u78 78),Z1311,Z1311⟩,⟨Z2223,Z5430,Z2223,Z2223⟩,⟨(R u121 Z2942 121),Z6078,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4163 u86 86),(R (R Z7579 u92 92) u95 95),(R u68 Z574 68)⟩,⟨(R u96 Z1530 96),(R Z4857 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u46 Z2366 46),Z5552,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6362,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4390,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1836 4),(R (R Z5149 u86 86) u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5724,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3430,Z6654,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3721,Z6961,(R u68 Z169 68)⟩,⟨Z1137,Z4638,Z1137,Z1137⟩,⟨Z2052,Z5333,Z2052,Z2052⟩,⟨(R u120 (R u117 Z2782 117) 120),Z5846,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u1 Z395 1),(R Z3982 u78 78),Z7302,(R u1 Z395 1)⟩,⟨Z1353,(R Z4787 u78 78),Z1353,Z1353⟩,⟨Z2254,(R Z5472 u106 106),Z2254,Z2254⟩,⟨(R u121 Z2976 121),Z6140,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z644,Z4230,(R (R Z7688 u92 92) u95 95),Z644⟩,⟨(R u1 Z1663 1),(R Z4876 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,Z5578,Z2429,Z2429⟩,⟨(R u64 Z3221 64),Z6440,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z899,Z4482,Z899,Z899⟩,⟨(R u53 Z1879 53),(R Z5173 u86 86),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2607,Z5751,Z2607,Z2607⟩,⟨Z3505,(R Z6737 u92 92),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R Z6784 u95 95),(R u65 Z24 65)⟩,⟨Z958,Z4528,Z958,Z958⟩,⟨(R u46 Z1935 46),Z5233,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2690,(R Z5778 u106 106),Z2690,Z2690⟩⟩,⟨⟨Z225,Z3784,(R Z7073 u95 95),Z225⟩,⟨(R u96 Z1213 96),Z4686,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u121 Z2126 121),(R Z5379 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u120 Z2892 120),Z5974,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z466,(R Z4022 u78 78),(R Z7456 u95 95),Z466⟩,⟨(R Z1420 u32 32),(R Z4811 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2299 46),Z5502,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z3036 121),Z6224,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z732 79),Z4314,(R Z7782 u95 95),(R u79 Z732 79)⟩,⟨Z1765,(R Z5065 u86 86),Z1765,Z1765⟩,⟨(R u64 (R u46 Z2457 46) 64),Z5677,(R u64 (R u46 Z2457 46) 64),(R u64 (R u46 Z2457 46) 64)⟩,⟨Z3341,(R Z6526 u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3613,Z6840,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R Z4578 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1976 u110 110),(R Z5275 u106 106),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2726 53),Z5801,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u79 Z321 79),Z3809,Z7105,(R u79 Z321 79)⟩,⟨(R u121 Z1274 121),(R (R Z4751 u78 78) u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z5400,Z2198,Z2198⟩,⟨(R u121 Z2930 121),Z6036,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z543,(R Z4122 u86 86),(R (R Z7513 u92 92) u95 95),Z543⟩,⟨Z1500,(R Z4842 u78 78),Z1500,Z1500⟩,⟨(R u46 Z2354 46),Z5535,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3092,(R Z6316 u95 95),Z3092,Z3092⟩⟩,⟨⟨Z758,Z4358,Z758,Z758⟩,⟨Z1814,(R Z5108 u86 86),Z1814,Z1814⟩,⟨(R u64 Z2473 64),(R Z5708 u106 106),(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3390,(R Z6581 u95 95),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3682,(R Z6892 u95 95),(R u4 Z157 4)⟩,⟨(R u117 Z1069 117),Z4613,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2010,Z5301,Z2010,Z2010⟩,⟨(R u117 Z2750 117),Z5829,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3866,Z7202,(R u68 Z365 68)⟩,⟨Z1331,(R Z4773 u78 78),Z1331,Z1331⟩,⟨Z2232,Z5448,Z2232,Z2232⟩,⟨Z2946,Z6094,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z587 68),(R Z4184 u86 86),Z7594,(R u68 Z587 68)⟩,⟨Z1564,(R (R Z4861 u78 78) u106 106),Z1564,Z1564⟩,⟨Z2402,Z5560,Z2402,Z2402⟩,⟨Z3158,Z6376,Z3158,Z3158⟩⟩,⟨⟨(R u65 Z840 65),Z4398,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1848 68),(R (R Z5156 u86 86) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5729,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,Z6713,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3729,(R (R Z6983 u92 92) u95 95),(R u68 Z173 68)⟩,⟨Z1154,Z4646,Z1154,Z1154⟩,⟨(R u120 Z2062 120),Z5354,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u53 Z2817 53),Z5854,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z3988 u78 78),(R Z7323 u95 95),(R u65 Z415 65)⟩,⟨Z1364,(R Z4791 u78 78),Z1364,Z1364⟩,⟨Z2267,Z5479,Z2267,Z2267⟩,⟨(R Z2998 u106 106),Z6150,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z654,Z4250,(R (R Z7700 u92 92) u95 95),Z654⟩,⟨(R u65 Z1694 65),(R Z4881 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2433,Z5585,Z2433,Z2433⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6460 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z914,Z4488,Z914,Z914⟩,⟨(R u53 Z1888 53),(R Z5186 u86 86),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2623,(R Z5755 u106 106),Z2623,Z2623⟩,⟨Z3531,Z6742,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3545,Z6764,(R u1 Z8 1)⟩,⟨Z935,Z4506,Z935,Z935⟩,⟨(R u117 Z1909 117),(R Z5198 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2648,(R Z5762 u106 106),Z2648,Z2648⟩⟩,⟨⟨(R u1 Z186 1),Z3738,Z7039,(R u1 Z186 1)⟩,⟨Z1174,Z4654,Z1174,Z1174⟩,⟨(R u120 Z2072 120),Z5361,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u53 Z2822 53),Z5867,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4002 u78 78),(R Z7365 u95 95),(R u65 Z427 65)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z4797 u78 78),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2276,Z5488,Z2276,Z2276⟩,⟨(R u57 Z3003 57),Z6184,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u46 Z661 46),Z4270,(R Z7736 u95 95),(R u46 Z661 46)⟩,⟨Z1726,(R Z4887 u78 78),Z1726,Z1726⟩,⟨(R u79 Z2440 79),Z5662,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u64 Z3270 64),(R Z6494 u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3583,Z6793,(R u65 Z30 65)⟩,⟨Z968,Z4548,Z968,Z968⟩,⟨Z1954,Z5257,Z1954,Z1954⟩,⟨(R u120 Z2698 120),(R Z5787 u106 106),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z251,Z3793,Z7082,Z251⟩,⟨Z1235,Z4701,Z1235,Z1235⟩,⟨Z2145,Z5387,Z2145,Z2145⟩,⟨(R (R u120 Z2906 120) u128 128),Z5990,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨Z493,(R Z4029 u78 78),Z7476,Z493⟩,⟨Z1470,(R Z4817 u78 78),Z1470,Z1470⟩,⟨Z2336,(R Z5522 u106 106),Z2336,Z2336⟩,⟨(R u121 Z3041 121),Z6262,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4334,Z7810,(R u79 Z740 79)⟩,⟨Z1788,(R (R Z5078 u86 86) u106 106),Z1788,Z1788⟩,⟨(R u64 Z2462 64),Z5686,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3357,Z6541,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3635,(R Z6850 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R Z4587 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1986,Z5284,Z1986,Z1986⟩,⟨(R u117 Z2738 117),Z5815,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3837,(R Z7120 u92 92),(R u4 Z335 4)⟩,⟨Z1282,(R (R (R Z4758 u78 78) u86 86) u106 106),Z1282,Z1282⟩,⟨Z2212,Z5411,Z2212,Z2212⟩,⟨(R u121 Z2935 121),(R Z6058 u92 92),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4146 u86 86),(R Z7531 u95 95),(R u4 Z555 4)⟩,⟨Z1509,(R Z4848 u78 78),Z1509,Z1509⟩,⟨(R u46 Z2359 46),(R Z5544 u106 106),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6330,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4374,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1822 4),(R Z5136 u86 86),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2498,(R Z5714 u106 106),Z2498,Z2498⟩,⟨Z3418,Z6606,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3691,Z6920,(R u68 Z162 68)⟩,⟨Z1093,Z4620,Z1093,Z1093⟩,⟨Z2024,Z5312,Z2024,Z2024⟩,⟨(R u53 Z2759 53),Z5837,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3882,(R Z7260 u95 95),(R u68 Z373 68)⟩,⟨Z1339,(R Z4778 u78 78),Z1339,Z1339⟩,⟨Z2239,Z5456,Z2239,Z2239⟩,⟨(R u57 Z2952 57),(R Z6125 u92 92),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z609,Z4198,(R Z7603 u95 95),Z609⟩,⟨(R u96 Z1646 96),(R (R Z4867 u78 78) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2409,Z5566,Z2409,Z2409⟩,⟨(R Z3206 u128 128),(R Z6406 u92 92),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z859,Z4416,Z859,Z859⟩,⟨(R u68 Z1859 68),(R Z5164 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2576,Z5737,Z2576,Z2576⟩,⟨Z3489,Z6728,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R Z6770 u95 95),(R u1 Z15 1)⟩,⟨Z944,Z4518,Z944,Z944⟩,⟨(R u117 Z1917 117),Z5214,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2662,(R Z5768 u106 106),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z207 65),Z3757,Z7058,(R u65 Z207 65)⟩,⟨(R Z1179 u95 95),Z4666,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2083,Z5366,Z2083,Z2083⟩,⟨(R u120 (R u117 Z2836 117) 120),Z5923,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z436,(R (R Z4010 u78 78) u106 106),Z7405,Z436⟩,⟨(R Z1393 u95 95),(R (R Z4803 u78 78) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2289 u106 106),Z5493,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3013 57),Z6193,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z666,Z4286,Z7756,Z666⟩,⟨Z1736,(R Z4893 u78 78),Z1736,Z1736⟩,⟨(R u79 Z2445 79),(R Z5666 u106 106),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3321,(R (R Z6500 u92 92) u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,Z6803,(R u65 Z34 65)⟩,⟨(R u4 Z976 4),(R Z4558 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1966,Z5261,Z1966,Z1966⟩,⟨Z2707,Z5791,Z2707,Z2707⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3799,Z7087,(R (R Z280 u78 78) u86 86)⟩,⟨(R u57 Z1253 57),Z4708,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2151,Z5391,Z2151,Z2151⟩,⟨(R (R u120 Z2910 120) u128 128),Z6002,(R (R u120 Z2910 120) u128 128),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4038 u78 78),(R Z7492 u95 95),(R Z518 u15 15)⟩,⟨Z1479,(R Z4821 u78 78),Z1479,Z1479⟩,⟨(R Z2346 u110 110),Z5526,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u64 Z3064 64),Z6296,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u79 Z749 79),Z4341,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1797,(R Z5086 u86 86),Z1797,Z1797⟩,⟨(R u64 (R u46 Z2466 46) 64),Z5692,(R u64 (R u46 Z2466 46) 64),(R u64 (R u46 Z2466 46) 64)⟩,⟨Z3375,Z6557,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3642,Z6858,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z4594,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1998,Z5291,Z1998,Z1998⟩,⟨(R u117 Z2742 117),Z5820,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3854,(R Z7139 u95 95),(R u4 Z345 4)⟩,⟨Z1302,(R (R Z4765 u78 78) u86 86),Z1302,Z1302⟩,⟨Z2220,Z5424,Z2220,Z2220⟩,⟨(R u121 Z2939 121),Z6070,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4154 u86 86),Z7568,(R u4 Z563 4)⟩,⟨Z1519,(R Z4852 u78 78),Z1519,Z1519⟩,⟨(R u46 Z2363 46),(R Z5549 u106 106),(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6351,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4382 u106 106),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1831 4),(R Z5141 u86 86),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2505 u128 128),Z5718,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3425,Z6634,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3716,Z6946,(R u68 Z166 68)⟩,⟨Z1129,Z4628,Z1129,Z1129⟩,⟨Z2028,Z5324,Z2028,Z2028⟩,⟨(R u53 Z2763 53),Z5842,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,Z3886,(R Z7296 u92 92),Z387⟩,⟨Z1346,(R Z4783 u78 78),Z1346,Z1346⟩,⟨Z2243,(R Z5465 u106 106),Z2243,Z2243⟩,⟨(R u57 Z2956 57),(R Z6133 u95 95),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u79 Z639 79),Z4222,Z7649,(R u79 Z639 79)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z4873 u78 78),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2418,Z5571,Z2418,Z2418⟩,⟨(R u64 Z3218 64),Z6418,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z885,(R Z4474 u106 106),Z885,Z885⟩,⟨(R u68 Z1864 68),(R Z5170 u86 86),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2598,Z5742,Z2598,Z2598⟩,⟨Z3500,Z6734,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,Z6781,(R u65 Z21 65)⟩,⟨Z952,Z4525,Z952,Z952⟩,⟨Z1928,Z5221,Z1928,Z1928⟩,⟨Z2680,(R Z5773 u106 106),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z214 65),Z3780,Z7070,(R u65 Z214 65)⟩,⟨Z1183,Z4674,Z1183,Z1183⟩,⟨(R u121 Z2121 121),(R Z5374 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2846 117),Z5962,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z461,(R Z4018 u78 78),Z7448,Z461⟩,⟨(R Z1417 u32 32),(R Z4807 u78 78),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2293,Z5498,Z2293,Z2293⟩,⟨(R u121 Z3027 121),Z6202,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u46 Z670 46),Z4306,(R Z7773 u95 95),(R u46 Z670 46)⟩,⟨Z1761,(R Z4901 u78 78),Z1761,Z1761⟩,⟨Z2454,(R Z5671 u106 106),Z2454,Z2454⟩,⟨Z3331,(R Z6512 u92 92),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,Z6826,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R Z4568 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1973,(R Z5269 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2722 53),Z5796,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z306 u15 15),Z3805,Z7093,(R Z306 u15 15)⟩,⟨(R u121 Z1268 121),Z4728,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2190,Z5396,Z2190,Z2190⟩,⟨(R u57 Z2927 57),Z6022,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u79 Z531 79),(R Z4044 u78 78),(R Z7503 u95 95),(R u79 Z531 79)⟩,⟨(R Z1497 u95 95),(R (R Z4839 u78 78) u106 106),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u46 Z2351 46),Z5531,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3072,Z6309,Z3072,Z3072⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4346,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1805,(R Z5100 u86 86),Z1805,Z1805⟩,⟨(R u64 (R u46 Z2470 46) 64),Z5705,(R u64 (R u46 Z2470 46) 64),(R u64 (R u46 Z2470 46) 64)⟩,⟨Z3384,(R Z6570 u95 95),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3649,Z6886,(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),Z4609,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2004,Z5296,Z2004,Z2004⟩,⟨(R u117 Z2747 117),Z5825,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3861,Z7155,(R u4 Z352 4)⟩,⟨Z1313,(R Z4769 u78 78),Z1313,Z1313⟩,⟨Z2224,(R Z5444 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z6082,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4166 u86 86),(R Z7580 u92 92),(R u68 Z577 68)⟩,⟨Z1533,(R Z4858 u78 78),Z1533,Z1533⟩,⟨(R u46 Z2367 46),Z5557,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6366 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4392,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1837 4),(R (R Z5150 u86 86) u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5725,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3445,Z6664,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3722,Z6968,(R u68 Z170 68)⟩,⟨Z1146,Z4640,Z1146,Z1146⟩,⟨(R Z2055 u56 56),Z5338,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2784 117),Z5850,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3984 u78 78),Z7304,(R u1 Z396 1)⟩,⟨Z1355,(R Z4788 u78 78),Z1355,Z1355⟩,⟨Z2256,Z5473,Z2256,Z2256⟩,⟨(R u121 Z2977 121),Z6144,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z645,Z4242,(R Z7689 u92 92),Z645⟩,⟨Z1680,(R Z4877 u78 78),Z1680,Z1680⟩,⟨Z2430,Z5579,Z2430,Z2430⟩,⟨Z3237,Z6442,Z3237,Z3237⟩⟩,⟨⟨Z905,Z4485,Z905,Z905⟩,⟨(R u53 Z1883 53),(R Z5175 u86 86),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2608,Z5752,Z2608,Z2608⟩,⟨Z3506,Z6738,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,Z6787,(R u65 Z25 65)⟩,⟨Z961,Z4530,Z961,Z961⟩,⟨Z1937,Z5234,Z1937,Z1937⟩,⟨(R u120 Z2693 120),(R Z5780 u106 106),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z228,Z3786,Z7076,Z228⟩,⟨(R u96 Z1216 96),Z4688,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u121 Z2128 121),(R Z5380 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u120 Z2895 120),Z5978,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4023 u78 78),(R Z7458 u95 95),(R (R Z488 u78 78) u106 106)⟩,⟨Z1447,(R Z4812 u78 78),Z1447,Z1447⟩,⟨(R u46 Z2300 46),Z5506,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R u121 Z3037 121),Z6226,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4322,(R Z7788 u95 95),(R u79 Z733 79)⟩,⟨Z1768,(R Z5066 u86 86),Z1768,Z1768⟩,⟨(R u46 Z2458 46),Z5678,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3351,(R Z6533 u95 95),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3620,Z6842,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R Z4582 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1977,(R Z5276 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2728 53),Z5804,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u79 Z322 79),Z3823,(R Z7109 u95 95),(R u79 Z322 79)⟩,⟨(R u121 Z1276 121),(R (R Z4752 u78 78) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2202,Z5401,Z2202,Z2202⟩,⟨(R u121 Z2931 121),Z6046,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z546,(R Z4126 u86 86),(R Z7514 u92 92),Z546⟩,⟨Z1505,(R Z4843 u78 78),Z1505,Z1505⟩,⟨(R u46 Z2355 46),Z5540,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨(R Z3099 u128 128),Z6318,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4362,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1815,(R Z5113 u86 86),Z1815,Z1815⟩,⟨(R u64 Z2474 64),(R Z5709 u106 106),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3412,(R Z6582 u95 95),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3683,Z6893,(R u4 Z158 4)⟩,⟨(R Z1070 u86 86),Z4614,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2014,Z5302,Z2014,Z2014⟩,⟨(R u117 Z2751 117),Z5830,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3868,Z7217,(R u68 Z366 68)⟩,⟨(R Z1335 u92 92),(R (R Z4774 u78 78) u106 106),(R Z1335 u92 92),(R Z1335 u92 92)⟩,⟨Z2233,Z5449,Z2233,Z2233⟩,⟨(R u57 Z2948 57),Z6110,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4186 u86 86),Z7595,(R u68 Z590 68)⟩,⟨Z1566,(R (R Z4862 u78 78) u106 106),Z1566,Z1566⟩,⟨Z2403,Z5561,Z2403,Z2403⟩,⟨(R u64 (R u46 Z3170 46) 64),Z6380,(R u64 (R u46 Z3170 46) 64),(R u64 (R u46 Z3170 46) 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4402,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1851 68),(R Z5157 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5730,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,Z6716,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3730,(R Z6989 u92 92),(R u68 Z174 68)⟩,⟨Z1155,Z4648,Z1155,Z1155⟩,⟨(R u120 Z2064 120),Z5355,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u53 Z2818 53),Z5856,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z3990 u78 78),(R Z7334 u95 95),(R u65 Z418 65)⟩,⟨Z1367,(R Z4792 u78 78),Z1367,Z1367⟩,⟨Z2268,Z5481,Z2268,Z2268⟩,⟨Z2999,Z6162,Z2999,Z2999⟩⟩,⟨⟨Z655,Z4252,(R (R Z7702 u92 92) u95 95),Z655⟩,⟨(R u65 Z1698 65),(R Z4882 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u79 Z2434 79),Z5586,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R (R Z3261 u95 95) u128 128),Z6462,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R Z915 u86 86),Z4490,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u117 Z1900 117),(R Z5190 u86 86),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2634,(R Z5758 u106 106),Z2634,Z2634⟩,⟨Z3534,Z6743,Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3547,Z6765,(R u1 Z9 1)⟩,⟨Z938,Z4508,Z938,Z938⟩,⟨(R u117 Z1911 117),Z5201,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2649,(R Z5765 u106 106),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z193 1),Z3739,Z7053,(R u1 Z193 1)⟩,⟨(R Z1176 u95 95),Z4656,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u120 Z2073 120),Z5362,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z5868,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4004 u78 78),(R Z7367 u95 95),(R u65 Z428 65)⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z4798 u78 78),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2278,Z5489,Z2278,Z2278⟩,⟨(R u57 Z3010 57),Z6188,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u46 Z662 46),(R Z4274 u106 106),(R Z7738 u95 95),(R u46 Z662 46)⟩,⟨Z1729,(R Z4888 u78 78),Z1729,Z1729⟩,⟨(R u79 Z2442 79),(R Z5663 u106 106),(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨(R u64 Z3276 64),(R Z6496 u92 92),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z6796,(R u65 Z31 65)⟩,⟨Z969,Z4550,Z969,Z969⟩,⟨Z1957,(R Z5258 u106 106),Z1957,Z1957⟩,⟨(R u120 Z2699 120),(R Z5788 u106 106),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3794,(R Z7084 u92 92),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1239 57),Z4702,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2147 46),Z5388,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R u120 Z2907 120) u128 128),(R Z5993 u95 95),(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4030 u78 78),Z7477,(R Z514 u15 15)⟩,⟨Z1471,(R Z4818 u78 78),Z1471,Z1471⟩,⟨(R Z2342 u110 110),Z5523,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3050,Z6274,Z3050,Z3050⟩⟩,⟨⟨(R u79 Z742 79),Z4336,Z7824,(R u79 Z742 79)⟩,⟨Z1789,(R Z5080 u86 86),Z1789,Z1789⟩,⟨Z2463,Z5687,Z2463,Z2463⟩,⟨Z3359,Z6545,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3637,(R Z6851 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4588 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1988,Z5285,Z1988,Z1988⟩,⟨(R u117 Z2739 117),Z5816,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3839,(R Z7123 u92 92),(R u4 Z339 4)⟩,⟨Z1288,(R (R Z4759 u78 78) u86 86),Z1288,Z1288⟩,⟨Z2215,Z5415,Z2215,Z2215⟩,⟨(R u121 Z2936 121),(R Z6060 u92 92),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4149 u86 86) u106 106),(R Z7534 u95 95),(R u4 Z557 4)⟩,⟨Z1510,(R (R Z4849 u78 78) u106 106),Z1510,Z1510⟩,⟨(R u46 Z2360 46),(R Z5545 u106 106),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6340,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4376,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1825 4),(R Z5137 u86 86),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2502 u110 110),(R Z5715 u106 106),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3420,Z6610,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3692,(R Z6923 u95 95),(R u68 Z163 68)⟩,⟨Z1098,Z4622,Z1098,Z1098⟩,⟨Z2025,Z5319,Z2025,Z2025⟩,⟨(R u53 Z2760 53),Z5838,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3883,(R Z7262 u95 95),(R u68 Z377 68)⟩,⟨(R Z1340 u92 92),(R Z4779 u78 78),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2240,Z5457,Z2240,Z2240⟩,⟨(R u57 Z2953 57),(R Z6126 u92 92),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z621 u15 15),Z4206,Z7613,(R Z621 u15 15)⟩,⟨(R u96 (R (R Z1653 u92 92) u95 95) 96),(R Z4868 u78 78),(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u96 (R (R Z1653 u92 92) u95 95) 96)⟩,⟨Z2412,Z5567,Z2412,Z2412⟩,⟨(R (R Z3207 u110 110) u128 128),Z6409,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨Z864,Z4418,Z864,Z864⟩,⟨(R u68 Z1860 68),(R Z5165 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2581,Z5738,Z2581,Z2581⟩,⟨Z3491,Z6731,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,Z6774,(R u1 Z16 1)⟩,⟨Z945,Z4520,Z945,Z945⟩,⟨Z1919,Z5215,Z1919,Z1919⟩,⟨Z2665,(R Z5769 u106 106),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z208 65),Z3763,(R Z7059 u95 95),(R u65 Z208 65)⟩,⟨(R Z1180 u95 95),Z4668,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u57 Z2086 57),Z5367,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),Z5954,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z440,(R (R Z4012 u78 78) u106 106),(R Z7434 u92 92),Z440⟩,⟨Z1398,(R Z4804 u78 78),Z1398,Z1398⟩,⟨(R Z2290 u106 106),Z5494,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3014 57),Z6194,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u46 Z667 46),Z4290,Z7760,(R u46 Z667 46)⟩,⟨Z1744,(R Z4895 u78 78),Z1744,Z1744⟩,⟨(R u79 Z2446 79),(R Z5667 u106 106),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3323,(R Z6502 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,Z6808,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),(R Z4562 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1969,Z5266,Z1969,Z1969⟩,⟨(R u120 Z2709 120),Z5793,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z281,Z3800,Z7088,Z281⟩,⟨(R u57 Z1254 57),Z4722,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u46 Z2154 46),Z5392,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R u120 Z2911 120) u128 128),Z6006,(R (R u120 Z2911 120) u128 128),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4039 u78 78),Z7493,(R u79 Z525 79)⟩,⟨Z1481,(R Z4823 u78 78),Z1481,Z1481⟩,⟨Z2347,Z5527,Z2347,Z2347⟩,⟨(R u64 Z3069 64),Z6298,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4342,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1799,(R Z5087 u86 86),Z1799,Z1799⟩,⟨(R u46 Z2467 46),Z5696,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3376,Z6561,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3644,Z6860,(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),Z4596,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2001,Z5292,Z2001,Z2001⟩,⟨(R u117 Z2743 117),Z5821,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3858,(R Z7140 u95 95),(R u4 Z346 4)⟩,⟨Z1305,(R (R Z4766 u78 78) u86 86),Z1305,Z1305⟩,⟨Z2221,Z5428,Z2221,Z2221⟩,⟨(R u121 Z2940 121),Z6074,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4158 u86 86),Z7575,(R u4 Z564 4)⟩,⟨Z1520,(R Z4853 u78 78),Z1520,Z1520⟩,⟨(R u46 Z2364 46),(R Z5550 u106 106),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6358 u92 92),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4384 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1833 4),(R Z5146 u86 86),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2506 u110 110) u128 128),Z5719,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3427,Z6644,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3718,(R Z6950 u95 95),(R u68 Z167 68)⟩,⟨Z1134,Z4629,Z1134,Z1134⟩,⟨Z2029,Z5325,Z2029,Z2029⟩,⟨(R u120 (R u117 Z2780 117) 120),Z5844,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3966,Z7297,(R u1 Z389 1)⟩,⟨Z1347,(R Z4784 u78 78),Z1347,Z1347⟩,⟨Z2245,(R Z5466 u106 106),Z2245,Z2245⟩,⟨(R u121 Z2973 121),(R Z6134 u95 95),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4226,(R Z7655 u95 95),(R u79 Z640 79)⟩,⟨(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R Z4874 u78 78),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,⟨(R Z2423 u15 15),Z5575,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R u64 Z3219 64),Z6424,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z887,(R Z4476 u106 106),Z887,Z887⟩,⟨Z1871,(R Z5171 u86 86),Z1871,Z1871⟩,⟨Z2601,Z5746,Z2601,Z2601⟩,⟨Z3501,Z6735,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R Z6782 u92 92),(R u65 Z22 65)⟩,⟨Z954,Z4526,Z954,Z954⟩,⟨(R u46 Z1929 46),Z5228,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z2681,(R Z5776 u106 106),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z218 65),Z3782,(R Z7071 u92 92),(R u65 Z218 65)⟩,⟨Z1185,Z4676,Z1185,Z1185⟩,⟨(R u121 Z2123 121),(R Z5375 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2847 117),Z5966,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z462,(R Z4020 u78 78),Z7450,Z462⟩,⟨Z1418,(R Z4808 u78 78),Z1418,Z1418⟩,⟨(R Z2294 u106 106),Z5500,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3028 121),Z6208,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u46 Z671 46),Z4308,(R Z7777 u95 95),(R u46 Z671 46)⟩,⟨(R Z1762 u106 106),(R Z4902 u78 78),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u46 Z2455 46),Z5672,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3335,(R Z6514 u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,(R Z6829 u92 92),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),(R Z4569 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1974 u110 110),(R Z5270 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2723 53),Z5797,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u79 Z315 79),Z3806,(R Z7098 u95 95),(R u79 Z315 79)⟩,⟨(R u121 Z1270 121),Z4730,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,Z5397,Z2194,Z2194⟩,⟨(R u57 Z2928 57),Z6030,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4046 u78 78),Z7504,(R u79 Z532 79)⟩,⟨Z1498,(R Z4840 u78 78),Z1498,Z1498⟩,⟨(R u46 Z2352 46),(R Z5532 u106 106),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3076,Z6310,Z3076,Z3076⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4350,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1808,(R Z5101 u86 86),Z1808,Z1808⟩,⟨(R u64 Z2471 64),Z5706,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3385,(R Z6578 u95 95),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3651,Z6887,(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),Z4610,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2008,Z5297,Z2008,Z2008⟩,⟨(R u117 Z2748 117),Z5826,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3862,Z7160,(R u4 Z353 4)⟩,⟨Z1320,(R Z4770 u78 78),Z1320,Z1320⟩,⟨Z2225,Z5445,Z2225,Z2225⟩,⟨(R u121 Z2944 121),Z6090,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4170 u86 86),(R Z7586 u92 92),(R u68 Z581 68)⟩,⟨(R u96 Z1539 96),(R (R Z4859 u78 78) u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u46 Z2368 46),Z5558,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6370,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4394,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1838 4),(R (R Z5154 u86 86) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5726,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3446,Z6666,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3725,Z6972,(R u68 Z171 68)⟩,⟨Z1151,Z4642,Z1151,Z1151⟩,⟨Z2058,Z5339,Z2058,Z2058⟩,⟨(R u117 Z2785 117),Z5851,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3986 u78 78),Z7307,(R u1 Z398 1)⟩,⟨Z1358,(R (R Z4789 u78 78) u106 106),Z1358,Z1358⟩,⟨Z2258,Z5474,Z2258,Z2258⟩,⟨(R u121 Z2979 121),Z6148,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z650 u78 78),Z4246,(R (R Z7697 u92 92) u95 95),(R Z650 u78 78)⟩,⟨(R u65 Z1689 65),(R Z4878 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u79 Z2431 79),Z5580,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R Z3258 u128 128),(R Z6450 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z911 u86 86),Z4486,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u53 Z1885 53),(R Z5176 u86 86),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2611,(R Z5753 u106 106),Z2611,Z2611⟩,⟨Z3527,(R Z6739 u95 95),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,Z6788,(R u65 Z26 65)⟩,⟨Z964,Z4534,Z964,Z964⟩,⟨(R u46 Z1939 46),(R Z5248 u106 106),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z2694,(R Z5781 u106 106),Z2694,Z2694⟩⟩,⟨⟨Z248,Z3787,Z7077,Z248⟩,⟨(R u120 (R u96 Z1217 96) 120),Z4690,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R Z2131 u106 106),(R Z5381 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u120 Z2898 120),Z5982,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4024 u78 78),Z7462,(R Z490 u106 106)⟩,⟨Z1450,(R Z4814 u78 78),Z1450,Z1450⟩,⟨(R u46 Z2302 46),Z5507,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 Z3038 121),Z6234,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 Z735 79),Z4326,(R Z7789 u95 95),(R u79 Z735 79)⟩,⟨Z1770,(R Z5071 u86 86),Z1770,Z1770⟩,⟨Z2459,Z5679,Z2459,Z2459⟩,⟨Z3352,(R Z6534 u95 95),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3621,Z6843,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),(R Z4584 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1981,Z5277,Z1981,Z1981⟩,⟨(R u53 Z2732 53),Z5805,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u79 Z327 79),Z3830,Z7115,(R u79 Z327 79)⟩,⟨(R u121 Z1277 121),(R (R Z4754 u78 78) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,Z5402,Z2204,Z2204⟩,⟨(R u121 Z2932 121),Z6050,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4130 u86 86),(R Z7522 u95 95),(R u4 Z548 4)⟩,⟨Z1506,(R Z4844 u78 78),Z1506,Z1506⟩,⟨(R u46 Z2356 46),Z5541,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6322,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z780 u15 15),Z4364,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1816,(R Z5114 u86 86),Z1816,Z1816⟩,⟨Z2485,(R Z5710 u106 106),Z2485,Z2485⟩,⟨Z3413,(R Z6592 u95 95),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3684,Z6898,(R u68 Z159 68)⟩,⟨Z1079,Z4615,Z1079,Z1079⟩,⟨Z2016,Z5305,Z2016,Z2016⟩,⟨(R u117 Z2752 117),Z5831,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3875,Z7225,(R u68 Z367 68)⟩,⟨(R Z1336 u92 92),(R Z4775 u78 78),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2236,Z5452,Z2236,Z2236⟩,⟨(R u57 Z2949 57),Z6112,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z595 u92 92),Z4190,(R Z7597 u95 95),(R Z595 u92 92)⟩,⟨Z1568,(R (R Z4863 u78 78) u106 106),Z1568,Z1568⟩,⟨Z2404,Z5563,Z2404,Z2404⟩,⟨(R u64 (R u46 Z3174 46) 64),Z6382,(R u64 (R u46 Z3174 46) 64),(R u64 (R u46 Z3174 46) 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4410,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),(R Z5158 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5731,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,Z6718,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z175,Z3732,(R Z7004 u95 95),Z175⟩,⟨Z1156,Z4650,Z1156,Z1156⟩,⟨(R u120 Z2066 120),Z5356,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u53 Z2819 53),Z5860,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z3992 u78 78),Z7340,(R u65 Z421 65)⟩,⟨Z1381,(R Z4793 u78 78),Z1381,Z1381⟩,⟨Z2273,Z5485,Z2273,Z2273⟩,⟨(R u57 Z3000 57),Z6174,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u46 Z656 46),Z4254,(R Z7707 u92 92),(R u46 Z656 46)⟩,⟨(R u65 Z1700 65),(R Z4883 u78 78),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u79 Z2436 79),(R Z5653 u106 106),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R Z3263 u95 95),Z6468,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z916 u86 86),Z4493,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u117 Z1903 117),(R Z5191 u86 86),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2635,(R Z5759 u106 106),Z2635,Z2635⟩,⟨Z3538,Z6745,Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z6766,(R u1 Z12 1)⟩,⟨Z940,Z4510,Z940,Z940⟩,⟨(R u117 Z1913 117),Z5206,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2660,(R Z5766 u106 106),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z202 65),Z3741,Z7055,(R u65 Z202 65)⟩,⟨(R Z1177 u95 95),Z4662,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u120 Z2076 120),(R Z5363 u106 106),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z5872,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4006 u78 78),Z7398,(R u65 Z430 65)⟩,⟨(R Z1391 u92 92),(R Z4799 u78 78),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2285,Z5491,Z2285,Z2285⟩,⟨(R u57 Z3011 57),(R Z6190 u92 92),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z663,Z4278,Z7749,Z663⟩,⟨Z1734,(R Z4891 u78 78),Z1734,Z1734⟩,⟨(R u79 Z2443 79),(R Z5664 u106 106),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3317,(R (R Z6497 u92 92) u95 95),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,(R Z6797 u95 95),(R u65 Z32 65)⟩,⟨Z970,Z4552,Z970,Z970⟩,⟨Z1962,Z5259,Z1962,Z1962⟩,⟨(R u120 Z2703 120),Z5789,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R Z277 u86 86),Z3795,Z7085,(R Z277 u86 86)⟩,⟨(R u57 Z1242 57),Z4704,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2148 46),Z5389,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u120 Z2908 120),(R Z5994 u95 95),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4032 u78 78),Z7480,(R Z515 u15 15)⟩,⟨Z1472,(R Z4819 u78 78),Z1472,Z1472⟩,⟨(R Z2344 u110 110),Z5524,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3052,Z6286,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z744 79),Z4338,Z7834,(R u79 Z744 79)⟩,⟨Z1791,(R Z5081 u86 86),Z1791,Z1791⟩,⟨(R u64 Z2464 64),Z5690,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3372,Z6549,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3639,(R Z6853 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),Z4590,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1990,Z5289,Z1990,Z1990⟩,⟨(R u117 Z2740 117),Z5817,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3840,(R Z7128 u95 95),(R u4 Z340 4)⟩,⟨Z1299,(R (R Z4760 u78 78) u86 86),Z1299,Z1299⟩,⟨Z2216,Z5416,Z2216,Z2216⟩,⟨(R u121 Z2937 121),Z6061,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4150 u86 86) u106 106),(R Z7536 u95 95),(R u4 Z560 4)⟩,⟨Z1517,(R Z4850 u78 78),Z1517,Z1517⟩,⟨(R u46 Z2361 46),(R Z5546 u106 106),(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨Z3105,Z6342,Z3105,Z3105⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4378,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1827 4),(R (R Z5138 u86 86) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5716 u106 106),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3422,Z6618,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3696,Z6929,(R u68 Z164 68)⟩,⟨Z1100,Z4624,Z1100,Z1100⟩,⟨Z2026,Z5320,Z2026,Z2026⟩,⟨(R u53 Z2761 53),Z5840,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3884,Z7273,(R u68 Z378 68)⟩,⟨Z1341,(R Z4781 u78 78),Z1341,Z1341⟩,⟨Z2241,Z5462,Z2241,Z2241⟩,⟨(R u57 Z2954 57),Z6129,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u79 Z637 79),Z4212,(R (R Z7634 u92 92) u95 95),(R u79 Z637 79)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R Z4869 u78 78),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩,⟨Z2413,Z5569,Z2413,Z2413⟩,⟨(R (R Z3208 u110 110) u128 128),(R Z6414 u95 95),(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨Z871,Z4420,Z871,Z871⟩,⟨(R u68 Z1862 68),(R Z5167 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2582,Z5740,Z2582,Z2582⟩,⟨Z3495,Z6732,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z6776,(R u1 Z18 1)⟩,⟨Z948,Z4522,Z948,Z948⟩,⟨Z1924,Z5219,Z1924,Z1924⟩,⟨Z2666,(R Z5771 u106 106),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z212 65),Z3775,Z7065,(R u65 Z212 65)⟩,⟨(R Z1181 u95 95),Z4670,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u57 Z2089 57),Z5371,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2844 117),Z5957,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z456,(R Z4013 u78 78),(R (R Z7435 u92 92) u95 95),Z456⟩,⟨Z1410,(R Z4805 u78 78),Z1410,Z1410⟩,⟨(R Z2291 u106 106),Z5496,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3015 57),(R Z6198 u95 95),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u46 Z668 46),Z4294,(R Z7769 u95 95),(R u46 Z668 46)⟩,⟨Z1750,(R Z4896 u78 78),Z1750,Z1750⟩,⟨(R u79 Z2447 79),(R Z5669 u106 106),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3325,(R Z6506 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,(R Z6809 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R Z4564 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1971 u110 110),Z5267,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2710 120),Z5794,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R Z302 u15 15),Z3801,Z7089,(R Z302 u15 15)⟩,⟨Z1256,Z4724,Z1256,Z1256⟩,⟨Z2160,Z5394,Z2160,Z2160⟩,⟨(R u57 Z2921 57),Z6010,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4040 u78 78),Z7494,(R u79 Z526 79)⟩,⟨(R Z1495 u95 95),(R Z4824 u78 78),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u46 Z2349 46),Z5529,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u64 Z3070 64),(R Z6306 u92 92),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u79 Z753 79),Z4343,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1802,(R Z5094 u86 86),Z1802,Z1802⟩,⟨(R u64 (R u46 Z2468 46) 64),Z5697,(R u64 (R u46 Z2468 46) 64),(R u64 (R u46 Z2468 46) 64)⟩,⟨Z3380,Z6562,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3645,Z6871,(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),Z4598,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2002,Z5293,Z2002,Z2002⟩,⟨(R u117 Z2744 117),Z5822,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3859,(R Z7142 u95 95),(R u4 Z347 4)⟩,⟨Z1310,(R (R Z4767 u78 78) u86 86),Z1310,Z1310⟩,⟨Z2222,Z5429,Z2222,Z2222⟩,⟨(R u121 Z2941 121),Z6076,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4162 u86 86),(R Z7578 u92 92),(R u4 Z566 4)⟩,⟨(R u96 Z1527 96),(R Z4856 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u46 Z2365 46),Z5551,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6361,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4386,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u4 Z1834 4),(R Z5147 u86 86),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2507,Z5723,Z2507,Z2507⟩,⟨Z3428,Z6646,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3719,Z6956,(R u68 Z168 68)⟩,⟨Z1135,Z4632,Z1135,Z1135⟩,⟨Z2030,Z5326,Z2030,Z2030⟩,⟨(R u120 (R u117 Z2781 117) 120),Z5845,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3978 u78 78) u86 86),(R Z7298 u95 95),(R u1 Z392 1)⟩,⟨Z1349,(R Z4785 u78 78),Z1349,Z1349⟩,⟨Z2248,(R Z5471 u106 106),Z2248,Z2248⟩,⟨(R u121 Z2974 121),Z6138,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4228,(R Z7657 u95 95),(R u79 Z641 79)⟩,⟨(R (R u96 (R Z1658 u92 92) 96) u128 128),(R Z4875 u78 78),(R (R u96 (R Z1658 u92 92) 96) u128 128),(R (R u96 (R Z1658 u92 92) 96) u128 128)⟩,⟨Z2428,Z5576,Z2428,Z2428⟩,⟨(R u64 Z3220 64),Z6428,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z888,Z4478,Z888,Z888⟩,⟨(R u53 Z1874 53),(R Z5172 u86 86),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2602,Z5750,Z2602,Z2602⟩,⟨Z3503,Z6736,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,Z6783,(R u65 Z23 65)⟩,⟨Z956,Z4527,Z956,Z956⟩,⟨(R u46 Z1933 46),Z5232,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R Z2689 u56 56),(R Z5777 u106 106),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z219 65),Z3783,Z7072,(R u65 Z219 65)⟩,⟨(R (R Z1207 u32 32) u56 56),Z4682,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2125 121),(R Z5376 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2848 117),Z5970,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z464,(R Z4021 u78 78),(R Z7455 u95 95),Z464⟩,⟨(R Z1419 u32 32),(R Z4810 u78 78),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2295,Z5501,Z2295,Z2295⟩,⟨(R u121 Z3029 121),Z6212,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u46 Z672 46),Z4310,(R Z7779 u95 95),(R u46 Z672 46)⟩,⟨(R Z1764 u106 106),(R Z4903 u78 78),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u46 Z2456 46),Z5673,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3337,(R Z6524 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3606,(R Z6836 u92 92),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R Z4570 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1975 u110 110),(R Z5274 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2725 53),Z5800,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z316 79),Z3808,Z7099,(R u79 Z316 79)⟩,⟨(R u121 Z1271 121),Z4732,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z5398,Z2196,Z2196⟩,⟨(R u57 Z2929 57),Z6034,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4048 u78 78),Z7509,(R u79 Z538 79)⟩,⟨(R Z1499 u95 95),(R Z4841 u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u46 Z2353 46),Z5534,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3086,(R Z6314 u95 95),Z3086,Z3086⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4352,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1813,(R Z5104 u86 86),Z1813,Z1813⟩,⟨Z2472,Z5707,Z2472,Z2472⟩,⟨Z3388,(R Z6580 u95 95),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3652,Z6888,(R u4 Z156 4)⟩,⟨(R u117 Z1067 117),Z4612,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2009,Z5298,Z2009,Z2009⟩,⟨(R u117 Z2749 117),Z5827,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3864,Z7174,(R u68 Z361 68)⟩,⟨Z1322,(R Z4772 u78 78),Z1322,Z1322⟩,⟨Z2226,Z5447,Z2226,Z2226⟩,⟨(R u121 Z2945 121),Z6092,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4182 u86 86),(R Z7588 u95 95),(R u68 Z583 68)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z4860 u78 78) u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2401,Z5559,Z2401,Z2401⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6372,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z828 1),Z4396,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1839,(R (R Z5155 u86 86) u106 106),Z1839,Z1839⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5727,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3469,Z6682,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3727,Z6979,(R u68 Z172 68)⟩,⟨Z1153,Z4644,Z1153,Z1153⟩,⟨(R u120 Z2059 120),(R Z5353 u106 106),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u117 Z2787 117),Z5852,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z401 1),(R Z3987 u78 78),Z7320,(R u1 Z401 1)⟩,⟨Z1363,(R Z4790 u78 78),Z1363,Z1363⟩,⟨Z2264,Z5476,Z2264,Z2264⟩,⟨(R u121 Z2981 121),Z6149,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z653,Z4248,(R (R Z7699 u92 92) u95 95),Z653⟩,⟨(R u65 Z1692 65),(R Z4880 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2432,Z5584,Z2432,Z2432⟩,⟨(R (R Z3259 u95 95) u128 128),Z6453,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R Z913 u86 86),Z4487,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u53 Z1887 53),(R Z5177 u86 86),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2613,(R Z5754 u106 106),Z2613,Z2613⟩,⟨Z3530,Z6741,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,Z6790,(R u65 Z28 65)⟩,⟨Z966,Z4542,Z966,Z966⟩,⟨(R u46 Z1942 46),Z5250,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2696,(R Z5782 u106 106),Z2696,Z2696⟩⟩,⟨⟨Z249,Z3789,Z7079,Z249⟩,⟨(R u120 (R u96 Z1226 96) 120),Z4692,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2140,Z5382,Z2140,Z2140⟩,⟨(R u120 Z2901 120),(R Z5986 u92 92),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4026 u78 78),Z7469,(R (R Z491 u78 78) u106 106)⟩,⟨Z1458,(R Z4815 u78 78),Z1458,Z1458⟩,⟨Z2321,Z5508,Z2321,Z2321⟩,⟨(R u121 Z3039 121),Z6253,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4328,(R Z7794 u95 95),(R u79 Z736 79)⟩,⟨Z1782,(R Z5072 u86 86),Z1782,Z1782⟩,⟨(R u64 Z2460 64),Z5680,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3353,Z6537,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3632,Z6845,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4585 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1982,Z5278,Z1982,Z1982⟩,⟨(R u53 Z2736 53),Z5809,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z330,Z3833,(R Z7118 u92 92),Z330⟩,⟨(R u121 Z1279 121),(R (R Z4756 u78 78) u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z5407,Z2207,Z2207⟩,⟨(R u121 Z2933 121),Z6052,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4134 u86 86),Z7524,(R u4 Z551 4)⟩,⟨Z1507,(R Z4846 u78 78),Z1507,Z1507⟩,⟨(R u46 Z2357 46),(R Z5542 u106 106),(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6326,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4366,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1817,(R Z5130 u86 86),Z1817,Z1817⟩,⟨Z2487,(R Z5711 u106 106),Z2487,Z2487⟩,⟨Z3415,(R Z6594 u95 95),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3686,Z6910,(R u68 Z160 68)⟩,⟨Z1087,Z4616,Z1087,Z1087⟩,⟨Z2020,Z5310,Z2020,Z2020⟩,⟨Z2753,Z5835,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),Z3880,(R Z7238 u92 92),(R u68 Z371 68)⟩,⟨(R Z1337 u92 92),(R Z4776 u78 78),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2237,Z5453,Z2237,Z2237⟩,⟨(R u57 Z2950 57),Z6114,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,Z4194,(R Z7600 u95 95),Z599⟩,⟨Z1571,(R (R Z4865 u78 78) u106 106),Z1571,Z1571⟩,⟨Z2406,Z5564,Z2406,Z2406⟩,⟨Z3202,Z6394,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z849 65),Z4412,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1854 68),(R Z5162 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5732,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3475,Z6719,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3735,(R Z7006 u95 95),(R u1 Z176 1)⟩,⟨Z1158,Z4652,Z1158,Z1158⟩,⟨(R u120 Z2068 120),Z5357,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u53 Z2820 53),Z5862,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z3994 u78 78),(R Z7343 u92 92),(R u65 Z422 65)⟩,⟨Z1387,(R Z4794 u78 78),Z1387,Z1387⟩,⟨Z2274,Z5486,Z2274,Z2274⟩,⟨(R u57 Z3001 57),Z6176,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z657,Z4258,(R Z7724 u92 92),Z657⟩,⟨Z1706,(R Z4884 u78 78),Z1706,Z1706⟩,⟨(R u79 Z2437 79),Z5655,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u64 Z3265 64),Z6484,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z917,Z4494,Z917,Z917⟩,⟨(R u117 Z1905 117),(R Z5192 u86 86),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2639,(R Z5760 u106 106),Z2639,Z2639⟩,⟨Z3539,Z6746,Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33607 ok33607)
