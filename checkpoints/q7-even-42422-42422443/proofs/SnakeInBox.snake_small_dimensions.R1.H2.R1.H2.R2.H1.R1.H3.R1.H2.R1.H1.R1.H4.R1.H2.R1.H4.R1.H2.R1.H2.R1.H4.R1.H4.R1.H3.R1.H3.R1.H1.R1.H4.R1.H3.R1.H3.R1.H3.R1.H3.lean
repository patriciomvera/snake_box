import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s39695 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195139) (lf 122055723302932) (lf 90117)) (node (lf 18144022470681) (lf 1116988373152940037) (lf 18144022470681) (lf 18144022470681)) (node (lf 12685107373) (lf 1008893184392773662) (lf 12685107373) (lf 12685107373)) (node (lf 8389402653) (lf 9372026976508780085344) (lf 8389402653) (lf 8389402653))) (node (node (lf 1006739467) (lf 3277113) (lf 6936714446720102334490) (lf 1006739467)) (node (lf 12416524455) (lf 1135020364721520718) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 6862999539014284247086) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 114355853721662) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14027071633) (lf 3539313) (lf 8560226086891635212320) (lf 14027071633)) (node (lf 91277957880799342247591950) (lf 1116979577059786780) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 122609573945543) (lf 9298122882434240004148) (lf 122609573945543) (lf 122609573945543)) (node (lf 7449927759) (lf 7969840193544191967244) (lf 7449927759) (lf 7449927759))) (node (node (lf 50031738724379) (lf 138546786828295) (lf 999907981544439868) (lf 50031738724379)) (node (lf 103916265447573) (lf 1144027563506122780) (lf 103916265447573) (lf 103916265447573)) (node (lf 14497120404) (lf 8855446073854818779212) (lf 14497120404) (lf 14497120404)) (node (lf 17114800375) (lf 999900281875922958) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1204363) (lf 3244303) (lf 999883789738131478) (lf 1204363)) (node (lf 2617548835) (lf 1144013270325116980) (lf 2617548835) (lf 2617548835)) (node (lf 1548473) (lf 6862972516317008347180) (lf 1548473) (lf 1548473)) (node (lf 1144037465621446814) (lf 1130488178395004942) (lf 1144037465621446814) (lf 1144037465621446814))) (node (node (lf 42334217805837) (lf 3342661) (lf 936833390257618970) (lf 42334217805837)) (node (lf 12550774955) (lf 123154228576346) (lf 12550774955) (lf 12550774955)) (node (lf 15638012101) (lf 9298077843139431333934) (lf 15638012101) (lf 15638012101)) (node (lf 16175145129) (lf 5534689831825006821388) (lf 16175145129) (lf 16175145129))) (node (node (lf 14161240211) (lf 3416479) (lf 8560136017098110894116) (lf 14161240211)) (node (lf 62125695688749) (lf 810743593928343580) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125297806) (lf 9372062981116543303732) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 6936642382528994508814) (lf 1974385) (lf 1974385))) (node (node (lf 2214830107) (lf 963857190736281630) (lf 999917878491414608) (lf 2214830107)) (node (lf 135251876954262) (lf 1117015860944044060) (lf 135251876954262) (lf 135251876954262)) (node (lf 122609976631495) (lf 8855446074954330406990) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466033208) (lf 7674521155976508391444) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 122887) (lf 3244321) (lf 792716001950433302) (lf 122887)) (node (lf 11611185315) (lf 1135009369739460666) (lf 11611185315) (lf 11611185315)) (node (lf 11953832472922519257092) (lf 8264979109117012951084) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15101206689) (lf 1130491477735243802) (lf 15101206689) (lf 15101206689))) (node (node (lf 96216999387275) (lf 3277145) (lf 6494001599448057430048) (lf 96216999387275)) (node (lf 97318390292645) (lf 1135030260326170720) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 1116988373153300526) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 999881590043754508) (lf 1941707) (lf 1941707))) (node (node (lf 14429659287) (lf 139646903238663) (lf 7969930279830390702118) (lf 14429659287)) (node (lf 16174686377) (lf 98962086723612) (lf 16174686377) (lf 16174686377)) (node (lf 123709085573321) (lf 1008908577555562554) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175145169) (lf 6789095451536813932558) (lf 16175145169) (lf 16175145169))) (node (node (lf 4093878285) (lf 1144001175831429150) (lf 4093878285) (lf 4093878285)) (node (lf 16711622837) (lf 8264916051025648255006) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348761) (lf 8486511197877514797142) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089211) (lf 720657308400746516) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1187975) (lf 3391789) (lf 999906879482658838) (lf 1187975)) (node (lf 15503515811) (lf 1117004866700378188) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 9371909854331165917228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214782563847118798918) (lf 122056528912416) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473615) (lf 3514795) (lf 999900283083882528) (lf 3288473615)) (node (lf 6936768500368374268044) (lf 1135043454599921784) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936861435992506508) (lf 8855274923874838855732) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1974509) (lf 7969714092754625363980) (lf 1974509) (lf 1974509))) (node (node (lf 5973155865) (lf 6040027143) (lf 999917876343930928) (lf 5973155865)) (node (lf 1482805) (lf 927853678659469340) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 927853679464792140) (lf 6107586627) (lf 6107586627)) (node (lf 2056439) (lf 6493992582353198022670) (lf 2056439) (lf 2056439))) (node (node (lf 88521357615247) (lf 1135001673158066220) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126003273486385306) (lf 8264979101420431556638) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101272217) (lf 1144037459110920282) (lf 15101272217) (lf 15101272217)) (node (lf 2089213) (lf 792714902438805524) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 548871) (lf 3383707) (lf 999907978860085268) (lf 548871)) (node (lf 87046200935750735069642768) (lf 1135002772669693998) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12685058221) (lf 1134993975838195742) (lf 12685058221) (lf 12685058221)) (node (lf 123710025162959) (lf 9298240003512342544486) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 10403029131) (lf 3391803) (lf 6936768489915630878746) (lf 10403029131)) (node (lf 15637749925) (lf 1144027563506122759) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 9297969756748374245422) (lf 7047028807) (lf 7047028807)) (node (lf 13282196222757367775272) (lf 16846143550) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1543675923) (lf 3473779) (lf 6789194542823244169252) (lf 1543675923)) (node (lf 97318524477583) (lf 810742494416699420) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945487) (lf 1116991671688183860) (lf 122609573945487) (lf 122609573945487)) (node (lf 7449731119) (lf 122055186432012) (lf 7449731119) (lf 7449731119))) (node (node (lf 85231410240267290920763402) (lf 139646432673799) (lf 1044957171957956668) (lf 85231410240267290920763402)) (node (lf 828761849185206420) (lf 1080981565829988380) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106488855) (lf 9298194953222417596492) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 999902480899211278) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597587) (lf 3162391) (lf 6936696430122569564182) (lf 1597587)) (node (lf 11476983971) (lf 963872580610506759) (lf 11476983971) (lf 11476983971)) (node (lf 1515681) (lf 8855220876281263800364) (lf 1515681) (lf 1515681)) (node (lf 6510288977) (lf 1130512367651176462) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552835723) (lf 3440975) (lf 999906879751094298) (lf 112711552835723)) (node (lf 11745452171) (lf 126452763508826) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 8855364992568851546158) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 6493920523659648335884) (lf 909421) (lf 909421))) (node (node (lf 10182728842672787832836) (lf 3359103) (lf 999906880422182948) (lf 10182728842672787832836)) (node (lf 62125695672337) (lf 963865983540641820) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412365) (lf 8265060181606887161914) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510992432) (lf 5682272792713718054926) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 33537051025421) (lf 1008893186875850782) (lf 33537051025421) (lf 33537051025421)) (node (lf 1405154423310975000) (lf 1117019159478976540) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122609976533143) (lf 9371981930616901648462) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130777) (lf 6789095454835348815892) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1171591) (lf 3195173) (lf 7674674279463350894614) (lf 1171591)) (node (lf 12148088997) (lf 927853682350473292) (lf 12148088997) (lf 12148088997)) (node (lf 13758931139) (lf 9371783753541599313964) (lf 13758931139) (lf 13758931139)) (node (lf 811043) (lf 1130517866014703642) (lf 811043) (lf 811043))) (node (node (lf 96217938911371) (lf 3391835) (lf 999890387479085088) (lf 96217938911371)) (node (lf 95119232770189) (lf 1144037459715145824) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448837) (lf 8855446057362144362542) (lf 5436448837) (lf 5436448837)) (node (lf 1958059) (lf 6936669403027247153164) (lf 1958059) (lf 1958059))) (node (node (lf 14429708439) (lf 94567060045852) (lf 1044957170481561638) (lf 14429708439)) (node (lf 3959857203) (lf 1135006070465789980) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579145) (lf 1135009369000984634) (lf 132505178579145) (lf 132505178579145)) (node (lf 8892402629997261095088) (lf 7969687072256372719630) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 34636831121435) (lf 837764092583575559) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638710399027) (lf 9371720695450234617886) (lf 34638710399027) (lf 34638710399027)) (node (lf 12691900403601495359512) (lf 9371954913417183887446) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980484285) (lf 999887088138846228) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1187973) (lf 3457327) (lf 1044957169407819798) (lf 1187973)) (node (lf 2751782949) (lf 1144026464464650316) (lf 2751782949) (lf 2751782949)) (node (lf 118211393167559) (lf 1135001672419590188) (lf 118211393167559) (lf 118211393167559)) (node (lf 131407277777063) (lf 936838890701586468) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 5435957261) (lf 3457383) (lf 7969840204539308245024) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 1144052852743716988) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027648652) (lf 918833286070501428) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2072813) (lf 7674584201973245181964) (lf 2072813) (lf 2072813))) (node (node (lf 14563877015) (lf 123151744991239) (lf 999902483717783608) (lf 14563877015)) (node (lf 33538930286613) (lf 1035940071326973980) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728707) (lf 9150512914241415659596) (lf 1728707) (lf 1728707)) (node (lf 2056371) (lf 6936723447322287325198) (lf 2056371) (lf 2056371))) (node (node (lf 122606352326799) (lf 918829986595848199) (lf 122606352326799) (lf 122606352326799)) (node (lf 33539064504365) (lf 9371783745845017919518) (lf 33539064504365) (lf 33539064504365)) (node (lf 6107586587) (lf 1144040757645852762) (lf 6107586587) (lf 6107586587)) (node (lf 2089185) (lf 828743699457835028) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 1044957169273602068) (lf 77978150488493595035746308)) (node (lf 10625756950164750401552) (lf 963869285229969460) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 34638576082975) (lf 9298167906335885885470) (lf 34638576082975) (lf 34638576082975)) (node (lf 123710025097375) (lf 9298276037806919712880) (lf 123710025097375) (lf 123710025097375))) (node (node (lf 11476787339) (lf 3522875) (lf 6936804518712649908250) (lf 11476787339)) (node (lf 1400875) (lf 1008923973335646294) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 8264979110216524578862) (lf 7047094345) (lf 7047094345)) (node (lf 15638257833) (lf 138003609157712) (lf 15638257833) (lf 15638257833))) (node (node (lf 10134659219) (lf 3408249) (lf 999895885305741348) (lf 10134659219)) (node (lf 131403384938639) (lf 963864884028997660) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439694991) (lf 8855446060660679245876) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175194287) (lf 7969930265536739541004) (lf 16175194287) (lf 16175194287))) (node (node (lf 86871821664394) (lf 783713205641134110) (lf 122059749982270) (lf 86871821664394)) (node (lf 16577405079) (lf 123151745499164) (lf 16577405079) (lf 16577405079)) (node (lf 12618104419007622332438) (lf 9372081008709192351820) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2023655) (lf 1044913185855356942) (lf 2023655) (lf 2023655)))) (node (node (node (lf 172037) (lf 3162395) (lf 7969714098252183502870) (lf 172037)) (node (lf 1351717) (lf 102263641817146) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 7600869300864496861228) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401054597152) (lf 1130488178797658132) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 7527046280383705464964) (lf 3293521) (lf 8560226083593100328986) (lf 7527046280383705464964)) (node (lf 1417261) (lf 136348502523994) (lf 1417261) (lf 1417261)) (node (lf 5302214667) (lf 8265105211006091182126) (lf 5302214667) (lf 5302214667)) (node (lf 909387) (lf 7231790286609372577804) (lf 909387) (lf 909387))) (node (node (lf 12147957909) (lf 3473791) (lf 1044957170347343908) (lf 12147957909)) (node (lf 11879702701) (lf 1080959575597105180) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434513) (lf 8265069188806141919290) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194345) (lf 675618013592076302) (lf 16175194345) (lf 16175194345))) (node (node (lf 33537319477269) (lf 1080950781048127518) (lf 33537319477269) (lf 33537319477269)) (node (lf 1515701) (lf 1135039055815114780) (lf 1515701) (lf 1515701)) (node (lf 8191327264458147414166) (lf 9372062995410194464846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16711884985) (lf 7674539170375017906196) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 139271) (lf 3326245) (lf 846759197478977558) (lf 139271)) (node (lf 10846892702916925472774) (lf 112159246467148) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758963909) (lf 9298077842039919706156) (lf 13758963909) (lf 13758963909)) (node (lf 15906414757) (lf 792721501991600160) (lf 15906414757) (lf 15906414757))) (node (node (lf 6420178585566483398790) (lf 3539291) (lf 7674638256163890004000) (lf 6420178585566483398790)) (node (lf 130304007577765) (lf 1135033558861054054) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 9150620984139798331438) (lf 114912724082885) (lf 114912724082885)) (node (lf 1126030764565676202) (lf 999883789067042828) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 2214797335) (lf 98965106622492) (lf 7231970450385677025328) (lf 2214797335)) (node (lf 12550840499) (lf 963872580610506780) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906966728) (lf 9150593969139103825978) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 958515) (lf 6493974567954688507918) (lf 958515) (lf 958515))) (node (node (lf 17044242358287) (lf 94566926204972) (lf 17044242358287) (lf 17044242358287)) (node (lf 94905178124558541550600218) (lf 6862999530218191224862) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384969) (lf 9372026971011221946454) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529086) (lf 6936714443421567451156) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253521) (lf 3260721) (lf 6789122479731647971354) (lf 1253521)) (node (lf 3288670245) (lf 1008919575289135182) (lf 3288670245) (lf 3288670245)) (node (lf 127007486173379) (lf 9298167914032467279916) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805189808295) (lf 936845487771353136) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9731956877) (lf 3391851) (lf 122056528609312) (lf 9731956877)) (node (lf 26941189349391) (lf 837756396002066460) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920481182758551622) (lf 927840485325258804) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16980484269) (lf 792710504392294412) (lf 16980484269) (lf 16980484269))) (node (node (lf 12416458905) (lf 131948911755271) (lf 1044936275599540280) (lf 12416458905)) (node (lf 93091568025198314593337380) (lf 1144026463994478620) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564352197) (lf 8265105227498765598796) (lf 14564352197) (lf 14564352197)) (node (lf 8121131061) (lf 6789194530728616263694) (lf 8121131061) (lf 8121131061))) (node (node (lf 122606218043535) (lf 95666437832750) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570860077) (lf 9298077834343338311710) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510305357) (lf 1135043453861691482) (lf 6510305357) (lf 6510305357)) (node (lf 2072817) (lf 8560117993903508357140) (lf 2072817) (lf 2072817))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 6936669408524805292054) (lf 1138823)) (node (lf 15100813465) (lf 1035926879268028468) (lf 15100813465) (lf 15100813465)) (node (lf 1432179320012783646) (lf 9372026940224896368670) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 140202699579551) (lf 1130491476795719692) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 7674692296060883664922) (lf 7453250302387237781643)) (node (lf 3959775267) (lf 1135024762163740677) (lf 3959775267) (lf 3959775267)) (node (lf 14564270279) (lf 7600977388355065577518) (lf 14564270279) (lf 14564270279)) (node (lf 136904835915977) (lf 5903597691702104670220) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403111059) (lf 3187075) (lf 7674674287159932289060) (lf 10403111059)) (node (lf 1071953480082866318) (lf 1080958476085461020) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 131406606491791) (lf 8855473082258443518004) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114718415) (lf 5682263785514463297550) (lf 17114718415) (lf 17114718415))) (node (node (lf 837756402512576650) (lf 837756401169678366) (lf 999913479639531588) (lf 837756402512576650)) (node (lf 135252279705766) (lf 138546787336220) (lf 135252279705766) (lf 135252279705766)) (node (lf 135804653084887) (lf 1080977167783510094) (lf 135804653084887) (lf 135804653084887)) (node (lf 66528306077785) (lf 999917874062229518) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1220741) (lf 3408159) (lf 7305658333195195957270) (lf 1220741)) (node (lf 10773132748219717271556) (lf 1080966172666970119) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161584323) (lf 8855247897879028072492) (lf 14161584323) (lf 14161584323)) (node (lf 15101321377) (lf 1130488178931875862) (lf 15101321377) (lf 15101321377))) (node (node (lf 43433863667727) (lf 3473751) (lf 6789140497428692369440) (lf 43433863667727)) (node (lf 59926672416781) (lf 139646433181703) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980235) (lf 9371909855430677545006) (lf 13758980235) (lf 13758980235)) (node (lf 614443) (lf 8559955859918876213260) (lf 614443) (lf 614443))) (node (node (lf 84023517438318590189256710) (lf 95666437472263) (lf 999902482509824038) (lf 84023517438318590189256710)) (node (lf 16174686383) (lf 837768490630152220) (lf 16174686383) (lf 16174686383)) (node (lf 114912858317001) (lf 8265105217603160948794) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507191877809) (lf 8559964868217642598414) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 4093911069) (lf 1134993975837704199) (lf 4093911069) (lf 4093911069)) (node (lf 1515673) (lf 1144052852273938460) (lf 1515673) (lf 1515673)) (node (lf 9076798001593970114710) (lf 1080981565830021206) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 6051252713483388846100) (lf 1040507) (lf 1040507)))) (node (node (node (lf 204817) (lf 3260711) (lf 936831191234363414) (lf 204817)) (node (lf 127005338443943) (lf 1035940073407561804) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630151028807) (lf 9371873825534146887724) (lf 56630151028807) (lf 56630151028807)) (node (lf 15570862244) (lf 137999447212064) (lf 15570862244) (lf 15570862244))) (node (node (lf 7600842271574514024582) (lf 3375457) (lf 6936804522011184791584) (lf 7600842271574514024582)) (node (lf 103915460010125) (lf 1144046255673950320) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 9372062977818008420398) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194605) (lf 6936696424625011425292) (lf 7584194605) (lf 7584194605))) (node (node (lf 3825410069) (lf 113258757996572) (lf 999907980739133488) (lf 3825410069)) (node (lf 1466531) (lf 1080966172666970140) (lf 1466531) (lf 1466531)) (node (lf 8855446076609906933904) (lf 9298239979323086733370) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 811091) (lf 7674566188674247294990) (lf 811091) (lf 811091))) (node (node (lf 10551816850933027127318) (lf 1080958477495304236) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 103916399648923) (lf 8855247890182446678046) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043081) (lf 1035951066443415642) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114783983) (lf 747678906165018644) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1646745) (lf 3522869) (lf 7674566195271317061658) (lf 1646745)) (node (lf 7046832169) (lf 1080977169327194190) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 9298239971626505338924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 138001326260284) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 10805715085) (lf 3408241) (lf 999907979665391648) (lf 10805715085)) (node (lf 61027123601455) (lf 86867458637852) (lf 61027123601455) (lf 61027123601455)) (node (lf 12322920480632667160590) (lf 963869282344288308) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523751535) (lf 7674674273965792755724) (lf 8523751535) (lf 8523751535))) (node (node (lf 1269787) (lf 136347495137287) (lf 1044957171689521208) (lf 1269787)) (node (lf 103915996995749) (lf 1035941170838618140) (lf 103915996995749) (lf 103915996995749)) (node (lf 14497235140) (lf 1080976068271882316) (lf 14497235140) (lf 14497235140)) (node (lf 8121147479) (lf 999895883829346318) (lf 8121147479) (lf 8121147479))) (node (node (lf 999887088878043278) (lf 1008901982968873006) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 68723570810909) (lf 9298086841542593069086) (lf 68723570810909) (lf 68723570810909)) (node (lf 6107537437) (lf 9298194964217533874272) (lf 6107537437) (lf 6107537437)) (node (lf 2040033) (lf 7969840197942238478356) (lf 2040033) (lf 2040033)))))) (node (node (node (node (node (lf 90119) (lf 3227907) (lf 1044916484390240276) (lf 90119)) (node (lf 18144022470673) (lf 1135002771930857477) (lf 18144022470673) (lf 18144022470673)) (node (lf 16980091067) (lf 1035914782559649822) (lf 16980091067) (lf 16980091067)) (node (lf 8389238813) (lf 9298276029010826690656) (lf 8389238813) (lf 8389238813))) (node (node (lf 1812045835) (lf 3309881) (lf 999889287564787738) (lf 1812045835)) (node (lf 15637749927) (lf 1135020364117164039) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 7896017207143898185774) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 138002668585022) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14027202705) (lf 3359091) (lf 999917875270189088) (lf 14027202705)) (node (lf 91277957943850287122169870) (lf 1134993975837704220) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 1008905279020679220) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 999902480764993548) (lf 7449927727) (lf 7449927727))) (node (node (lf 50031738740763) (lf 138547525812252) (lf 7969930291925018607676) (lf 50031738740763)) (node (lf 103915996881045) (lf 117653784674332) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 9150593979034708475980) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 846754799432466446) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335435) (lf 3195157) (lf 8559982887014198624278) (lf 1335435)) (node (lf 11208532131) (lf 1144013269854748679) (lf 11208532131) (lf 11208532131)) (node (lf 1548465) (lf 7527055302971760164908) (lf 1548465) (lf 1548465)) (node (lf 1144037465621381278) (lf 1130491476929937422) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 80999653353768227677749252) (lf 3162439) (lf 972862187813453850) (lf 80999653353768227677749252)) (node (lf 11611234443) (lf 123151745499143) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 9371864819434403758126) (lf 14564335817) (lf 14564335817)) (node (lf 16712016073) (lf 5682263784414951669772) (lf 16712016073) (lf 16712016073))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 936838887815757860) (lf 7748434236364146507923)) (node (lf 62125695688745) (lf 837765192095219740) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092566125265038) (lf 9372080995515052818484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722695761) (lf 666610814337318926) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944730714125) (lf 86870344810526) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515577) (lf 1135030259721961500) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 9298167932724164952142) (lf 122609976631447) (lf 122609976631447)) (node (lf 13872496543862660726840) (lf 999881590580625428) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 188423) (lf 3277089) (lf 999895884366217238) (lf 188423)) (node (lf 12148056227) (lf 1144016568389681157) (lf 12148056227) (lf 12148056227)) (node (lf 1459205866317692932) (lf 8855274919476792344620) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1013431976446263456) (lf 1130500273828397082) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 96217938927759) (lf 3293529) (lf 6789149504627947126816) (lf 96217938927759)) (node (lf 103915728511147) (lf 1135030260460388448) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436448843) (lf 1135002771931217966) (lf 5436448843) (lf 5436448843)) (node (lf 1941675) (lf 5903651734897633214476) (lf 1941675) (lf 1941675))) (node (node (lf 10671546515) (lf 86870478536732) (lf 999913477626265638) (lf 10671546515)) (node (lf 16174686353) (lf 1008905279020367900) (lf 16174686353) (lf 16174686353)) (node (lf 132505178595529) (lf 1035930175722438714) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175145137) (lf 6936669404126758780942) (lf 16175145137) (lf 16175145137))) (node (node (lf 1302559) (lf 783720896249823239) (lf 1302559) (lf 1302559)) (node (lf 16711622825) (lf 8855211861385427648542) (lf 16711622825) (lf 16711622825)) (node (lf 66526426882121) (lf 8855446079352376918102) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056379) (lf 7305631310497920057364) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253511) (lf 3457325) (lf 999907978994302998) (lf 1253511)) (node (lf 15503581351) (lf 1117004865827602439) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 1008900880974168108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108203214782563847118798886) (lf 122056529109024) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957263) (lf 3359079) (lf 8560118000500578123808) (lf 5435957263)) (node (lf 8707709976289488486564) (lf 1144050653250650117) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707800064226900869260) (lf 9297996781644673400884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980517101) (lf 999887087601975308) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268893333) (lf 9060433948) (lf 1044957171152650288) (lf 10268893333)) (node (lf 33538930286643) (lf 963882476215304220) (lf 33538930286643) (lf 33538930286643)) (node (lf 6107586579) (lf 8265069198701746569292) (lf 6107586579) (lf 6107586579)) (node (lf 2023635) (lf 6936714440123032567822) (lf 2023635) (lf 2023635))) (node (node (lf 122606352326811) (lf 1144008872278605868) (lf 122606352326811) (lf 122606352326811)) (node (lf 9224218816401005428890) (lf 8855274911780210950174) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711885001) (lf 1080990361923141722) (lf 16711885001) (lf 16711885001)) (node (lf 17114800353) (lf 7674638249566820237332) (lf 17114800353) (lf 17114800353))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 7969930269934786052116) (lf 155659)) (node (lf 10625756950164884652056) (lf 1144009971319816197) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16980091061) (lf 1144001175227154462) (lf 16980091061) (lf 16980091061)) (node (lf 140202833862871) (lf 9372026979807314968678) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 11476770955) (lf 3440955) (lf 792718200973688858) (lf 11476770955)) (node (lf 12416589993) (lf 117656804606038) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 9371756733043346669614) (lf 5973286981) (lf 5973286981)) (node (lf 16175145191) (lf 1130517868967493702) (lf 16175145191) (lf 16175145191))) (node (node (lf 1812111379) (lf 3506547) (lf 6936768495413189017636) (lf 1812111379)) (node (lf 131403519221927) (lf 837764092583575580) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405666967695) (lf 1135006070466101300) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 1044912086343729164) (lf 16175194343) (lf 16175194343))) (node (node (lf 102815008776339) (lf 139647037456412) (lf 122058944577598) (lf 102815008776339)) (node (lf 12416606375) (lf 1117010363385823260) (lf 12416606375) (lf 12416606375)) (node (lf 12618104419557713788998) (lf 9298239989218691383372) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17114783959) (lf 936826793187852302) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1597603) (lf 3211543) (lf 720658407912374294) (lf 1597603)) (node (lf 12013854883) (lf 102260621656069) (lf 12013854883) (lf 12013854883)) (node (lf 1450145) (lf 9150368781461153497132) (lf 1450145) (lf 1450145)) (node (lf 6510288929) (lf 936826794463068174) (lf 6510288929) (lf 6510288929))) (node (node (lf 112711552868493) (lf 3457359) (lf 999907979262738458) (lf 112711552868493)) (node (lf 12550758563) (lf 131950321729626) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 9298086850338686091310) (lf 5302231115) (lf 5302231115)) (node (lf 893027) (lf 6789068428839538032652) (lf 893027) (lf 893027))) (node (node (lf 10182836931263069331460) (lf 3383707) (lf 999907979933827108) (lf 10182836931263069331460)) (node (lf 11215841098488869093392) (lf 95663551791132) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843434573) (lf 8855355991966666555450) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312605488510795824) (lf 5903633721598635327502) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1946378253) (lf 1008893187010068510) (lf 1946378253) (lf 1946378253)) (node (lf 11511308765289616048152) (lf 1135033558256893980) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804653068439) (lf 9298239990318203011150) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130745) (lf 6936669407425293664276) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1237127) (lf 3227941) (lf 7969822184643240591382) (lf 1237127)) (node (lf 12148121765) (lf 927853682484691020) (lf 12148121765) (lf 12148121765)) (node (lf 13758931139) (lf 918828888023990316) (lf 13758931139) (lf 13758931139)) (node (lf 15906709701) (lf 972862188551864346) (lf 15906709701) (lf 15906709701))) (node (node (lf 113810124955787) (lf 3440987) (lf 8560036935707285307424) (lf 113810124955787)) (node (lf 103915460059277) (lf 1080990363332509798) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 9298167915131978907694) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056395) (lf 693631312589963276) (lf 2056395) (lf 2056395))) (node (node (lf 7895918115861830975622) (lf 95666437472284) (lf 6936804530807277813808) (lf 7895918115861830975622)) (node (lf 3557187619) (lf 1144013269854748700) (lf 3557187619) (lf 3557187619)) (node (lf 132506252353741) (lf 1144016568389943354) (lf 132506252353741) (lf 132506252353741)) (node (lf 974965) (lf 999883789201260558) (lf 974965) (lf 974965))) (node (node (lf 18144022421519) (lf 918828890909671468) (lf 18144022421519) (lf 18144022421519)) (node (lf 34638710399003) (lf 6641611579735509680158) (lf 34638710399003) (lf 34638710399003)) (node (lf 103972048137830297584074776) (lf 8855473100950141190230) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 139105000063164) (lf 8560009907512451268628) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1253509) (lf 3178801) (lf 6051252716781923729434) (lf 1253509)) (node (lf 3288670247) (lf 1144026463994478599) (lf 3288670247) (lf 3288670247)) (node (lf 127007486189767) (lf 1144008871808548908) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805324288167) (lf 138003608813606) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288604689) (lf 3506535) (lf 999902482107170848) (lf 3288604689)) (node (lf 8707709976289488437388) (lf 1144052852877934716) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695823) (lf 8265060178308352278580) (lf 1695823) (lf 1695823)) (node (lf 1941709) (lf 999889286625263628) (lf 1941709) (lf 1941709))) (node (node (lf 10805780629) (lf 123154362794012) (lf 8560136028093227171896) (lf 10805780629)) (node (lf 31339638464533) (lf 1080976068271767580) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 9298086866831360507980) (lf 1728659) (lf 1728659)) (node (lf 1728691) (lf 7305658328797149446158) (lf 1728691) (lf 1728691))) (node (node (lf 87421577519247) (lf 927837185984806919) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504349) (lf 7600977379558972555294) (lf 33539064504349) (lf 33539064504349)) (node (lf 6107521051) (lf 1117024657037197402) (lf 6107521051) (lf 6107521051)) (node (lf 16980582641) (lf 7674674278363839266836) (lf 16980582641) (lf 16980582641))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 5903651740395191353366) (lf 1138821)) (node (lf 10805829785) (lf 98964972716084) (lf 10805829785) (lf 10805829785)) (node (lf 69823216705583) (lf 9371954882630858309662) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862815) (lf 9372081028500401651824) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 13624270987) (lf 3309885) (lf 828746997992718362) (lf 13624270987)) (node (lf 3154485291) (lf 1035945570965700694) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 8855274920576303972398) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803303) (lf 138003609223256) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10403094675) (lf 3424633) (lf 8560081973902582349860) (lf 10403094675)) (node (lf 792729753094504590) (lf 94564040146972) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 131406606491847) (lf 9150593965840568942644) (lf 131406606491847) (lf 131406606491847)) (node (lf 17114718439) (lf 999913475881435148) (lf 17114718439) (lf 17114718439))) (node (node (lf 102265185853586) (lf 810734797835190279) (lf 1044949469739221054) (lf 102265185853586)) (node (lf 12013854871) (lf 126450683035676) (lf 12013854871) (lf 12013854871)) (node (lf 122610110882003) (lf 963883575995449422) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023639) (lf 999907978457432078) (lf 2023639) (lf 2023639)))) (node (node (node (lf 303109) (lf 3195163) (lf 999887088273063958) (lf 303109)) (node (lf 29140078370853) (lf 1008908580038639674) (lf 29140078370853) (lf 29140078370853)) (node (lf 5570617411) (lf 7896017206044386557996) (lf 5570617411) (lf 5570617411)) (node (lf 15101321433) (lf 720657310883774484) (lf 15101321433) (lf 15101321433))) (node (node (lf 918828891447050372) (lf 3342673) (lf 999917874867535898) (lf 918828891447050372)) (node (lf 33538393350181) (lf 138547391594586) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 8855401021365870575662) (lf 6107521091) (lf 6107521091)) (node (lf 909355) (lf 7305577262904345001996) (lf 909355) (lf 909355))) (node (node (lf 810731505810817156) (lf 3506559) (lf 6936768496512700645414) (lf 810731505810817156)) (node (lf 132503030849709) (lf 1116988373152940060) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192781) (lf 8855364999165921312826) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192074449) (lf 7674521152677973508110) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214830101) (lf 1116979577059786759) (lf 2214830101) (lf 2214830101)) (node (lf 12416622761) (lf 1144046255204073500) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 9372081009808703979598) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136904835801273) (lf 7969687075554907602964) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 204807) (lf 3162407) (lf 7674692293861860409366) (lf 204807)) (node (lf 10847144904496058220550) (lf 1008918475643289676) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646789) (lf 927836087278747692) (lf 1646789) (lf 1646789)) (node (lf 15839592644) (lf 1130500274231050272) (lf 15839592644) (lf 15839592644))) (node (node (lf 7600770206283894702214) (lf 3178845) (lf 7969786161343779700768) (lf 7600770206283894702214)) (node (lf 103915728511117) (lf 1135033558995271782) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 9298194936729743179822) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 6051252709085342334988) (lf 1941613) (lf 1941613))) (node (node (lf 3825410071) (lf 102263641554972) (lf 999902483180912688) (lf 3825410071)) (node (lf 12148170915) (lf 102260621656092) (lf 12148170915) (lf 12148170915)) (node (lf 8265082710607389065360) (lf 9298167921729048674362) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974947) (lf 6789122473134578204686) (lf 974947) (lf 974947))) (node (node (lf 34636696870935) (lf 94567060422700) (lf 34636696870935) (lf 34636696870935)) (node (lf 94905178115550791936065562) (lf 7896017198347805163550) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885015) (lf 9298276023513268551766) (lf 16711885015) (lf 16711885015)) (node (lf 1720444884832141374) (lf 738671706910261268) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1384593) (lf 3309873) (lf 6936696432321592819738) (lf 1384593)) (node (lf 3825541157) (lf 1035941172919189582) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 9371954890327439704108) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365787996358) (lf 138003608895536) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 10805715087) (lf 3457387) (lf 1044923081460006944) (lf 10805715087)) (node (lf 34637904994343) (lf 918821190502694940) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364581849158054887438) (lf 8265069185507607035956) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906480301) (lf 7674638245168773726220) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563942553) (lf 131950455947292) (lf 999907981276004408) (lf 14563942553)) (node (lf 93091568025196665124454420) (lf 963883575726948380) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564352149) (lf 9298122895628379537484) (lf 14564352149) (lf 14564352149)) (node (lf 8389566517) (lf 6936768483318561112078) (lf 8389566517) (lf 8389566517))) (node (node (lf 720663361889681550) (lf 95663551791111) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723570860061) (lf 9371864810638310735902) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389402715) (lf 1144050653250650202) (lf 8389402715) (lf 8389402715)) (node (lf 2072801) (lf 846758097967349780) (lf 2072801) (lf 2072801))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 693636810148102166) (lf 1204359)) (node (lf 15100813457) (lf 1080962875541815348) (lf 15100813457) (lf 15100813457)) (node (lf 1432213954964602910) (lf 9298275992726942973982) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 140202699514015) (lf 122055186735116) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1155085) (lf 3195205) (lf 7969840201240773361690) (lf 1155085)) (node (lf 3959775243) (lf 1135024762768031830) (lf 3959775243) (lf 3959775243)) (node (lf 15638012103) (lf 918829987535618094) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915945) (lf 6493893502061884063756) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013723795) (lf 3219847) (lf 846766894060372004) (lf 12013723795)) (node (lf 1071953480082833550) (lf 1116987273641295900) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125297862) (lf 9298194940028278063156) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718383) (lf 5903624714399380570126) (lf 17114718383) (lf 17114718383))) (node (node (lf 18143888236565) (lf 918821194462494750) (lf 999913479773749318) (lf 18143888236565)) (node (lf 135252279705750) (lf 139646433181724) (lf 135252279705750) (lf 135252279705750)) (node (lf 122610110881943) (lf 1117005965339344974) (lf 122610110881943) (lf 122610110881943)) (node (lf 66527500640313) (lf 5903633724897170210836) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1351813) (lf 3490079) (lf 999890386807996438) (lf 1351813)) (node (lf 10773132750418941878276) (lf 1116994970222804999) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 13624729795) (lf 9297969755648862617644) (lf 13624729795) (lf 13624729795)) (node (lf 15101272273) (lf 1130491477466808342) (lf 15101272273) (lf 15101272273))) (node (node (lf 81604190059559036492267526) (lf 3490135) (lf 6936714450018637217824) (lf 81604190059559036492267526)) (node (lf 33538124849165) (lf 139647037456474) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893198019) (lf 1008901980485795886) (lf 13893198019) (lf 13893198019)) (node (lf 109412288176133264657432618) (lf 5682272791614206427148) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256777031044749778950) (lf 98964972404743) (lf 122056931262502) (lf 10256777031044749778950)) (node (lf 11879686313) (lf 918833285130780700) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573325) (lf 8855401027962940342330) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507057856721) (lf 5903651735997144842254) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 33537050976269) (lf 1134993976576671774) (lf 33537050976269) (lf 33537050976269)) (node (lf 2039993) (lf 6420241643651337650206) (lf 2039993) (lf 2039993)) (node (lf 1777753) (lf 1117010363385856086) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 6493974571253223391252) (lf 1007707) (lf 1007707)))) (node (node (node (lf 335889) (lf 3309863) (lf 972859988790198294) (lf 335889)) (node (lf 15503532199) (lf 1080976069681348684) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 963864884297777196) (lf 56630687899719) (lf 56630687899719)) (node (lf 15839297700) (lf 1130512368859136032) (lf 15839297700) (lf 15839297700))) (node (node (lf 1187857) (lf 3440993) (lf 828750296527601696) (lf 1187857)) (node (lf 130304812884133) (lf 1144046255204073479) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 9372080992216517935150) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389501005) (lf 720652910354235404) (lf 8389501005) (lf 8389501005))) (node (node (lf 5972893717) (lf 117656804573212) (lf 7969930285327948841008) (lf 5972893717)) (node (lf 1466515) (lf 1116994970222805020) (lf 1466515) (lf 1466515)) (node (lf 8855446076609772716176) (lf 9298276008120105762874) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 811059) (lf 7969714093854136991758) (lf 811059) (lf 811059))) (node (node (lf 10551816850933027127310) (lf 1080958476085460999) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 103916399583387) (lf 9297969747952281223198) (lf 103916399583387) (lf 103916399583387)) (node (lf 136903762043033) (lf 1080987063388209242) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783967) (lf 7674593213570546450452) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1646761) (lf 3178809) (lf 7969714100451206758426) (lf 1646761)) (node (lf 7046897705) (lf 1117005965339246597) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 9298276000423524368428) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 122058407960636) (lf 1908841) (lf 1908841))) (node (node (lf 11879456909) (lf 3441009) (lf 8560181050895361425440) (lf 11879456909)) (node (lf 34637770743823) (lf 1008893184392282140) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858300615) (lf 8265105214304626065460) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 999900281741705228) (lf 7584211023) (lf 7584211023))) (node (node (lf 32437673631771) (lf 136348502523932) (lf 936852081955291196) (lf 32437673631771)) (node (lf 103915996995733) (lf 1080977167783411740) (lf 103915996995733) (lf 103915996995733)) (node (lf 14497235092) (lf 1117004865827717196) (lf 14497235092) (lf 14497235092)) (node (lf 8523800679) (lf 6936804512115580141582) (lf 8523800679) (lf 8523800679))) (node (node (lf 999887088878010510) (lf 1008901980485435399) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 68723570745373) (lf 963857187716382750) (lf 68723570745373) (lf 68723570745373)) (node (lf 8389353501) (lf 9371981940512506298464) (lf 8389353501) (lf 8389353501)) (node (lf 1974497) (lf 999902481301864468) (lf 1974497) (lf 1974497)))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 7674728321559367811092) (lf 155655)) (node (lf 53328528793629) (lf 1135002772535476270) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021045) (lf 1080950779504443422) (lf 139100906021045) (lf 139100906021045)) (node (lf 1567305452923486236) (lf 9372063005305799114848) (lf 1567305452923486236) (lf 1567305452923486236))) (node (node (lf 1812062219) (lf 3326265) (lf 747682204699901978) (lf 1812062219)) (node (lf 11879653541) (lf 1135020364855738446) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 810743596478529582) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642313) (lf 138003205521470) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7674638256168252850316) (lf 3391859) (lf 8560262115688654241824) (lf 7674638256168252850316)) (node (lf 91277957943849737030778894) (lf 1144001175226662940) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 1035926877187555380) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523735119) (lf 8560136003903971360780) (lf 8523735119) (lf 8523735119))) (node (node (lf 50031738707987) (lf 139646432673797) (lf 999913479102660668) (lf 50031738707987)) (node (lf 846777897163571364) (lf 1008923970718318620) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 48934106587207) (lf 9298167931624653324364) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 7674692289463813898254) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597579) (lf 3277077) (lf 6493974572352735019030) (lf 1597579)) (node (lf 11476967587) (lf 918836587491065914) (lf 11476967587) (lf 11476967587)) (node (lf 1548449) (lf 783720899202629676) (lf 1548449) (lf 1548449)) (node (lf 1144036915261587614) (lf 1130493675953225742) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 81000833945388945089052676) (lf 3211591) (lf 122056125956122) (lf 81000833945388945089052676)) (node (lf 11745452195) (lf 123154362794074) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 927837186790375470) (lf 15638077641) (lf 15638077641)) (node (lf 16712016041) (lf 5903624713299868942348) (lf 16712016041) (lf 16712016041))) (node (node (lf 1220629) (lf 3473789) (lf 122056797044772) (lf 1220629)) (node (lf 62125695688721) (lf 918829986595848220) (lf 62125695688721) (lf 62125695688721)) (node (lf 8781650092016033906830) (lf 7600977394952135344186) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 7674512145478718750734) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 33537051025429) (lf 86867458637831) (lf 33537051025429) (lf 33537051025429)) (node (lf 66524279119913) (lf 1144037459110920220) (lf 66524279119913) (lf 66524279119913)) (node (lf 118211661586583) (lf 8855473096552094679118) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496542763149099064) (lf 5903651739295679725588) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 319495) (lf 3293473) (lf 6936804516513626652694) (lf 319495)) (node (lf 99517413531813) (lf 1144016568860000314) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459208065542299652) (lf 9150422824656682041388) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 843875) (lf 1130506870898262042) (lf 843875) (lf 843875))) (node (node (lf 113810124972175) (lf 3342681) (lf 7674593220167616217120) (lf 113810124972175)) (node (lf 97318390292621) (lf 1144037459580928096) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 1144009971320176686) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056431) (lf 6493947545257412608012) (lf 2056431) (lf 2056431))) (node (node (lf 118208171532435) (lf 94560953008133) (lf 8560226090190170095654) (lf 118208171532435)) (node (lf 8855234388183685070992) (lf 1080962874132037660) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709085573265) (lf 1080966172667232314) (lf 123709085573265) (lf 123709085573265)) (node (lf 132506789224625) (lf 693632412101591054) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 18144022454295) (lf 810742499852582956) (lf 18144022454295) (lf 18144022454295)) (node (lf 16711622809) (lf 9150359766565317345310) (lf 16711622809) (lf 16711622809)) (node (lf 66526426882073) (lf 9150593984532266614870) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 7674566191972782178324) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384583) (lf 3522861) (lf 999913476552523798) (lf 1384583)) (node (lf 8486285992611741450374) (lf 1135019265209892940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768226848774) (lf 1080958476085837868) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563297027211302) (lf 138003608764448) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731789) (lf 3408231) (lf 846764695037116448) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 1144050653720461432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697804) (lf 9371783757939645825076) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177933) (lf 8560009903114404757516) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805780631) (lf 123151744991237) (lf 846777889176649784) (lf 10805780631)) (node (lf 31339638579237) (lf 112156226453532) (lf 31339638579237) (lf 31339638579237)) (node (lf 12470404365078690807826) (lf 8486430127586663841868) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2023603) (lf 7674584203072756809742) (lf 2023603) (lf 2023603))) (node (node (lf 88521357582479) (lf 1144008871808172039) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126002723126591642) (lf 9150422816960100646942) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16711884953) (lf 1117019159478976602) (lf 16711884953) (lf 16711884953)) (node (lf 2089209) (lf 999895884231999508) (lf 2089209) (lf 2089209))))) (node (node (node (node (lf 286731) (lf 3227913) (lf 999913476418306068) (lf 286731)) (node (lf 10625756950164884652048) (lf 1144009971790233646) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 16980091053) (lf 8855446048566051340318) (lf 16980091053) (lf 16980091053)) (node (lf 123710025162911) (lf 9298276032309361573990) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 13624254603) (lf 3473723) (lf 7674638252865355120666) (lf 13624254603)) (node (lf 15637815465) (lf 1008923970718318597) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 7527109347266800336942) (lf 7047028805) (lf 7047028805)) (node (lf 16712016103) (lf 138003609075782) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812127763) (lf 3252619) (lf 792723698531827748) (lf 1812127763)) (node (lf 131403519221903) (lf 918828887084204060) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439695047) (lf 1144013269855060020) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114734831) (lf 999906878811570188) (lf 17114734831) (lf 17114734831))) (node (node (lf 102815008776331) (lf 774706000279355399) (lf 122059078811710) (lf 102815008776331)) (node (lf 12416606359) (lf 1135024762163740700) (lf 12416606359) (lf 12416606359)) (node (lf 12618104419557713788950) (lf 9372026965513663807564) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2089207) (lf 972855590743687182) (lf 2089207) (lf 2089207)))) (node (node (node (lf 7158066364012550996100) (lf 3227927) (lf 7305631311597431685142) (lf 7158066364012550996100)) (node (lf 12013887651) (lf 102263507599418) (lf 12013887651) (lf 12013887651)) (node (lf 103366442483872) (lf 9297942734051098345516) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510223393) (lf 1130517865209397262) (lf 6510223393) (lf 6510223393))) (node (node (lf 774698310208405636) (lf 3244369) (lf 8560181047596826542106) (lf 774698310208405636)) (node (lf 12550758539) (lf 131950455947354) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 9371873826633658515502) (lf 6107537483) (lf 6107537483)) (node (lf 893003) (lf 6936642381429482881036) (lf 893003) (lf 893003))) (node (node (lf 10268876947) (lf 3408255) (lf 999913477492047908) (lf 10268876947)) (node (lf 11216124826914795094032) (lf 1008901980485435420) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434569) (lf 9298077849736501100602) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312605488242360368) (lf 6493929531958414721038) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 4093878299) (lf 1035914782559158279) (lf 4093878299) (lf 4093878299)) (node (lf 1405189058262794264) (lf 1144040757645852700) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 135804116066455) (lf 9372026966613175435342) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712016089) (lf 693635710636474388) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1368199) (lf 3260709) (lf 999900282412793878) (lf 1368199)) (node (lf 6641602578041397330052) (lf 963882479369502796) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 8265060173910305767468) (lf 1614019) (lf 1614019)) (node (lf 15906709669) (lf 1130522264061280282) (lf 15906709669) (lf 15906709669))) (node (node (lf 113811198697611) (lf 3473755) (lf 6789194540624220913696) (lf 113811198697611)) (node (lf 103915728511141) (lf 1080990361923141639) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436448781) (lf 9371954891426951331886) (lf 5436448781) (lf 5436448781)) (node (lf 2056363) (lf 7674539165976971395084) (lf 2056363) (lf 2056363))) (node (node (lf 1253401) (lf 95666571690012) (lf 828759092620623920) (lf 1253401)) (node (lf 3959840787) (lf 918836583665713180) (lf 3959840787) (lf 3959840787)) (node (lf 123709085556881) (lf 8486511182484352008250) (lf 123709085556881) (lf 123709085556881)) (node (lf 958563) (lf 8559982882616152113166) (lf 958563) (lf 958563))) (node (node (lf 34636831121431) (lf 918828887084204039) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550665770) (lf 8855220868584682405918) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900407449987383320) (lf 9298194958719975735382) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2089087) (lf 6493992585651732906004) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384581) (lf 3211569) (lf 6125039693076896153626) (lf 1384581)) (node (lf 3825541159) (lf 113258758094926) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 8855446056262632734764) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608413863) (lf 846773493613166640) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436088337) (lf 3211625) (lf 936836688792502304) (lf 5436088337)) (node (lf 1433647) (lf 774706000279355420) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 9298077846437966217268) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941677) (lf 999890386136907788) (lf 1941677) (lf 1941677))) (node (node (lf 12416393365) (lf 126450682527749) (lf 936849882932035640) (lf 12416393365)) (node (lf 33538661720085) (lf 1117004865827602460) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 9371873843126332932172) (lf 14430134467) (lf 14430134467)) (node (lf 137455463973042) (lf 7674593210272011567118) (lf 137455463973042) (lf 137455463973042))) (node (node (lf 122606218076311) (lf 963865983540641797) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860085) (lf 918821191442595870) (lf 68723570860085) (lf 68723570860085)) (node (lf 50033349713947) (lf 1135039055815114842) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072825) (lf 7969822183543728963604) (lf 2072825) (lf 2072825))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 6493947550754970746902) (lf 1204357)) (node (lf 10805829777) (lf 98962086723591) (lf 10805829777) (lf 10805829777)) (node (lf 69823216705567) (lf 9298194927933650157598) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699579599) (lf 9372081032898448162936) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 11476885643) (lf 3244351) (lf 999900282681229338) (lf 11476885643)) (node (lf 3959791659) (lf 1080981565829988359) (lf 3959791659) (lf 3959791659)) (node (lf 13490512069) (lf 9150422825756193669166) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404873) (lf 138004280361064) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013707411) (lf 3449251) (lf 6936804524210208047140) (lf 12013707411)) (node (lf 1071953480082866342) (lf 1008900880973791260) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 122609439662223) (lf 9298167918430513791028) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040911055) (lf 999917873928011788) (lf 16040911055) (lf 16040911055))) (node (node (lf 102265185853578) (lf 810734803405406238) (lf 122060286918718) (lf 102265185853578)) (node (lf 16577257623) (lf 131948912263196) (lf 16577257623) (lf 16577257623)) (node (lf 119311441748119) (lf 9298122896727891165262) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 7969930266636251168782) (lf 2039929) (lf 2039929)))) (node (node (node (lf 565253) (lf 3244315) (lf 8560009908611962896406) (lf 565253)) (node (lf 88253503491431971867082756) (lf 1008908577555300359) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 810742496966901804) (lf 13356277955) (lf 13356277955)) (node (lf 15101321425) (lf 1130491477332590612) (lf 15101321425) (lf 15101321425))) (node (node (lf 918828891648401540) (lf 3162451) (lf 1044957169676255258) (lf 918828891648401540)) (node (lf 26941055082509) (lf 138547525812314) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 9150548926545760272430) (lf 13893214411) (lf 13893214411)) (node (lf 811083) (lf 7674512144379207122956) (lf 811083) (lf 811083))) (node (node (lf 1237015) (lf 3539327) (lf 999895885439959078) (lf 1237015)) (node (lf 11879702697) (lf 1135002771930857500) (lf 11879702697) (lf 11879702697)) (node (lf 101553310987325458780586000) (lf 9298086856935755857978) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175194321) (lf 7969669057857863204878) (lf 16175194321) (lf 16175194321))) (node (node (lf 33537319477261) (lf 1116979578067157022) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622837) (lf 1135043453861691420) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 1008923970718351446) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531562716496056) (lf 999883789603913748) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 335879) (lf 3211559) (lf 999902481436082198) (lf 335879)) (node (lf 10847144907794660253702) (lf 1008918473160097799) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1679557) (lf 8855364991469339918380) (lf 1679557) (lf 1679557)) (node (lf 15839592612) (lf 846764697520144416) (lf 15839592612) (lf 15839592612))) (node (node (lf 7600842263877932630150) (lf 3244381) (lf 999895885037305888) (lf 7600842263877932630150)) (node (lf 130304812916909) (lf 1135039056419192944) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 9298239972726016966702) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389533805) (lf 6493974566855176880140) (lf 8389533805) (lf 8389533805))) (node (node (lf 5972893719) (lf 112155286536199) (lf 8560136023695180660784) (lf 5972893719)) (node (lf 12148170899) (lf 1008908577555300380) (lf 12148170899) (lf 12148170899)) (node (lf 8855378520966094717072) (lf 9371954898024021098554) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974931) (lf 6936696425724523053070) (lf 974931) (lf 974931))) (node (node (lf 34636696870927) (lf 1035922481221517356) (lf 34636696870927) (lf 34636696870927)) (node (lf 94905178124557991190806554) (lf 810734800385507358) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384921) (lf 9372062999808240975958) (lf 14564384921) (lf 14564384921)) (node (lf 1720444884832075838) (lf 7674584206371291693076) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1646737) (lf 3424565) (lf 720660606935629850) (lf 1646737)) (node (lf 7046766629) (lf 1080977169192976462) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 8855473077860397006892) (lf 127008023109831) (lf 127008023109831)) (node (lf 1108016365787996326) (lf 138001057824824) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 11879456911) (lf 3285391) (lf 999906880153747488) (lf 11879456911)) (node (lf 26941189316623) (lf 927828389891653660) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551566) (lf 8855364995867386429492) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1957999) (lf 999895883695128588) (lf 1957999) (lf 1957999))) (node (node (lf 14564139161) (lf 136347495137285) (lf 999913478834225208) (lf 14564139161)) (node (lf 93091568025198314593222676) (lf 113255738097692) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14161584277) (lf 9371909871923351961676) (lf 14161584277) (lf 14161584277)) (node (lf 8523817079) (lf 792711603903922190) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191075032088930599054) (lf 95666572050478) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33538661785629) (lf 927828390697353246) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510305309) (lf 1144052852273938522) (lf 6510305309) (lf 6510305309)) (node (lf 16712081633) (lf 7231970434992514236436) (lf 16712081633) (lf 16712081633))))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 7674539171474529533974) (lf 1335431)) (node (lf 1008894837821472912) (lf 1135006071070359604) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12685090993) (lf 9372080983420424912926) (lf 12685090993) (lf 12685090993)) (node (lf 1144037465621446862) (lf 138003608600588) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 42334217674763) (lf 3260741) (lf 999902481704517658) (lf 42334217674763)) (node (lf 11745468587) (lf 1135024762163740679) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 8265060175009817395246) (lf 14027399365) (lf 14027399365)) (node (lf 16712081641) (lf 6936615359831718608908) (lf 16712081641) (lf 16712081641))) (node (node (lf 14161207443) (lf 3375485) (lf 7674692301558441803812) (lf 14161207443)) (node (lf 1071952929991475342) (lf 1135001672419213340) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8191291231262545068174) (lf 9298239976024551850036) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 6124985643284297842702) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143888236557) (lf 927828393717252126) (lf 999917877820325958) (lf 18143888236557)) (node (lf 1107986675349635222) (lf 1035951066443415580) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 119311441649815) (lf 1135020364117262414) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164312) (lf 6789077440436839301140) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1613957) (lf 3178785) (lf 6789194535126662774806) (lf 1613957)) (node (lf 11342749859) (lf 1135009369605242938) (lf 11342749859) (lf 11342749859)) (node (lf 14161600707) (lf 9371756731943835041836) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 1130500273559961622) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 81605370651179753903570950) (lf 3211609) (lf 7674584212968361459744) (lf 81605370651179753903570950)) (node (lf 90673421238059478307651620) (lf 1035951066443415557) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 1035923578652672046) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 5903633720499123699724) (lf 1958125) (lf 1958125))) (node (node (lf 10671562903) (lf 102263507337223) (lf 999906880556400678) (lf 10671562903)) (node (lf 11879686289) (lf 927840484519739420) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595533) (lf 9298122885732774887482) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177905) (lf 6125012664882062114830) (lf 16175177905) (lf 16175177905))) (node (node (lf 1946329101) (lf 1144001175697211422) (lf 1946329101) (lf 1946329101)) (node (lf 16711622825) (lf 6641602572536254922782) (lf 16711622825) (lf 16711622825)) (node (lf 53332287348809) (lf 1135024762163773526) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007675) (lf 6789122476433113088020) (lf 1007675) (lf 1007675)))) (node (node (node (lf 598033) (lf 3326247) (lf 122055857520662) (lf 598033)) (node (lf 11745419427) (lf 1080976068271767559) (lf 11745419427) (lf 11745419427)) (node (lf 56630687948871) (lf 8855401020266358947884) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 1130517866417356832) (lf 1892455) (lf 1892455))) (node (node (lf 1140973581) (lf 3473761) (lf 7674674284960909033504) (lf 1140973581)) (node (lf 130303739076749) (lf 1135043453861691397) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 837768492777685044) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389500973) (lf 7305631306099873546252) (lf 8389500973) (lf 8389500973))) (node (node (lf 3825475609) (lf 6040027141) (lf 999913478297354288) (lf 3825475609)) (node (lf 12550824099) (lf 1135009369000722460) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 9372062984415078187066) (lf 1728595) (lf 1728595)) (node (lf 679987) (lf 999887087736193038) (lf 679987) (lf 679987))) (node (node (lf 10551816850382935736334) (lf 1135001672419213317) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1126003273486450858) (lf 9371756724247253647390) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101272265) (lf 1117015860944044122) (lf 15101272265) (lf 15101272265)) (node (lf 17114718431) (lf 6789194534027151147028) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 7379454317793767374980) (lf 3211577) (lf 999887088541499418) (lf 7379454317793767374980)) (node (lf 11342766245) (lf 1117005966346223694) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 9372062976718496792620) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642343) (lf 138003608993852) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940557) (lf 3457393) (lf 7969930276531855818784) (lf 14026940557)) (node (lf 34637770711055) (lf 1035914782559158300) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945547) (lf 8855401024664405458996) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584210991) (lf 846753699920838668) (lf 7584210991) (lf 7584210991))) (node (node (lf 50029859676187) (lf 138546786828293) (lf 122058407657532) (lf 50029859676187)) (node (lf 99517816152213) (lf 1117005965339246620) (lf 99517816152213) (lf 99517816152213)) (node (lf 118761350267028) (lf 1135019264605634636) (lf 118761350267028) (lf 118761350267028)) (node (lf 8523800663) (lf 828740400922951694) (lf 8523800663) (lf 8523800663))) (node (node (lf 999886538786652302) (lf 1008901983103090734) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11658617006051033448476) (lf 9150548917749667250206) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 8389402701) (lf 9150666047623862812768) (lf 8389402701) (lf 8389402701)) (node (lf 1144052860462170336) (lf 8560136008302017871892) (lf 1144052860462170336) (lf 1144052860462170336)))))) (node (node (node (node (node (lf 286727) (lf 3514795) (lf 999906879348441108) (lf 286727)) (node (lf 10625473221738958618640) (lf 1135002771930857479) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 139100906021037) (lf 1116979577060278302) (lf 139100906021037) (lf 139100906021037)) (node (lf 1567320846488928284) (lf 9372081019704308629600) (lf 1567320846488928284) (lf 1567320846488928284))) (node (node (lf 9597722763) (lf 3359035) (lf 999890387076431898) (lf 9597722763)) (node (lf 12416524453) (lf 1144027563506122757) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 8264952088618760306734) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642281) (lf 14898978878) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1204243) (lf 3424627) (lf 1044957170078908448) (lf 1204243)) (node (lf 97318524510351) (lf 783720896249823260) (lf 97318524510351) (lf 97318524510351)) (node (lf 131406606508239) (lf 1080962874132348980) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523735087) (lf 936825693676224524) (lf 8523735087) (lf 8523735087))) (node (node (lf 50031738707979) (lf 139646903238684) (lf 999917877149237308) (lf 50031738707979)) (node (lf 846777897163571348) (lf 1035945568885194780) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 48934106587159) (lf 9371954907919625748556) (lf 48934106587159) (lf 48934106587159)) (node (lf 2040055) (lf 7969840194643703595022) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335443) (lf 3293461) (lf 6789122477532624715798) (lf 1335443)) (node (lf 12013838499) (lf 927843786880041018) (lf 12013838499) (lf 12013838499)) (node (lf 1515697) (lf 8264925065921484406828) (lf 1515697) (lf 1515697)) (node (lf 1843297) (lf 1130500273023090702) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 1044919782925123610) (lf 81000834017446539126980612)) (node (lf 12550791339) (lf 126450683035653) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 8265069182209072152622) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579047833768) (lf 6051198665889813790732) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 83417800140907063963435012) (lf 3539325) (lf 7674728330355460833316) (lf 83417800140907063963435012)) (node (lf 62125695672361) (lf 927837185984806940) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 918836584605384762) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 999880490666328078) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1946378261) (lf 86870479028254) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119897) (lf 1080990361923141660) (lf 66524279119897) (lf 66524279119897)) (node (lf 135804653068487) (lf 9298194954321929224270) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130793) (lf 6493947549655459119124) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 581639) (lf 3178789) (lf 828744798969462806) (lf 581639)) (node (lf 11611218085) (lf 1144016568389681159) (lf 11611218085) (lf 11611218085)) (node (lf 112713432342723) (lf 9297996777246626889772) (lf 112713432342723) (lf 112713432342723)) (node (lf 811075) (lf 137999044558874) (lf 811075) (lf 811075))) (node (node (lf 113811198713999) (lf 3359067) (lf 7969741125347505913888) (lf 113811198713999)) (node (lf 103915460059301) (lf 1144037459110920199) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 8486511175887282241582) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958091) (lf 6789095450437302304780) (lf 1958091) (lf 1958091))) (node (node (lf 14429642899) (lf 94560953008135) (lf 999917875672842278) (lf 14429642899)) (node (lf 1466419) (lf 1116991671687872540) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 1116994970223067194) (lf 123709085556937) (lf 123709085556937)) (node (lf 16174948529) (lf 7674539167076483022862) (lf 16174948529) (lf 16174948529))) (node (node (lf 18144022454287) (lf 837764097616855084) (lf 18144022454287) (lf 18144022454287)) (node (lf 1531963) (lf 9297933719155262193694) (lf 1531963) (lf 1531963)) (node (lf 12691792317210438467608) (lf 9298167937122211463254) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14020088513050675347516) (lf 7969714097152671875092) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1646727) (lf 3359023) (lf 999917874599100438) (lf 1646727)) (node (lf 1384489) (lf 1135019264605519879) (lf 1384489) (lf 1384489)) (node (lf 118210990497987) (lf 1116987273641672748) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407277777095) (lf 936838889090973732) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288473613) (lf 3424615) (lf 7674692299359418548256) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 1144052852273938437) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062962225558880396) (lf 7600977391653600460852) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177901) (lf 6936714439023520940044) (lf 16175177901) (lf 16175177901))) (node (node (lf 12416393367) (lf 123154228576284) (lf 7674692312553558081592) (lf 12416393367)) (node (lf 33538930286629) (lf 1008918473160097820) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761491) (lf 8855365009061525962828) (lf 1761491) (lf 1761491)) (node (lf 2056403) (lf 999889286759481358) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326807) (lf 918829990421299246) (lf 122606352326807) (lf 122606352326807)) (node (lf 1548349) (lf 9297996769550045495326) (lf 1548349) (lf 1548349)) (node (lf 9150593986187843141784) (lf 1135033558256894042) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2089201) (lf 6936804515414115024916) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 548899) (lf 3260681) (lf 999917874464882708) (lf 548899)) (node (lf 10625756950164884619280) (lf 1144009971319816199) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1135011022429913260) (lf 9150593953745941037086) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 140202833862863) (lf 9372081023002843512934) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 10403045515) (lf 3506491) (lf 999895884634652698) (lf 10403045515)) (node (lf 15637881001) (lf 1008923970718318599) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 837765194242801710) (lf 5973352521) (lf 5973352521)) (node (lf 15638257865) (lf 122059750137936) (lf 15638257865) (lf 15638257865))) (node (node (lf 5570256915) (lf 3375481) (lf 7674638258362913259556) (lf 5570256915)) (node (lf 96218744414351) (lf 927836086473162780) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 8486511179185817124916) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 999907978323214348) (lf 16175194319) (lf 16175194319))) (node (node (lf 837756402512576650) (lf 783713199668314119) (lf 972891874627551294) (lf 837756402512576650)) (node (lf 12416508055) (lf 1144031961552699420) (lf 12416508055) (lf 12416508055)) (node (lf 12618104419557713690646) (lf 9298276018015710412876) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16577781975) (lf 122055320649742) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 106501) (lf 3293463) (lf 7674566193072293806102) (lf 106501)) (node (lf 801734203301724323) (lf 102260621656071) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1597507) (lf 6862999537914772619308) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 138003608616974) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918813498284261508) (lf 3260753) (lf 999913476820959258) (lf 918813498284261508)) (node (lf 6862972516324592599178) (lf 136348368306266) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107553867) (lf 963865983809404974) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 666609714825691148) (lf 892971) (lf 892971))) (node (node (lf 12147925139) (lf 3441023) (lf 999917875538624548) (lf 12147925139)) (node (lf 11216124826914660876304) (lf 1035923578652311580) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192783) (lf 927843783860142138) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312604388730732592) (lf 6936651389728249266190) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 18143888187405) (lf 1035914784774340638) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511308765289616048152) (lf 1117024657037197340) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002144061571270) (lf 9298276019115222040654) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712016057) (lf 7305604288900155785236) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1630343) (lf 3309861) (lf 8560117995003019984918) (lf 1630343)) (node (lf 1368103) (lf 112159112249420) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 8855355984270085161004) (lf 13758963909) (lf 13758963909)) (node (lf 15637979301) (lf 138003608715290) (lf 15637979301) (lf 15637979301))) (node (node (lf 113811198828687) (lf 3490139) (lf 792721499508572192) (lf 113811198828687)) (node (lf 97318390243469) (lf 1135033558256893957) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167947789) (lf 8855473078959908634670) (lf 5167947789) (lf 5167947789)) (node (lf 1663147) (lf 7969687071156861091852) (lf 1663147) (lf 1663147))) (node (node (lf 1677910037) (lf 98964972404764) (lf 999900284157624368) (lf 1677910037)) (node (lf 1482931) (lf 927843783054671900) (lf 1482931) (lf 1482931)) (node (lf 132505178579089) (lf 8855446063959214129210) (lf 132505178579089) (lf 132505178579089)) (node (lf 958547) (lf 6125039686479826386958) (lf 958547) (lf 958547))) (node (node (lf 34636831121423) (lf 963864887183458348) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124558541550665754) (lf 9297942726354516951070) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272279) (lf 9298239994716249522262) (lf 15101272279) (lf 15101272279)) (node (lf 1720444884832141422) (lf 6789140490831622602772) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1646725) (lf 3244337) (lf 6493974574551758274586) (lf 1646725)) (node (lf 7046766631) (lf 1008919575154917454) (lf 7046766631) (lf 7046766631)) (node (lf 118211393151171) (lf 9150593961442522431532) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407143297191) (lf 936845486160740400) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436219409) (lf 3359083) (lf 972865486348337184) (lf 5436219409)) (node (lf 26941189349415) (lf 810734797835190300) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 9371864822732938641460) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484301) (lf 6936768482219049484300) (lf 16980484301) (lf 16980484301))) (node (node (lf 14563877013) (lf 126452897726492) (lf 122058139222072) (lf 14563877013)) (node (lf 64324987297813) (lf 1135019264605519900) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 963882476483821644) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 999890386271125518) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606218076303) (lf 963865983540641799) (lf 122606218076303) (lf 122606218076303)) (node (lf 33539064438813) (lf 8265060166213724373022) (lf 33539064438813) (lf 33539064438813)) (node (lf 12765696388194831515674) (lf 1144046255204073562) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16980517089) (lf 999900282278576148) (lf 16980517089) (lf 16980517089))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 6789095455934860443670) (lf 1335429)) (node (lf 15100813471) (lf 1008905281503756340) (lf 15100813471) (lf 15100813471)) (node (lf 69823216607263) (lf 9298239963929923944478) (lf 69823216607263) (lf 69823216607263)) (node (lf 122609976598687) (lf 1130488178260787212) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 13624369291) (lf 3350935) (lf 846761396502233114) (lf 13624369291)) (node (lf 3959808043) (lf 1117010363385823237) (lf 3959808043) (lf 3959808043)) (node (lf 14027399367) (lf 9297996778346138517550) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404841) (lf 5460875833932270125068) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161191059) (lf 3473785) (lf 828752495550857252) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 1035922479140667420) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 9371954894725486215220) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 1044957168736731148) (lf 16040911023) (lf 16040911023))) (node (node (lf 102264984453258) (lf 837756396002066439) (lf 127558247841854) (lf 102264984453258)) (node (lf 101167016493206) (lf 136347495645212) (lf 101167016493206) (lf 101167016493206)) (node (lf 122610110881991) (lf 1008919572671840334) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528440295513) (lf 999913476015652878) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1155205) (lf 3277083) (lf 999889287296352278) (lf 1155205)) (node (lf 10773096719422698307588) (lf 1008908580172857402) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13624713411) (lf 8264952087519248678956) (lf 13624713411) (lf 13624713411)) (node (lf 123710025113761) (lf 138003608666132) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1171471) (lf 3424599) (lf 6493992592248802672672) (lf 1171471)) (node (lf 33538393350157) (lf 139646903238746) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 9298122879135705120814) (lf 13758980291) (lf 13758980291)) (node (lf 811051) (lf 999880490532110348) (lf 811051) (lf 811051))) (node (node (lf 10256524826167014998022) (lf 86870478536709) (lf 999900283486535718) (lf 10256524826167014998022)) (node (lf 11879702673) (lf 1144009971319816220) (lf 11879702673) (lf 11879702673)) (node (lf 101553901350691461164236816) (lf 963872580879171642) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175194289) (lf 999881590177972238) (lf 16175194289) (lf 16175194289))) (node (node (lf 2214830093) (lf 1134993976442454046) (lf 2214830093) (lf 2214830093)) (node (lf 1515689) (lf 1144050653250650140) (lf 1515689) (lf 1515689)) (node (lf 9076798002144061472918) (lf 1035945568885227606) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 8559982885914686996500) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598023) (lf 3227943) (lf 8560136009401529499670) (lf 598023)) (node (lf 11745435815) (lf 1008918475777507404) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 9298086849239174463532) (lf 1630279) (lf 1630279)) (node (lf 129757942939812) (lf 1130506871300915232) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 7600842271574581174406) (lf 3318163) (lf 8560081971703559094304) (lf 7600842271574581174406)) (node (lf 130304007577741) (lf 1135039056553410672) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323589) (lf 9298276001523035996206) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194637) (lf 6789122472035066576908) (lf 7584194637) (lf 7584194637))) (node (node (lf 2214797333) (lf 112159246352412) (lf 122057602351152) (lf 2214797333)) (node (lf 1532083) (lf 1035930175722176540) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906966672) (lf 9298194943326812946490) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974899) (lf 720654009865863182) (lf 974899) (lf 974899))) (node (node (lf 34636696838159) (lf 1035922479140667399) (lf 34636696838159) (lf 34636696838159)) (node (lf 103916399648939) (lf 8264952079822667284510) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709622509721) (lf 9372081014206750490710) (lf 123709622509721) (lf 123709622509721)) (node (lf 14093884496544902529086) (lf 8560027921910960783380) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1384601) (lf 3473717) (lf 7305631313796454940698) (lf 1384601)) (node (lf 3825606697) (lf 1080977167783411719) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 9150620983040286703660) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108013067185733798) (lf 138003608961080) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 14026940559) (lf 3375473) (lf 7674737335355692335136) (lf 14026940559)) (node (lf 34637904994319) (lf 963857187447488540) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758518798) (lf 9298086853637220974644) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584211047) (lf 6936804511016068513804) (lf 7584211047) (lf 7584211047))) (node (node (lf 7969822190145161576596) (lf 136348368306204) (lf 999917876880801848) (lf 7969822190145161576596)) (node (lf 101716973740181) (lf 1008919572671741980) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564237461) (lf 1008918473160212556) (lf 14564237461) (lf 14564237461)) (node (lf 8121147495) (lf 7674638246268285353998) (lf 8121147495) (lf 8121147495))) (node (node (lf 999887088878043286) (lf 1008901980485435397) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 68723570810925) (lf 8265069173412979130398) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389353549) (lf 8855473106447699329120) (lf 8389353549) (lf 8389353549)) (node (lf 2040049) (lf 7674692292762348781588) (lf 2040049) (lf 2040049))))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 7969687076654419230742) (lf 1597575)) (node (lf 1335331) (lf 1135006071204577332) (lf 1335331) (lf 1335331)) (node (lf 12685090977) (lf 6641611587432091074604) (lf 12685090977) (lf 12685090977)) (node (lf 1008928926440472734) (lf 1130485979371716622) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 24740957921293) (lf 3293509) (lf 8560136011600552755226) (lf 24740957921293)) (node (lf 11611234467) (lf 1144031962022789206) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 8855355985369596788782) (lf 14564270277) (lf 14564270277)) (node (lf 16175145161) (lf 7674485122781442850828) (lf 16175145161) (lf 16175145161))) (node (node (lf 12013756563) (lf 3391869) (lf 999902482375606308) (lf 12013756563)) (node (lf 1450033) (lf 1144008871808172060) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 9298276004821570879540) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9372026984762097385646) (lf 6493920524759159963662) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537319477275) (lf 963857187447488519) (lf 1044957172629045318) (lf 33537319477275)) (node (lf 135252279607446) (lf 1080987063388209180) (lf 135252279607446) (lf 135252279607446)) (node (lf 135804250415255) (lf 1144027563506221134) (lf 135804250415255) (lf 135804250415255)) (node (lf 13872496543863466164280) (lf 6936651393026784149524) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1105927) (lf 3211553) (lf 6936768487716607623190) (lf 1105927)) (node (lf 99517413499043) (lf 1135009369000722439) (lf 99517413499043) (lf 99517413499043)) (node (lf 945866985711370435) (lf 837764094731173932) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15101272225) (lf 138003608682518) (lf 15101272225) (lf 15101272225))) (node (node (lf 81605370723237347941498886) (lf 3227993) (lf 999889287967440928) (lf 81605370723237347941498886)) (node (lf 90673421238059478307651596) (lf 1080987064797626464) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 927853687049044106) (lf 1080959575597465646) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056429) (lf 6936651388628737638412) (lf 2056429) (lf 2056429))) (node (node (lf 118208171548823) (lf 131950321729543) (lf 999907980068044838) (lf 118208171548823)) (node (lf 16174686381) (lf 963869282075574300) (lf 16174686381) (lf 16174686381)) (node (lf 114912858316945) (lf 9371909862027747311674) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057660081) (lf 6493947546356924235790) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 4093878293) (lf 1144001175226662919) (lf 4093878293) (lf 4093878293)) (node (lf 16711622809) (lf 6862963501421172195358) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769431) (lf 1144031961552732246) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072827) (lf 6936696429023057936404) (lf 2072827) (lf 2072827)))) (node (node (node (lf 79791760605869320014184452) (lf 3375405) (lf 1044917583901868054) (lf 79791760605869320014184452)) (node (lf 127005338427555) (lf 1117004865827602437) (lf 127005338427555) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 9298122878036193493036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 1130522264463933472) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731791) (lf 3490145) (lf 7969822190140798730272) (lf 2214731791)) (node (lf 130304812884109) (lf 1135043454465704056) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697860) (lf 8264979113515059462196) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315497005) (lf 7674566187574735667212) (lf 7315497005) (lf 7315497005))) (node (node (lf 5972959257) (lf 8926216220) (lf 8560226095687728234544) (lf 5972959257)) (node (lf 12550824083) (lf 1144016568389681180) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 9372080998813587701818) (lf 6107619411) (lf 6107619411)) (node (lf 111830139851395718072385586) (lf 8560009904213916385294) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 88521357615255) (lf 1135001673023848492) (lf 88521357615255) (lf 88521357615255)) (node (lf 1126003273486450842) (lf 837756398149779486) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16711950553) (lf 1135030259721961562) (lf 16711950553) (lf 16711950553)) (node (lf 1148555360443678942) (lf 6936768486617095995412) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1138699) (lf 3227961) (lf 8560009910810986151962) (lf 1138699)) (node (lf 11879653543) (lf 1135020364117164037) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 9372080991117006307372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243913) (lf 138001997414462) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879587985) (lf 3482023) (lf 999913477223612448) (lf 11879587985)) (node (lf 91277957943850287122169894) (lf 1080950779503951900) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 9150548929844295155764) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735143) (lf 7674692288364302270476) (lf 8523735143) (lf 8523735143))) (node (node (lf 32437539397643) (lf 138547391594524) (lf 1044938474622795836) (lf 32437539397643)) (node (lf 103916265447589) (lf 1135020364117164060) (lf 103916265447589) (lf 103916265447589)) (node (lf 14094467220) (lf 1144026463994593356) (lf 14094467220) (lf 14094467220)) (node (lf 7986798679) (lf 7674674275065304383502) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 1080959575597105159) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 9298122870339612098590) (lf 12685107381) (lf 12685107381)) (node (lf 6510190621) (lf 9298240000213807661152) (lf 6510190621) (lf 6510190621)) (node (lf 3162371) (lf 936830091722735636) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p39695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20244435321926a4a3298fc03700760ccc14e82e4a3d747ac3af5317807200ec1a7931690cf24ac433531d87760e6298dc70b0ce9239e473891511514c661ab83988d3b1a74329531787760e2298ac6ff0cc12036486880d00bd38e60b3807c9c3f38e47178e210b52071470f4e398396071c71c85a91c9d38ee7328e411c4616a40e88e3a9053246441453118f824c52981c1712605241649089050ebd4c1e983882c917b4c4409488bd1047246c41153158c3a3a32989c3ed18814c4624585cca61f057491a530d865a0eb4915c87f10dd205e9158816a6171da43b09309809601341d04907922a241c3af481d9232207245fc8bf260f2434420523b8efe162c91d8660a60b246c40b530381fe01f2980c04b009a0e724e2c3f107da271297fc10100f921de4748876901f017c40788c0915b22fc48688ac9097243442552fd81ee01f20cac5d30b65064e0ca80210325491e383877d248d4bee1a1834100f94be619992f78e220c6297ac15302c21632975c3d125d617ba979c3a1073204640b3814aa5e309c411a52ef887a10d42bc52ed86be0d7493e52eb9122226446848b7922a22da974c6f90efa4a12973c89911214b961988314a5c70cc418c48e991fe23a2494c929110e1f463dc87d10eae0f32970d1e712394b7e39492dd863e0c52925c64524954b6e3bd86ff0f9d4b6607a80d2a5af0a9c93b52d588ba1982969c35d239615e28e0c2a70f86100c8e052d1834206cc7d652cf8b520e82966c45509cd49261ab9248a59714f428f52c9896a137a963c4a100f920c641e891910614b1642192c3901e017a960c84110ff243443f52bf85121a9a95ec8c31107235c44152bb8abe163295cc13d00f923ce37c87ce8d7723cc35d52458e220c5248fd2451a112016402891ea56f14ac3954809901224743e352b58f860a9c1f052b3854e1b42958d27d0da14abe0678520a55b115426f5291a52222da955c5670b654a763b5857aa48b4a743f99244918f24ac46347d58f721f52954c07500f20872953c475234d4a9638287d491bf17d46844807900e237a8dbc7c3236d4a8e08c8190a5430ab40c69276a53f0e8c18f842ca53b342468985f5168d46be3e191aea53715a42b5802c87cb1f0c1f25299829207da94bc7c323454a563e187dea5271e4c0a483a08b6f05242d8c5b70ec616c2948c915125d4a3e25e84bb00594a363dc877b0dfe1f42332c6450cc94a2e38a84750f1e19e2944c4b524d94a1e141827d0ca94a168d687ce91df202447786ba919f201c46752838bc201f2940c921119149fe15091c2a4fb12e425b802c8aaf155c464527b8052064293cd251125d49de3e1835707c949d63be87cea4e7247c49088f8a4e346a447b526f8db249343948867125623da936c6f3240949ae37c92698f721f42933c6eb0da149963748654a4c7247492dc80924b54986067925f854e0c6292ec6ed2409496e49487cea4b31e4c0a4839aa4af48f449452558736494e3b585b8a4a32454473524f852e0bfa926c29306420bfa478c8f10d75492e22e8664a47723a447f88b88faf1f5c91d82fea4931b2436283dca48f1eec14b84130302476e8ed87d6a48b347c2fd8b46a4871abc35c872b05e213d2920c6bd0ca91f3e3dc87cea47f036406b808f01e603d48679041038a422a91ec92b123921a647f8868860b1ee414b8413060a1f5c91dc86911fe24c291cc0d901ae0084038814aa46f1e1c1dd87b4a46b0eb402f8881101f23d4407523386b61db408e839aa46310d423c522f809a19a41858264815b00dc16980aca45b208c915c91b107d48a60728206822f045c08a876ca44f000c0028188a44b0d441ee52238f26052a910c34f0735487e01c834f06b604ca8d3c791234d487624b85030aa9486e3b2876b0b5d48662c985990ed9485e90b90cd04f6435a90bc27704f2438a882d217220a124487e52178926123c8805215807205b403e52138cde1b42908c223070e0932907c04f087612d423b520d809a0a7414f8264a41708a41575207a40e482423e847b0a0210d426f5209892a125c26f52078a1a4692902c7c305421b42901c715240312d436851ff822604ca8fec277075147ee089816d026516862d385a10ed947e624b85010ab147de027849b00f947d63e087890ed947ce25287af0e821a9a8f8c0370159212648d88489147246445148898a8e01f241cc889124220e20edc4110172076a8f7c3c3078a01f28f6c4a500f947ae4838915111547a638e8524a3cf24ac44351e5842604f40fd51e383d60e822abc805125915462a880750aad47860a481fca3bf1f0c150840107c14776204842ca3b746fc1e851d9829216ca8ebc82d121a20828eac7930ed9474e3dc841502f60fbc14a83d0a3a30f041c351cf83060f528e6c3570ed923668d488d8a397112c01651c98496471e22a865aa38b1dcc36e83f70f8d470e3e191c186ae0f728ddc7b9238146d63dc91bb101224748da8889100a24b48e0c7d30faa1d2c35487c6a36b0f3c3a891b4a37f24b48dec921111146ee3dc888712520f3c3ab87d2a3730d241e651b786ae0a9c1ee51b1a362378a3e5c7bf0f9546d61e886af0f8d46ce25086a6a36317d45d351af86ae0f7a8d6c6bb125a23c649088f0a3571dbc36d87c6a35324ac49451a78e2e098c33c51a5887611fa8d1c78d0fbd) (ReplayFast.packedGroup 6 0x4fd633d8674a7e7092c32d53f1854e4ec2181c0b90e120c0a9f7c1c50392416a9f6c81112394b169628206a7d71b3c17353e9895e02e438484f4a7cf4f9c68e83eb1ab14f9e1fc83f319c14f9625a861ea7c701cc03b821ca7c319ec32a53dfa7be0fe41fa8c78a7bf34741fd8c38a7bb159c2d753db8ace15ea9ecc4490af10cbe915832ea7af11c401653d580e2156a9e9c17b079d4f461a88386a7174e2c3ef53cf8c8218ec88153cd85b61b429e5c6ed0cb54f261a483d2a78f0a541e853c58e3a1b429e1c2a107b94f061a8876ca77f024406c53bd85424ec29ddc2ab27730ab494d53b7811647c29dac23f05c54ece23a851aa7630ffc91253af8d1a4cf29d6c67b08ae19ca9d5c5bb0f394ea692b87c6a74f089c12653a5886a11da9d1c7c725c20f3a3afc8bb0ebd4e8638987890932129c339539f8ace15e2060c2a901820c629cec89b08814e6e8e7851ea73324643ce88af121d4e5e450867b0f39114637584510ca54e56482892ca7270a9c18e53918dd2194a9c7c08f01a14e3615083e2a7171b241f0538990e6202a9c3c16d02654e1615383dca7071054448936ca703023c06c537f88aa15f49bec11702654dee405887306594de612583849003200440f537788aa159c2e78578a6eb14ec9b9c4b5255b1bac9565371811e4b629b7c08f01a54d9629d84b50a354d6619b833500f94d061a483d4a67b1bac22a8652a63b03dc06b531582020872981c5970bcd48d613b9234a5e70cf419d807ca5e3202c439832ea5d716fc3ce52e9852e0f5296ac28d0d4d22a645492d3916e162a937c0f501ad493614986ba8a3b1b1c28e5243886a11ea91fc8f111c948ee1af92d2a4731ef497552118f724ba2903c70924851f5e3dc87d6a3b3070c91f51cf80924d928dcc35b267938ee322923a9c3f387c71d492ba6124bca490c32124dd246e01d921092331dfc96a43058e0e0c1248ac04f240d244e3de91ce921b19149ac490b8f264762443c1b1110d24263de91b89207191498a48ff85164c0a47ec357263923d63c2934091c700cc97848e18dfa493246bc04b24710f463de83d0824f00c409346618c8a198211bc033046d08e60198238846b00cc11a4441806a1102221c0350885029e01780a6814700bc05140a5805e029209cc043027104ee021813a826f010c09b40bb808202ea05fc041017d02f602080bc84a701141294251808a0942095c0310255111601a8444847700cc11d4255808a0952094c03102511186023846088c7011c231445f808e117a232c04708c91f4e3dc87d28cc71914331486192422182408c92b102122be49588e2913b23d444e485991ea2162426c8f51099206e47a881a90e323d4438489991ea22ba008c90d0021215e4868856905b24344164879913221e2432c89910c922ee47088ba9077238441d46bb91fe1aea462c8ff11f9228648a891290eb245443a4897912e228245ac897118922ce44b88b2914f225c453489391ae224a439c8d710e5216e46b885a909f235c42748019236200244dc91b113520ce48d88328acb24642b247ff92321ffa429c91910a51d7e485875e902724243af481192061d7a2b2c8b50ac9017e409805e9017204402f48039016017a008c803002120064008010a3b7104c38387b903020a5c8ed48919122226449a9268a6db10540c183cf0eba1ee41e886b90eae1acc934936b925a232649088c90bdd4a963dc92a4879b1ef41e643d58f7a0f521e7c7bd079d0f4e3de83d2a3571edc8d545ef8f7617ba9aac04f26a913ee02784faa6a701249a952d980924b6299fc53d267d152e372854aa5f30a7497c52238096488a917c27f245d02b607d80aca463013c91852618e3a49829b4c70524e948963e19224a3f700e48fd51ff807247fa8f9c28f23e50996026826488f7013c23d447f809e11fa23cc04f08f111de027847688fb013c23e51a5809e46923efc7c10fbd468e3e091a2816700dc05940af806e02ba099c0390265035602480d481b3012406c414b8096052a06bc04901ad034602480d081a7012406940b1806e02c205ac0370169093601d824c87bb1f0c1ee43df8f860f7a1f0c7c307c10f8e3e183e2a38b1edc8e2535780924d5a9a7c7b7269d4d363db934c8d3b1b8434e531f8dce4c7a3ffc7ff00214d9e0779234a6cb0344048936381261b429b0c47b26bf10f43b6535d855a0aac3b6935b8ada15bc01648bd82b600d445e53598dfe198a9abc0f709fe4d4a27dc4fb26ab10ec23c53538126034a9a8c049009a0c5a91ec26324794d3e3dd87bd1a914d363dd87b91be94d2e02785b0a6931dec3be8dcca3b318348ec53478e0e1bfc66953458ace15f29a1c499093e10fa9a0c5db0b694cfe38784b50a414cf69848027023209941d0533b836606dc75b5339a17e3f241b590e0a66f3f1478d84ef1f854cd676d81bd1f814cce7c7919109de4632998c019003606421dfc787077e04f41cd53219122226499048098f6e2022997c7872639218e47f8863057924a63db8928a65b056491a5327807200f499347c78f6e1f1a995d3231f554ca647f8862a64f177c2c0454b806e00f42a584e8a64b41bc7dd81a31da946e614b91b8a47b1a4c3c1931aa0070b0c36849298f8e48f449448ab91fe22aa785d0031e1606bc8795323910e3b640d19072910f066c0d78ec89013)) (q (ReplayFast.packedGroup 6 0x468a457c8af1239555649288c50e4d4a5638c929496532cac594954b165a1fcc59a85f726ea2c92a86c4750f1e16ba646c4550af12ca6aa58b2d0fe62cd436a8c25164e5434595856716524da44968c8d2aa320143e34c8d8bee3234592554f8f0e4732a86d54b165a1fcc59a86d5164e1be43e1954f165e1dec96d8931125e22ac46288a12aaa15ec2bc950d2aa219ec33e8b330f6a1db408b8351270d555661285bb0bbe2cccaa9c67d0f395546a86867d16661e1422a8b29164a117429584ab09e15436a868726aa9f1e448e6550d8a565432aa6c5270cf61c9aa7cd4f91669552ea7c8b352853100ca1487caaa9314bc25784f0a39b1f0c8e65547925e22843ce5545923a46a496d5543854210048e15541849654fe2048384aa7b09941cc553b8fe62cd22dbc6170b6d54e61a795378f260e6aa9ac0e70656028c982886caa4723dc8d494f6aa431e7c45088faaa3723bc42f48138d76204a9dcd45324d13096a918b2d129625349dc8b250dd6546c59a876f0ee62ccc59085df08aa15e432d85810ad6090c61253b9a7725482a99c68d0f6954c622e9369126222ac278490b8ace242aa97c7c10f1a5262a96c7e1166d54ae37c86d70a661c9aa94c2950799549e14a8b06aa4b19ec18f8728aa4753e4a90cb352a371fb4a8d8b32aa3f19ec99e551d8f221db2a8dc76f166a1ba43b88b212a33102c3e55517895a4842a8ac78d073153de37c94dd8eea1f3a9dcc5f716554e3617182e9067a02ba8e4c7e9166d3236496880525020f9c4a5894d0aba1dac59584af0bde05e46468b212392308ca7b51c98ed653749dc83e2991b0f9c1f691c516464e345834c238de64722610c449087d27d661189f507f60fe41f98c811842092c376865b08aa180c64653f38eca0e124fad4f90daa1f1c2fd860313e932161c18580984753e436a85fb0c06308c3e389f58ede1dcc6428c9b08aa1bac32d803b048632ec4fa8cc10bbe15e42c0856b184b04c493e95069847180c2fd83fb07f2321461283512832308a612c4550dd64fcc612551384961bb4171546ba8d624baa88c5670bcd543e45087270c521e72a86c4551649542e33d9236aa13219448055078dd6137c273865301fa1a94351807caa0b0bac173823f054600b2a81c5792a031d8c3da54ff8f0e0ed491054fd8ee60fb43e354fba4e21f3aa7cc6010be62caaa7bcb2307e22c1aa7ac4550afd4fe637693f8a36349c43934df7a36237daa79c36b0469511e23d8477241e511aa78c79106b209841cc54ef823a046c3b654ed810e03c48f880af28f60344a75c4b50e3a52eaa74c1632446487c3b654e7854a539612f94e38e2e0c52a70c02301e6079412e80d0a9bf05a42ce814a89d31af436384e289c313a436084e0a9bb0d7415583e2a9b7049ca6cc3a91106209aa6bc311297553563768654a9a7199c28b8478a9a31b0c36784e48e7712942ad87338e761ccc36852018216066c0944523893619b4375920108f1147628e8522a99f011c0219062a99b1c4c3ef54cb8d4e532603b85e6a98f040c2ad54c580e2179aa61c0fd0ab1530624d847ca97f1d8c2bd54bd8d7a1b1c27254bb8de6502aa5cc1730bcd52de4298250a96b01ec03985588f671ecc35354b3869e51ca929c7930292494c94954b18f221c5c1318674a95f1b0436782e2873f134c26d86d0872f0e7c3b28396a95b179ca55c7830ed952a62b8876ca94f18ec2ad54a58a0a0352a51c11f01120f640cb54a18c76179aa4fc11f0ed9527638a87910ce9526e0848128a9330d3c3b6549786fa04caa4ac50508f9524e1c8838d0ed952461c9876ca91f1e4c2d9548d811202baa45c095032152261298853108d521e4278826a90b020405e80a5103f4c1440f4139824e512409c548386b600b2a40c7410ab151fe04080bea8fb216c12a547b810e03c406947d1a352479c3e847538f7a1d4c35d888d12621f423a9c7530eb651e69349477a37e0f32a3ad28f288d51ce3c38398a8e317dc2fd8b66a58f00f4963546f810e47c2a36cfdf1fa20ad4756546b91421e7aa34c7790b7e162aa33c757079951960868136a8c7038406f90d0a8c303b40718f50a8bf09ac12a545d8f2219e2a2dd35b0b6551663bd928d24f2240aa2bc76528ab1dac2d95243892a490aa29c8a1125d20e6110823483b7104414b81db10720f42a28c7c306ae4752a27c0f90169513607980d6a8971c541308678a893208c41554478e2a1b42a22c0890321510e0478190a88303c405a543f8e0e49a27abc1d11ead50f61ab839aa877100c8d75439854e0f92a1bc707199150d63ba87d2a8671df43e9543184c60e82a17c119029550b68dc826500460642181c293060550ae1da941aa847234446792e71266508a3ebc7070fad50a620186c32385509e38a878f08ea19ca35cc6b907a9509620b87d2a84710543ea87d30d661d5c1ea541d882e5072a10c3b12835507e1f68908a83b1c1c3ea541b869e0e1aa0cc4012785505e3bb8906a82b0d64132541387620d3c9bc5411869e0ed41c2540f853a0b9aa06c29d0631502e14e86d0a813060c1e9540788520e6a627c6db189d5016257870909f1500e1ec876ca8034a4495d53ffa51e1b42458c87311614ece38a93b2a7fb1c6c3ef53fb8b7e1e82667c707199d4fe61258654989f1b74627524d8e1249329fbc2ad07c1) (q (ReplayFast.packedGroup 6 0x534e24d94d2a9670ed4a5949198e022462a25c791289551fe06e947ea8c7038ca31546181de5182627c6d5189d24363bd890c92071dec48148fd8f0e23f2adbc0e1065a56dc4354b2396522c8ab6cc0f12db158260439608abb303d4aec55bb81e256eaa66c78929995bae37787caa74b12549d244fb892e13ea918c495246146b638e80cf06390d5632291ad25190d4e1aa8352add3093c1cc540f8666503ab73d1e707995b9635486af28f155061a783b12a815b8e30c94cca59f469c13192ceadc30a1412656df891e03bc40156dd81fa02d2b6dc5750ed95b66043947b0e3a0342b6bc1eb26dd5b563cd83acada7010c0aa880cada309bcb67c221046d5b3607a80d52bb24d8ab65c6170b615b26154831126c55b1e3368478ad8b03dc28496c383de4dbab60c6c10a415afe38e851ead7b042c0ad81a702515aee0b0880cad731b9c3a445cd82c21e6c2e656b780121102b5ac0fb2ced5ace07a938ead631b2436785248423205c10856af811252348f8926d032d57460e395d0ad5b1af436482e290e321c442156ab81ee03528f6c28d23d95aa604b80950da15a9e081828d0e8a0d12b52c1010ab55a8e2818478a5ab1d1496a564f81fa593a1a9c35300595a8638784b50dca1b4297fc16525fd563eac78440a7831f0c9e0569fabf25a7607a91ceaa7f0d3ca9f54c5892e11e218dc07529890c4e18d86c906255a6e32286f711dd5a6634694b0ad2f1ba43e55695a44a5a4e36187caad230a74198959705cd59d63c39674ad1f24d43ea568d8df25a2e3b9954aacd359a426f5689aa862c52b43c7930b695a161f88b54ad070d5cb3a48d991e62364318568181e64dbab3fc3b1244159f61f583ceacf710ac3a4567981f259de04491f0aceb0eec1cd56738daa53f2b38c76f2a9559be054966d85460262b35cf99234213bc8ce56698de647c4270549b8e1619caa24c109289123060a7949a8b974b0c46085caaccf1b8432a566588ee586423d549f8242527ab31c0812cc5471e37591c6acc70374052566185921b42b2fc00f046d59761108250acb70e7c05755b5ab6a0292b2cc49900f9595e0f3821cacab125c2828476aca714540f4947aaca3229c02f564f89b202bab26c79328b5592e3d494eeac93070ca76564786d60ebab22c82711060eaa175c4a72c810b8617086c305d5590e1b083a8ac8305ccb02551d804e09941ad951cac7f19a413287110d4d563eac785c6ac7b5654126563b824e48b4103563981f247c2b1bc0e909960292b1ac083014958ce3c586152bfd58c6242845eac5f0a3c03e55cb910620baa24c14f2892572ab16c1df285d58aea77814aac53081c96083acac4f126423b55d78212575ab12c08701e202ba4e0c28923ed26f64e089bd00f9588e251863d0bcd588600a801b00f9587e009801900f958460f69610aa2301c403a9510ac3b24144728664ac371e143c1847aac331c5433a561787024e1a900c157240158560908196ac27022c04686d0ac23166cb05558b84fa562ab07c2f5017520960188824ac1b10c432f8460ac1705a4a17560981e247c2b03c5670b71581601b80f900f9580e27f850b0da1529e25194a6ac03110444d88a4abff1c643ef55fd8ede1f1aafdc50f0a2e1b42afcc307061a1b42afbc1ed285d57d6085836b024d57ce015847104c957c603b80790cda1a9aaf7c26d075122fe24d866d26a9082610488bf0b8d57b60b4859b029557ae40595e991060ea2af3c5a3023a052aaf2c51126a5578e23e847f00ea578601280d4abbf099401180d0847309a41108238abbb159c2e9857ca893512409455db8dca139aaecc091060e0352aebc1b32bab08249168128a3db040c8f655d38612099401180d4aba3021405d4887910e3a8c0cf8eacab9f0da40ac8126ab9b053cae5c109026d2096961882502515726078808701a156cead98206ab8f1034ae2c6f10f9556fe961879b2b7d570e07295c18106028aadfc881075556f600c8061015d56ee04380d4917b066c08588bcab731aec44683d2ab27058cac955b7903a02eaadac817041156ce41e8829026d56c601080aeab5f00840994951818a14824a7c94f12a201f24a5c94b129a01f2ad6c4a3298a1562ad5c49d01fa13642ad55a9925a46f41e7532188264c8448455a780c647fa9c4d3890655569613f8264ab47021c05755a1894a1d14acfc1030ab1567638c861b2345566e37c877524d1203e40785c68b930eb495e85c8ab33202c44191fcab2f1af43618318ab2b1bb43295593822204caac8c3ff235d563e44e88c0ab1b16942d6876ca923488ca48558b84460932ac4c0fb23e144ce17e9132a8d3157ca34558786ae1e441cd558586ba0aac1ee50818cb60a243294ee7a1023b9c0d18fd0ab071bac225865aab031bcc174557f82de47faabecf03223e0ad48a9557b8f561db2223c6e50a92111c27155798e8e10b2abbc0f3271d55d639f87390da155ce025804903f955c60bc956f8abe17ba92dd25b121d55b62b39450aad7159c3b655698f0e0e6aab3c6dd2a974ea43e74b2996522cc43fd954b165955963f88b349233191448c556383ae3d52a96c16502952ca6595952d166a558459491c8aac317cc596555f8be62cd2aaec6610f3a115c2dd85aeaa5b2ca4a96555b8fc22cd2aacc4570a4e146a9ccc6fb0c8a19f49cc55578e32) (ReplayFast.packedGroup 6 0x60de20a9528a8f3104c383829728f160d63368396ab5305ec20a95a924d122c613b832b116214d2c19c6d90dae3132c18c0cf0e3a60be957982d8d9e0c62c15c0b7063960a61a48d16b04f0d3c1d883988d6b1ad42f7582585520c72c11c92d237a54a2477c709095623babc7c4af2f1d47ae8f583d2b0430ce4189581f819e07ea983d30702754b4e969892eb03b1b24173581b8e0e59c2c0cc6e10ca5605e12e8398b02b1c14c09c6dd2ce16046b9b8c20b01f0cc4172580bb01610b2c06c7050f9d602e19f87fcb0131b9c17346658dfe1992b7bc3492dca5bdca7e5807882650fac02d1b72b0a0992c01d1b902320edc1cd58018f1a0ffcb3f93b1235e5c5c08c81ed29155e6603b83b72f315ffe14b83d2afcf5f9c1c457fd84ee566294fc67d2f024a7c39453ed86924fb4a7e571d853a0cc4b965719849a5c64b8e55d384fe574abfdc4112c395fe607980d2afef09fc1a257f5afea33aaa41c35929055fd6688852b19e55fce3c5876cafe352c45ce437986f21db2bf7c5b909324d52b80c1632e015fb6867904103963dd2bf5c0b32e165fa61569276afcf09241218264afcb033c18957e3853a1b9c1999726afc31c3c29e8748afbf46a4acd531b8f224c6abd4c53d2f525f2abeec27d04c95f6e37c86d527515f660fd81f72faf023c06a57d58e224acab7ac7112de95f4e2d985b10ada11e2be8c66d0b695dde32284af2eed5f3e1ed86d0a67f14f499f57cd8d161d22be5c6e50a7a5d6abe4c53d2f8f12d427157c58c32468a8adc62d22b55f0e30d95feaed75aa4bb557c183763b0abdfc24d06b20e82bdec7130ce5502e378940aaf731e2c38d97b8af771ba432d57b98c321f7abdbc03d0076196abdac78b0b5d5ece07991ceaf63052430c81faaf5f191438084af0d75048e0a3856f02455eb63c88398a82f1a2ca5849278c8a505a43cc879124d5eae3b396a0a6bb1e4c9ae57a9ac12147abd3d61301655d5ebab83d2af4b1c5433957a38a4e190abd0c18302f62e6abcfc725232d549612f9524af3b1e1c1da87b4af371bac271579982960e6abcbc7830ce55e563b287b4af271bac32a579189561aeabc7c7090d755e3633d94b0af1701340278678adbf1b3c17254b7a96e5b7aba3c6f72e8d5e2603d8264af0f088c13257858dee19f43bb8662ab6b020c072819d2b695e0e3758652824f042c09357818cfa1ddc3cf46578dd6195aba1c3572e8524861278920aecf1914bb356ff86b25bfabbfc0c302095df63bb8660a57307e40fb80c325715dee1278662aef3191438086baaeef1c0447757758056112cb875773812612fabb8c089032d5dbe3c8826307395db6a84872aaed7527c0cb46b58d6a241abb4c18118155d9e3bf890685ff21a446282ff0e52093c9fa57658e261e2433a5745896a5d12117c2a504be08babb1c03b006e0b82bb0c71b23455d7e0bd818317311316262872aaeb30094bac575d8a765d6e25a84e4aeb300a40cc57578eb61aeabaac3e7236d5d4eb0481f8aea3028436f82beae9f03ec058574d8dbe1aea21bc437097d5d2e82a81cb1f11411e0e29046ae9312bc2f752b78df64adaba3c67d0e515d1629d8520a52f1c6494b574387ca1b2494b44dd89aa13743685741ac2602ba203c40724fd5cfe07d80b4ae771af436384dead275a4c1f15739ae7206ccb9d573d8dfa1ca28e5c6eb0ca6472c32a527b804a49ea459c05f116614d2b9dd739034e41ba99ad335036606dc75757399f4e06847dd5737809e11cc016573585020992b99c71b252d5cc607e9676a7371b24367939aae5f05a40a5572d84c6538aa18c79128615cae04b808909c95ca6173962506255c9e173962528195c96025804903f55c8e18a92d906395c8601280d2ae3f0d74b7783e4ae3b1a9c32a563fa1021a9c3295241ab1658fc9205719ae1e01ec2509718ae374a1c1325719849a1952b8bd1c30d92468ab8ac4e109ca00f493e5713a50e46ce32a91b30cb55c4630880cf03f1472e12191caae1f196c840824cae1b23a433252af8e3a4aba99fc4b50dca4cfcb0484e4ae17022405953b5853e4ed2b84c2632de60e841cc80292e0f059c0a5570584c61e44a5883990cf60e8c3cf55258e2e0c54a928674ae07031428e57018222052ab7fc2a504ba08bab7ec4710a355bee37984e69113153444456f9a8d6566aadcc7bd2b714b7e38b94b104c619ec96f56f7a7525b9e48e86b32dcd5bd614e86e70da148e60c187d50fa61acc358875524715bce8d394b12de3126c23b5257a38a495ca0e56ef8046009c0c8551b86420a4ca8d82beaa435484394538d80460a7c9c656ed90ca249a9d4d3a924d15876a7e92e1283d4f4e1a483eb27a554a61a483e92a51563e322961c8b9305842e4523b8ed648ea1aac7b906a9122e245958eabab055caea55d782a2575aa6dc15929b54e663bf9398a6bb1f0c9ae5361809e4d828ecc04923b15b560b096d4ace31dd4b3854e9822253a2a98c7052a61532e25394ca92431bf4490491b84fa246a2e6c4930b994bfe02592feaa7f0ec4a9f55f582b257d2b06c48d2c1958fe141963eaba703d4ae9548581ba5212a79c27329e51ece14787b2a8e317cca3853cf8c6a4f3ab71c7892dc55b1e24d96c6a5ab129496a5695880a5a52b11c1732c4559be25c966e907309a441c4447896e111aae1c19d2b85)))) (q (q (ReplayFast.packedGroup 6 0x650c70285f91b06108491c8c0f0292654e1cb9933ab16471a6fed9353266380a689c4bd01961492637d9351c06344cae38c6e9a2764d47018d130fe237f2689d9431c0a1be43be9931327e354414a99351c062e840c085f907de0f4c6c18349317a344a9e4c3eb03024f22ca8c321256d642e30a9760901320241e947598eb217baa3bc297321524a649499510ea251daca8d2690e9624a2ca7c6d50f8d653633c867508765bc2972c29d25c9652e1ae82ab07c96526b0980acb28f0d5c1d883ff070964fec9f8ddcafab12dcbea59459f0643940e59050b2871f84c9a8e02b27f64fc5d05941889a15fac9fc5fb0bf2380c6c1993d88065baac3bd1a9118e157cc3b9274a4971c0492553e18f924f84394593b8df2552ac9cc55f120d64de3be954aa5cb1c6c97259358bf62e82c99d6eb1b0617e45d05931a5ce24d43e748918eba1d54209889125d164be33288e709f164b6118812506e55b9eb72985b2dce1f1ac95c1f7011e07eac94c03b00720e224a8c53f12a163de1a798f6b24f4b84c5759259eb6075c81859239b565e146d3470d8e1a468ac62c4b5318952261109489107164863f38deca5d71de4975540f8dce503ac8fc6bd0a35647603980d0aabb1ddcaae591b8d9e137ab40c1e12d0164663fd8bb2b22f440ca268f98b22b05942d955e988262f3a417d5e9105d644e31d863f21fd6446237851aab3303bcacc590f97ce4fc45e7590d8efa2e2ac85c41107a1642620987d4b20f11d4c3693b32896051c94754678faa1f4c3599466a7530a5cbc7484d909a220245cc8b90b214e8e1f9817b27521d5c9d159058df21f52c81c1030aa958ee0ab963aa7af1c5413085210a36032c9eb5901854e5cb2c7fc047008a1992c7ec46f0b7163ee9d886c90fbd5f5637297d4b1f31c4419c8748b1ef0ec492c58f58826493aa35c77528d653da656c6fb0dfa32b2c75c0ef2ff95ba6b7497849a87126423d4b5796ae350ac04c5070da146c637c91b111e5353619f980896af2d5cc758d4cb1e704646abc08f03312d5e5ab87f31aae17ec6a158f188aa13848408888ac5f1294b1758ef8f0e1ed2c17c13d07720e6a8f0c0cf255e47a42a0847a81ff05243c986170e3a033c8f081fb01fe60bc12e825731de516c2db85b3012a11a43b5831911fe0e6ac77c17300fa1264251851cb05f185c9299293235a11bc154948281ff033c38e810101fe60ba485c5cf121563b61f396ea832b159c0ca58eb8bea2d5ac74c023004e065ac73c51b0a3e033c31058e5a8a649d2c71c081017563860b591feb1bf3b5c0de8fbcb1bb12d429e84deb1b70084c6cc0710265635e07d84e0b1ab1b94a1c92ed2fa9634e33e98b4a78b0a9c9e24c85a38e11546425867824a15fa412c711053a0cccc3382e6821304244125239882a48e2bbbc7bb2eed5f563e197d4891b123422057758dd65dd2b8fc2ab2e3d5b5613d96d4b0df1824c3757cd8dc25f32a89c4092a2563463be98688ccb1dec33257c98dca5f223d9c4a70f65621619898848d171a2c99e58cf82ae2092c66d7d901ea07eac65c3eb07de30f299dd33b1f9206f477158c9812610daa93c2972a4d5ef63c497bcb18f232c468890725ce1adc1e958c58a7a146ac61c1692fb1630636c867b316962de03c98b6b17f1c2c3a49613067e5622c5ec6ef2a3162ee37497b6b173033c8f458b780e21552c5ac6fb0a5e1c9ac59c6f70e4d62c660a867d182d04e60848138b15f0a5c1e652b78dae4adac56c5b1092e5f4ac36c78f30d962ae19996b88d7346f494086b8b153031408258a78e1e147ac52c52f0e55628e29986d70e55628629392acb13f1be4393589d8dae3142c4dc7052e995f3638597cc90e321c410353aba67a115433d93ab0af162660ba842ca7ff1c3c9ff58978a6213c2941c57f0af6114c94158878af215ec2279886acfb0604b3e46b98d7217babc8c6db2f2162562f48906b1271b1c27358918f7a1c1c14b86ba8bdb1d642f687bd052a1b6435d588f82f63012c46c1c103723b6a673c53319cd502e3df940ab117127c2bf5889893a15e2c43c13100f95c9e14e9726b10b0a741715883819e0cc49fdc71d28194db63b893faa4734db48df9238b103085cb88587f9a161024634587d853a1c441998314b0f7115c4815879a5ce24d444788cf0abe49a4c3bc6b10bdd61d62d9878f246161ce918857cb0e319f448c586f8ace54362e7950cb0db11d42dc586b8e1e1b9429e84230e9161a63829268b0cf589418b586585820b4436846958d2a1e3c385846d0ce5618e7e081b91fe55e8e3ce87270b765e8ac08d35b24fa6044016430386420c0ac30c6cd0631617e375927d30be00b294fc6f7253d4eb603893acb0bf112c26f585d87ea0a4c1909750a80b02e4a02585badca4ea2a05c71d281561660c08c00b0af611c4985855ae6e19e2c28c6bd30a14b8e38d92e2b0a707bca215851a97a139c24e8558b09f01c41a2584d88de10fac25c6f90e0a3682c24c04b009207caa89c3312a25608e74086baae1b608cacd53ad827e084cbec420d89561c9c9d684f08417082c02c820c91735c3445c5525854a5492a89c29d2a25611e3de82952e9b12acba658458cfa1982c21c55724e9610637c9274b07f5aa40cb575787de0a5436c9756af4b1e44bd2583d86920dcac1dc4132b3560e61f583ef186d) (q (ReplayFast.packedGroup 6 0x3cdc15882b71d821baca20443b80823cdc022903b0612410c176800300a2014c02a8e3f065621cc4229535040e5924760430580823cdc022903b299e38fc182807508760c3c18880c726aa1b4221dc30500e6011481d94cf087608a4236867104c910ee82e80411e6e0c1407b906501ea01cc03a80452076533c71f95fb32ce0994337866d242653348348749087620644ff847715b6104cab68a3888db010479b830501ea410c82e80f720ca03c47608073008a40eca6786c90d9e08a48d182650cda41a43a4881913fe2b6c209967f147248144ed958b056a40da182c0411e6e011481d94cf007e38fc23688bf0a0a145c28795fb20ca473c1148a77159a19b423a90692bc220644a0893913fe24fc54a93d700fa1df41828a392b0e062c0b881f692732504022903b299e38fc0208f3708da22fcafd8acd08e219b428b85050e924174022903b299e19c40208f370122109c01f839b2b0e520c49c841312792506a6780411e6e38fc022903b08da22fc5668517239e57ec11495e12b3a11c43388a77012200fc4a0807d290660ba40cc8190e4a410aaf0c0452076096c566d4cf008a40ec2368e3f00823cdc45f95fb0452145c8e7850520ca011c132827f05065674821874920d21c94566866515b529de03d846b04c922fe06a80250046024404992132f1211e2236c0411e6e011481d94cf1c7e0c3c18483112d9257ec82186d101a622fc83495e108da1d24a5884fa88db533c21d84a914ee4d5423696f3234957ce0c5835f287111b60208045008e11b4bdc8acd15b61c04c975355917e52c49aa55e180823cdc022903b299e00240298e3f0e421c9483284970a0a15542ac84c10c4e18ec83395e1061e0c44368920f09a2160c2459060abc31414af080d50cde12e449dc0910da1206639080411e6e011481d94cf1c7e03d413f8309068a2064afa920d0e42011481d827f00823cdc07a8309068a38fca6788192bea0b0c82a809133b640dc01f866f0ce25b34b3f95f3084e41341cd83671276520a40cc721008a40ec0208f37061209fc07a83451032109c82659d9892e14142aa481985ae3b0416a905500823cdc158800300a20154cec884b1032028c0da842b2065676e16082d12be9578607b84970a0a578423c59d9808a40eca6780071c7e0ac4ced95f505860b04cec59db85620b5416899d9a0aa40dc1b38234abeb0c24afd95d30cde5b32a43d4f3290e57d2cebc2f5065556be03980772b5e47c2ad9c1c502a256caceac5730ed9674ece78b54b3a32d74ce7c5f316a567361b58ffcb3971fa45af45c98f361722ce4c3dd0325671e0b5821cb38b212443e83a8b387229444d8442b383121496159bf833a58d2cdec4c10a6900360068250a58f0a3c96348ad89d6189229ac48f0a6a22b42e359bb8b12203acdcc27729b566de2f98b40b36b2d8c6b999b38bf635ba90ac28f242904e60a781388213053c084463d8c7a6692b5dc4872d7566c62f98b74b35f17dc5ba59938bea664acd6c6ff2a9566aecd48d970bf6368acd4c6010bea3672cd3c63904393586cd38d6b0bf63582cd3c5f90c063672b16c1652c5966960b9821cb34703e410e481f903e028acd0c2f72b6d667e0b7999b8946179aa38d471333617d42fc8d84b33b2e842f985f51769666ea388ba30be22dba42cc859110166665cc85fd16c9665e2ff86011af966563f88b98b32736d45c186011b796646079821cb31f0ec4ac9598d92221e72426c1eb271d0eae1d5884d046921c6075887106555e862e987b4a4e71ca4939994eaed35e84bb48b04b31766246918ce507e62d2acc4d98907f20fac6af598997720fb45af5985b30a2c7acc3d98518fe2c7c1f98c48b30b66146af83fb16bd66161f883ef1771660eb0f91f08a6f123c29b59819a462d2c2fd8d0cb2ff0a0c132596d867265b2cbec36b29b565ee5d285f3173565e658285fb181565de37b86fb1b5165d6ac9857cab4b56941cc536784ee4d9acb9c3f92ce165c62518558b2df2eb45db867d176565b6388925eb2d716d422b8664b2d3159c2da52fd89464bf2332d2db24f21992cb3c02b04c211e2b60c6bd2d8165962f98ac4b2c7259c4bf85f312bd4756a4191d4aeff0854bbf596180ce018c3f685e6a5971c3c0278049096a4b2aa98c4ab2a61657e3ba954731731c14a6e52af8e261e24bc54d83a55e360cc5c465fa20e197c87c46938d265e5acaec3f9329d29e643c8372938300ec4e04a758096013c2dc480194f229d401640bd900202f2cadc79306b21db2cacc0af016a1b9cb09582b8c2e07dab2cc04f2cb159f625a84d9086a147a986c4b5089261326f5c27726192ebe5d78deaa78f0d24b3e4e1187de4f1a5d7ce110bea2ebaafbc24f30554b3e1ab826325ae50c4967839902ce57dacabc55f2ecd65561ff9421235e470c089948ab287047c0c84e119c222e82c9fc3f1052a104cc9ac70712510d5637f82950dbe0d52708cbaf326a1fcc70859358bf637aac3cc28b06895db61fb954aaea306bc77e574981a24e3c9fb524b838e3e3a35cc28506890f562af98790d720f5449686b324d138162af97489c071b5c37e83212eda5d426fed1bf07a537769468dc5a4f224326c1c49708f535463be926897432e846ee4c6f8ea21f1a607c77f24952e86c9f8d51326a380c6fe840d07ce2e842058c6f1b8a) (ReplayFast.packedGroup 6 0x28724a5c01512be281400a89f100d601a4036806f129617e44f387ed13b528ce1b399cc8caf00ec01e8656945b0fb44ff4a25806e00ec15084012b01284e8e296ed30b927fe2098a1293ab1004170495f93aa257c2fb85fd154127564af8a9514a617cc527495f807200dc01e858113fe00f44af932713aa1be401d8a610ede268c526495f8bee257a4eac96713aa286e2fb8aaa94331c1caa546938e161a4a509c297326928461f8892893ab259c4ea49cb944a550c4e544c7898e1aea4eaca9514b527468f391a9082a519a4e7c149072d271e293989e92ef1be4394469d953655b451e455383de0c4a1bfc03b007a4f2a00ad8bb0aa6005401e837f0072577454d877d0d3a24c446288e90076274432c865b0d1a1be433d86bd0d861b4c568872914ee243234ec37f002a4b6c3e78ad10df248f456a45538d3a25dc36a803d06fe00e4aee869d139e4c5c3fc85530f8e1dcc50b89c58be6284a2a9c3e7236e154c4e289c6939f0054492891d118a46a496d89d514221be4c2089cf053a4b7a508c37f247a5c744ec49d5802a2754549931f30822b2a34ec37f007a00e4aee8015006e28cc34e92db15261df49b498410f9e29cc56597c914b217dc516469d807a0dfc01c95dd14661b7498b8015007624c449688e9118a20148e28a1114321df437f86590d3a196c33d8a1b0d7a1b0c331872914ef093c96e4a33ad320dfa516c37f002a1be437f8aab247a2aa24e8c03d0d3a2b524bbc37f007600f434e865b0dda2762084c0430211257e301895e86ff29dc1bf8a33156617e44bf437f959a27444bb8a330bee2abc8e2837f14260fc49f88a2c955f00544bb891d235253dc4b38aaa93a329dc519803b007a196c37689df0bee274253bc7f3159925de5198aaf0bf225da519cacd007200dc01e8a771466298253bcacd002a00ec01e8a77317619644b38a650cf6296c3b786f9149b1dd401c803d0b02152c2dd8a4d31ca1e727abc039007a1602760c33924c124ae15392d706ae4a9c1318791235a24aa566c0150f9a62ec4b387fc95831be436b85332a461c9a54ac03b238d275e382954a8fd70fdcb384015802a1fac4eb89db14d129de01c8037007a28ce2c089ff8c7613824edc06b007200dc01e806f0b0215fc27085672941275e00a8ab70bf2261a4d4c03b007a268e33d865892cf00ec01e86e10cb51fae00a8ab7264e2b143f585f114d11fae00a8ab7264e1faccb28ae88fd701a401b803d00de1bbc27087eb10e721cc273481f856e444200ac7e90fc2259c3f2801500d600e401e806f103e268c2f989a8936f187cbb049678fca00540358039007a01bc4db881faf72259a00ac7e5002a207c01c803d00d6189c03789678bce160240fc0692c6600543138037007a01bc3f3855909c20054313881f0f8a658ca389996802b070c38d806b00d200e4009803d00de1f943f48967054e275c00a94390ed6108c2be83190bce642c069401583860054009819093af259c15381c3002a004c0c883e092cf207c0e187e912ce01ac034821d0f8a00dc00a8013007628cc0c7817b07e6275c4ed840f053a1bb4c0749db80d601a40e187e9043a259c0098015031e28cc0bd881f07e6275c4ed876b084264a24edc1c30fd21f940358039002a00f4037857d0bce1e2c9fe95ed2cfd275e01c80372655207e40f87e90fc22b0240fc1c300d601a401c8037002a01bc313821d0fca1f844bf8adf040a275c2f3814b153616fc7e38ee121de40c488181a303ae41ec40f8f5a93af25fc102806b00d2070c313821d002a004c037990b0fce2a04559819115aa1564297817d20f127360e89032928342e41b690d8927f1dac2bf493d8ec615fa49cd0751eae40aa439c4b50ab121b67568fbf033a3eaa425c15d1fd9211606796b12359207e00a98529033020406e881f31c519c6067871d06320c4c36782631b0519463c981490b665f4c3b594308aa70cc4bb1454b807200f42e7858088db0d3c1d89928887710541a483ed30b50dfe3b791ab329e293c2a58aaa860b597c2464007860a1bac00340a181ea5fda003c3050dc2010479b94cf000e419401fc0f733b1001e003906910320282003c37f007e3b04003830500823cdc022903b0506192c3269061206e132c4e682b5208603d41a240a186fe00fc76089db14ba02844b8437f8dda0c12053c4cb14b900fe18286ed0082582479b400780823cdc0038ec101e200fa003c007056210ec0208f37008a40ec1849043060a0024002805300ae015415a90372b160d841bf83830ca241347d1906123fa536c43e80a1273900fe00382b1008251bc79b400788760c140208f37000e3b04078808705be19c405840078876010479b804520760c2482182ed060a001c001805100a60154195953510de21b443f884b260a029c01f8fa3035e40cc20f904d23fa53cc1b0903705b6562a01fd4cf08da1304022903b04ae098c12e80411e6e00fc01c84cd20ca03dc282807d0aa611e423e85d7004a5932236c497092a419426590608877011481d825704c6010479b830920860bb4001805520aa6014236843b206621147609535037606a47d190210226023c0f0818e908b011481d80411e6e0c24821846d2c4a19c6022903b04c65d8418280470de6279433289d68877011481d80411e6e0c24821846d037210ea236c3050082))) (q (ReplayFast.packedGroup 6 0x1c6ca064a778dda11548e3823104820dccc338a73802611542b5929b24fa02a42734a718f1a05242e986192555295e1d08399023a5c1a528c17b28ed26ae90f99d492af295c4d5895714a217fc4b1495794ae26ac2f885f512ad295e4d58aa514ae17e44b549aba6e626aa534c5670ba615ea52cc6bd0d82147a527c1cf03ae40ba513c04f0096174c3c285b493fb1624b3549ab8c46293c51389ab154a29c425789fd14b22984952892d250229a4027804b039629be83184ef20c929a655289ab00360064024804b1e6e07147a585ef033215742af945115212986024804b14b7073c0e68f3693fb26ac027804d009210ac9998313082e27f2513ca27009a012c52d8a6914c20124025862d1f2e072c8324a69934e17cc4dd4a5b94da17cc5424a2794b62674536969707ce100c91c8a2694cb0134024804b072e109c1894a5b809a012c52d8a6194b210a41cb4a5b8092012c3168f9720ca072c4d385f512852966027804921fe3d7427790f894a718a487f4a4f95922aec2fa898a949b0b1c16d8a4494930884a434a458a3214443684a3d834a573a512c1672bce524a50dd26f0a325a72509c60d24a528360099483252528160099233256127e627384e5093a03dc2ac49df869e277a4f8c0132c5d278ea388b9093bf1e4cab549d9a552179a4eac037176a37c42fc8d8e806f00dc30185f7172d272e01780dd10052716b2785809353141406943bd877a51ca4d1d6dd015e0b5cb0949878f2616bc2da81490c4525fe22e946892cf01d403986a691cf1de437d845d0cfa198447384f091df0e5ca0a839a8f57033c38e93928e131dd43bd8de48caf1eaca4f454b81ca66fa279c031005e3a92106c6fb118a22ac295820c898f12ac37d84f088db03bc407437f86fe381c2ff8bb886ff17f43018ba486df1b64149832105790bee0c083d285e3004c3b492ed25650bbe0128029032d084607b94a480df1bcc15180a905c901b6047819680d7067410895c280d30aa40668098807b04641d0403b854e0c5201cc013009638e201bcb6d0bf635ea009c46d0025005e35e86c905d100567a882fd2181004e034806f00d6259c1bf87e90ab200f401b8013002a138452d4015807600f400b89a30029005e00998bb00761b548e38a64802b00541bf87e900262714c5d801714ca294cc5a88f9100a4714b3989ca802f01a4037806b12ce0dfc3f485590a950056034806f00d6259c1bf87e90ab2004c01b803d09c22922009c37f00d662ec0098a810fd217f4537401380260054c5d8a0506fe1fa42fe89f88027005c1bf8967002614ac29487e9157d004e0348967002a01b4177834500de01ac26085550026035401b803905e20ad417d8e9e80731b7c149806912ce005403682ef068a1c24255806f00d613042aa89c5317600e401d8e711fc6443c737836f06da23c4ba688f9124a1cac3e38ad4802f0bbc4b398bb13b2005c4ef42fb806e3bcc17b8f0685df0bbc4b398bb14362b52178c96700d201bc03584c10aaa00dc01d803d224e133c77442ef80d201bc4b3806b09821554009801501aa00ec295801705de399c7348f6522461b5c17b82fb256e23bc47b42ef802601a400a806b01aa271401c803700760bbc79282f105c23fdc21383671fd50bc62118fff05ee3f8a177c9c506da0dac1779167006e3be4c5d842512fe06bc86e42ef806e00ec210842705c1005e29586d700d201bc4b3806b098215544e28039007600f43db8773002e1f1c17784cf224e0db480242ef807200dc01d8eb506da3ba200bc52b0dae1c24255806900de259c03584c10aaa0dfc009801501aa005c0368925123a22ac462872b0e4e19ec17884f31c56115c47797bd05de09947b642f18a561b5c17b82f11d0223ba1bfc06b12ce62ec1bf806900de2ba42638ac50ab2284c2a5c037007a1382263c9c5098e248c45098bb06fe2ba43b9837f007200f4993854b0b022b9454f85bb13521de43ce44c786fe259c56c98bb15d227143b9995d130d01ae1bf801500d628342638a45052e62ec57489c507da0d244b38ad90daa261c4f894fc898f0dfc4b3806b15b262ec57489c513aa131c562865713c62894509c5fd14d1195ec5d837f15d21b5400a8a0d0dfa471449288c50e561ca4299867b0cae29a24eac37f002a283418f832113aa278a263c37f00d600dc01e84c714d214ec27044c786fe259c0358ad9138a284caa1837f12ce2b64c5d8ae90daa1edc00a8a0d0dfa27140348037007a01b41a289e307ee0a4c8e28e6d22a23bbc2638924942762ec1bf8ae9002a283420089e31426261a4eac03700762752510c6d52ff501ae3f2806b00de58cc3f485e71ead28760e781d72049285e1b590b6938b0dfc51087e9142e62ec4e28a1c94671e3498c49f1923a479c1e98181156d276e0d7819b1d89257e1ab83a0929728cc8b5836d1fe11b4e7f08ef1035e433a1bfd8bb06fd1a76973893532090dfe4b3801500d201b434e837f06891a764af896715aa252c01c803d0d3a0c844ef976308120f9c2008a1d147a276c4f38adf0efa577454d469d92be259c56a894b0e0e27c456f86d311ee46a4acd841324ea1a72369c95f12ce1b4c56a49f192be259c56a8039007a577454d984112622314369c03b007a1964bdb867b0da625da4f3c34928f1276e3ba83e71296257ca3c83490812) (q (ReplayFast.packedGroup 6 0xdac8ba56f9a12a3ed41b59082ad7707cc0fb80cf0c395abe0d1819d1f815a4e1098176acd703d403e565f8fca1882b2ed92b032d5966b2b8afb30b22f82b2bd65716aa05f46a0565782f6060c5c84eeb9dd6595cb2c836b099a4032b2cc4cd22e9595e266912c9dd73adc77d836b1dd55936b268eb7034e3b42b26c1ab037a3ed2afac4b50e2a147aae1c04b009a0e5a0fed57303fa07dc079807c83b705ec0ed557d809a0a0c03e546f8776496240fc21500f915160dd81b51f911506800917d1e1206eca3742bb8a8a150403e42b3aafa207c15982bb1de9207e40f8eeaa8df40048be912528de57d2a8dd51b1db643940dd8fc0aa37570c0d8951aac931b0c35e831cac5f18740f48a588a5314cc2948b7aac432e7c5b3852b16ed587e7818ffb035e43aaafac36d161157b603a807b068906563c28194abc30adc5df55ddac3e58840cb55d1a042072c7a54c819902105c5e84c8b8822322aae7c351080a5a4aae5c3eb13cd459610a842ca237446c8b2836b1fe5570eba88ff2a36b10548da55b387be0f8415691269c774e6433e874f1c7516163bc92511142249c33085850f3931261fa8c48aaef0d7c0c583dea23f3fec1b5911eaa373f040da8eaeaa0f1fc46f74e038526380a495c717054e098c96b892b2e46023c18e53d580f24f52a82c6d70a6662ca6c1cd830d9e448c12e91ac911f098c44754f3b11615eaa74c5010c39333e37f86f9199d533e0d08304a94b1e4c3c89242a9430ad4ae1548981ca06741825487821665f2a41c66d050603d418490c1027a577a164c0fd059251d6b09965aa883277cac952fda8e235dc26089e30c064bf2262c6d7118a131435d4a9187da2a42473c52b11cd50ceb1997c3029550562fd8db6a51b233446892e715c932a61a78384911f1c54a2e8471019e0c7415482a5256200b40a194308fab24cc3e989330faa1df44999905282a189c9468df70e0a223c2fa8b7b254e2e22447c62712664a34c8294151bee1c1438386b30efa1d5c4478cb319521cec30b8bcd122655b4a2054158fee1fc449994350be64a3470694330faa1c1c38294149c230604708546f9e120aec8925433926650caa34c40b16895106a208c92a8b72c6c5a3952916b5510669992a71a7550566e98cd7254e36ba668cb57236e33429ffc1612bd54f5e2b3930ca797090cb8d53c584fa5e1a9ddc40d2dd54ece21296eaa75360bc8f280cb25614c6ec9592b08d2f096c34b931a9a2712942ad473b8f221c54bc5928b08ea509c1308d13261a1d9c90284bd2766149407b8091239e1bac39d530da84e4a2c141826108ea1e4438a978b261a16bcc36814702d2448c00985249a27052468992050b714e760a491a704c61c5ca18847325620324c12539b842a084c03e5393a486147a9aec3212e794d6e226812f00594d6608195a108a215629aac133004e0932999c02b2657436421f52798dd61f0c368926d055a5dd40164ae3aa9e49f48e14aa78ee62a9a567c24114e615e254bc089031d29ee24e855494bf246493c936892eb03ec1a2496d8ff225b454b87f315ba4ddc4ba496d92da1fcc56e8acf14f64dd44bac97514bd2b3e3bf870108ba2b3c52f933d0cf61984928892f0fd24b6c5714acf8fe62b744bac60312e92af612788fc94a30fcc5284aa7806600c41f6983c92db2a9c4b6932b159e17d43f98abca6572a9c2fd896ca64f074c0a990372b9647f298fc10d03a60622736c2f71cd922a63bf845d0e0212bc2af88a909e14bf6a388f651bbd004e00992fca62f004cb2c51d580264752986c013320d4bfe00998f0a5f7004c9eb52f380266352976c013310d4a0e0099282a5c7004c9ff52dd8026604295cc01330a94ace009985ea563004ca4152ab80264d72952c0132e6d472e00991caa537004c95c488980262222949c01325fd0d4e0098352a3db004c8f6528f8026541293ec0132775494e0099506a47b004ca3a523b8026516a902c01326b547de0099358a3df004c97948ff802623fa8f0c01325d9454600992faa24f004c91d512380264a3a887c01324f94366009929aa183004c8fb402d802600b203ec01300f942e600991eea16f1f0c0c9506982aa66ea25fc097097d418e3e097f2a0c3303c93c98d081ff004c07f504d8636529a81dc71b0e26099281bc153026d40ae0aa858909de14d2554d62d0ace2aa2802c61123c12b6637e8ad89537011c54d49d982e62762035c0e500d53fc607099d6860b0434ad9427584ea0c127f6c0472d750f563be83d49f471eec9d448258dce2092568c70f15a12b363668acc898f14ac2634f6d8f864f127b2c5f5332d3d5e0b296569df31b1cca64ef1866e5dfa774c77332b9224638388909ce309a4a444951896a254251ec10b147926a607b89a880d312f403440a186120282737c2692cb939b606f95d09cd31e34b3f4e678ada613271cc56d261932b637c8cac82470d6c0914a278ace289a003c043000d38ae0f0957695d30cd412b831295cb1ef4bab4adf853a5ca256cc6d92a352b56363985095a312d4bd44acd8d864e6a565c7912e112b2607c96ae958b1becc4b4abf8f6e5e4255bc7b931352ace3dd978e955f1dd4b7c4aab853a4b8a554c1df29d12a86af39490953f0b3cb5a4a9b81da670254ac4cb0a952a4e1fd83f716952a4640291bd069253f435783cc9503) (ReplayFast.packedGroup 6 0x1c9487647b382ea0a1c81a872d0f66159c1c59062a06b5654a3f97be9ebf3d7cccb9034a607126498159bb896a147accbc1d721e51ece0ba87b30e5a165c33c597d9f363f040eb8f1a9e53073482449399e5224e2985c4a301fa4c2c2ac59679f62512480e591b8d86646acb2c15102ba4122cb1c78d11dd6576af6974d0bcd6536bb0878d2d625674ae458e383a641ca460d20111824072b58c0f1010e5ac2bddd0250e4a40d2a3fd5952b1540e635382892f75293e7998a4f20b13dde02190389e5703ac7bb493992723cac79d81d7202543dea3f8fc4821343dc0848fbaaf43638c7bb5307838a073485250fbac661e2ca6690fa9f3b055c7ce510182a24c1c1034f399e661c9479c50fba46216e287bd0fb21ee40bc7e297a1220143ee39290fab1c703bcc71530bac66179a87dd30b090a43ea889c27304f6444aa3fcfbb0e4a3f2a871d0cd0e4a438a4e5c9cb103a51fa81cc047008a40e285dc04d04fe01f24a0c94106d20dac85d45898b12422c0eb90148b1307540e890408273162409c4a4b8a6614bc52543fd87fa16d2b35c6c30ca5536613d94d890975e2442550cba03e0734851414f82b2055c0a7902684df09bc8654f31809259aa794cf2b1e62073c0e68f2895373ec454d8faeb27f5adcbde4ef3b27e03940768ef2b27f3b5407490d0a3d3448c8f4472f8e5e3d4406e8ed49d3f3a7cca6993e97d714cc2978beab26b64d47ac594d81d2038c74c593f9dbe03747ac4e9f81ca03b406f8e9ea1af579ca974109a1a2435c8128491021164d652790ecb25f072c7bc4f9d82ba05447ce5463809203c403e4f77a8c651847bb515b8f7e1ff274dc62b22b51cbe07280df1d351cb625385e68d531cbc354872ca4e71b543b792728943128421a868d08f14a96952843e90e721cc2ad59298d7e1b2c272590b8e2e5e2ac83d2af04864362c78c7652f1611341a942258092024411290d8b1cf3f147d881c91ffd63961549363062d638e0708f58b1bb1a9c957807cb1ab013c24a807cb1a3072c80e58bb82ae081ac59c0e101ce3a62bd0c48902115ade9d28477087a15fab58d3fd01a941a60219068acf7073479c564b8396073c82f564583c65ac2adfc85328bd0ebe01a83af10fa220444d96b72585536624995bea80f592c0a54f1d85e60bdc78e5327821a4c9a999c15929b204aa985cfcb021240d2980c5f30c022e6a614c6e531b9207e40f8c291cc938be210839a985318b47484a3d893216740b485e6903f207c74886291d25207e51e8e910c4e4c0440f842b260252e43d68e9502e61b1435f8e730e921c94212930b27c639f47448e730d9a1b1435f960500fa387417380f3056e38bc18c82f718514c063e086c50d7e1efc2f184a72cf61ff240fca3d0ed21d8431394b90f624ccc9808173103d4cce3d88e770f5a3a5413d81c3147a3a443b48761266658b40f28e4f1c5e3a24042839904fe39cc39299a0a6671ec471bc7690ec20e6a51eca3d084a39f251ed407147a077c85b4a3d8f821efc3139333085610a4bd087fd0f2a39cc73b8e4f1c6e0da413b8a3d02b25912bd0c7692666189c3b098b3085662ec21486c50d7e1d24bd080f92afa0e62bd0ce1d1ce639dc7278e371d120adc1b48159024d4ccea03862708560f9cc5987670ec229d4c5d97a1334610a41f387690ec20e643e086c50d7e1efc99987490ffa4d6e2e998eea6671b3408887690d961b14abe828301e60c6404c9593070a088c9ad8265005a19b499957a1b17662cc3b3876114ea10a43e087690ec21b1435f87bf042a564c03e838505121d24bd087fcb1771f043b086c50d7e1efcc5d87490ffa10a42ec87b4b1771d9c3b084a7093616baa03c7610ed2501ac59c7670ec205940b985b2b13710a492c58978f821882c45c34f33a9430e771907d035243aa137c26f04f6430a865d0cb04da438a88bc36906da445ac43c39f01615cfeb9f91f10dd6584ab23c1c3039e071c85b8e46912705a498b482784e6591a1fec1ed0b5d049e0d281270796209c44983fcab9b053c41795cca7ef4fdc01652ab86ae4aaac3cd14f22ea1c948bc488790da06d4443586d8f1e16d2c33d1a72de64e94015970ea6473d5483981d12051406e0d281a91d4921b6991886c9e63406c83a81cb1e893cae79881d50392074c7954f319272071c0e28f30939b617c4e681c51e6d617e83e89cd1eb9616e03988eead271124016413f827e5a4ac2ccb2b165a17c45925855889a1962c28c49d0ab5613e4a983f113050dde1bb91fab09b03ecc3c4c6f87e20a5436e8c6f079960f633e955cb04b1e44a4c526da21e49b2c08c29d3009603e33e8584b00b1bb436857efafde48ea508c29514215fce36e993eafa7159c2e8857caf6f044ca2240138092004abd4c49d298d172e249827b0f36172abc8c22504995e3e3b58578af13056c0af81611f795e1e36286cb0a3d5dfe010814301a15d8e047809506315106a209700a9031294a40420982be08224f8c0f7009205d44f8455582061d142528554aeaf0c24b66570782325c1aba8d4ef2a5900f696b8357054e1e3438d839907420c5418e803d02ce03d4a1996d6a7db1edc9f649cd838e2732ba6c077309d5cf64348302a7a74f4c8df8d50ae6f1c74c7357299f5a41d40d78ecaa18b3d6486282f521a15c8e0c08be297d35da45f45709a25a))))) (q (q (q (ReplayFast.packedGroup 6 0x109cb248f6b30b2433486292c51fb63c9417e8ffea58b055c7f592c504f24232c45c4bf1d9a1ecc30f8247311607ca3d9c7dd0fb61f9439081752326179c24f87b30cb1622e390842d01420e5a766c7db0fca0c6ca5c84291eae127cb6f4887833606bc76644bf8842091c3f0840f097e187c0f887db287912fe21082470fc2103c3ed8887084a091c3f0840f0fba1f943e0988b127e0f9436184beb117127c2f38169340112fe49f857f0ad2187c25f994b07ca612415690d8897f0f6c25f86d0b06b52f48d14f9dae721c947ce5693a21e5a4c90053f7ab0a55dc9fb57f5a8e266645c857c1ab164e9c1cc5213834e41e2884c353070d40ee885836d06d244225fbc2c505ae484a5f5cbeb2fea14ac5fb502d808e010c816501b844640ea801d043038a423a16ac2d52005041e08398ce910f5844a1e486d910e21b480d97c11f493e9e4ed8fa6a9931eb4a65407b80f65322a6ac16932c5525e0db81a11d914bf6cea837b33d1091e3f48246a59b24fc1c442c79eca4bf2123c2472aae0b1a8afcb4317460fb45aa4b47976a2d6c1f68b468c3706f476f4247858e1c843f282470c36676c38c87c129da457c25a86f30da20b2c162842d02ea4c0c985851ea2bf0c6c82680af097a584c28f82df05ae62649814247858e091c7e7c4b51f6f1bcc96642478fca0b1c30d87db33b61f041238fcf22be10847db4fcf82de4c0c390904d0636108c1988acd1f9e0344010988b02653f3e52c949705d13ede7db842c848f1f94123817533d9091e163861b048e286e0b499f4848f0b1c38c861b1f9e1f84ced87c1048e15c42169a05066224e43768a1a9f9f5bbc998819328320d7c891925c848f0b1c3ed87c10846091c0248a4d33f10b6e0e481cd2045091e163842315561c843f2904d0e32091c995851f29aa60d4a6542478fb61c643e0872105b64f3425e850d048e129c7e74247af7a091ab7dc4b52df5681657c8afb340717cc58159fd85e60bdc7a759fb836e3ad2cedd59d0c7e1f944ec42c78fca0b1a7ddd9db1f75457ea4b82e0858f1f0416399fd0c661f6c37699f322be67eccf659f38aee525c32d515fb3fa18cc163861f0c66109c21587dd0fb667cc9fc915eb3e71bb43e083312d9a10ac396806302d207cccf9949f2d525614ce6515f8dda1f7431987c1267a565432a844d30ca451425f98c8a19b5adcc2c90cd22bd68060f9861eb3ff0b1416b86d0a92f05bc08b949733a967f6a6699fd0fd21c8416394cb2b2a127ca5c98990bcd67f63f487210dda109c19d8331299a532c8d993f9228a658acfdc17502e610b2cfac7c102961e34a7759efacd202ba9f5c6c127d5607635e981cb39b4364ce64571b3de15c40df81c11d4966363b88905331967be0dc81b3036e3ab22b8ced9037a3efa163c7c10ae21f6c1638fb782de10249be42c78ae218cc18d87dd0f820b1c16f82d92c26471c0574f9d9f3a06cc0d08fb69f3b43dc0d3907e829f3e740a758c9b19207cabb9c7c12ed55ade39096210a5214bc5b04ee59d723f2c77281a320fd0b1e2b88633058e187a7e7c64f1f9d0b1e2b8977327424abc3ed87dd0e42109421199ef33ea1f040f986ed2d6e5ef4cfc82c70c9e1b440498fceb3f31bb432d82e52952113415192b0aee715c431997730c3d091e12388eeaee715c4319872129961f6c3ee842533de67d43e081f3267a56543768655089a0b1cbb986d0b3ef126423e59f5880267ce3e086ed2ed54f3616393ccb3e352a427059ef8ae218cc0b499eda326179c24f9594b3d7068c76f59e982de4df2a3fd7612fb115c63f4857105be0b64a3f59e798222beccf2c5fb180151fea668721299619522b8c7e90e425334a6585710aee56522b8c7e90e425334a65842308421024cf287630ae251facf2c7e9084253cc2f3807702d2678e3c694cd27fa23baa3fc7df0d7a1b24172947f228a0e5acf0c29d277d58560449614b3bf15c4a9747a58de613923d1c7a30e961e9275cc1b3036e3ae2ceec34f0711676e0de8ed4b3b306f477255b9852a56e2cbbc6f932ed675e1898319009a1b3c15282a924016736ca0802cb3830e6c9588449127d5986b3097bca217442c8a5836b1fbd66fe30f90bcadbf24fc1cd56618b2e5332a8ac35f00590b7616e9660a6571b04b6f522daec2658a5dfcbbf07da2f1a900d32b0059464e3d6872ca28b05a439685e700f6127ca3f963d044e545288ec7ad257d43368c982f3228925064a08fb91f7a0d9c7df4febb17648b49004fd59faa3fac7fb836b2239285e7dd8a1721993f567f5836906ce3f52c4ec6d50db26272cb2c6d52aaa459ab14ccf71a36342c4548d00a2cf1dccca7511982ba58a27f5d1191fd60db48b34f6b808e01140208f6aaa230a1416693a70ed94afe25392bea17b533449e857f0fbe159c35e94cb0ca540e69c884a720713ac60188035005e3ac27e7d63f048215fc95790d89de718ec8264ea79de6544254dc1cd03963e2a460d9651d4e20fc4219305104623047e78a9b1d6a52847ea50419f8a437485e907904ee521a7e7c27704e23f3a0a7c14f1f36054c7de5015a02a07240e29040a02b422c0e69014afeb2fac5f74ce78e425fd42978ce6b27f4e84c9f5997a246146a779c0eb1de5544677980ef01ce3b7a439c4a30afe54444394ea7806200cc0178ea6af7f023c2905035a1e6) (q (ReplayFast.packedGroup 6 0x500e2dc849908f1167e2cc859f03f53fae3e194029f3753d42a84f719d7a06f47cd4e999d3206f478d4f61829207ea78fcf1f1ee20dac7b04fa19fd6533c7d0503b8ec240ec8f8591f896a59a2995d95d2656647acefc76925f9676e6fc982d8bf63762b5fc71d305a5afa344c4910d116766027802d21b210d42bf59c9837e3f22905c30f24153ace0d98eb299cf43fc99c8ce6949341f48708fc9217e292486459bf96863bac5b3540ba8f65724b129609096a502acccd26b24e225dacaed32b05ca1b2428d593f88166326ac981f6af3f6094ac95199a3225e7c8ab4e318aee1c847518f9d2c4a582407894ed0c9e3aa4158957d0cba38c2786d8f1319253b2264d1991e1a13247895199899a133c8cc592f8d7a1b0c18a57ada20e435439290fea0ff4ac4bd6506da0de41fc39290789ce341f48708fc9290e42fa71ace3501da03ac8ae4e35a1aa03bc87f4e319c6a06cc0d08e309c6b38d40d3907120d641b41b58e70a1c7438c86e590797461b54bf359038c0217d466158f1b1e206840db8ed0b1e341f40d58ee2a99343fc7f590ae81bf03b406f8f96a64b4c940d681b920f94c9687581a121393efe7df9325299206b47d24fbfa64a53247df58d1a2a646243929184b19f633c83e81a71f91633e0d081b31f69632673281a11c9d4a4606f80e51d39163e3be87cf2522163ac59c1b903423912c4cc1132afe0d440cb5893ab8647ba9c9d5f52725622eb5a8570b0b32d04c1ac5f31691091e123842cafeb564c0f94eb3836e3aca751cea31d4a3b0c0de8fa49d4b06ac0d38ea4aa2b47347e2d27d24ed186ea8a861b1f89485e3be89e68213485c08450f7809a08acb49468587121a1439290f72a2b06cccfd50f787121a14392861b21ed3e767ce8f8aa65b0d4c207994b2a293ff6018932c9fc743447fe8fe2a9f753ec39557e7974a2cb45d18b55145a2d0abdfd21f07355eeeabb959102653b260d38ec8a72712d4a5e939309c15b0e08981969f97129cb1f4a7b89b229ea32dc2410cb53ae66a983eb1a291a1675c99d91f9519fe342867f1751410e25199029f631b5436b8b6e9d6b3ad486a472fad861cba75ad92f2085221e75a8fb1110e41e275ad7bb110e067475a57bbb3d63f12801d00321a9442ea4599c89f9b3f3488557a1af221b42858c18d06ba00b2783cf0721d942b68588f4d09de42b2992c1bf2992069c839503b8de60b2c3684bd197b62ef41f88bd093b7276c9924fdd896a5afa7e6d03b1fba0d9c7e656dfb33e15dc2704ea3836606840db8ea2ad8703acc594ec9837a06fc76456498de60b9a7a3c6bd31253cae79597a09e673ccc0e398d09e673d1c0e28f3290e721cc80e8f4703ae4282439d64910e63ccab24c1d503a24162b14cf732112074481f560ba0a63e140e89098a8ff2dbc2958b7e897f12fc30184bf0bf23022909c06700c6179a846cafb15f217c45794f8b9f16484c7e24ffd9fd642327c5c1b303423ec2439c1d31f151a6e34d807c848f61248f74225844a51fc39087e909461f9418d855b096a3ff438c82470f82115437586d1276e21ca326c64d274156b60e681cf1e5d53260d981b903423eaaa4bc309072d51fe11287e90fc24e9e9b993a1858e5fd29b1da0315f14b369e099e8a28b5bbc998819122465efa866c2c734090b6e16d90a7038a417a81ad035205f43b481781d320f140d6bdd8fff0e4a40d40e9907e9fff433c0e9906e9e0f3c1c0d78ffea17b12d437784e4813312e404c4f25a38e3c949564ea9a23a471a112c7e90e421f941128247063602d475491f109724ab27ddd19326793aa631d95ac8c9b15dc3264a1ba18624ee0dc94968f6706b40e08ec2897f2fc42fd8bec844b089425f8a1b1cd119367fe84e0844b08943d982250fca1c8418d997109c2677c25f4225897e08942b9952e844b1fa411243899f7606dc0d98ea8844b12fca108225097e10843f2807b0f1a1f7cc13834f20360e22112c4bf28421f743ed87e5097e1964390842108460ffc49d864d2ee60892326c64b0c9a4b3249dd93f0f8267dc910816903e253bc2f3849f304e0d3cceb97e6844b532c8c981690fba1f040f9893b0afe196c1129363320d24ee0f987dd0fb61f04c6494a9127663c232cc425284112fe3f484bf0aee1f940b7824700f6464c9aa86589ffb18ecccf4fa7832621b2792d58b1df13c163f4861e897f1f9425f87e90e420c6ccb88ef388aa13824edcfa713b606747544ecda13e3ff40d18f048f6718ec3199834897f1fa425f87e50e425334a6487b302ea179c8d1849f1d631af432947b3897e1c8475887b30fca091c216976132b93ac63d984bf0fca1c847798247085210ac3f08eb1228a5d8416396b730b245747ea832116113ac6a5c93a100f648b23d9c7e5084a12fc03d82470fc2108420787b333c6582cba147b386361c84a3f81690bce127c85e44bf897e1f843ee87db0e421f9477982471d9a15c4b5b8eb12c221ecc216995d1e4a43347ea8b3b168617f45a450cd80f61f049d394a9337d3c9618d96c32c225adc03d8f25219a5b7a962cb410bee2d22866c7c10b7652a4bb993a70c9652c47ea8b3b2c523f6e2fb8b409e4b5614abb82a7031a0c7402699cc9d63187c3f2988b02d2179c24f8eb1090228f48c984bf1d9a15c4b5b87211de6091c0e181f11d3e194c32c91452b16) (ReplayFast.packedGroup 6 0x531eaf694c6b3f30ec421659f5882a105c591443f893a125c21f59f38d3e48528c7d18f0c5a43bacf6c3b9076e01f2617c3fb185d67ae114839696730fc41fb8b38abd357a45f38417192d57a620a95e8b3c71dd492d879ea10b421458a4d299a8217e469459bf8df2610c2f759a38a7a0352cb3d0f10c564652caed1bd100a31baca0d2430ca563cebca8384a307153c2a4807ca1cf439c315862d2305639e14f802c94a7639c5299102b1cf18ac31691a0b18b12bc9b5980cb0d312bc9b59868a1cf43a431490e6b16343ac3159186b10f37842fd8ba4b0bf61dc48e585ba00245bc1b59124afdb5a3c5ac57e19eba075c81957c5a67659dcc6755db8d96576c9d0522d8c325f140a4871324595ebe0549692ae972db42f88b968faf1dd43eb57098c0217d46f6530b8a522daa842cc630bf231327eccd870bf2378279ed7091f923b8c0d1907c99274c2c20a8c929e473c8c17982f71e793c8e7a282f521093c7678e8fd905ea3c8ab84d7091f6a067475b5709835e066c76856cf8dd65c3ab47c4152beb54a48df9434aba303f4c4354458dba5112a64c4a709461d22a22c2951011503607580e51de945e613c827722f14e5612b8396a6a74b9cb4753218092013c28e531b84c200b21ebc35f07ae4b8a985cbe308262f328ead31b073540d63dc877b272a4b6a7f1c711018650327e5c6e52fc119fe33f8cca9927105c6494f9d829263327bbd3532bf13d7e365976a9e5b0c34937409988460262738c7ad1f9516262c48f2c9c6311d4afa49cd939a5744c2f4ce7b162306a5f5cfe31cc919fe7038d531a2a4c846fc42db8dd65d6a084c1192889041e958839a813302643c587c10ace4bf4a7a87e1274102665f58109084a02642e987210ffa1efc3e484030842064c08385d10ace175416d930b0afe38c449c859b319d0b6ebd78f9c820f042439085d30ffa100c0c98421081610343e487bf17d6109404c85d10ace339c083930b0afe193c16d930d0d4e3aa4b678267337e39c4316903885b7166c49c8a4524160e5a083c10912ae3d7ca13859b0b32165c90c8939206a4bf4b048a45202a0b6c753920b045a024413c867f0e4a3ddcce6810731cd339e08485d3013210945f587210ffa1f2420584030ace064c21087bf0c463d7c985857f0c9e53d4b5b8ce7207342bc0e491909ebf3d7c8cc8ba5082a2d527afd1992f5a072431690ae97d70424212809920721f043c5856723aa58cc97e8f5f29ea2fac7c551d5a072042457c8afb0fc2680a81cd039094e19ec08484250132174c39085bb0ffa1efc3e4840d0816100c21081930ace1754985857f23aa53247518e312d9e1c5423a95f52f4d5b3e4b38ea9016953265808b0515de1be43ba94dd0ee2551a985c57725fa1e3c7e551d58c4615fcc67864f0c462bec57a8aef0a5e5c2480650398212109404c90390f821e2c21094c925fa1a147ce808903260644846c119257140e608484250132174c39087fd0f7e100c0c990391f3a532281cc79325f902662e981090e420264846856720721e3c8ea90390f1e17542b384250ffa1efc97e8f5f1f364a2cba594ef2921423604c85d302121c842b390390f1e42348eac7c12c6615447cd86eb33e5423639090390f1e17542b3842509461ff43df92fd1ebe3e6cb67928b2afa14fc84650398946259c754855a8133175481c8109084a174c39091d52c664c2ccb894cf0aa201843c587c10ace418c97e8f5f127e24e42248098a3ab174c39087fd0f92103420591d52f5f15dc32951d58e421ff43df91d5284e159c390995b29ea5c6403994a6ae9724e428485052c0d4756390933d0aa102662cd87df23aa1b2404c50398212174c81c967ba67a4e8281cd4c90ace109425187210fc2100c0c9967b284e5b3c2bb9038ad9f15fcad58ea2acf7530c31198f0a9934cf48464a578ed6295a858d74b21d53a960d08ea49097062c858415782ae212a4e6c17913991eee3dd97ae904f0564413535d8db24d727f8c26b1fe150f60f598f2a417024490553a38ad2650295cc78d2879444e13b9112a53305accd1426984d25b3a920c70f3189406e13e901a9ccf12ec7334a05ab86281217fc6fd05fd45b620a93a288771dcc21d43ab84e60eaa820c78f25713ca6794916c9e5b3dd479681d31e7d3f8e74481c91c9d2876bf68a1d1e5a07347a843cf882a0f3a7afcfeb03251a767af964b2cf50f3e34e83ce821310840844fa1aada065a3ecc1fb2e4a0464016459f881a02d2084c1090b3e1c843ec85d3084a678c3fe871b0e3256ec92047d9821210942cf840d2c124902084c59f0212174c3908fa133c61ff436287d925f93e8621287c90f7e67cc2cc993e8213109408486170b3e4a62084c425021123060a78c9d0bf232ea0a7c5ff0bea326a084d95d0b3e616c0e18ea32d6e3a9c75185670afe0424a64900c82133a8c7538fe30b2e166c0a7864f02123e84cb3414f829e41044608206b3c75f143fe595d8ace53d2c2dd85b0c2e109494c585b8e42616ca679240b0b7128cbe1c1010ab149060f9859b03f1167e2cf81ef03d6023c92085d30b3e1c843fe84030ba61c843fe87bf0ace023c02482ef23a9533e07b9970a4831e2cbe193fd299a616c06a459f884a167c3908f610ace3fac2e985d12c2218643fe87bf0f921034205949f307e065c0119241072d))) (q (ReplayFast.packedGroup 6 0x44c0cb910f01125cac273928f093a040c2ba4fcfa53a474273dc3b1301514de9a68179025a05dc75c8e7b21ee14dc56a8ba3170a2d5458a8b911686157c3be829506921dcc8f54ad5a1d606ccb468ffb11330224b6145379d724e8473e9187032614dc3fb85390de6044c8ff8197307e01c40448fcf15a914de9d084c121d6057c0e187fd0e420cfc8a9842d01d60edc1dc820f2306210c8c288990a6d5a3687581b71e0504b6b4b812c9b03376c2fc8d80ad0b612c3e755b3a6260fe41fd8c36a9035a148afd15f07f60fcc620515f98e20fbc6a94eb9a2be3ae440ad15f07e60fe466f452386624342096c1770a46188430e93a1025a621cad990f727424344b4694810ffa20549b9568da2165a347df959303e65824c58c93b1db15a365d18b85162a2e7c5a186dd0efa5a32c43c61d2742113e29e9372825b4e8430e8621089e04b287bd8871c0d04b6c4191df21a21ff41dd8787025a32a41678fce825b482c7df95932f7e0e6c0f98397025a145406590f6889f4e8419f97cb185202ac2279809b3da10b276cced9035641cabd4c67b33c5196e376865aae9f0ec432bc23f1951148e29191c3012a18840c586572741540eba6842c8a47540c291974f0c4207b4a4090d1274263a4b7091c6ad0b2e8cb428b14ae9f1874b4fd7cb27414346868842cad07135cc0455038a4618747e793a0a9f30dcc43cc8790f8d53a63bc8dc88a4718842919a2b274152161bf8d86a90353fc3fe53a796860fdc58a531398e22e8c1fa8d14a58f1e1cb41520bb20e2e7a885d20b22160fdc989520b9a2a337c1f88c36a21731c41f48d52a1a70b3c21650c58ee60d244044177ad2e05da825d6eb2b8a02d228cc1550a311e9607e87a52db93e1e58d85bf162114660b09026877b05740a8904a82ef05dc28c8a53077a1d1c3fe88151f0d0ef61de851902ee431452981f9085a03dccc78581093a67b2862c1771f0f5c049d0853988aa160228cc519274e187228cc1770c42187428c8f870a72109c09e989334493e1e28c87470ffa109c9ea9502902b04f48f692368a330ef40bb8621085a663c7df81670c3a4e84869858121ce11249fb90d127425f2c40a80ab076268a20bbc3bd0a32482c0fb932514a61d1c3fe8103084e62c49d092c71f0e05dc862959f29025ea2862d357020614e428585752d3e1b0c37983e134511e969db839e8a331874310920b077a4e8425a96bb03e6142407a80cb0a32439c876910b323e11249fb87a50bea1804c818df5082635223d2c4b533a253e486284130f4a6612905c3bd241607dc9d092c714a603dcc589357264a68847c394ed342e0adc9b186f3303a52ec8e75363963a17cc58952c783ea27349929362a4170ef4310861d085a07cc28480c501961444885d3a12cd2113ccf650c7a0fa074c81950c5819603c48d7839704fe38dccff974f068a482cb50481598524b1c7e5454f9d36431431686291eb60bd486343bd877a153c52994e932ce442c0e181eb2742130440a998f02c655e421691ed31de1ff240ac57114a6685cd0f858101ba0204a429663093a13ac40a881d01760bdcd10961b8e8e567a885c119221553a608c80892e62550c0cb454f83da18821dec3bd0a9e4e84089910b272764ac0cb95853446689a885c1931eab522c8e149f982260224b989a09032e1aa689394188aeb04c4c794523822602240cb865702265c2ca4693bd31b10ef62a7811330a618749d08657004a025404497cb077a52f4270992927261ff42ba844f2c361db41bb97950a460e5a1ded3a10c3a044c32b80892f9618840c698530a4e434c18f87fd077a17d430097091b7a37d4c208931118a48dc33d86a8877b4e8486984c109d6070c7aa831f2742149cbe587fd084e3f3cd099985341e1be439588f723524b6cc2083bd111e2e1a32bc621032e5614d1391272d2611241ee94e93235153ed088a532742153c081874702ed153e52993a10b0213647c384d709a2113c21690d30a9e1ff44fc857b0cae07ec3b5910a8a9f153ccf65a118c3a13ac31081ef03864e842609a11345615c47aa97cb343253443fe857b0ed647441ee9a28b4334e8429f90d302ef109c3fe8177343168ae2c084490112689cb0a857ab4536744c2c83ed3429689eac29577005968469d08581089e187425a9a27345268443d25a29a742113c05599ecb44f10b40bb91eeb44b14f429f853921a61ff4cf691f70779688e86c93d8b443458431590d4b43f3d743158f989f0f3a4c3158e649eab3d543158f01290a3e1a7aaced9290a3d52c79d1ed00fa0a14c795a1dab165e448d65a1b849e1992d0cc581297e113c3da828d00f9434e29e842d21a61ff2d0bcee30c563c52c44c7630af14ba620992e8af535404c445503af5247b4a815a1596ba2d241f48b1cb4272d645d883f116314c2eb5b930ab42314fccf650d38a7e14e485c50d187761ff276fc6290c563b7a74dce9b21a64342d07c6d50db22c72d06d7f316214d665dc8a93163d0ef608196a7068a5e5413f83bca2834d642a850c5a18a3a6c315914105ea3e52869c62921a5682e3d3876ca7cf4f9c5a28bb107da2d62d04c0fd2919681e62183f719c168161ac87870ed9463e1318396a1db463c314862b21d90c5ebc883169e233c443168ee0b40707340e78f34a9b30584a6c5a0182a640c2cfdc7cb0ff9) (q (ReplayFast.packedGroup 6 0x447c8b44279ae525abc76d819b1d5d06c60d8961e84cf1bfc5ce41b18a8a3b8c0d88eb6841f1eb43fb849104ce0eec3c38337041e5c943f682790946040c8f791f7217623f499794b3243e5f149054279841e124413c81f90912477c05088fc8913099c248827903f2033c10783bb0f0e0cdcb9280f50fda178c8f790bb0846582499794b3243e21b490542798922083cb92827908462b8a19bd72500ee491a13cc7870776099c24897252581099e107849104f20eec1334279ae4a128c081959f0672630c8a842678fee099c107849103f2576493b81f702d21e1cb9287ed0846178c8f791f72c1209e2133c7f7041e0cdc0478266866f083c21184912e4a07ec8f28119066e12248db95432fee23f2244c4230fda0bbc0cb962701123e4c24482ed0a4647dca40848121d646147c4916923124604781815d04f613bc4e5448988461e1c3f682790bc647ba19bc20f08461e1c24897250fda03ec19b833d15c609e6a408e7d230a4e4c8c489ab0e46506cb0f97e684cf03d40f5949701a9083e3d683bb0fda099c10782790a7e4e8213cc2670922083c06281f900ea1ea421698a92e065b047af94a30f8610041ed936124065c2a107c4910fee1fb43ca81c304f207e4a67820e84f3099c24887a90fee10b4b9285bb22c6149c07b80fd0aa209e43e1954f031a4bf486c933b29e22e445c288a916ed09e60fd811901b601cc3d487f7085a5c943f6879505de63a4b13910f1f2609e48bd959722fe0c4a13cd3111d2a39cc70e8e651cee122413c802f261d45eec7493a70e3e0994bb594b322f54e9e33986770d7a45fe1c9917ea2c712443fb87ed0f2a070c107d393041e61e413d917922c5099e3fb8267267a529a8ead72523a9491e0b4981f248d431e5cf8dc3218e3802133c5e509225c942f1807d04ce1fdc3f687950386083a960c2ef1ebe07ac0478106841f4e4c71a98792f5a05741d692c1041d491e0b493a911de11c4bd251939b8638046fb8d4f199234443bf89e6892310a42484fbba3262f42454c8a91739124624896230fee3eea8bfd4a909cd45ae17b82fd22693eee24884a302e63eecb525057a1b2553a248c17320ae1cb424894b9093e10ac758c7f11d621d2437293a0a0af1fdc248c17320ae464c24850c79a9e376c9238cc8a0af08948634f5f8a3a126417796651a8619bc29086c11ebd252e4a5917e892310948b584912aee56140c690572972484c24c849f24021b043295057a2d61244b1692c689234e9c3f6879522d658b4212905702e610ac3d4800729fe5efc75c8ffb231245a48c29153006205642489366a2d710948d7916b274f52e43fe849f272145ae3f6842b20ae55cc212821502e6178c03e916b31a24e4e5cf93279bfe17ec6ed516b9d725204122953ea0af415cb1187f702e6464c82b84a3267a5a92890d0971fe6068c77e5057884a07a40b9842b2326415c98191212c5e1f2c84f5155a2464802890c2250fce431a84fc61d0ffa2f44c53505782e6464c3f6967a9297427c8b5915520ae44844a593269def3bdc7f381a321214c965528ac30bf625aa989cde1030235528bdc6f3081d43be1f2840ea18f2e7c6ed85fb0fc237fa56ad0c715aa43c282dc78d0fce57fc7c64bdfab86041a5eacc0917be0fb45ea4fc59f8a553a82cc49b2be255f2829d0d90af540be84c917b03a6414a143c287072d407e018802f1d593e3603c80710ab12efe5df902e9e934ad4ba445758aea41ec87781d320613cd67a48f3520b607447c64f3583a6075479a4fb7a0b241740e98f368d4309dca9a469f8d421a7c03e4f539f6e3d4a29cc53921de14e483d81d51eb53d267a490a303ae407a983d1030392465282cc1d520b9021604281d53341042e085905897a31b043638748825b04b45e85291810e572412e802c862f562c18b4f93808e01047c950c795aa431a82ecf8f214a074482e5067a32a419c0e990b2a51f0e5c3c3957d0f69492ed019924a3d718ac85951d19352432e0129654a0b30da4cdc501da03a0724925501da14a073c7a54ad595aa4c1c8104d1382061d146894fcf8d861b243a44fb7a0e2075486d4bbf977e07240e29058977f42840e6901c95ab07240e2905c93f3071c0e28f2e938b55d42a84575a7de432a29cc5392146071c7c645398392073c7a4412d977e0fa41fb8be680db5a5c03691af00da4e8409695850a72044c0bb818d32a914de0e081b91dc505de86c93d9005904b69d0806d025a05dcac285370a72044cac9910f272606440478fb7041642c4b468afa8a6f01b4ac293a1011214dc08991ff13f2443cb49802d00e210d4b344537811201b4ac293a1224e05dc3e1812d0b022714224802d0232062ca7693c32d6a082c71a90eb1ff6415485895d6848f6794608420ba62656cc9d3412b8ee62862052cf8f20ba072c878406d80da04b40bb93251746029484e918721d6057c5c896592cae17dc10595b5107e3c0c41196bd1ff6091c0959752848f4274c649658814b05dc036812d264a2e9475c9481014a04aea1081311cf60f043fb974f2a7e148cbce94b3048e091434c8264814b4c945aa8afb082a5964852406d8326070c09681770a6e0d842ba9481230e43ac56a93a102be082c260883f260a208c0958ffb0226065c036807f01124a440528f028aeb14dc9d08e7b07821bcc17798e91f9e) (ReplayFast.packedGroup 6 0x368610787f7174229146d0841319bd36865d0876f07e65b9c1a4911f19be27fcbf986db0bf6318c6118d7699bf17ec65d4c6d8cfa49ca547c79d04d605841a4845b2b312a3636a876f327511b65468a8f1b8219f4bc097852e8e240cc4f879d04da0584243846c8cc70d24c07420f8ffa43dc037820f22fe198c6a78d391aa62d5c37c9841126224b447488051dd219fc66f4663a64e083c8bf806f0df21f3c49888e918da37e4331867fa46e52cc33d977a8cc7083c6368df91b8e45fc37c806f1d72345433f83492a160bee3e7892d237a24c44748a5f0cc6368c12791ad1bbe0a4417d4c6da2fe1be43e7892d100a24c4474806f07e617ec8b186f92f3a52cc33d824f0cc63762107c06f041e353c69c8d53308224b44028ee91b42337a107c06f041e370c6ff83f31b425a64929420f841e01bc6368da18d1a5e72666cccb0efa476c6ef4c6d9d7231b46e38ac31a2a1df44f38ccb111e1872636c6f90daa27fcb4c8c8719621dccc9b46a58ee64fb2107c3bb041e19c68af95411d71083e1078ccd2b861e1cb3f8143069e0efcc13825700de5e7435191f700fa085494d90d1032e0bbc04486711de232142a8420f999a083c03786a51bfe34443b98e011bee1bfc8bf8dc30f0e1ed433d8a5f1b42620cab38c6c8d4b570c03786a51b8e48dc6fc8e070cf6297c6d19883019e103c8f28ae90d464b32352c6d50d4a37246aa8d171bf61dcc322877f20991a968c9867b22fe570c35186a525961dcc67d8d0f14be33ccc4180cf081e4794966d1f700fa085486852cb8df24b0636a954aa32701bc91b4ccd8f0e083c0378ccd2f3a609ccbf82232a7e504421298e903f23eeeb0498f0999b083c03791930cfe4b046aa8ccd1a2e0a5c3b993131f754b068c9917b246e570c3c3867b0d461a94477813d00fa4b0469c8cdf16ae459ccb28a5f124a149c69888e930f65c0a960d17f0daa27fcb458c86a4a738046a78cc9242e3442909c7832a653eee36a89ff30522022107c78300de0eeca99406f841e01bc11287e7173d12463c69514841f083c3f0806e855f02d48f887a509ba1b9404684de841f01bc11287e7264d01be03787f1055d01be037820f17422e8c3b78ba5148a0abc2dd93a109225f2c5bb980d0dc74cf49cb892e8923083c371849127420abc18d921324a63eec19f9809094e4cf2929c20f0dc612449d082af1f76427e16c91c68dc701bc157820f174205e43718b85174a29145c8855f27425f2cc628b769cf712bc9b546e382f2083c5d0806f17461dbc5c28ba5148a0c6c2dd948d172261dc487859faa3e1e72037c2af00de167c326c6e30f95167e037859f055e124473d886d0c9a15dcbe482c69cf739ec2cf82af041e124419f8fba9cf7124410782af0b3e3eec248820f055e01bc2cf831b00f61b9c7df999f02de39ec39693172c4a427c0fc520ba3b6340a81dc1f30a1207da037c2af0fe201bc2cf82af041e12447dd969f0c993eee18d80b52c1247c4046921300f607cc0fc8169147a18748c198a6948b1dd4a74459f855e1fc47dd820f06362914b3b92130922167c0c5818d2b0a00b486c85712afe05bc9d885e70d9e4d0a7ddc2af0fe2167c1ff957f07b6083c3e1831b148a0abc2488d412d424e82522c2af0fe2550c2cf406f881a100420482af067e1b9c2cf820f092229147dd8e7b0b3e083c24882af0dce0cfc2048a451f760b6403782cb0636412c387986b096a5a8481d872d0ed260ba825c61d319d2916751999f0aee05bcac9872d03e607dc7e795db148a18727ddd62503f207cc30e81690e1e412a326c61d31e1167e107831b0b3e59dc2488fbb0c9a15c27ddc20f0636167cb3b82af0922108c9d086e51cf65f2c6a0c61d2f89167e157833f041e12442cf8d41241539eeccf857702de3eec26f4d41841e124473d820f06363504a46520b8dce15c4c0e816f209753242f3459f855e1244204957f2742167c825504da7da157c6f0504baf96187499d4d41aafe167eb0a94f4880f17ec6a042afa4165a5c20185bb041e2e8490582af174a5a5c1f38b9f0df21dd45aa840b16861dc44f38b2d0f9e24bc450879d0cf619f4bf842afa4160abca1d8491041e0c6c90582af080e59dc20196952afe15c2157d20b055e0f9cb4b42afa09a4b0490587bf041e0c6c248859f2dd61bbc206904b055e3a8a825c31b2c1247c40f981690bce128c24f973b2c25167e929859f31620abe0b7861d0f7e1f24206840b0266564c01380212d7607cc1578a448b3f167c82552c1841e482c2488a1b94365bacc5e840d03ee07e4ac996091d45286e18d925303f25894c9f8a1aa4a73efc2cf8ea2a09b63a4107920b00f61244929861d03de4134b7598bd081a09348e3504d863601ec82692c12afe05bca8c931714b14b0618d948d31d21efc03d8571081a102c3e4824d24ca532c38a87912ed5494e905820f0636124492996eb317a1034abf97c4a4a7482c107831b09225234b46933b081655fa923d1df2b22082a905c7fd041f1f9410751bf81c622ca8c0c7c3259945fe3be877b1b8145ee37c9436a2c7459c88fc5fb1a05096612c94e2913b35042fd8d52841f1fb41074843913a210a107c20f0bca187499293a1096a11549294f5f9b6a17ec6e349cbb00e22a68df92e8841f1f941074545ae86353a291c1352801122696595bc866f)))) (q (q (ReplayFast.packedGroup 6 0x354c68a8ddf0ef2157c1a48771030224d462042f199be447c203876f329e24748f38925118a23a437e86d50f1a1f041a497ff03022a946b18d970e2608346bb82f10746547c393935d0a4e318c22a91c7080a196c919910e880b1bcc16e84e285e31dbcca7892310ea222c1b842678fca04aa107cee9124a22ac4748f5f335617ec6ec845d1232131c33d933d1aed04ae107942902561fc4107412b841e11b40958b43174a2e7c37c820f170a1df45c887cf0abe24bc3f6820f02562e945c2877d16aa0d243dc806f17421dc4bb39697173a0f9c46089e71659083e0958b91041e099c037896b28e20ffcac895852aee06340bb4267825610141789481162a2e8c36e8b55174a5fcc59687f71742505c1339670880b04ac5d182f1162a1b74a40820f174a2e143be806f173e1be4b389841174224c491b88e90d1a19fc5ce42f18256083c5c88ba30bee308c5b3420f82562e8c5d28b850efa25ac5a1877305e2083c92391df162a1b745c8993b0bee2e7c5b392f314322cb2107c12b17462d0c5d28b850efa2d5440a86a9162a083c2028b9113ce17dc5968b670672278ec9997e4880b1b740958ba5170a1dcc3be84048d5304ac5d28b8517462d0c5aa8349102a1dcc3be820f1722279c2af8b2d31062ddc38287f7174259c4b8e86ab206a2e72202c9d716ed0bc60958ba316862e945c2817917220bc458a985f23890bc60958405031a0bc4037896b0d5110160bc812b17462d0c3b98b55102a0d242029445162910160958ba5170a2e8c5a18b55069220540bc87730efa1014596988316ee2e442af84af126a17ba202cba5242e2e12107c12b17462e7c36a820e85e304ac4f1422f8bee2e42107c12b174a2e145d18b43102a1dcc3be993b173d04ae107942921ee083c095822f05e21014b7542f1845e04ac178820e9883371c6ef8e051b450bc603783ff2b0a5644abb818d05e22b0c0bb48638ad24f62178c5fb154a05da117c8630fe24e82095c8630fe23d7c107886318824e84372812b054e57cc388996d06725f549a8926105e20c54064802d049e562c11799ab1bf6676a095c77d041e218c6208c7327421b94105812b1996377c383855f24ea24b49408d033296344622a970e9a07377c56187c300de05e42f784af1b465a8499f83db03c601b2095c6dd0bf6340c0958cba9a1f5824bad4c7398e631c267dc7f7174133ceb9a83a090c7218ca14820e90c73d7c431932698e717ec631486398e6083c9f8820f188231cc43183e70762570c57187fc90c71be43be8cf3199631c4ca382930f9e1b64190823110c624c2679c77d07fe0ec4ae18ae3151a2e82639cc731ebd333666691b698e731046399327041e4b5c0bc877d04161be49d087cf125a4a0440291631bbe157c2f784a9095e368c3758f6c999b108c9304c73a64e31049d0820b22f61df463987cf126224b4994880522c629146384c7399be332a620d543041d083636b820c946f14aca9842fb911e360a107c20f00de0bec51b8d54984f06842f74a37946e1fc46a74a378fda2e84a7b8931265223a469496eb07ce10342118425188229146488a371a7223046c08b5730e234c2522c36f111708c48e347af822652fa17dc2fb0fe2083a1eac34907a90bee3d78ba1041e01bc17d93131bc2222c68b840b2dd617e46c3488b87d60d243b885f91b0e5bac2068c73052a0f4c445887508aa471cc968580926b1ef4c6342fb841e0bec236c40b2d2d0bee3d78ba1041e571cc1c82fb2b8e60e4522806f199a309c49a96eb084610945328d812d0a11b44988d1119f6343c67988e930e13606067871d2fca0c6412e82a902ee414c0a1811303e511b63b88349148a1ef4b428931125e24b447488c5237a11b46e18df732ae376a236c8a10ee20d243de8d6303020f4c35786b7327211b26b1cdb51bb261c46cb4935b072421414a893519d617e46814935948a0d243b88d810f7a1be4c198d6303020f4c446888b25ce23a446288a1126a49d42364d638df236d46ec867d0b0a313649794f6984f60e48bd8c87184e0a546b142fb80de23048bd87af1742291410787bf05f61bbc62692030522358c68191db190d358e1a489e7197632c40c08dfd24e93136b42892d25023134666c9e72415313665d8cb1194e2ade0c08e0491831e448d394b13216223c24d92ef08ed0bee17d841311810bee3d78ba1148a431c17d920b1181227633e8a5e8f5f1fb410746718f0e52c48d3826332161ebca39888f231e1dac9d2997485f749ac49691bd13ce4f1c65d420f913a31346e3820f0ce20bec8af8eb92e3a2ada17dc20f189a371c33882fb062e2ade6fc8e07067255046388295156e033cbf2824f0cca377c22b85f92d7e14f46c24ab78c8a381c6e38da325b6297c498867b156e4cf46c243178f22098cc1342fb841e31346e386711c0e1fdc5d08ccd1bf234541a4871106720bec33d86e1267a599c3a48d850a4e54c46d180cf31062ba418b42fb8dfe1df417d4ccd9a2a1dc47038dc70efa2b0c037888f234e368cb7993a5317210f4a298dc88ce3381c3388ccc989b43dc6d0820f1b82505c62683f31742505c3b787c7123a46a496d99da989b60b436d86dd1ebe17ec626933d18c619ecc418a5f1b2d3136626987d3106093c6b18dfb88ba19926e4d4b10cf61e7c2be83a32b26463a6e0c7f7041d) (q (ReplayFast.packedGroup 6 0x2b1448c858b0b221c8c29686812da63e8c3dd8821053602ea263c45b04ce01bc6948c4107e61fe426385570d6b1b542fd88eb1be5155e2fd8de8898f1b54cbb87b71b522a245438db10efe1dbc33e92730f8e249449188e9118a22842c297850cc21c9c547978088b7131c22d8dab0e0a35646f69843156d116e263826700de1fe422d8d3516ae22746ad445b80de099c26387f932ee116c2ab936914be24b433e8a768aaf379c7068ab70aae53da22dc77d150629fc6d78d9d1b4e19f4a7b855f030224c4497892d11d2231445b92810bf2648c33086b50bde093c22d86ad07625d1cc4f839701de09ac09a88b30b8a4aea6c2c3493319340e18f9746898f099c33884c7175e17ec6a28d991bc60fcc3828a5f2ce219ec36d933d1af1131ecbb84c716ae361468144c78daa0fcc2fd8d9726d259c44988de51156117452f84c70cf64cf46bd4d978efa2a346cd4d8594be19f424846718ff201ba133c06f04ce19c46c0cdd71aef17ec6df46718ce236f46ca8dcf1a7a060425787f91ba61dd4a7b8d63925e24b445092810bde17e42ae874f275666d2338c6711a9f17ec6dc46718ce234c62fd8d368ce319c436a83f313fe345c37c87912962098c33d85fb1b7649cc18f98272e3a64bcc3346718daa0fcc4ff86711a2f17ec657467184c652cc338426784ce01ba572c71704be19e2338c5df0ce12aee6909167175d1f5e68595cb198512462fd8d4684cf1fe413384910fae36cc6af8e131bea1bec0c084af156e233446892e715ca550463f47d78fae29043c8834f2cfe609cc17814304c2096c6a485f91a2e34b23ebc77d042e2aec6989369126224b44349281156e37b43c8982704c6093c1d88361042e330c20982970fae238418f8d39b0fe10b2698cdab0f22609c1d886f9049e098c655841324d224c4434924f11c20c7c8ee8c56957736bc9b4892d14ef4a0455b8df0926b347cae58cd68923099c3fc84911b66357c6918e1533121dc41a487791bea157c0c089348923085c3dc877d0922290469a8ce31ab61c143b887cf1a9224bc496855f095e22849408c270bde17e40d38d2d14ee09848e393ab2b1629ce3798a7294ef338c3b8879114823be453b83b7077222249564a7787320e5c1a395931c66241a49ac935156d124653b8dab0e0a124253bc6f909231df410b87cf125e24b494086b5156e342cae5849119851ad63be87b919ee36746d787710692157c0c086b484cf1fe41338a77157534a62fd8dee957717ec55d8791069e59fcc13982f0286098412d86031afe345e444910f255930fe9ae840918d529de53b85fb1a8e0d3c1d88d450daa1be4b3883e707f60e141258c3e9a0717ec6974a778efa0fcc53b8baf0ede17ec6cc87052a961b74639d54118c929de1f986d513fe17ec53b9369125a201418b89f494ef0c5c65242678ff2099c53b8c418bf6352a53bc7f904ce085c3c884910bf60fcc6868def198a1dcc1a486d51dd20a5c491880910ea05e468683490ee62aec1f98c410c6a180c6bf8a771e4931060fb81f92b2656ec751426798e617ec1338d451882351a639c2170bf60fcc3be8c7118c61246b7991a72e3a009401482ef087a5dd4207986701661afc248886c98e30fccae589ff0daa341a631ccbf1982310636a867f8df259c2133c3f902570fcc66e406f82565674107806f02562e143f387e1173e2ddc5c884af0abe2e8c1338b9d0fca2e84c38876f11ca4a044028c4084cf2e7c5d18b770df62e444b58789299a099c5d085f70d5219fc5b34c418bde653c0bc92468cff2e8c9679543165a2c54105868c84cf0d5c133954e80df04ac3f3812b0fc2083c0378b850cfe04aa475d871115e57f233fcb9f17461b545ce8b770df62d544b489650fca2e843b798710cfa4e64472925111d217142e1880511f6245cb3987290e4e63acbc0406f82561f841078ba302562e443c4806f0fca2e842fb8b670cfe2304596467f97461dbc5cf8b770cfe308c5d186fb162a5204346c3212a3e49ca33fcba3173e2d544b58b431d7259cc1a4892310ea29dc79291c708aa3e34a5a93550b01083e10787e102551246bcf9387231d083e10787e70255099e95092af0f121242107d32704ce083c346867f1bf22e840958ddf1b8e157c3bc959d0f1a0d5c6d1987108ba23944759281117631042c88179026a38bc8d7467f8d1a099c5d0812b0cfe083a50cc32124e519fe36a876f2b3a19fc3e385fb07ce0fec93f8c628d1b04ac346820e902b1bac688468d8f124abc1ab92a123ea1246248868d21b11aa69d8927d27811a36a66826103da0e82107c20f02561a346a982671742377c0c08dff1586371c3e0959d0f1a368c62086fb095e233446888e925ce61c45728df918e21c4cc1294cd041a39a4c138d8503e207b4130966f21b11a36107812b04ce1a3499386d517421dbcace878d2ec239a4c1381f104c62aac8af87c70cff2494474867e8d1b099c107812b0d1a0fcc203468d97421dbc99386d519be1f1c49288e90f1a0d3c984959d0f8239a4c13867f0e266094a66826103da07c486c85fb118a365c1068d772a3e59bc9ae8c628cff17ec6b142f18fca2e82107c12b04ce2e8475c82f1264e3ae4095959d0cfe04acace8eb900de1dbcca7911f1246083c45096f3234e15a49d28dc90ef23d7a178cba12b3a4c9c178867f9b8e) (ReplayFast.packedGroup 6 0x1be46ce8d9b3026314a133c06f046e550c3fc87fb0cd64ec49f89591052205e451b86810abe099c46484af0bde233446788c512664da42fd8e1318fe336cca88d90919323241fd8dab12a236ca464cc5512a23162133c9ed12a223242fd8c7f04ce3642464c5fb1b651a06340888f11924da46fa83fb18d5232649888c5119231a46618d7d32a237b2464c3fb0c06312a447cd9d07f6314a340ca8f195a2a1c44e989d0efa35849b4954b2ce224c43a68abf1af519ae03782372a861fec10b866b2fd61a0495a886d2f7605b4a814681aa865fac3fd83e70d02223c53f92d711d51a06210842307ce085c3fc87fb11961a0446486f912a249d42fd893111d217e44ea8d6b30e2362475295932b0d232e547989d11962a24c808a828cd701bc11b866b11ce28da55dcd0107ea317a473c1790ff6239c4f689510d0317ec34049518df22542473d5852a865c2c0c6818b0ff6085c47393df313a2aec3be86f90f9e24c42b888c523fe47ec03b8063085a0934016831f0e5219ecc2a4abb9bea2a4c63548e7aa861fe43fd8a8f11ce2a266fa86031afd239e8db8a828cd708dc0bc806f2a861fe43fd83e7084610841ed866b03da07bc51b8abb13da17ec4738a89195a25443404abb95762ebc6328ded1bde60546cc4abbb13a561c4654a898e2e0c62335c23707b6108c1f3806f2a8605e43fc87fb0cd628dc54489ed151217ec47394e5195a254463f8d911b66099e1338cda95132a24547cbaf18ca37b46f78d990ef21dbc36e89d69513627446594e515062a1e6628d9f1afe099c6354a83913a62743be86f92ce2552c3b98d088cd708dc037866b146f28dc4474a7f8bf6373a51bc5fb0bf235ca475c5fb1b2a32dc6b9826718bd223e6de86031add19ae10b9725084606340c581792a861fe43fd888f11d619ac4f6c5fb1b56384c38289508cd70f6c0bc85fb11ce538cac590d9005a3fac335985491cf65dc4a88e0f1b2236cc70a84ad11cd25462af92751cf63582475c8eb1af2180c6f648eb87b60f9cc4e972d119765dc465877f1089232ecbb8845119637d46ce8a371af9232e46586b51b3d232e5468d97146e35ea464c5fb0bf2362a447c217111e550cb85933a913b31a46618d9d04ce35f2447d59323fe01c4bec48478af6569c0bb48459bca37a468299731bcd0afe36c832105260afa404c92d035a23223ffc64520691d4e37d8df31baa31f40c084af251a2ada11bc06f0fe608da133c52b1c05092e14b84130ea508de11b824b00de099c6a485f926ea34b2125c2672b3a01bc133823704951c8e0fd81f902865dc2343d74526ca25441e846619c2a383c33e8e128ac70fac1f78c3a8497092c30882173102607cb9298e905de0464891888f2009092e9ba824a87a311accf688ea84971fe435b8687042e27543fd85630d024d1c9a4841303020a5c3309269076224b48de8e1107a20f9c2fc8ca9049631422b1cdf51bda379c3848d7d0ac6104c36b867d06c20ec4ccc831f064234e2343c6870d6f330c352c5f919411a1e4ea885b0ac61984340c5f91b2119863ba95cb0bf233b22b1cdf51b7a342c3be95ca846f099cace823686e31dbc3ce42378d0208dc133837100dd15863c8872286e317ec30193751a4d0a6e3bb86f70cfa5e14330824f08ae211211bc67100de099c11b806f042e158414d8d771a520dc436a83f30ac6198c3b7994f124a248c46288a10bf637a433e8c3f253d198e2fd8df28ac71bf41f987b70ac61dbcca789230bf637a43318d0c8ac70fcc55d8d211be624741a4818123ce5ffa14dc29b1a9e0fcc36a89ff1a2d0a6e1f9877d0bf60a6c65f97f318e631c214dc6d513fe0a6a2b0c611042e5c94c40981f05de04646c1429b8efa2a346604237846e34a43c8872305360dc62fd8cc48537216c1f999810dfa0a5c36a87150c22085cb928773069220240bc81f903ee031414d99ed071e11aca2e429b8196184410b9725119623aca2590d8846f216c3c88723113a08dc6598baf19fa0a663ba95ca846f216c3c8872307e61b5437c89ff196a27b44fa89ef190632bc3b7877512460d240c088751142202435b829505360a64352855d0ac2158c3ff884711960e8c3cf83710d0e08da465c7910c22085cb9288cb097612f48ea907f0286098489148cb8c22085cb928a7711d6232a53bc7152f4a146c33d852732c923ae06280cb0f2211c423593a920fe096c03e48cb90b61c5410b861123ca07e429091ff0c7615ea42dc7910c22085cb92834f304e59fcc17826104b6216a44ec77d0f221c8c44e85fb18e232fa44ec7910e460fcc36a86f913fe17ecb388cc090b70aec0a1912325f51c8ec85888e8d031fec037426780de1fec1334591a38e4eac1208a728a631dd4a1f445b915e61c222cd20908f9099e03787e908b6099c6c042518c8a1edc36a876f0cfa1ddcca79273124a248c47488c511425e1433087272f021e7413584590a6213b40b0880b0d76216c14b829904a1099e22d826700de16446ca8d3d1b9a4d246de8181095e1a046e98d6331711a0669e92db1b7a12bc0c0892d250217bc2fc855d336a177c646459188b6099c03787f91a6250546a783f30aaf17ec6dd84c78ede5514ca7445b84ce070c22d84c71c1e36cc5738d5f1c2637d4296c45d0e021dfc322855f095e2adc46688cb115623a445b84f909e2))) (q (ReplayFast.packedGroup 6 0x1fecaa187f9199a07f49a382bb013e17e49ba8d8a813f027c6808d1f1912346c61d98410cfa11ea04fd347269213ac19a8a9d1532374c65b8abb18be37343b886d905260c84322867d12ee548447d88f9074a0e9c92888a110c223c4481879d057e12cc243845f013e594219ac5f9066a4dd46504335b08217e449888c5066a0f4436c83212e8e4dd46c443d1a6ea314219ad3751b1d0aee6de8ded1be2342c6618de718d21dc433e83f526ba0cd447d875d0b0907f666687f903fa2ebc68e8cd50eea0f44383925a83fb184410b972506ae1e44c1781fd0cf63334aa182bb1a02322461d984108f749c49ae42bb999a1fe4aa1847b1ba632dc62f8775057511ee30882172e4a0d5c3c8982f03fa19ec66687f92a861df4c208931125e231445083d119ae4d7463d43d18ee2239a15dc77105750cd619086fd0db21dc43bc95210e5223ec47c83352ecd0d9669187f91c2a1dc46eb87791bea157c9a687fb1c26333466d86fd2a86232463f86d906420aec3308e0f0e52548432288f911ee204419ac86106ca0dba15dc3570c22085cb92879111ce60bc48b81fd118a232a015c02b08f5097e037823704ce1fec19a95430ff2097c5d793df0ede1dd43ec89231142239c15d85fb0aae341a12fc06f046e099c3fc95430ff60cd412f87ab111e653c49188a10bf6550c44787ab1b7633e43ba88e70576155a12fc06f046e099c3fd83350ff2550c3be825f0bf619ac15d8557151a342215dc611042e5c9415d43358ce208dc03782670c22085cb9283572a860cd42b08791305e07f433d83d1197237446ea888f18c21bf450c43d1846e550c037826704be2ebc9ef876f0ef223ac3ec4335846e01bc30882172e4a254415dd5f3019e498438e8d83066a479425d82bb0a41097e133823700de097c1e84557999e1c24931855692a308dc2fd87b71b7e37bc6f98de91a1a33143b786f70cfa0fe4774927312460c842c28c6b068e50623ecc76f0f8e17ec36e8c648f571dbc3b98cfe8d0f17ec6dd425f8c22085cb9295f3019e1eacb88825f031a1f6423891e887a301bc13382372a861a1c2fd83d091d7248c45088e78c22085cb92871506ae1e44c1781fd0cf61e7c1d183990736096c130866d0286233e15d999687a319ac36a876f0f8e248c4508925118a1de430882172e4a1c541ab8791305e07f433d879f07a20e8c66283990736627c130866d0286149cccb43d18c22085cb9283570f2260bc0fe867b0daa1dbc3e38925118a1bf49ae83d083fb1e4495097a52c322334235825b0316050c0fe43d18c22085cb928c35119e49dc0fc86cf018a0f4453b48cfa5421b543b787c71246228449288c50ef2184410b97250316233433d97a2919b1e44bd2961908e24c6a343c5fb0c22085cb9287151982342477489252652550c633985d0d0e35ea133c06f0fd2099a447c3f907f630ca404c6dd24991d663c892ce8d1b1c0422e88ab11d213e4afb8c0e8aaf47148b38c648aa7177c8e38455159d112eb7f825d059a478c1894267846e01bc10b87fb0ff2550c133855327620ffc9f89591055a0aacabb817908961a342fd8557095e1d646e78baf1c26157c9b598b88eb312bc9a688091ba6317c6eb8cb70db253dc498892d0eb24932404c4af0abe17bc40488cd18fe2bac4738cda8aaf155c6d5468da7620aac156829127e217ec3468dcf175e384c6d5855f1cf662e2346c557095e1a346e98c5f1bae32dc36c94f7126224b45598759a5021d62346c4af0abe17bc46688cf265224ccc208c7f15d6336c36c8321057a00b411895828aaf32b46ca8db3150a315c65598770db20c8447b872b0a4e4aca225d3b105560ab49f887fb0aae223c2258c691bea23ac6f6444b87f631ac6328c5b13a61b549b4802d126223148e5844b0cf6271cc8d4557a7620aac15693f107fe1fe43fd868d0aae31a46fa8d9d11d736f455a8cc326d224c4473c8c52396232e33d935c8d1b2a3c6dc4557995a232c34688e718b62a2c6dd8557195d1a366f98c6b0d1a3312473c6d526d2318c49896712652319c55882bf02ee026c319968c9197366c5368c53194a155e19092730cf6472a2a9c06f046e099caa187f90ff6155c2a993df0bf6211425788c910122aea464cd2307ea31fa404c55f10126102422ccf707ea315a2a9c06f046e085c3fd87f92a86099c2ab88450bf6375c6e98dcf1a02317c37c87750ee21b64a7b8931125e2314450933d238e205433d958b2b0a652c9ae97a30846154c65b48458ff6157c2fd88451c2636ac2579369125a4a044654845a69a17ec2af87f9042e21146d98c7f1c2a12bc46488cd0bde309c0bc81ab11ce4b5c66d48e786422b6472884231ca9232663f86d90df64ca447488c530e2383c52288c919b521162af877d308224bc4969281108a12bc465c5ef02f2652c40a484591421bac3fc8daf19ee1dc48e38d112756562cac2835d0ec61ad621083988aaf155c3358c6907ea342a335c3fb07f230d22abc66b19f236f46c98dbf18b636e48b385570daa1bec4928db7118a1ad44648d168d6b459c49288c50d03547c9ae466b951e19ac6fa8d9f1a1a31ac35a86d50df6459c4228925118a547c9ae88c9198919ae37c866b26d224c4496932911d22314402868118d237c436c9871108a291466188c9854e4b7a340c6f90daa3ba4b388d088cd7) (q (ReplayFast.packedGroup 6 0x5b8cab697b90f1663a417786612e6a2832340d1331ee519ae84e8ffb03463c0a2e0cfdf1dde068c844454f8512137637597a0853305ac9be420d89ba16020fec7112fc5053e2a7820d029e1fcc107414f841a1fb40fe866b041a189c3f681fd029e17043f096eb081a100c21286e30bea364c6dc8cf918b636fc14c86d929ee24c446088c531a636da2e0c1fd064f17fc11ec5f51add07f611e8327041a1fb446f81fc847b08343f8820d0fc207f42df820d0fda08f40a7880d0c4e18743404327841a1f8419344b1a01606cc87e43278a9e08343f6823d10222ebc19394291aba571c3a94327847a07f42a7820d0fda20445d7852f0df6189c0a7861d03861df43e789310bea216cb75880d0846103420184250b7616f42e09a2118ce274c1948327096223046f2485b8bea20862ff8d7a902307f4313814f0c3a153c10687ed047a16fc4068681926a17d4340480d83fa189c0a7861d041a1fb4b75840d080610943718a5322063e340d081b323d647fc80746e38dde187418d8a1b32e23504089972b032d1a062df85ff0ef2189c2a88d790a5e468446c868103664032340c16f0aee1cb49c8454f8fe20832133cee1037a3f1a11ec23d0fc2083211ec1fd0bea053c678820d047a1fb40fe814f0bfe571c3f882670a9e367c6cd8d990efa1dc437142679ada35a46928d670efa1dc42df82668a9f16fc6cd4267ab96610464c892f0dd2619c45095531ac908f6a14820d91ce053c42d823d029e20442a782670bea1f943408267041a64841338df11bce1dc42df9398841b1f0438987890fce37b46f882250b7e1dc43bc852f1a924d3c10686311eca0684375933d08aa5dac33d85791c9615746c2420d91ba236c10688a1143235f2340c2670fca17d46f887710b7e1a046f3939932411a063b88789299a1f9c6f686fb0a5e550c9678c6919860fd436c8321113a1cac27bc68111f512c618f88e91156117460784b109ee01141278821016e0bd44068313140112c647488ab08ba303c27884f70962583a408c14f102108f611e88e78a9e053c4738266847b053c133823d0a9e25da42dc85b04cd1a064508a18847b053c13386810a9e08f44089369125e22842fa89ed1be21dc450cd51f25d527b62fa85ff1af925de2fa8dbc92a3104c9a998ae922b14bc27a47d9acda480211ec14f04ce1a0442d8267047a245440887d912a2547c52f49518bea379a3ecc7d904cd245613393af0fb12046cd482668d03053c2ab82668a9f053c11ec60104cd053eace88110d02053c2a787f10479223e3dc870705264a1211ec1fd12ee07f411e888f0dde64f42fa8299019e1584465cae9343a46ca447c23d03fa50a433585f51b720a646b785611b6e19f4560466b8bea36ea11ec1fd18c250a46e888cb1a7e0d2414a8dbf03020f4c44688c50bfe08f46ba454f83fa053c42d423d98c24cf440a91c70cf608f49ae9a1d1971053e0fe88110cd6153c0a785ff0bea33a461a87f113da341a0a7c681102219ac2a787f103fa17fc2fa888f28521df40a788eb12a25bac067871d08460c641528814829f50a42fa85ff1a4e1ba4b4b95cb0846053c2b097e52b165c4a447cd7b0fe22ebc447984091d71dc42df877d0dc71b8cc20459f9142167a447c931118a1be463386d911e1153e0fe88eb102219ac0fe877d0a9e3d9430085f518d2223c4f69708911f14f444780cf06723f742b097e508ae686c6f3454f8d02204433581fd0c4e1f0c7b286010bea31a44f697090e1e3b04568933f2f9614f437296a13206145448a93b72c2658e4ac498bf0cda0c6c2a749ed8df2610436c8931118a23c24f1c6010bea37c24e3c3f3185d19ae408868103fa271c33589e30bea34324f1c1fd0bea37ccb7584232a0e31ac3b8951f25d6245c462935d13c633124e3c1fd126b17fc2fa8d7e9197632c624481191961fc44e388cb0e1e1a040fe833f310620447e5867b251224d44bb85f5053124d6475877d126a1dc4975890f23521f3c3839902926b1df449a85f313a7351cae58cc0938f232c3f8866a92ef17d467c42999a6e32bc14c8dba92a33514ae58cbe926b24d46ad48cbab8e1a040fe86270ff91a063fb87ed0d0207f442dc62733251c268a7911106d63f92340c85b0e12232c0fe8681019e2ba4d0e91c68d031fb4b8487ed11d661044968805126223143f68ee90bea31a43408cc291e34cf4aa6937291971c243f681fd2e1207f43f688cb11d71804473c5f51a15232e0fe9841125a2014c4187ed2a861df477485f50fad232622a91c705b25bea447ccc32b9635222b1c8610ac6338a430c3f507d60fe4623485b8fda20460fe87d98c4e4e823ebc7d71a911eae2dd92368d47232454983f91879114635184508e131fb433546718d46565424f87b48cd7155c0fe466185de570c0cb8143020d155e30085f51be914862af99be897710f423f44b38166636c05a447ba97e0e6a22fc02310290f461e881b703423b121e8d06f03563b5219ac335036e06847634335866a41c21d2c3a5036606847d443a5a0e2069c7de4365b1be06cc0db8eaa866b06ac76b41fd80de1fcc0fe42bb83ee097eac98ea283fb027cace8266813f01bc1338237013e0d44308821727620ffc9f894192e4a1b0c15682ab0ff255dc01683b110b61fec21695ed089a58fa04fc06f04ce08dc12f934d06ca) (ReplayFast.packedGroup 6 0x5ab4b0999c12e811986b8d827d0d2a4e6a2b6c1050fe2053cab68149020a1ecc0f798e90cc21e8c210840f072e38dc37392f90ada5c6a3d1cad90ae119863d981ef020a053cab687932ee2198497b86cd293d19860a7956d0f261ecc0448661076e0e8c0a49771023e38bc177801b141a15bcc7481050fee185c30686e304ca1a54385980901fa274cb8586e50e9219ecb6389870b7666ac2ab8ba121ee1e8ca2998b893a7053cab687b331d21e4c0448661076e0bbcbb8801b141a09940828149023e38bc34a98090c1a24d605582c68f67053c30b860d2ada1e4c0a481050dc607ccc2487b31d460aec210840f1c5e0e5c71b97bf0dce1dac1ac835b33be01c44c382c702ee032445f47b3829e05240f98793020a5894b0480f12b761b94388884704ba0a743d984211c6e28123d9d8491f7e1ecc99e44d5926a3f6221bc4d5086d271e2cc99e892773bf40de8ff289071084214857088c710c4241960108c523ee0db81b31d2d239e07e9474832b564c0ca48dda9a213948f083e4913b1cd43d2408584ee02147648faa8faf4be49db92f6810b06ac0428e9c8aaf278c30085f50aae1dd43eb456d8e1615b244cc2f311b9212e9188986908f0c4cc3e960890071e4c477415982c205647fc454781c203bc7c2449d82b2127209dc8032bd620a488d813b0a8e3cba3d9d9f30859176e01a8ff48bb31f0cbe7456d8f2655b4bb5454785ee4dea250c42b084607dcac9886c893b054c7cf4495a07e3f347ef95cd2295051616582df0da104160a2810502d604cc08a989b029d05160a78a6902890ff624d85b4878b00b490298fc878716c4027923a828b051408286e30ffa1094b4b4145842e041209fc13f0356069c755413f9d8e06f47d44105829e041409f81450786564c1e281f32076533a1e2d5932fea03dc54496cb1f1a1564099849d0ade15e21e1c145027e0414371814f1f7e3a8c07e83c30ba665c43fe8617081a5d4a1e1c105027e051475195ab0b01051609f814f0c1a0f0cc648fbe827f0414371814f027e0514ac991ff078a4f547c696eb0c2e06543fe43c59216053a0a2c13f020a1b8c0a785712e6203f424a84a1028a185c8fc94c332e20ff4033856d0ade151cbb84145829e1b8c09f81050ae25cc424a84a13412136407e83c532e2399c07e97312e4a151cbb88a87028a15bc545454790965062250c7852b8a1ff224ac60d0c760f16b928a76827f04140a7813f0ff20f14ac991ff032a185c7c643c5827e29a40a7413f820a1b8c0a783c30ffa100c09f959323fe044c7c681970c2e64aa09fc6e307861ff4201814f020a04fc21083c5092a185c2c98f9a8787053c08284210c76183450d413fb4125cc407e840d08025dc417781450ade04fc3fe87850ba616d48fc85b2827f183431d853b0a8e16c44e38478820b053c08283c3027e0aec7df959303e660ac47d413f878604140a78427027e55fcc4584a10bb61764c4944a1878604fcabf8571020a622c16b8ac10dc667ea09fc105084e0f0c56086e3029e04fc2b8959323fe159cb4b87fd0f0a065447a87b50c2e12842bc413f820a109c1e1814f01f65ad4044948d058a0cec56787b3027e044c44c9585108d04fe3c287b307fa04fc860979524b11ece3b5856f11390f0e2118105878604142b88ad9057724ec3d98ed8820b0f0c56086e3029e041447385d32afe05bc3fe81330f7e045490c82ba91cf1084473814f0ace15e408295930f0a16d40ca8617242648c2473c1052b262b04371814f0ffa10843df87c90806159c2bc88e703e660ac3c997bf072e261c03888bf2be252c491848e78ace15e4ac98113032e274cc95410587862b04371814f1d460f142e987fd08421f2420185d10baa12540f781ed020a57749438396892b3a8c1778ac4878b4f6c0a743c395821b8c0a78a9d11ce3efc61387fd0ba6053c56086e311ce2a747df95930ace309c3fe87850b6a15e424a842d07860f14a3181f2984f5bacae284b292ef41d40d38fc091cf2a740a78977081a58244734977953a2b04371814f0ffa29a4ac981f312ee589254eca9d029e2b3c5348ad9a3f610b2567cac10dc61ff454e95c515821b8c3fe8a9d15192b16547814e9583053c3068abf8b9e190a55dc4231f7d2ac60d981a11f5d2a760a7842129464962018c03100663ee254cc0f715112a4e1778a8f82921e4c8ea4861ae4a05243c98860951b5bacb854a8783f607e40a2977095074f0c1a24a7fa0b219b44b3415782ae5e245414a6daf1229fa4e3c5b1009e1e3c54381f690c364ac5364563806200cc7e845198ac621844e3415f82be146250dc79314352a2e2dc8a898a0a204253bc79314ed2a1e0448a6c950b05240ca4a83a1be29fe0ac815d1f8d29de044956d14db63a491d8145032d29162ed85d900f928de02180411e5d1a6e34c869a94370524a2a92589403426c78081a31ff127b67cf901903463afa4e9c1ed0c2e18343c9956d072e261cbb5866f246125de84f960891f7582419895ba91cf05240f948dfa22e3f4c1b38fe891bb0bdc7b448dba1323fdc0d18efe844f089cb6748d9ab263efa460c56730e65ed244ec08907ba065a407c48f101d216e2e7929c9023125c2ac480da122069c7f346e3829e1b8c3a9c6192b3a5ee49d681490f1610a492c97bf0ed643ec2bf46e38c325c940a4992b03ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59408d47c981b2636c06b470b8b821c9476645999f0641440e890968b273b2475681ab1f5506f67598fc3037a3b721dec1b31d41057e0af83bd3402437a138c27704e244522bfc113152d08ae1158be48a27026411245118ace5a1a23dc07926a911be86c856c84bf097c76781b720f5097e0d081ab1dc108b6379853f2eb508ae0c08c06818302141158429018218843f087db045a02144ec858108aa0b1a116c16b2b265efa115c085018218843f08193045a1084237822b1d46564c042840f0c421f743ed989704be5efc8c780710dda473a12fc0850c3e144420786210fba1f6cc4b83a129760b1a115c46f010a064c12f822a87430e84cb1446f810a030431087e1045a103c3ee9897028a4f94163411b8296009c08d953c874301dcbdf422d810a064c15d8085018218843ee98970c3e08b4b0495c90a226042116c08503262364115c085018218843f08085032611ba060c085032608b421293e3085610a41d085930b32165c2cd99a502e6018407c80f308f61f043f087dd0182598433c90630456144c55582e127d6547432787d88a2720549d040c180c202140c997bf0736658c091835901825a4c9d0447b845a02141d099a501e6040407c8597084a188c52c99fb0fe210da1d0c22d08520e843e0878b08f6168c042959302ca051ca48929d07311286c08958a88f718543c587c108f60e6c250929c88f71e2c3e0839b0ed616d4918829926890e8611684290856021495493e3084a188c23d87bf0fe2144c1d081651eae16ac2d4929301e615fc385928b0f6753bc550470b8d4e5f04932457fb03a4fac28f42af855e3bda1d0c22d08520e82289c7bf010a188c9f1940b01f23d5c10e80632766513c05786f127f6008c010808b247a200a23dc0850c4608b421492a927c61ff41d08f570b524a4c07998a7096a0b1a1d0c3a1253a11ea286c47530d90e86042816b043a04cc030870a845b02140c983a10afe3a8c3f087f10f7e1ecc20687c9045a166497e422d810a188c40685a70a26143423a85a126fa1b4411680772e3120362b395932d0d1ece2bf80850e7b064c15d457f810a0e843f08623032615fc61384210e7915feae38567010a502c3f087f11f7e4f6c2bf84230b2e166c04c95ab12722ebc5e18bd918322f8cb5f8c932be91cf6ae3959309661cc42cc85d52f7d1cc62b38c8c8e1700a4010810687430e842b3808503260aec751870b0ffa1f043c59633058e4bf47798f8d26fd1c2e3f38623086f5f2c16343a1810a064c21b84210742166c3d9861528f611ba1d0c437084202140c983a10ffa1854a3d8fbf2b2611be49c8246874310dc21084270ace02140c987e70c4623647df9387004e008408a844f015e02cc07e81fd0f260e8439897d12e6910de39e846f0fce10dc04c8556886f11bc3ee873d081e58cc3c587c105be0514b0984370b025e3cac98e2e848f091c280c5f50c023022237c73d081e108c04286230ffa11bc2cb89350ba2175438784230a021d04abe88472b92629cbc384b532b1140616f82d90ca911be3fe840f0ace11bc03980f125f21c2c04286232d0e169c23a88ee88df1ff404286230a021d04237870bab264f6a237c0850c461c2c24485670b6a145423792f9101a02bc011813b072d14062b385012b2615ea406c0a9020d1cf604281930e7a16642ea87b30f824df47df47b38baa165c04286230ffa1ecc07880fd2f0e271c7df47b39f7e15dc0998c292b611cf604281930e7a1e2c3f38615085a236407d85670b6a47e4042947b032624e43d990e7048d1ece042947b032624e475c85f517a91cf604281930c461ff446c842d0e860d0419c942710051cc63878fcb2d7212cc7df470b8e1e1d842d394ed33766562280c4890e1e3f2c05a80af0dce5ae401180210116140497187610b691b8e9fb818d00591a0644c86808d07159cb0393170b6519863ba93b90f4119366958d8d0826327a0d7d001035e43c22bec1490f2655b4c7483c2820f1e4c083456d88aa15f22b1cf8d0265155eb84932689431e3c14c449d98ce0c846604495834e3cea241c1a720ed05d60d78f14829f3f848a6836b221904163cd8ba0810b05d4042814f0856109c082956d152504160828085067e10ac0ba81f92c1212820bac175029e183408280850e7a1d1c39b87f10856108c15d857123fe044c03182c732521394a68983f23c20f72157c2af035206ec7d442af9d5606947634175810a10ac0a78617010a04142118339067e56ecb5a88d903e504fe09f81b5033e3aea09fcebd0352404a042c14f020a02143c981490426085421492592f7e570c1cb876b29e64e6cabe827d2ccd0216042814f2ada1e4c0a4813f2e4a07dc0fd992b05de63a443091fb141a48140ba82810b721264a318482827f02140a7956d0f2605240fb82ef23a904ee336997e810b15b4212856d03d2078c09d8429020a19340828721029e1e4c92c81491c6e0a640428359072e570cab682af0a31021609f9121010a1702157c6e725f21984170413b820a19342b6814f0f26183407c8429029238dc14c8397020a07a43eb81e32ada1c84371858303861fdc3d985192b1622749db82af146e20342b1870b0e621274889894b092a151c2ab813b17421a0cced47b3820a1b9c2b6814f0f2603e42149259029238dc14c8359072e570c0f487d70cc2) (q (ReplayFast.packedGroup 6 0x5fba44ec04d25f5226613b93328fb71dfc45c473d81c640aa397c48720d11b4e37592fe8bb364bc56f45abb1163efa2d0c6dd1421165e20a93d284e709cca43455b96ae2c5c1f88baa8aaf1dfccd642759092226c13a44df8c4e183411b448980ce01842ad43658fce05dc24481ed01020d4c26f8177091205240bb848903da0d9226fc177091207b404082ba891305dc04080c109121f0ca208a2527a112260bb80810e7a10dc1a9808102ee0304a208a25283510de08c8a96877b63dc060436581023efc1b2806d0aee0c6c30e870f185265621b2c4890c390d4ec598e41035a395a196d22119520e5c3c897dc858f064ca45922482ef020406081770672099e1d886e1195259fc1cb8791279508a60178ed2841b0ec46544177810267e4060415d8f2652642d1922081031094040408d8f1a4882040c08d018202041c191c6811b030420582c6810302343e080810182102c0bb82c70fce1f7410685130aad02360ae8423011905761a980c0811b099c0bb8081011a0574114960903e60304c7b813d20962b44bd593030af508a60bb826701021084046815d018207b4196415dac120304205970b016a02ccb6e80230ffa036c038807300ea030421092f7074a1c84b9c836131ee083c2f38a6d21da0574be682651131023604680c1045239a4a9781412bcd08a60bb808d0f8208a43ee93e524cd08a604682670102030405a807121ae39a2046c0c10762030420587fd04ce0204b048177011a08a431196a115a2625c70f82468453030404083ff152e0464114408d84ce0204b0480c108161ff405996dd011a188431198a70b2e4f6a1a9c40b0ff90cb6c7b8e372d421872040c32d01823a8c0f781ed010239a406040818842102c3fe872103860d942118080845308a4910432d81820ffc0c98ea284531e4c3104177818208a41bd838104ce0d4c36486cd0d865e9c3d29609065a1b3c26f96db02ee07cc2d587db0c3a529428f41778d861b2436687a50d9e5e9c26f8577276e0184b0981ed022667ac0bb422984ce0d4c9db80610d921b3436197a70f4a5824b09832d0d9e030420584df077a10dc3fe81f30fb65264c1394ef087208a401644378d9a1b0c36483533292099c3d286cf086e5e9a1dec6c30d921b3413383530f4a5e9cca4832d0182102c1de87fd0d861b3c21bc4df1f9e108432799dd01810f6eadf887a86a70cb41a986cf0d9a1b0c060840b077a3a8c1bd87db2db6139c16343bd83da39a21a9c0c10d9a102c3fe89df086e1872040c847266a0e2417b808104ee002ccd0432d84ce0cb49db807101820d4c86b826701820cb473483538d861b2436687a50d9e5e9c26f93b700c25824b0980c10c46147cb3e83530b410cb636680c1077a0cb41ebd4411cd10cb606083ff077a1b243618ea30fb65dca0aec277065a48ac1d4415382ba054a1dec6cd0182277c3104081871209dc99a872f1296211c19699a110de02044169037077a3af2133c409018303041ed91af04ce100c060426784ce0f6c8d780c084cf030404283d708421f6c95c826700e2579c8e642678182099c1ed8401276e49da1ebc0c108020f6c13387c3010a1ff444e994b12ae1764372862315a20f5c2d0c5a10c411766bf480b287b70f6c060840304ce2a34aa180c087b7099c04480c1010a0d5c1ed87fd0fb64a8c71791c3018202143e1949f29150f6e13380c12a865cc4b3b970b0f860214a7687e707b601cc31186211c6217621edc3db2d42188a133c267018246bc21282670182477c52c87c30da64ad443683df0eca0d7c9be93872a051b4e0608a5908061ff421086d313c52a4ec0e93eb24b929663f380c104ce29648d74a8b8dc25c3a0a9c15302c240c2544ca8903a607348384a89a04e072480b4a77a02a3ffc8124a5994b2564c0608a77150f0d5c3c98e2e94ef02143104a59884a278e1338ea293a7142498e493b99e60e6a422c097032117668db91c30f2646e4a4544fd908a0fe41fd8c3084cf099c2ec84fd018250a404280c10ffa10a449d49c7820247e249dd1c32572025604a92a289fb176413380c1138e46dc3f398e10fe2274c04280c1253a0f74a68893b037e070427e89e31d5d24ee49d84fd13c729642ff860113c52966a428417193a180c66549d3810a0304214958527c658443d149c7810a030413385d9085256149f192a925265b14cb687a3872e561c13245d9818250a406082670ae247ec2ec87fd0da7564c95c45d984ce15c48ff806300ee55fc8fd959301821f9c03687a30672561c4014267884a099a27ec9d30bfe18045f8426784ce47ecac989c70182100c95c87fc89af1b4c3928f0a84cf271c06084030ffa108c21087dd09ae099c846985284cf0e2406093350ffa02141ed884706320bdc133808509fa4f6c30f44fda6e60b1a26bc38901824cd43fe808507b65b14423831905ee099c2c080c109fa154426b84d10bb113f606083db0f8613f4b4182c684cf16ec13385131799099e99a88471296073cb08826693c7364420b8ca093a72fbc3018c10938f03041ed84030f8602143f386232d420b1a4a5c847266a073c0eb8f7091f70bdc423c8fb1d312036406884731c640a249ac18117c923667c8964b21e522667918f1d05e60bdc0cd8f4e90c340640e58f42908f07340e49018901b439482881c5212d1c2e38588da8fb3) (ReplayFast.packedGroup 6 0x2f860878be09437286cb4b4be1aada2d5250dcbe100de55b45f0806f16aa1fb43f8842117422e7c087809914352f863f082470fda2e845c887bf174a2f84b758b67095a304cb2c8b5528461054ab79435170a24b44ef95c5237a2d0ca948b149827304ca1d4be1974a0f9c91c8be0982750a40c94b29965250ecb2c4b299826091c3f08ba5214a105420b8b2916a9304e1238a9d28161efc56a94411d4530064e6944118b52fbe2b3952e97c3100c5aa4bd7b00203025e0d9270f8d091e12399e695f75c7c40a424795f6091c20196eb17dd091eae38be1048e1fb45d087e118261dd437c8afb17820a546768c01317a2f5cc9893c899db2bec5f7cbef0bf23002606d4ef0b2a5cba123cc0d15f61fc4123473ba54e1cea675c45d0fb5338e3c992df04c6469c38b9525055211cc82092b1028e50c2545c02d089a2a2a667c4ad0a4132ee3c886a6997301bc57d4cb391060eb2405c48f02c2202a656c3c7032531c61bd876c9047208c41f98ba984b0544a324b63810a1ad2015c49b027619b40154b39821a40da59bd81d27d6604259ac4a52af92cce08c94429663527cbb841e182260784a214a6fac4a52ecb0448ff82821e4c2ea85b291a729bc79b484b8c5e45da06ec0e501ba3d722e5c1610b952026149832105fd1b7e10d821900f902eebb48d4a801b2074429800d01751aae38e87172461146628c8b388c0b17842ee91508bd31edc4044565a56a4e14198976332850af636e8c992dda0af227cc04b269505c630c806e821f183430c8171021e1efc4ef8b30877b277c06041718c1a1e541de860d0c2e63dc5bb860d16862e4425798b912621c143ba810f0c1a185c3de81710d6a104c14b89e707ce5bac3f88b672c4215445cf86d7304505c6306896b021e186430b85670f7e1e4c3b6995b029213e40f4817105322ba49cd97d30ba2212a27cc35b09f22c5420683312dd610b41c585d889f325ac1a484af125a46f449888ab052a0fa41e9817903e602dc06484f908ae469cb498b9d16ce1b7c3dd410f8c1a185cc7b808516ee2ccc30698f7010a23fcc5c892d100a043c2b28ba3329e2e7a2b2c3c71d71043e30698f716661dd41e3808511fe2cd4c5c892d100a46f44978583166e2d8c97c80b70aca3ae40878b428acb02145d1410f869262e44968805237a24c4455892f0e0a1dd43de94fd23561abc35586ad07a6241c27c810f086617a42b288d30c092d8e3de8ccb190e32eca7e834907da1abc355989507a52cde1e385671d7262e44968805125e22843ba89e71a2a46ac9d58cea966b1c1404283c722161dd45d1956716292ccec7b8b3290271c0432284af0f7a1b7414a95b90bd2204a599c60d0c322cc60428ba491ff18343b7877111fe63dc68a48ff8ee218346598085168505c638b82630cea51748c7828f093623fc0b890c101e60c4a597c6f718d92cb6638809e919b5e9402788cc847b2cb46b987f304792cb6cd98b6296571dbc3ba97da964f10241ebc3d7284108f65b1823d1ae12c9620a83ed13a22a4448e892d23752c8e96d8df696431e14ab54b078822105c5af46b599562cd4ae38b27165a2cac35a8b330fda557a35ac6b5166232acab246b5964e2cb4595955f195a2cdc5938b2d165653dc49691bd12621be45919527160e3094b4b83e708162c841a483d30bda17c43ff8b25165e471c40a87912b160d6435a4cb58ace1e142e98a690eda16d41bd959299671efc4ef4cadaab632ae5959561164f4724595953b0ff22ccc2fb8b2526ea2c9cc5c892d100a32ac3fd8b3099572c8c612994f2ce60f9c1f88b2128262c1a60cc3b106592f0e60c8bc28fdf184c3f78bfc994b1fdc1b24a798ee60fb4b39834914f1327e5d28c9d8be22e6a64cc6dd0f8d32563be92750abe4b4a641cc831729324e25681790a41320e5d98aff24722d6263fc4af0a4131f65608b8f0ef22eda639c23127c131c604295cf046d31ae59185fb191d319e2fd8cc098c71d9c2bd47eb8df21faa630c90b046d317e15198e6802b67f400a4b399672685262dcfc91e4e071c7da4adfaed22d7c56f8d4a98b33c0c84e9055291243aa601cbf517f624646014c53a246644401640118c920042628d4b11725312e76581cd1d7531260be9722926b05f449a4c47811e5aaa622d7df11ed0cbe13b832f0759310607b936e987f05f40c08be6987b1b54c4f4c3b852e4d021e1c147078530d61278793263130cec7b808498631be437f8e08985f1f3c96d877d170d309e36a86db16d52ca696b8b2898330fcc1fd8c4498231c44c554bfd8c4e183404f474b87e645b43a587512b512fa61ff93d097cb070ccaa4be382fa5d7c6a44bd98dba1b6c5864b3996722c2c1f68b0897ab2d441f68b3e8dc756143714bcd882a105c64a4bc39ab60fbc63d439d869e0e7256fc17d17d12b663e193c126f92b4693780f51eed2b3e37b984493b733642088d5c910f21b44438ee50846276a26bd51b1e0e108c26b49db8e4a276a562cb5b08262cca560c77532192a863ba877d17f92a7654e901d20fa07547ae4a9da03a43c20d7c1af1e112a3637c870516f5041eae1810694eb0fb486245538de6154a125c70704952546383895088b3469422c4a6d8fd2416a52cc0492521295e0bc8fb6845b02ac1164a2586663f8a508c76314ad278e204974e92974dcc79248b994ea))) (q (ReplayFast.packedGroup 6 0x29ca3f7c0192c811f2e00c92148da7006436940ff803203fa381c01925d91a0600c92828c27006496e460f80324ac22d8c0192555156600c88888a3b0064b0242eb80320baa27cc01923d9137e00c927c8913006490243b5803247da1cec01923dd0c9e00c9150863b006489341998032448a0bbc019221d01f600c90d8805b00640164067803201f2031c0192171018631586291eb1013e76f8f10809b527c163404b909645d2024d1950c5e464200fd6a90321007637b867d159e5564393401b8db2202200cc9cd0fc20c743f781770032268404289cd143e1a4c20596eb064d00664e6804b0fe61fbc024804f0912018428e899d003e007400c801b009a200418e8085139a05dc349806308161fb453e85bf23425bac525406382ee65844e6404b873a05dc3f7804d063a012c03186930bea2ab2031c9cd0f8a250a025c31d010a27343f981770fde0c7403180670d260664025439d8912287c4ab404b80c212240278049009614bc1da88d283330e742f34061863a01844bd808480c306643f0817700c218820ccc7ef13760c740bb87ef00c218043494061863a0184032c08513c25a5426f4061a66205dc24487ef009a0c74031806100ca019c0cc84f9136224dc4d089bd255e183c50444f98c4e05dc18e8613165906663138177063a1f3459687ef063a06644ce89a70bf24dd44cd419982ee1f344564177809e006c00c804b0ab205dc2d88703032233ca0bbc5cf144e13e424487ef009a0c740318061009e006c00c8049009601940338177255e6374340819703e626c44da89af134e266433e8181215a25640cc4681995605de3f7804d00c6018403280670ffa1efc2ac89b5137a1a040bb89988d031dd43f7831d14ca2644ae589df13291566619831c8a1b1f0c4ef44f9863a018c0308c3304391226026806300c201940338983143e1564244821d0d0255cc4b995dc891327340268a1f13060184033855900360064244861703221432244c9cd009a287c24486ef13061fbcb9284f9136202643e549839306287e3f989cc93071fbc50f831d13061a4a50fc9cd009a0c740428a1f317a122250fc0850c4e5a5411b4a09935e26744d3852d195626624e6c9cd0e0527f6aaa95fc939b273418e89e1042e5c924f0c61317f9273618e89cd158617d455a49cd863a18042fd8aa4930717d44d34973863a018c030804f0092087404293b12c8a56424a4c6fb04a11c0e3f7870313751fbe031806103861fbc10e89488fdf1fbc4a4c0190036070c0c889828fdf18e40e1804b0092006400d81910fde25244a9d0211e96075c82e4949863a05f40bd8a308fdf070c00c801b0322018418e806300360064ac891df026647c4b26441f83ae4082026c7fb009905de3c98952809b01340bb841f2b8507d6cea838682ef018c18e8061009a2524025821d010a007460c404d809a0c7400c801b02ee06446529724809b05dc00c801b009a06420bad10302ea403a026c62702ee1f9c02687c5063a027c00d80191f4105de18e8049009625cc04281f5073a1fbc0bb498b8dfe604a4b9c97313070124025893892e70134381c31d0bf6269a349c20f048d01363f886932a861f9c0268ae115d60124349996d14121c1c00e80652b860e8c1d88a1f049a1dc4bd49666809b1a4c02688fc8d2725244b987ed1412013c3498ad30e060c743f38aeb0ef6260c4dd839d0109260e5758a41063a0e7450f83eb27062ad24b9c9490fe22904504897313c21f9c4c19541143d260e5708aeb0eea572c18e49738fe225cc4bdc3b12b8525ce18e806100320ac48f88a4107de018c00d8133081e02140c7859292df1be4a7d496bb0822c8a4b1c7752dcd256eb9e893092b3185430c899c8c1f183c990495386ae4c224a6c3ed123d252602680493041250e3f987fb15ad06660258049009e14744ce89cd003600641e38198876b27f48cd439d809a012c3c383b507390c7600d8019063a25340cb8049009624e4c248942863b0c74a148982863b0c744a18049009625244a680a514c25f824a6c4292b85252618e806300c2669c18e89430092012c9988938863b0c744c5894912e625340bc89630be625ac10b97250c1a18444ad8c7f12b1253e3b9976c929b570c214984892931fec4b585f312c51a0603180610c12185c10e431d863a1f9c4b9431d8fca25ec957896f0dee1f1402680490d022534972871b06260c744a4831f054e613c636468180ca019c65589530daa018c030804d0092012c73495c3129e109c21083ed0d025872655c3570f1a4c22467c6dd13fe32aa3c7c6fb31491cee3ba95472b35175ea13928b05061e3c38a978b28964c3439d856f0bae233a68acd8f0be237c2688d65d03ed02c607e80b0853f1bcc14f86d09a13153c8e34d05869e55aa680c7071aa12a6e2d8856730ea4e7a527d9351536293a67fc71d24bd33e6102817b07d641f4212909c8e5309dc13d872899ef038c0748f3b28f63b0a679c7f30a1933c65ca85f116d533b682f81d11f2115d61f485748a1b1fc42864575960a2bc44a886b480d3584c034450d99da4f6cb4b87e10c46159c3f684250f7e02042109441143614342ba8b0515fa1e4c1cb824f32d515d649c85750a1218a45df4cedad2e1f84ab685d3013202045d795c728d22ecc57f97ed1631316e07999c69827433c7ba81c72115) (q (ReplayFast.packedGroup 6 0x23fc12b86828a6333ec3868ba516aa104c65c824715f214c44968a9131ee2d0a27ac70509e914ae1b7950926b912ae99e8b66849714ac582824b164626ac25586d711ef17dc5cd46d78a562c141258b23135612ac2fb8b970dae1ad447b8c3d0cf619f462848f791ee2e5a36bcb050a56092c59189ab095617dc5cb86d711ef23dc8d498b88daf17dc36b8c3d32a219ec58993f92a862d045168b52895712ac37d86d709822ee45da8b990eea60344b789311156231427a872715b21ad417b920715663a04743863527412b6633d867d15ed26ae3fc89aa831f0454a208a4f177e4dbc047807115b2063a591c7e91357092c26093a0880717544d5424bad2e1fcc3f684c114365d2c50d840d08061f8426087210aa20f9c58286fb0a562c8c30e84ab0df61b5c64f85f10f7262e45898b531262092c14a88c50d6a5de400c8b9296473a3c64f85f131722c4cc2b8b52960b66bc5bf87f316ee17c45ba452b960a14accd74b058a562dfc26087f32d6d2c0e5bf8c0f17552c06127949c95fb03fc5bb4af994362e8a57bd4b117552bd6a588b6894cb6094a5891a714ca158421e96f095db2bb45c287eb0fd22e3a576cafd0fd62bb2560c5610039278638386b48fd71fac5c487fb15e91fae00d8b85160227843f586b516a21b545ea89fe93c31fac35a8b5113c25504d068b8c8fd71fac5608b8a8fd71fac57b801b170a2be4580c7f317192be637c86d517aa59c257bc7eb16a21be44f09541171a2c44d07890387e259c23f5c7eb2a862c423f5d3f1167e240c5c686d50fd5240e48187f31709240e4818af695eb2e1400d8b890fe22e0c5c285f317192bb63f08b8e8dc755dc3714ac180361fe45c249e1803623ce3f98a1a8037006c49888f30d6a240c57e48f3803623cc5a88931118a1be4aa18b1106424d74c51867b267a08f2479cafd0826006c49888c510d21fb45c588f316221b6419088e126ba1e3cba3824f0cf62dcca4e8b8691e74eec576401bb20a2bd435a841316a2006c95086f9185e23cc56089e111f92bd600d86f9185e2bd457e4af792622bda57ac56116e662e457a490395f22e1c58088c511d21be43e686272a56240c11e845727762c4436c8b030e4e2dcc29384b52e6d2c0e36c98b5160319f457a4af99156006c37c8b830ac2469c5b984572a91006e00d8aed847a17c45c1401b95fa2bdc498801d0f9a2bb457c86b5082e21a49dd87911622006c181871516e52bfe20a85a095fb2e342f98b8295db1be46178931118a2e1c3f68b8b0cfa54ac11e86ef2dd6571ca8c840316222cfc5768b5095f32e3c38b8af7126223143df801d0df224aca5891a70f22098c5a8867b093654ac11e920f29762c445769827167d2bdea7b8af58fda2e2a579c7f9123d1596200856495e31824a8644b3b1e212ccc67406180c23e543168f5a86bf15ac1af876c95df14cc4b744dfa3861e4426f91cc95db60dc20a935295d712d49334ae98a5e1dec8d84ae38d6a323c57185f519212b8e63587f3192d2b862fa86b48fff157c3ff4ad785960e7a454c0850326633a2bac8a90ae92b4e78698cf024a3002567c141073925de968897695871c7419897268da3064c67c44bd854612f436842098c5e082255ac41532092ab6244843e850f09f414342e9a41a4f141744aa5b2fe0e5a025c04b21c10ece1d9824519512a2e3c9949894fb0ec4c1383970f265c02539c3f1052a0af2532c14928612986975945325b5292e3c69826948b2314bd14a4196e22d3458697f316dd28c608c802c944f2dbc3f08b708baf11d42eb4a1fa81a43540738ee294131b2436180f7239d2786130899a8d23174c2f6c169280d007600e8691160515d63839908854b0fa44f3401d803a571c576401d93c22bbca148af1069228242ba95c715da1fcc1238a09160a1fb4580801d15ea1c14c5c8931118a1fc457f86d90a5e1c9c33d867d29622bf200ec7f10e3a28248e087ed0fe6091c5828b010eea2784577877115e2571c576829507d20d243df8aff0db223cc498892f125a23a446288a1237a0f4c0bc86e900d217b436782a5143e2bf4b8c801d0cfa01cc57485092a564edc85e8af2943f469cb8284710c1d17b646286d914122c1437c87b925be2bf457c85ed124d2836a15944129fd27863f9840b13c25bac57949e195f217c4123469193c228343fc8a09160a2c043488afd0cfa2be42fb8af326ee4dd457b8a5f15e91a465808a1f15f21a442fb8af526ea2bca348caf914122c143ba876f0df21b542fb980d15e624c4497933d118a228433d868f0d221b7cbd14a1f943e2bcc2fb8af8943f278450f8a0926ea189250fcaf90bee4ddc5794a0d8ff62bfa504c7e116061fa44f0c2470be62be24e6c7c1164d26f60bb94ba803300646714605803218122c8c0190b211b7e00c86de9377006454549b580324e724d8c01918bd26be00c8c528dc70064371446f803211ba4d3c01920a5237600c88dc8d37006434d49a1803229121e2c0190789267600c939a8aa700642a9499b8032415a354c0190d51266600c9154932b00647e2469f80321a7a4c8c0192f5d01b600c806c930700648c1497b803267b24b9c0192e29256600c910892af006499649438032673249bc0192d25234e00c91e8915b0064936488980322b8a17dc01905f5212e00c92789013006450648018032) (ReplayFast.packedGroup 6 0x2e163fd8b778be605c25b9cb5516cf1fec0b84b55b36e1fc45a4460f8c1e1db25a8c7e902e21f84c2c48c98f7e5bac2a7c4b5267a471c464854f0e2a1922559cb6f04962ec247dc4890b6919e633c96f10ce90e2699a88fb07110bd689d915705ea3e3a4fbc40913ed0f5e3e083d68d471a8c9ac49db9566684a1bcc3792a21194607f8650904709f44ed40fb81f6208a532c34f14c901a6b548068968715cc8c0410b834a042a25bc4b7184108be117806e94131b34504435f8f860d7a596c1c51849271e31b89c6964f0d6cc0143a18f1a0e82225c359089522e624488b89647018c947484b82ee212a3d2c0fb2e7d0b2616487a485f703fc17d4b158bc617940334b058ce2562a57ed585236e1e8a57cc4530d3e606257bcaf717ba322c6724af795ba32042098bca95bb105420b8ae28a5b2ebc56e8d5b1c1a374c6d7852d1be1276e9e2822308a61a3cb1e48df91be446a49acbcd13b506ee8be900103763c22115c22b126a05ec6a34ad9a0aa42740e9917c95672acc1f983ef18f12ace62183fb1ab129d622a92ad0dd642042ac4a718812021250dd8f90ff927de10683b121a525a65f1896893570c2493749a39892623c6a2498b894e55f24b4cc3f1811259690f95369243580cadd48e384da08841b399c511c5208e3d289a3058a0e7a094c823025123fe02e80590b8d23b60e4801c915f590cac54887ac4a582437984d3058a580cafc95ba90b305dcbcd47efabde2164737470d810a3e9a341c7c122b514fe252853f00cd117e038813108be47c2324c6eb08aa420499e84b509ce4b2461480fd23e21294cc180230d4e1794b8781310b0101ae15a806a8a8b4c144764531abb255d205ec6490c8e02f2203c39533a9100ec3181b3037e43921f0c3092d650dee3b2837b26f90ef63c2937d07822c841bd842c84f33d4c0e481cf1e8109460b887c10fca0ef411785670f161f041289441080616ca128c22f02e21f943f394cd048e094417684072c660f84ae4931d01ae51344b38279110e10442a243e18f161f7c364822f02e21f943f0824704a2101c2b38a9d084a10ac9f192a907c2595c298851d0fde6452298c6c907c205c4c0e948122423d0c17b9088880f58cc2b3878b0f82064c93d93c1018253342989441080d14c62b394030b65101e0c98119032202241ab878b0ace064c9e080c10fbe1b241ee8425267509463f285312ec209443f38cc884a31e2c128840702e21f943f08ccb1aa64ff49f880c0880f1f94128878b02e2159c66f93fd01824f0420342518f1609443f287e119964ff4298c22f02e20bc63e0853084a308bc0b8825105e205c43e087950a6302041eb80c084a353343c593fd198e0bc437b878b27fa27ec4fb83f304a258cc653422f82e22fbc0424171807a08bc3c587c11a0a05c2117c22f0a622e7c01e822502e22be45c885f7190a2d9a117c03d00de1f041eb8170807b08bc5d28171007a2d5434198f713be00740c984151c8d1a0e1178ba5007a2d540378cb90c4212ae0c98415214908be117803d2cad08be0b8824731ee32e20b8c03d16aa2be42988b9f0daa286c75c81710d6a08bc4ff8ba4845f00f45aa81710d6a0a5c5a1834915f21dcc50d8eb90a622e7c36a84ab19721e2c53a822f178112ae01e8b5502e223fc35a417196862be42988b9f007a286c75c868322ce249446288e909561acc0b88b15053a1b543f292e51742093cbc292df17391a0e0b88b1515f22d0c01e8a1b1d7214c45cf8ba522ce2474b8e91a90e1912ae0b88b1515f22d0c01e8a1b1d722d542988b9f0daa12ac5d286f922ce24a449284152e3a091c65c8b9d15fa1eec5c844ab807a2d545a1834914363ae457c8531173e1b5453a9167123a479c25583cc82e300f45aa8b4315f214c45cf86d5052a1a0c5d288af0d6a29d43c68170915f22bc00e803d16aa23fe5a18af90a6228845cf48af8d062e943e08531173e01bcace878b04962d9c409c5670ef753d422a99e90af11a0e01e8b55052a2be45a18a1b1d7214c45cf86d50df2471457f88cf123a091c65c89b515fa2e44bbb8b9c895700f450d8eb90f1a08be01e8b550a622e7c57c896512d205c435a84110dfa091c65c959d2dc629c45bb8b9d04a22e820b8c03d27fa05c4b2c420b8f0a159c53493c12b2500f62988b9f14362be4aa18b15007a1ad437e83210d06070c3bd8ba132aa082c939867b045e12aa3bdc7e50d06070caa18b150a622e7c01e86b506421f0c50d8ba5082e23f41dd92c732aa562ca208b430416446c211814e8eb319ec490403daa862c5457c8531173e1b54153803d174a1be49f88b43238a249448e88c523524b7c386d2db173900f68db83e72a862c542988b9f15f25d8401e8759049e2e743f28ba10ede5e1436bc8af193114c629887e7174914c629881c314362be436b8b550fee2e8438684170d6a550ccaa892b162a082c4c58b9c8e1b2e8436b8b550e1a2d0ca1a8af9125a20148e296888e1b1b5c5aa8be50a611b5e29884150fee2e84a1a87f70a62105457c8ba10ede1dd436b892d237a2014637954116291b5e1e38a1b15f22d0c75c96f68a631fdc2984683aada32e2298c247197214c45f08ba08a6332e4ab682470a621ad45aa870d174a2e4465c8a1b15f21e4c0a489b531ee2bf45ce8b431d721dec3b9834910262c54c3e8a250ace)))) (q (q (ReplayFast.packedGroup 6 0x50c1ca8393235e0e3c17a810b2b2e095c1318b09133a0fbc4698281070e0cdc0fa96db33ae1c44a8c87fd246e2cd4b9d93a0866f1b14c304281ab2e093c09a8085162e564c140891b160a4be4cfd428195da6214140855d066d0a061408b5716be2d3c37f8cea866f0cdc28c87bf0ed90fbe131814900de0e4c1ca84973062207c9af847e85030cdc1e596f8821710ac0f381df042e052417a838f07260e540a1803503ca042c12d8261133a0fbc1c384070d1e0a0424c93a531de4e44c0c87fc8503526c33986bd0d8a0f7c14044078e2a0664235852487df021458b95930d6a208c7e6833705ee3e041b38f6682170e3c9e28ca9010a2c5cac986b51f9a0bdc19b96f91f02042c79342f5871e46bcbb094cd23461f849e296ad19522c5cac98519066d00d620380850762077c20380852b2210940f281e70856070c01a82f506262b8c7c7915722de45f489d8573001b038400683ef10d63fc2140d5190ff900d6203808506c210940f281e708560d3c1408387133a12041ca80348b7b13dc29f92ac880f052421281df080e46bc576440796aa10a421281e722de45f42de8395080d16f61b083692b264002203c1e71d122d54214821702e210940f2842b162e0d3c0fa8387232a16f401ace891f1e455c8b784072db601040708277232a462c01a93fe96ab07940f3842b06260bd435a4b518e3a01a25a5d57b0f0e682c3da4b49a07243fa124c24915f2019a179d16b1ede0bcc7bc4653889a194a5a2c2ad00590a06140827d07092cfe0c58b709643007435a91c3160d1e063b08b210f0201b259ec5f5048d2cde2fd801c9633180400e4a9b81c209dc54d4b17810a2bca588c36928362bca587c2a931ca5b2418c4b0986b2605a54dc2f727111cde3c9945507351a4eb7789728c6f18dc98a463d853a0b9c35f8b3685d70a24175457384ee09b489a45378a6e42c21efc76d0ae61ed208ad1fb270e04541ef4453820218f2193c33f0fee10ac21187fb0e6e1f9c3a385ab06ca2c24349806d064e0214ac9824715aa2a6c0899144864f10ac19f84230ff61f9c349806d0b5604c49cf8453064d1a4e3fb87fb0fce2c242158365067e108c2d587f102de286404f86932e022b5408982c723fd2c2621587f70ff60d9419f84230b561d1c1a18a5302de2ba657c8326943317542e883268093012487849b1b17a1ff24d3c19f003923ce54e81f900390f0e01080270f260f0a475c1492a72021233cc79324a913de99e84550dd64ab427384a52985113e33c818b09ee113c3f08b1e8cf3113c3f48b1e889f113c58c818b0cf22c74d07933d0cf6117c58d85d7275e2c3c58b85f314be05c49bb8b1088bf4cf433d91c708aa1be43ba94f70ede24c449788c511421c9c3ce93ab0a4e16ec2b592ad09c216040bb845f048604ca445c5f3031519e633c8b17275e2c6c4458771317a2bca445c44f163219e458b93af163653dc49788a10eea4cf433d93ab0f3a159c7c388f28cf34cf433d91c708aa113c32e8649223a2c3c9cf8a5f162113de5bb8b1c889f2d9c0c585f30fe22c72171cb5b07e22ed20c5c18b173223ac3f08b9a844f562c33c418b91d62e6c3e0818b1706159c3c58d05044d062e0c58b95089e2e5c3b788eb17362c4c36c82e30d6a26c4ace87e916ea05c427b89a685c72c4c0c58b95089e2e5c4758b9b11160fc41fb82e316a5222e19082930ede222c15e49b193625c7c9f888149363113c5cb818b172a1dbc4758b9b16261b645a983f10f8e248c4508a1912071fa40b848eb889e2e5c0c58b95162626c45c188eb17321dbc37c87750db2552c48183f116a523aec5e87f315e623ac0b849b1972a26c45cc96eb0fe6026439849b18f9a1f149bb87fc92071dbc37c87750db21f3caa5893107ee2314579933d27e219ec22cd35d0d69113e589818b172a1b642eb8b750fca2e6c3fc8171275e4cf45c9867b15d1062e227999516261b745ba87e717361c140c58af307ee1fdcb388b968317062c3fb8b9683172dd43f38b9b0e0a2c4c36e86e5120659c41f383f116a656143e191af32aa137c924818b2d52116449b49038dba2e6c286890316a5269ea8f98b4844f11548e3822720c50b8ec008af2848b218c37993b5048a0a8c4d8812f134d091637993b505c60b9c12280a9015601f43814af38fea2bcc464cb0916922dcc5a286d5167e2cec2f48b511696232459e87050eea62e43b79671125e14645a0c8a10b212cfe9628b098fe61fd63fa8b5502e11fd60b88b41306a23245a2824b167605c459e8b5116961fb448f98b92b8e24c458488c531824cf22f4cb8906ae2d043fa8b4516a22d2c4648b3d170a247c2f486b5054e1f0c2578b21167e14840bc83e48feb2e1448f8b410fea2dda5c2cb4128522d245c88b8516892e464648b3d16a22d2c3ba942916921dbcc06892d100a17a435a9755329d2e1e2f881708bd32e44a148b49168217cc0b88b870bee2cec4648b3d095e2d445a5980d126224b440291df161217a436e874d0f8e0f9cac2881497232d040bc9429169217dc59d85f302e22e445a88b4b1682232459e84af0a424ddc59f45d7a75e192223ac4750bae5b2a5c8c7fb16892e26a148b48970f2d445a5877515e523265c388c916912e1e5a085f3170d23265c38b410be2232459d4b8782e22e1c9ba8b3a970f05c47ed87f31691) (q (ReplayFast.packedGroup 6 0xb3487581c1058a2c447e442c582c60e5a134d0bf1cde2154424826882db08d4732803f0de60b0cb018ad1110e0ac406d80d502da5b346238f470cd263c4162841d059a1024524959332550b163279580858708d427c82b1053a0244aec82c10586084427590bf21d643e409382d6807f399411a874509f20ac42aa803f09d6142c27f90f905aa619487590bf024e0b1414e82d7801e016402d83b907524382162c5550dda580a11ac05921fe38d406f80e91dc608d4176830921920b1416782d3217e43ac17990e106ce1fba162c0df21fe03a4b048ee2846b38d414680db046a1d0c1a242359c6a109c87f80e91dc6037cadd8e35058a399416b95fb21f20b4c87582cf217e0ac4275805900b643841b383a9001f017402d887b10fa228c42482351072087c00790c908c21974cbf416dac06248450f87452d9a4b543f2871e824f0db41b38fc902da4382071d0eb00b2036c426816702c643c483e8941024e3f2206fc0df21fe038c7ae42f3884e38d20fac5951515079e5a490ff232242bc74881e703ea00740ce94411e264194a768f97084610848ae91751cda475c59c41f5969243fc85789a72309079e5a490ff215e40340cd801c83c71ec40fa4069a85211b40f18069010a064c3f680c1081a108421288a90966564cca941e383ce078c2fa806883c71fc403481e72dd6078c2ff8d2683c7079c23680692dd60bcc04281930fda03041f581e3134642720f1c17f03c6079c23680692dd60bcc1f583490eea021437c95a90bfe2fb2179c5ff19d1079e3f687bf2d2e102c03480850182091c0c9842515a501a60bf806903ce62f446441e780d264f403481e303ce1ad40bf877505e663b44f342f380d25bac0f187f116b205fca7b8931118a4ca40f386b50e0e0f9c2068b0b06421b64639836e80d31fc403482f32b8e2c32179c06916d605fc0f386b503c650a45a684132e1a11b459d41e780d2078c0bf81e705e62c3420686f12e3a0cc456185d903fa2da45b0824f16d619f46e298b885e71fc403481e702fe11b446481e30ee21fcc0b8877516d61be436c82f329ee24bca91950e85e719ec33e8af483cf079c9dd844e83cf1fc499e82b108da1efcb7584230842079c3c891a72e5a539c8c792330552564ccec41e79d52115440a9889161101a6a1487f102fe078c3f9817103ce0bcc26086e90eea1fb43df95191192571c5898069054a1ad2179c7f3170d079e2f88b5280d323240858b132d1e01a400e80cf119501a638a879100d2158495391a704c611c4508860e83c71fcc3f081e702e232740f141e78fe61f840f184c109a9078e3f087f30dd254640f38d870f8a289c3f680c103ce1f14513808517e6078c67794290da1079e0f194290fda1efc37781e72dd6571c3f987f1084a108ca8c83e705e62c7c5d9933d238e153ca8f82890462562cbc884f70a561b1c18a86b485e75bac0408085032617d459441e78dde50a43f695c70fe654640c580c1010a302c0c98de119f234320f1c7f3285235546a585f516bd05fe0bf87ed172e05fc3f687f317425d2c9dd8b1b02fe1fb43f087f32852079c3f88baf03c62b145ad86d9052a0ac43df96eb1362108c2a78b7d04d62ea4a73881484d71eec49892da83cf05fc3f687e1176d078e3f087ed02fe2edca1481e302fe1fb40f393bb16d9079e3f687f1175e641449691bd02fe516cc5e8b6c83c71fb43f98ba10be21fb45cb817f8fda1fcc5d085f502fe1fb43f98821174105fe3f6817f317a247a0efd0a721421c94845417f8fda1fcc5d085f50fe61fb41b080c1010a2e84a14819302fe33e4603417f8fda50a46a34035806a1e14214800d042608542e987b50f0a51bc591876b07f9041e9858170806b10a4212800d042e084cc7b80350c2e041c9d08b17010a1fc44e789650aa205c467896b71faa5714ac5410b96ca092c5ca4107a76600d40f4875331ee0214214800d042e10ac10a87fd0dca38dc0bf810b0d6a4e5438887d7133a2c3c223810682170034214821312ca00d40f481e331ee2c5c042842508560bb408588df1f9a0bdc7bd8f631e8609cc790410b8852273c006810a82ff0034214821312ca273cab682170ea61ff401a81e931ee02140b88b17084a662428c92f90d6a674420988df02170a1c9e28695133900d63a9821731ee021458b8429084a00342158213042a00d44e7873712ca19e471b817f13164c5c35a828711be5bac3fe86e51f9622fc1404035b1ee021458b8429084a00342158213042a042c23a89cf0f2625941cd8e37246605fc9e283590d6a237c01a8280821710a40068213042a042c0bfc7370cf24e5498b410b8ea663dc58b80850852109400682170426085408587f1285215440b8873712ca19e498b82871faa237cb5b85290c99042e10b93a0806b032c1e2400d82920794215810b0626079c01a82f30d6a021400684250419003610b806f03ca10ac0858313006a077c0f381c305e61ad40429591304e52cc571879105ea0e0c0068f8907963d2a006c00d02fe0fba006d087211e4274135800c87df292c1e581812272454c6628cc1197a32bc13595b7098e19f42df8721198646248c386e90c9e39c217ac10b03ca10ac18981e7006a0bcc35a865901090a0614082f70e110a067c08f2706d63d9a085c425006a07940ef81e7042e10ac10982150292) (ReplayFast.packedGroup 6 0x2bcc01fd541162500e6b809420801f003c06f803f1c6a00e41679608807300fc00780df010e38d473290bf015a53b4875803921c20d9c6548b1680730bcc007c0e30162016401c90c9007e003c06d8e6501f61af436489211eba038486a827f059e0b4c02d80af271a487401082652a7e5e9453d98b7208604cc2c0405b807e02c407d86bd1cca038c36489211eba038486a82cf217e0b4c01c90c90d8e0ac402e805b0982136487a81390476214444b8441085e10c487c849717ee5a8a09cd0eb06ce109c87040fb81c602c41588039219200fc007910700ba016c06d8e6501f643540708f5d010e589410880d52c9e130426d84d3053e2b5c87c84eb21ea0b248758431217e123413a889f114a213c230823b0cba0d9cb9a90e081c702c401c90c9007e399414e81391eba038407190d482730c441cf96248163016401c90c9007e39940588f5d01c2435413f80e312e902c6b04803e80b300e4864803f01b639943a390d501c23d740438059016204e4cd140598e8e43540708f5d0072432401f8e652c4a134c29e94d72b7500e602c8f5d00720bf48784039807201647ae80e121aa00fc06d816d043e0b3c35c421f82da00e402c8f5d01c2435401f800f220e036c85f8e6f10aa2124b68823905620d841a2984d2b5e4ce20b6c0591eba03843a390d4807301647ae80e121aa00fc73280390e7e1ce41999613043d00e601c90e104420bb4293805b01b605b438e825510a621ec11a9103322665c211ac00f2daa441a01cc0590071088602c800f0cba197c24b816d0a0611e40128f5d01c24354198821f807e036c8f8416d80b23d7407090d5007e399407d405980b21974007865f092e141423e803f010e26a4108816d0e222a6429399130ca105b601f8087001e016432f82110cba13ec7328a6e80b3399401f805902da13641cf800f2cd505b606d95a3007d016601f800f220e016402d80db1cca1af4364850b12420bb4186871b0e22435410f95ab0aa2533c40890f50982440c87c816d08c643842c1842100d9087e9e78627007e399435e86c912420c3486a90f10e221c5c17696d90386142c37a800f220e016402d80db1cc639843fc87f302da438421090eb043e1e5c3cc945f10ba215c45a8895083610643e783cb079224bc83e89072dae40cc2c388fe843f43ac01f8baf1c1a0ca463b8cd113ee25320b6c79b07b60eb2093c497292900fe01f86271dc603a487f8a1f001e441c02c805b279e109c870879b0b9a32cc461403f824e087c01f80dd80d21ff201fc00f1dc6037407490ff007e049c54c816d2192197c50f97652aae1e349fe8c4720fa477c8788b5708460f2c875421f8fca049c0078ee301ba03a487f8a9902da08843ca821e84431e0c33b421f807e287c1988ee301ba03a487f812702da432415880591cca108c875821f217e0b0416896030e3e5b3210fc221084e43841b383aa82db3b8c06e80e921fe049c54c8a1f001e036c034821f0ffa1e540b6421f861209fcbde95d32b3a577a0b6ca1f1dc60374184803f024e09fc07490ff15320ac400780591cca109c21190e121d605b427f850b30ca5e5c85f826506ce087c1d5416d884e574ca679212807f3b8c07490ff143e1d1c77180dd007e024c06d80e921fe13fc06a82ed1cca1b0450f86c72eae4324007805d00b62a642a890f90cbe130426890f508621104a3e889e807f3b8c07490ff01ba287c00780db1cca00fc0b68235068a5d34af680a115320a2c14294b5219243e487090bf09d6197c110800f220e016402e805b04a6217442988a710f611941d696d50b061e542f39102846b14f4298416d807e3b8c07490ff143e531c093ca1f1dc603a43a390fe807f3b8c07490ff01ba287c007910700ba036c7328309060e57e48649575153243e437589c530a213ac87a960d0862670a007ce65046a003c01f81271dc6287c06e96a72b42344c186830709fe499a093c00f1cca08d401f81272d4e568438e80fa824f003c09390d48273021c188830f2ba100fe007803f21aa287c093c0e12c123d7201fc00f046a016402e805b2d4e13e417687f925aa00fc32e8ee301ba0c24864842708464384875825510aa214c44d887b2bde049c85f864f21ea133c222403f846a003cb538e6525aa1c5c07d400f846a016402d82b1001e03747ae8ee301c2435427c82cf05a642fc8758127007e4384ce2823a81c70c2c07d403f801e00e67ae80e1084e4352007c2b1046a129402c80db1cca00e450f803f2b76142c27f82dd028a42fc8758139001e038c3e599c8827343ac86a8283051e432447190e081c7399401c8a1f046a00fcadd850b09fe051487582dd217e021c10890f92b92070c15884a501b6518c09380e32066003c4f887cb220604e47e4400f8072287c11a803f2b76142c73284ff05ba051415884a528c613ac85f8087042243e48758127001e435402c91fd21c100fe01c8a1f010e036c732803f29d602ba01fce6501b608d401c8a1f007e438414e82ed094a0164a3d816d09a60e7ca6b87330e2e4324a61826900ee0a2485f87ef06c24ce48ff98c884d31fe4353416d8072287c06d95a2807f0a740438e652cb61c5c8f94039846a129406d8e6509f20a34443803f0de60b0cb018ad1038605b418482690f9600e47e4933b289240ca134d0c905da3b8c15890e104d2))) (q (ReplayFast.packedGroup 6 0xe5a0d9d387074106ae46b938115a9063e54e8a97036105a6a6687e50f1a1f9c08d807914da05a4353910482db4f8c21487d911dd057e03487cd0df205b4313818f196e2f3c644877d308208142cb892f15c622840af81ab26da335a0d5d543077623f496388892b165c043108425267105b60b6818f93ea24748d498411a2d05b603486f9196e2f3c6448ccb0b2e2b8c3fc815f19ae1dc4a35867b267a1ada0afc06902be335c3fc8ccb15c2330a0afc16d29ee24c449788e9118a057a0b6c0690b061f34caa86b5198617d404f415f80d2550c61686d90df21ca4450877d0746281c50187b919121dc41d3815f19a619f4bc297470b0a627c3ce834b296d057e034954306ae1e441cc958b0d6a330c8e386a482b7030457941238bc217741ce411180d218340889377097d044630686090c72057c0b6947b02b6048c088893882db056c0af86350c7218cc304860d0c4e05b412f81111272044401080d325b2036c0d083d102220aec2c181bd008605540c78ec320f200bc4078277084241c20c7c111037a06ac0e98eda82b7057c31c86090c1a056ca3d818f034f0b5c72081ab1c31063e306860902b6057ca3d816d2882063c0d0c1a1036e312a0c7c15f0c1a18240ad947b02da510431a85670c720aecb0b83350c66097c0ee85830c4e06f40218155034e169c638813300f201dc03880d32bca009401182a908f21c5c21183d11d4e09dcc088069057631c412690ef0582063c019880e834f18cc0af860d0c12056ca3d816d288214420adc15f03ba18d431c86330c1218343138069059a160c0ad81a1040608040d982d1034e24e4a2082cf05aa3ecccde8d6082b7056c0d3c5a91271056e03482cd0b06069c79d907720f241ec67b84ef1ac2130439e85352026056ca208fa4834f0b3449c81a702fa05eca20933725ae34ba166c7c31c3e0bcc17e8e41059a05ec0be8d2e85fb0684b238e2085eb39340d08e5e85e739240d08e5c85af068416b42cd9cb613bc71141bda02606ac75e415f80d2077431a86390c66182430685830c4e42dcb7781bd1ac2130416682f328825edc08991fb297a1a4cc29815f137a3a7c27e8a4f0a6a0bd487481b71e010bd6211959685e7159c319857a859b4fc40c941bd8c1a18e431a81bd0326077454391b6837b42dc2d48109023251040de861b30a613bc16641dd80d207741798cc30bf24ddc65042f383ba17ec301937719350b5e0db8e1685ab02dc7c584ef1562120c99b42cda8820b32168cf8b1e663924a2041dd8c7207741688abb0c1a064c211863924fe16aa168c6090c1a0774937863905a224e40c981132916108c8e142d1a88242dc211835283bb18d431c86330c1218342c1862703ba16a4168819305aa5104ac9835306c20e041c182f305ae51ec12f83d1066a09dc0b083a9110a22d42e3848f090e3a2a16bcf2b0a72037c0b082d685e7591c72c82f71ca50b5e7148e251c5a389c023848500665ff216ac9772e7205b417b947b059d0b463e182d128820e2408489772e720bdc167c2cf03661252168c7c328f6035c9c093bf05763a8c038837b07c907763fd87f90c1218e416a841705ae507449691bd0c1a07742fd8a5105a20bcc49c82f507ce6234bdb840285eb2a1cca242f3a8f64e0499a95910f910b460c98d451a8e24e4595947b3119077603482d5082e18e4304860d03ba064c4b49075127206dca3d8eca83bb01a43fd87f9283a24cc41d892d250224c445584170c72182431382d105e627746348c5718f231ec0be80b9095e50149f4832506461c940ee85ef0e5e1d3ccaf42f380d20c846f685f926ee362a16bd1d914390b56034860b05aa37d42fc93771b210b5630585fb0c064ddc6bf42d1880250648ef842d06ee216a167cf1b03423c62166c109108d0b265b0824b16f50b16a77972e80d31fcc03442c3a166403c0d18f14858341ac0d58ed2853f0304ba14061889e2c32027c04f1032018212ac255175d0a3eca58b4507c90a369458759284d0a2e1499329098a0afa13cc55f0ef219143af897e844f471cbba822684eb01f42bc42698df23114393425584962db2129d71f154908ee1fc801c82ff08ec5d0817f1632306a11dc23b0fe6306a11dc01d0bf6301a11cc415046b060c1ea4221882e256c680421f805a122495241c79f2e18bc7cc416dac9a18e4751413986921dc448340fb8daa27f2071ca5712a5038638d925e81bf3d4c13c9093038e3df2058d0e301623ca43929171039a413a058d03d039a4532057ca892126411c86d40ad839e072479f405ba2ae3de40e790d480b34e84057890b016202bc02c80ad17722e645b784ad16ba4e84576805b17622acc7d898410a4224c40bc98810d6a104c7439890816302bc02c93a10c221fec55940af80b202b45dc8b9916de12b45ae93a1003a064c0c184152472508cab783e70bde2e342ae87550eba22442e787d30d6a24b48de8913052a2c7405786350c122acc38883330dce20943a4824f04c619ec6ee8baa815f393c9ed9441291d02b63f493a080b34e843f493a10ff201642fb805b16d6309c5b88b4d13aa1be42fb967107e20fb4586805daa822bca02dc7fb274101665b286db16a64e843fc87e90ff627545cd8b950216016400e805b1626620caa086b5145a2bca02dc3f1098e233c2b08b9280b31be43ba843b15fe) (q (ReplayFast.packedGroup 6 0x30642fb826b03da07ac5b6974516f90b6e20586d9129d0af601b8bb684672edc0bf840b2fe6495c48f995516b500de01b81638616319c35a40378f1a0ac4190803702c61aa429482e282c7247c1f483f70a5900de3f48163006e247c16d82330f1a1c4c15e94cd01822e84186935d11f220148e291c70a610c3648f865d05261bf419086d90cf65d94127840b22ce24949948869118a0afc180872b3146598c2a2868885b71fa40b18037123e0c845d086d90a560dbc33d885f26522194bb28867124a240412788e1238a1e3c29683ef082256740bf42bd856208c4ac593f50a5500dea668ba1057a08c4295867b267a00dc29842bd8562083404085970815058e3c682bd304e058c9e29946857b0c3414986fd06421fa45d086d9123e14b43b99167057a24941189329118a0afc9ae878f0e56628c04d85270cf61e343f486732bfe030416d8b6c8ce75e4c6b4452d8fd20f142058085018205fcba192972e2e1094211938100b50c3637e83210fd22e841e387bd02c6247c296830d0c8a19cc0bf84112a522234462828b26ba547c1fe4673810a102a296c2930dfa0c8436c96730ee6288449282bd02fe2314118959d0f1e628c8e38d6882c71e343f48ba10f820ac439083b12cfe5264c139233278a67740b194410ace50cc0e185e70a5a102a1edc3db171519a614b84130e0e1f421edc68707b5197e3c698fa8ca31be43a5464d9632091a30dc01d167a0db2307cd450692341a2ffcb9506f617dc5b540ad982602b48378c13015a07547a845e78c02165e2cb84b28bbb169c9c083e48aef1fe4175c4a302e1083e30b8a84836f349c0db85fb1699051e0148021028e2f7a080c63f0aee083c07c810109c212ca107c63f00c715dc107816b02e2018c11287e50e5a1f9c1bd85fd2f062daa031c2eb00c610ac2bb816b0e5a3ac406e44a3a6020cb2175c16b338e003421482ea80c7671c006816b2c46128c03182eb8f525efa107c63f338e0214006820f29fe588a107c577041e13842ee82eb2f051776212863f338e0834042420f841e18fccd2420f88da18fc10745d98c4e242c04f45c78eca1ea43c045a7854e4efa163c193058e044c5f44597911605c22c4c041237d077e43985890e4a077c2cb8f4d03a63ce22cbc1d703aa408a0efc58910e61c9467681de80d301a49b1458780d2286a171c06905c514b6034852c8ae701a4cc2455b80d2661a2aac0691605154603489688a9f01a4559453580d22902298c0691a2914a60348bc28a3301a428c452580d2156a288c06917c514060348c3089ff01a4a3f44fd80d21a8a27dc069331513ce034850089df01a4877409f80d2027a096c0690259136e03495e889b301a486844d580d24f9a269c06913b513460349a0e899f01a467344bf80d212fa262c06912ad12ce03493a0892b01a45a3448d80d24332242c0691d710dfe034837e890701a4cce447580d251c2236c0691ec911ae034998888cb01a4c87446380d25d7a230c06927bd111e034934e888b01a44dc444180d225f221dc06915cd10c60348a06885f01a4533441d80d2334a20dc069191110660348bfe881f01a45fc440d80d22f3a205c0691769101e0348c7a87fb01a46c743ef80d236ba1edc0691ba50f560348c1a878b01a46ad43ad80d237fa1d5c069147d0ea60348b98874f01a458e439f80d22e321cdc06916b90e460348baa871b01a45bf438180d22dba1bdc06917610de6034898086ef01a46f8436d80d230221a5c0691a910d160348d1c866701a460e432d80d22ee2191c06917cd0c3e0348c14861b01a4706430b80d2335a183c0691c290bf60348cca85cb01a460b42d780d2336a16ac0691b9d0b460348cd4859b01a470942c580d23562160c0691bd90aa60348e0884df01a4207423f80d22f6a101c0691a1508060348d8a83bb01a45f841b780d234b20d9c069185906ae0348bc6829701a463c40f190da0072043d5c904ae03c4033825d28f65b64043814b14b2066455689ae82cf2b540e18beb288206cca108beb153a070ca76816700d21e348d197172bfe3cb4c0e851882cf46bc034851917d62a740e18ad502ce06dc36186c9053a473cb4e8071085a0e340d541b780d214645f58a9d038653b456a944110da059c6a681b701ea0cc419d80d12efe2c8404981dd0a1608043fe803d0f0e01244d082c48403190c2e7972e83bb01a4c028518836f01a428c86ed05cd06ae36186c90d9e0a74504969d0a3610b4ac683912c55059e0348a9d038651ec8d78167035610b41d881b30a3267846a641b3836e45f20d5c33924dd059e0348a9d038651ec56a81ab03ba10b48688167071e0edc0d98559297a534418a41dd83560cc403481c3153a4b6401191af28f62fac56a944128425b8428c8ad503862faca208541036f42740e490ea836746bc0e18a9d28f60aec02cc06900b106ae0348a9d03862b5498e88d724de2afc868418f881208fc01c83b1065a5084a07929913ed05b604781698226064200ac0850fd21e34a66816d2bfe468c3f287e70f8206ac54e8b2703665c04a17970700f201dc0a68a6d267211f4353816920365f047b5826f146628441588a97031e0de42798ea700b64e24978801509ad06cea66878d153a2c9c0d981b706ae38bcb8b41b780d22a748d186c90d7a021454b818f081e108c21082e52036) (ReplayFast.packedGroup 6 0x153c14d822507221e2427b91c708aa3be425c822304e90a6e1bd845d0e0205c420585bf1c7502f60c9846320e5017614d81710ff20e6c1808b5916b61dbc14d8171017a0174ca7891d23522d3cc5c99ca817b0c045ac82ff16be1be45ad877507361b543b7829b02e2552c9ba80bc86030a6c5b342ff92060a6ece7839a84f302ac03341b7836e02f405c8af31846062a0dbcb7700bb1fa402e85730daa117c05e405d81720172074c8f716e102f605e80b915e603a42fb8b5307e200fa074c0bd01722bcc0db83f12a822c3205ec7210a9e02e457983e701d202e4579832d00be0c5c05e9541074d043e1498bac81d356741eb40b981720fb408780e91699043e05c83ed0536043c5a78b530be64dd401e410f86c2146405c83ed053611ac3ba8771339e00f49bb8aed26d22d0449740b987360d8428c810f072202e4b8e86b5065a60ec497805904d31dd445087710b2102e6b8e839b07521fa40b886b504d25b8cb19801d03260e34231841101723d14297931d214109a611285f1070207a622a865b100215e2087c3610a320f9c32e867d021e017c23582ff07460d9c1b482690f820cc431e8a812ec210b40f494ec84d30ea43f4817107360d243de865d0ee20d8435a82692b260c04ace8149071a09e41cf4301873600740c9841108c63eb217fc3610cba043c02f846b07360d243de87770c8a1dc4bc0891712222314482867d0fd205c4a8283810f1a15743e0877a821f0fb4087829b8fd2674a134d96307420e5c14382831fad043e3b8846b021e11ac1d18363189a1edc3bb867d0ee20d8492888a1124e5e141b8855d049e16ec2bd9593072d043e33e946a80bf0e4433e8775021e017c1cd8269071a603452f8931073e51ac47483a3186a5e12134c05f073609a414d403b91d22314bc29747049e0c7c01d429b8cfa1dd437c87cf126223a44629785049e0a6c35a935d2a860e9a14dc71d0aca00ec2688d0284d3017c1cd82692ada0e7a134c05f073619f437c87cd14be29841c6803d0c220ea493a87ff12620d1c47488c528320a6c22c83a6821f0e4433e877115e6550408798f7073e297c1c68649070209a4ac88c93075109a63b88af3072219f4aa0810f31ee0e7c52f838d0c920e041d384d10c8a0e6c14a95170751043e3b88af3003a655408784150735043e3ba926b125a46f41c8867d1bba093c3b88af30ea25504caa83a707360a541e683e714fa508202fc05f0f2a1f34155405f8cfa19141bc84410eea1be43dc810f05fe007420a999924d6516455782690e7609dc498892f125a121c0778161237a4ffc02f98370692229c9c489270b0a624421984ed2c61043e3ba86af09a25504579810f003a1054935892d237a118c9a0410f89a255045798349021e0f9c33e83c70df21ee418086b53076104c4978aaf1bba16141d1824f139e1faa180c217066210b41d199e2821f189c33e83c70eea0c04268954115e60d244f396e50d6a105400e821731060e3452f87eb0292043c2e7830787863442180c67d06f211043ba82ff003a1054ccc926b28b22abc134873b125a121c13b80ef1fda46f49ff886f306e242419542ff878e085c626867d0eea1be492888a12f0a5df4127845714262bb448c838d0f9e1844522893085270f1c3ba86d50ede0a4c17f87c7123a46a4bed89ff082a1ad400e89d716f203fcc208aec85ff0f1c1f6805d0a490a4e626867d0daa1be43ba876f24a22284bc2977d31fe0dc4bc0826d090e0e8c14982ff1656168413483e707da03bc57993ff069e4de44a242ff8ede2284bc083a324a25e14127867d078e1be43dc8415072e00740a48aed0b0a0f2426342938ede2284bc083a324a25e14127867d0daa0f1c3ba86f90f726664939841507920e5c00e858502921faa05ec6b5017a19ec145d52326b902f63c887750d6a0c8436c896f056202f4145933d0a690a2e1cd80e98bee2d4a05ec3210db20a4cbf9983b082624c417f8715267a13fa04ec3210db20a4c15886fd130a15cc196898916be1edc3b78b2f24e629cc64c8bad0cf608c4492932910d2231415f872b01d21e448e3865516e21af495b828b013a19d417f875b049e2c1ca2283011736061405e42e3952224b41f6946725c246ea119cb13074e17dc03041db968667620b1c30b046605fc0b1954305c627343c6891f0fd22e8406082052bfe18041e283ef07d6076a171c16304660c2caa1817f126a0f6c171837707d10b8e0bf9543060e0f1417183e9aa82247a171c3eb05c50f6eaa186d5060e0f140bd9541123e572c3ab857486ef3ba4bfd891d1aba46a4c82430b8466058caa1830b0daa05fc57183770ca233621bbc30b0fd218045d042338466058c042831f08120c361d88e6905b7003421642338bb20aaa0b1c0371636101c2fd849c806f00dc11981630443198c18341638466058c01b82b10db21c84110852905b627fc06e8627057a05fc171d23906ed0b6e119822109220f1215ecc33013d0aae39080dc844300dc39080dd02c61c8401b823304d6247c1fa808502fe105c11083db064204448ab842322f90886390808502fe105c48f86fd0442354492b80dd12620fbc994985d26ea0ff2135c50d32aa027c31380dc8467058c14986fd006e1b643908233057a102cbf98b5b2ada31f416d891f276256441ff84df0d920aac5cb8ba901ba))))) (q (q (q (ReplayFast.packedGroup 6 0x104cb3a801d0d6a00341989883085a2a343fc83e708121f3c0b88af3125a1dcc402994f060103ee09180630f0e0eec3be801100ba1f4c171893115e621a420494b3049e03ecb3f800d085a0cc44f0818481f7160c031805d02460b8c57980fb0021048e031801100ba048c579818b003a105411a83a883172bcc3c383bb0efa062c1cb8135027a00340c786b513ce0f9c21686710739063e3fb837b0df2620cb8e838d0722297c22e867b0f56163a0c5caf306921fdc1bd877d049e062c1f3947903fe1ad20c5c24f15e61be43c383bb308224c44348185085a084c0068e372f7e062c46f94af2d5a0b8420986b5053a29bc18c418b84fa2c144ce4185863e0cc4c7a86b48247018c3fb8787002206dc204834f076652cc091982f2cea1fe4006805909b227dc3798185067a0ba434d8b15246d048e2c180fb881200e4a7f406381f61df402e80630d6a104c3839269126221a40088583031610244f183b10766306401c800d085a0c7c19e8123249e093cc1387630e0601620c5c0fb0efa017403186b508261c1c934892d237a2bcc4f3941f092a02e43fd837a81f71df402e80630d6a104c3839269125a46f4497801102e203ec0c586e7067e063c57989e7283e1254134830a831f10249da83b105b6306207dc171003a03ec0c7832b0815063e3be805d00c61ad4008954115e62c944f380b906f5061e180837a81f71df402e80630d6a104c3839269125a00442c180fb15222bcc0c7953e81f700743be805d00c61ad4209870724d224b48de80110b06118c00e829728ee4d041f38af3031e0832031c0110662018c07d971d030e0e44c3e824f20c237741c6867b0ff63f2c1d4833902e103ee02e801100c60b8ca898af280c70044198858300ba105400e80fb03f6289412a8af3081207f40c2942100c6091212ac25503f603ec0b8801100ba105400e98832e3a17cc5ba87730be60fb4388829d0efa4da44eb89310d5a1a345c94255802207ecc3e824f00ba105400e81ffb1060e34b8e8dfb072107ee07d818b836e037207dc01100ba1fec07d8415003a620c54682172e3a06145798349030e0fb43b9818b174e1ffc5ca418b8efa4b020c3c37b00bf017c2054185853a0cc420489f72c9103ee008805d082a0074c4187fb151a085c198854f04aa309cb8e967105260f9ccfc84d4802300443fd81fe802303ec0ff862700ba08cc14a81fb08820de41bd84d104da0e040c59375071a12bc3038521242223540c281870c8e0042136c4c100b107ee119826d03f613042ff41fb83fe03ec119826d00ba5fcc1f8877d036e320c0fd8a8d054909b607d805d2fe61ad43be86f915fe007413682a58dba0fc414a87bd0f9e552c498892d0e9a1d448de86bb07a617ac0c58b6483f7085c0fd86b484db07fc10b824b03f7033c308988103f60bbc08c82fa81f706dc0ff991903fe1fe402e81b7163e0a542b981ff0c4e1ef45db809d0d6a03ecbc6832d176e1dbc64c89231142160c63e83710f3e16ec1d183172e0a463cac9929c81f70cb45db876f1932248c450892511d224742c18c7d0e421b744c4898532de2eb41b8879f12321bdc59797852d3617142e1826d01f60ca426188b283ff06dc0ff80dd00ba05c413d82c9036e0cb40ff837b054a0d3420986b52d320e441aa83470ffe0ea21aad699072206dc1969841126223a4997824f06aa24321a6d841125a46f449888e910d254a457994b3049e238435a96990752155432483398be20e02164c2a500ba09ec0ff81b704ea0fc464c891d23521b743be88cf13ae2744c20896b15822dea152c1ff0b2e0dec268805d0f7a1d3413d8295036e0cb437c984112621aec1d484af08ea175c1c6427b80d205c20ffc2c9075201740b88583036e1fdc63e81ff05920cb420583390b7e0e9c2af923906c61ad42098707054a51e433487d50cc20d3448788bb25ea4bac2c6813704f620ba1b1c05d03fe06dc164832d02e2160c3fb8c7d08160ce41b1941707210d8e0db832d14c20d5633d933d00b10ce62df874f0ea21dc44a88af30d6a0c5c1c892db125e22dc2c5845d071a1924185c38105ff17c41d442c982e20b243fb832a859307fc2c181b70fee31f40b8805d094616fc3b785f303162f644ff954b0f8e1ad437f892311420dc433d8c5083ff05c402e81ff07e201a20ffc51907ce06dc2ad805d0fee5084098820d0b0607fc00e82c9001a01b418d82488593508409883b1041a099c124833922c907fe0b887f7081616fc1d39421026204bc106858318fa070c20a87d31266201c370824904860d0c18d806d03fe03e498a863112e65f341c0839109860d5213ac171065a17cc1bf8b3e836f1f944818275036e007402e862703260b2417f86b514422bcc4e685e685ff06dc3138583136e06dc13a805d03260b24185871b0f820bfa195c5f3172d0c2e31384b285ff189c25a94bb0bcd0b2600e86270b0608943e0840b0752118c2df85f1214642cc1c084110c3e1f7425a86b5297619243e094bb29620c5c684427584ea1f9c1bd427592061f9c18041b78fce1fa40b882752b3a0bfc1648b7b0fca1b545be876f0ef216fc0db87c70b3e248a17fc7e50fd205c413a82ff060317cc5ca42ffab3a1fa40b8827504961bec29782ff172e2d940db951f01f50bfe3f481710be609d62c1959d0fd20e343f287e706f6) (q (ReplayFast.packedGroup 6 0x11402389bf0cca26b2063c00700d65c041ca819b06660cbc0638263019a04740c396091e790476003804702ca5d4435f8e8d13826502066c32f019a031c0038333033601ac0d1827d2e020e54aff838f06e20594a968067005204741bc8959160a0dfc34080dc86ff1a7c2a18c1086f3001c199819b071e01ac0d1842506e3001cb80842d05b2021a197c0070666066c03597010543572404380f32efe54b20d1d70101ea0c24bbf95c92a5a021e79e818680d70ccc00393d70346145c28785a500d6393c545808709424f12043c33300d6001c1c790950246423c0d1859d21660e540a38141010e3b4428290af08d201440299083056a0a84079957d216a1e6c392832e85430ccc091806b211e001c1c78395028e05040438ed121060ad48528e4f03461414aff819b00060154216836905da0a84a9a406b800e068c2ce85050a2e0e3c1ca81470282021c09193d72bfe066c03589af019a4f14cbf833906ee0f2c1b8842506d10dc6028805322d20acc8c3915331a20dc48c4437780a2014c8ab916f232a3c24892919723320ad41b8c79b065d01ae00381a30b3a14141c78395028e050404381232bfe066c02994e104462c241b49157009243c4892806b1e110da6003859d06cf190c1b1ca530269068e003838f072a051c0a0808702460ccc02390ab231a456478781a3004653841118b0901a243e489580f703920ad4995898c8347011c003838f072a051c0a080871e1e45cc8c6833321564f5caff819b0332068c2448595019a4674cbf9237233e1e6c49a89b28347011c003838f22e63a349eb8395072616bc54599d52012068c139912b278a1c742504339808a011c5ab8665148d066e19992d706721f0c1e38333000e01140238347033644ec89f908721920a841a6434781e60794bf480d083370ccc19c819b0846143c28b834721aa0d563e1800707fe10040a2958b2b263b8c85f8f3d056a251a1a3c3330672066c3e182a106660ce4ca5819b084604ec282851712c20d1c1aa919912e21b843a44355878e0d321a3d0af216a0de4847872512e23f2c2fb89548543143c28b98f1028b0514b04419b86660f1c003804721564634150835521f20d340cd834720124ef4ac9435581e607945669276869b014402981c906990a86023833321560f1c003805100a60d5c1f282a11412070c0f290f9068e0d369138831040d0d1e0ce96091e1d0ce68d78333800e0cae0f58b328653023c08c81eb2b0a26bca178071236e2132192d43d000d0c662658a5486176414a1a8bae860363dc0c34173878e061a083c5d70c3904062008a71030d01ee18081870f8601ec1858301030e01ec00692c680f710a40808301030e2fa431f842b02e652e403d89d933361cb42128499093e1fd437195772b0a00942b493432c7a24dc4cc8bd1020e3f52180c42902020c04042863f063252e424f893f084a0e1a18cc301001a53fc04243018c7e2764b2f863f13b20c043e1830b8bda4b1a180c1930c7e05cc10e80f902025932178c5b123850bae08a851885d309b4199422184422eda170c62718c10b6e1f8944485931bacbae426d84da1fa412342a58f1a1f7c3f29591018109b6279801c84d30bc48d142558aa20072122d8911262601a11dc4bf003908d6088801c82ff07fc0bf821383ba00742fc836c82ff4cf40ff822902fe10640ec8333317224c44969281118a084c33d801d18460db40d58ab726ba1192114c7f903f9084e0fe81ff066607643fc84190efa05fcc5c8931125e23a446288a130e20c3c11f8771267a471c3758455210216449d5867b0d1e5e440d5970f2eea1d9c3b1944726ba2b9420641ff83fa076437d81ff32f2084c11498410efa24bc45087f902fe1dbc36a859108bd08a636a8bd304521fe455042298ee608ecaa54213842665e40ff86d5275e308c22f817e8427084c59b8bfa842765e40ff81d926d224c4474933d0cf62cdc60141ff803a17ec3018bec83fb091c58c861a83f7060400e41d9803a103c2fd8bf4838b4c8c4fc8860836f027c119418faada027a0c5c5fb0465061e0088aec830b00cc1144135958e27ec2098a34824726ac07a830904fe4f5caef409d8046024c9e6824c80d31f943fb806900c62eca034c7f70fca007402e8415013a01a491c8b13052a2e541d484d10df224a2034c01115da1fe43fb87e5013a05c402e84d3032601a400e84150ff205c4c82893310760f9c1e0941b07e253fc2318135288207642e9862b1c99027604e87f902e21fdc0c340fb9c7a390c0e28e52813b004457680630df21c8402e98f7003a105455a893110d2027435a801115da63dc0c9801d078210243ca805d141a53fca5985d31c8e3a2473a85a9049e3a140c181611cfe493c4ae8961090e0c9491a409db1ee1fe42048331141a53fc26c833702826642031c32d00c603ec5db4063865a0044576876f2a822c7c2b9809d19321ad449288e9062e0d3c1d887932dd22eb2008c063036e00443fd82ea80230044aa08063036e2ecc0db8063065a01745799673124622840918bb70ede160c63e8011173617dc2c88b70824706dc031857681f71fe4cbd40638efa004402e80630fee048c07d8347069e2bcc3b983ed28f25b9c35a8415003a620c3fc8a8d07da1dcc0b885f3326e1b545ca40fb8246018c1dd87f70efa004402e80fb082a) (ReplayFast.packedGroup 6 0x114131804b008e46349188e89000e0c4403580510b76004c4d5947b0b06169454580c5004a024cb6394c509420dda062d18b0096004ca3d8f09008e463402885bb0012014cbfc89a923220124265848a80d704a4022405180260114025800707260e54028806b0b3a67dc56588d680d7004c00380471d1a30343b64051800e01acac98045000e0e3c8bb804b002651ec78a89ab22c201ac002800300a2015405b900f018a536c1b5912f2b160ac4a9a80a305da4c14053944d322e20fc859930731750316025801328f605d4b4082c280d7004c022804b000e011c1c9838f072a031403588d704c612eccfb8e9329310316746919d246607d4b97406b8b3a3a4cac640138026030c022830905da001c0f2805100a6011c1c7813d0292095c131806b21f2435487088932182049c88191072f5a0312035c007008a004c131814901860324025806b018e4e948d2812733dd031e0358007008a004c12e8143019224dcb12406b800e01140098309071e0bb40f581c300a2014c02a804700d642ac787917322b20674103887110820ac415a887f115e44aa035c1c3000e07ac00980c3008a0e3c09e82570612098c0a4839505da012c9d288932182049c25d80c7212a01ac77d40c78386014402a80c700d6393c85a90b329321e6c0429118818f01440298f151e263c5c77a8725018b1e6c6f5406b80a60674914883f260a13242a5401380d6012cadd800703d6070c0228053008e052400995e3278a574c8558f0f225645640ce9229102e5282009c007029204f4022838f00d6012cadd81eb038601440298055008e096c062918d214a3c248b793a50056067491491192316465c41f879b260a465454a801323210316003814900d6012cadd81eb008e031c8558f0f033a0312063c007299a0524022838f00d6012cadd81e503d64e9401580c7085a0f9c08080d500ea03dc23b843d020a1fec3fc84c909c229744f48a6b085e313c53186fd2ce1041603a8007071e052409e83930386014402a8105063663c4a568795223239da082d4cd020a48dc06e4105a99a3f3c93b836281ab001c0f280450096533412d813d01aa224c03392a1092e0d9a063c149299a096c09e81e501ea42ec44984970c86108c036406b809656ec00381e503d60114028804721f241f4771806b04fe03d4a41838f01aa224c88390e1004a440c09e81492daa6354b2a887d21ea43fc98284cb0846430cb1a406b800e079486a804b008a011c87c90f12b763b8c730805100a6015c02a838f029210b487093a50056578c1f3810121ea19bca66806b018e10c457189ef13d6283c4e193690efa1c1415c89312a9659c4c238773075d031e86a80c713ca0c84c0c8ada818f435417c84130756272415c83212ce228e43fb8a3a80d7001c0f281eb008a49dc3678354808b012c003806b008a0794a2640a783d64e02022c0452192012c03595bb1dda011c89f8007014e4e0498e88d7277e421c8a185830b3a06748a386430c5e031c93b8aa3030628d2053c045009601acadd8eed000e014402981c303d6421c0ce8207107e4c140a480a6818f014402b8208814f0114025806b2b763bb4023913f00064e9489e96372286432c108406b808e011489f8e6b0096001c03581e52192029c0638a65076252cccfb8127298244dc8a391430c8645243178104818f0114053800700d644ec0f290c903d6421c04280c582e60d32053c007029201ae0238045227e012ca3d8eed00d65fe40128091012610acc979135062a4914a7186ab29a6531489e84e32292450c39280a680d701ac02290c92276012ca3d8eed064a421c0ce88ec80d70114864913b009651ec7768047227e001c1e382a700d60c54355913d018a421c08c8c4129be450c2748643228e18bc18c40c5833a0d32035c3c7008a44ec735804b15a24dc479686c1210e4ad4063834c80970114199819b0096421c03580cf22760314517899702fa0172062c0c503f62692062c045079644e40e48425219101ae0238045009644fc28b8333210e066c003913b018a43240f2806b019610440c189f2818b011402580c5227244ec023913f0a1e145c19990870336001c0e480c7069a032c0a481868197263c20991a3137d031e735819d028a3bb2062c045009644ec023913f0a2e0ccc843819b000e0f2c03590c9033e0d32035cae303ca265c20b91a3148d012e003806b019e0314065804b278a04f40a180c68097066c0358129000e0794199804b029232a42048fbb030d04a61c780068097001c1c780072b2601ac003814900d6021406580c5019e001c0f281c306660024028805300ae011c09e8143018e0474282802b2486012c24c90bb02523f2480382071086110a094c00500a2014c09490d521c24ce444c404b800a014402596f91f6a58ec83e404b8346001402890e11fde012caea41a3834609cc8979129226242fc896862f0f3622f20d1c05100aa3f2480790110f36446208ed0ab22e64024139912a818f096c13088cd00ce0664252889c80d7066c1998007071e0e54aff806b2e02031ccee811d04c60a8208ec0072e02068c1978ab914460474523432f80860114023832f16ae28a451786ff0abe1f6a197c415214a616c0c18a148347111c0228047132e11144cf89a5137e264c4d683490ee6157c3be86ff2b1d04760c196f8819b))) (q (ReplayFast.packedGroup 6 0x15e04e97610fca1fa402b409d810e02741668e692ec21f943f4803901020dea04ec3170a020b5404382e505521dfccaa82c5082a49a449691bd06f6655416282e523a6544c0a54087810e0dec11b80938bea0b02043d3f1010a0dea041c09f06f501fe2fa837a80af03041bd40178fd209448c2862d21d5002603f80092c66005c3c596b100ae5334b8b97b1086e5d64a01407f8012005c3c580570b660464b8b878b2c665ac4bd88a9680af1dac2b793c32ee1005e3c587df2c665334c0e801700ae0094011833b0f161f042b3807f2f6a48c423c849b2c7a55ac1be88c080ff17542e8839c80af5334004878b0fbe1c6cc0e84270676005c363824100ae5354244833b067a0e7498b9343146216e202bc4890f1600242d997b5023200b42338ace8013015c0fb814900ae07e403f8083329a0022041c05703ee5334bb0878d2b26609c9e2820c80ff1e349c5405782ce09b2025c7e90c99011602b95770dc6561401e804b2b3a1fa403f81770106040ca5a80450ed64e14541408380ae5614abb807f02ee1b8c012844931ae59a203fc04b0fd212ca02bc04b2b3a10ac0c386192f723e72025c03d0096061c2b3805700fe03742e98c8c80af0164025c03d08561b8c043804b01ba171c2e9820b25de65a2025c0870856012c371957700ae00f42e7860d0c8611342b48e67316e020a02bc0252b12561471c81770892015c27084e72c361b0c2e7831d07b9021e02586e3004a56242b495772b0a00f40438093096e1124270863b01ba1ea40ed4093810e1b8c01295772b0a024c35a92b5270a62644a14093ab0a1b8cabb8087004a00f404980dd0f522d0c4a1409380961b8c043809301d21fe401e804b05da5d34ac286e32aee021c01284270e0e027408593a3089a2d0c0998999244a4fcc23886c3257e194a04ec04b0ff231f404386332b0a1b8cabb80930b7610ac2fb823d013a49d429198cc813b009411e8c9508ae11344cc4093804a562401e831f073e0dec196854f074e0e041d484d10efa25bc6668aef095a1ad40b8888f0c66133470d40878dc615a4abb804b007a46dcba6844d010762242c093c10265012e19d833d01062c542138331007a1fe493f9237030e159c0a489cf041e261c71b804a810700f406e927f00ff242c0c3406b8b6e261a02bc56708ce12da02ac119024238dca8e8396807b108c3fd80570fce286402a833f064e10ac2139579007a439cab6851880af10ac3f380570ff601b202bc05700aa0cfc19381872b0a5b84579842b0c0a05c42139579128218b47ea4057864e01540c381150682564c57e4055884e506c1a1813115d1014e7bf904903964372028c1eb07c1012e141813b005619b453f88030b4a6812023c7e904a1011621f959e802700d40c3400f82fa05ec4d18511017608ac2638b568017002c1f394ed02da0aea005d4ed038207840d68ed0801321b40c34005ab9200143e186bf0d9a38747448e651cfa0024005943d01e2393cb8083cb001e39cc17395e0801f1da43b08123084e0e62005c7c31cfa572470e80e5036a1d8436686bf1c7e59fc182812d1c9e5acc1734009800a3a243e18beb287a004a002c0050016059c9c095572b925d2407a954301ee01cc21691c332aa4924bc88329001213f417581b133ea1502005d1af2e9203d4ae480f700e64e0421683a32a86470c94b995524920eec361979105662eec0d58bc9177a2f1438387730eea678c3e7867b125e1d2445080dd0f4216ec3214005800a01140b395c918b2002c00790f11dc641f4861903301060f2c086931f106a20dc416881b206e570487082b1076204b2005d5c918b2059c078800b027e0072005d5c900163b447848b2d0796067c086882b060a20cc06d818900fe0342005c151036a0394a449229107a20fc4149305026e002c05182b1056e04b48478a7d04ce0282022c0052b924e046ab8113004e06c40c3402786b6009c3c993d71275004e00493812aae5acc21683b115ba13ea004d05522fa07348754005ab9250f40b3944101e1000e003804b008a004c4d5806b0006029ca2693bf07260f940048005085900263628e8917d6032c4cb4005808a001c009804b0006036401180d700e60994a668393277e029c1f288d7263a513402885bb008e001400485a5231a190c09a4009808a001c009804b0006036401180d700e60994a66931d289a029c1c993bf07ca0e5446b806b00a216ec4d5947b304a16bc09d866f013a0da41bb4005808a001c009804b0006036401180d700e60994a66931d289a029c0f38393277e0f9446b80510b76011c317804906d243e2001c04504ba000c002848928a20c9400180510b76001c022839504ba001424485af00d6051c01684350026012c06980f72ff2160c049976104c651ec004805325ae079c02a80cd067210540c18ab880ab3b44854907d099618bc245400580d6011400383950006051c2c180932ec2098c1c980510b76012c009805700aa0094047828f27ba5b1c0668339082a2ae40c190950b9242d2001c04504c6095c003839505da01ac0258013135651ec002800300aa011cb808087004a0084047847f2a5a3cf48ac90091e1e45cc35094db023a0ac41b097c0810f001c0099701009651ec06997f900e250bc96b80868127011413180130096011c8c6809308fa11fc03a97208127) (q (ReplayFast.packedGroup 6 0x24e4190878d00c25c5c1ec8e2e80c31fa4aa187e517ae08ca02dc1c3002a012c19087e905da1e3402d87dd13a6028415291df177e05c4299806081431f943c69853023e0484a0c93c1013b0304119405b83862b54aff938080971fa4176878d002a012c0e1805b013a02ec50e8a7727021854c29822502424f043f280c1014102ee3f484250852070c9f18afc814f6004c70409d80b6012c0e187e9013a028e21293e308522bf204ec05b0096070c176878d20063ad494a938080b7012c0e182ed013a028c0e18357252e177402d40a38fca1e3402581c3014e01dcaf393c10fba02743e194410fd20bb400a8269012a0edc57985131466028413e80a2814f1f943ee804b038602743e194410fd20bb43c6801504d2550cc008af3012a108428980a12f82028e0a78a17039e3c7a050c17113a63a6a04ad1c3012a46ba04ec7c328821fa4954842527c605943f284290a3a56145498be9049a5c5c7e6815a8097027402598010fd2021404fd5430b2d02763e682e92b3a1fa4ab69801010a153c1c6839f0fca550c14d80a30721024e1908232806b00d47b0405780f22be2001c0031f25008e2f985fb02e1005600a80570bf6008c2ff4009806a0022045d59301a61f24012918f08f1005600a809f011655b46a2408b9bde0f1c04589df31ee42dc6028b95082a268c723408b9bde015c683808b164a3012045c90b0115005604f8015172a015c03f8d4507e637bc04582e1180a268c8da407fb0020ffc444826a802b015c683877301262ebc04e954306ae319436e83f7002a37bc03f891d2352028431380a7180a507496d8cbf1256378a053c18f1729028603f891d2352248c4508db90ef2015c4b5981b2e0a32fa00ac0931a0e1fa46ed8b95010a0054602409d813a027e3f4808a813b015c6838d4507da183c6dc8093175e1de43b98def13ce5b9c03f8cbf082a247460291a926d236642b092db1bc5024e3fc808b8116376a03fc0570f8e1b6c03f408b80ae17f403fc0231af1005610280c12ec20052011c08b0046471c120880129e9008e045808700fe471c99e828908aa008c49e85810bbe178495f85591295008e99e807f010e024c8e38289049a008c04584550b02129c04e9639013e0214b77861f319d027e2cb8056813b093402b84e12f86165c04296ef1d45024e0499375096a021c8e3933d0512027432487150141027603f809326ea12d40458087238e4cf414486eb0482027c03c86a70e2a4a240c3809d05ba12f49e6846f29721c3204ec7670ed2027204fd1c704824dd499e828908aa1bac396853f08de02a4be34093896a022c043807f238e4cf414484550dd611442eb8241012617942b6846f0ece15ac15180a915d6216404f9543014d024e033853f01565f1a045d1c7267a0a2404580930bae08b458a81e8814f061c0428192813f140c285966d1331024e045933d238e0a2404986a70e2a4dd425a8087013e028634184dc813f022c99e91c70512024c116806702de07a204ed1f501b9024e045933d094a4dca045d33d013e022c25381e88117471c04f8241267a0a2422a808b100215e40b782790da5022e99e91c70512022c353809f048201fc0438455014202740bb80930cce04cc4568f8d09aa061c42c840501820b6473e40a1a67a471c1448cba813f01fc0458087238e4cf4144809f01421a9c06e80a38f121c4c11340a1a38e4cf4144808708f5027e8e3933d0512021c045807f08f6471c99e828908aa1a9c04f988902de4d5204fd1c7267a0a24126802308aa089c4a58f470a9a47c2045c07f267a4ebca6080870116154c0498787013b044c08b835f0f82061c30e80851346393a049d1c7048211544c8856310b1022e04380570116024c230844f07ee17a2049c0570126062c63240938116021c02b80931a0e17ec2f4409380ae1b7404591c7267a021cac593af024a01fc1188773013e024c1d1887906e9024e02b87730dba19ec04988e5125a0284519809c8143015c6e185f31b71027e02b8773275e01fc99e867b0126239449687e3013a374496d8dca813b015c04e8dad0aae369204ec91926d2382a049c7732aa1022e9d7808700fe4cf433d80570116024c5ab8ce11a76310c69989190ee61b5a049d3af024a021c03f933d0cf6471c11880570f6e024c36e8295013a33f46838d1919ea19143808919095e48fa04ec6dd024a471c1188773069253e2049c057187231d462a8c5d0ee60d241b988771231022ed0383ed07e230e2043d1c704864cf414484550dd6021ca7a85810ece15ac03e84a702ee4ab427380fd01162c5403392bf0bc2480c7c64087a38e090c99e8289025e04c40bb8a750b7901fe03f87c126ee1cc42e980dc80ff1e4c4ef8812802f5ee430c963302925ec40fb97d9188e01cc00b84212459002630c800880af0dec02b80930759015e16080570fd20b3403f82c506f604440c08c3309560b92041c109267501feab6805786f6015c168809d059a1c1c16a807f05ca1df420b9269125a46f4041834532aa0b148e980868107020c1bd805705a2027416682d50efa572c162954332960d8404f408380fe020c162954332aa5c7c04f4083995a01fe03f8083013b1fa41d6807f80fe0b02043d5410295015e16a808705ca015c166809d068a0b0411c82c52a864b5cb77809f86f60b042fc88150401) (ReplayFast.packedGroup 6 0x9e1a48026806b002404281870f26052400b8b1704de00d400980111c5e061c4da87930292183404c86170496004c21182b10ed21dac1ac835b00d602740278075018611e417781f2809f061c17687930292183404c801301aa013c06483111012273c233897a809f061c3068171038607cc598804e813b0a7418a89bd049e2dc4cb58b68806b061c306817100ba004c00883e7017605243c98035053a031c06e825d1c5e1da41c58a05096500d61a486b5004f25442514017810a061c004826f002605240fb992b0afa173c2118099002e00d40138d10806b05240fb80350f265f5c03996070842052454784731005005e05d80350f26052407f89b50186112c06388b9020a03644bd8e3680230f9c00b4009813a00240428187008a004c00881710b9e0524183409d801202140c3860d02e201140084009810a01740c38b170a320fb40228013001213ec04e86170c1a0e3408583a9095e1c140b88013008a061c068840b0ee21dd4c5c842d126224bc1d188ab1142159c3d085bb00d6115c31484f0813b02140c38519162e002427d804500ba0fb4074809c81d7024c0b840e9810a061c58b805d07da02e420580cf832a29a204ec01300ba0d240c3842d01a20e8c2058149006a1dc43ba992b03ee15f40bc85bb0f42244448791bd23524ba4c5c86b5019e0e32008c09d010a00440c381c30026454c87580eb2202052482a409d810a2c5c0c386190c2e0274cd8838c813b004c02e83490c4e027419683a90e0a254435a8059085a0e8c08583b9076e0eec053810d0906161c3b897a8813b4c043b983490c4e17cc38285fd12a22d9435a810b085a034405383a307720edc5cb810d33c619ec090401d8d6a0c841d3401984da08ec00c801d013a07fc9bb81fc813b07f49ba823a803b024c0fe401985d208a41ea8775023a1f3c00c83232ada03a200cc92d237a24c446282e904520f543ba83c7013a0db400e8019081a136c9748c3b0eba08fcc3481d9020655040d5410381d208a49ae828d0205006630d801d125e228449888c511d20474074879305d208a41ea87750f72006418781030c8a5e141279827047e1dc409c855d046a557200cc11d01d25c7400c86d9035500761b6801d01262cf208ec0e905d21c1c38286ff081a0764953830e81d304b40bc82e901d21c1c20692d704a903a613680e902fe024c174841901d207649b4892f116e08a41ea826d048e0db44bf848d061e05fc08e40e984261064174822907aa09b49ba836d048e18842df8c9508ae0aac074412d883204b4498892d118a4a041b6956f0d5a1ac425684af03ba0764478810188aa0402096c2e904520f543ba812d06464b6c3e7830f0e0e24ac206412d827604d4174822907aa1dd4c03840d078e4b6c09b830f2e3a04b209dc349047e04de174822907aa1dd4c03840d25b60c5c187413585d208a41ea8775026a234497383d30d661f3a09ac2e9083208a41ea87750f9e1ac4ab7836c813b0f1c12a404b813a14ec15540158096005203fc72100fd01263908048810f1c8404341338e420c2a007c721001d015e02b8014825f1c842a741299376005201ec03d0029049e39089c6824b0d9400a41238e425f0a090d8f9002904763458014823765b400a41178e42531a086c9830029042e39084d8820b532400a41038e42133a080cc29002903f6390974c81e31c848a040e9a4820052072c69700290386390896681bb61f400a40d9adea005206ac72123f1034e39086a681a31fdc00a40cd8e820052065c7350029031e3888014818b1c3c00a40bb8dce0052053c6e5002902863708014813b14f400a40958fce0052049c7fb002901862a48014809b1f9c024404b87fe0d4401e8be9085a0e140b5821504910126ab6804d009253343c6809300c2012c3f283572e2e2c9cbcc84211c5e1a9c03c811a809b5d0c024c06100961f943f480490f1a1ad4060804d2b21024e03087e50fd2012435a80932b220a7a049c06100921ad4049804b002a1f943f4878d009a197ca66809507ce1094200809d014200dc61540a1a99a1f3430082e9083a081433e9106813b0bf46538251190e2e846588cc708b6459a04ac78d0fd21f94025806100921ad4b8b804d8f860132049c06100961f943f480490f1a1f0c38c95ff0d6a0a94026c081009a0302030d1b70f1a1c6c02584230842038496b976324f60cac5ef404b802a024cb9993f12f72089402580e1019207bc95a91df2872131443180608097108c025409380921e343548b6280c31fa4ace8085045e042c2f9854e809301840248423235d0186024842300963d5402484272119016e34e88d880970114c008084809300540249543084a012c190805b235e10a43f287e9014e2fa404e405b80921094b8b4049802a012c19087e905da1e3402d80612bfe1f7ca6686c90fca197c049954306ae0f741f285dd0a26108408c95931466562c04a942f2f3201e40388a6d0d4e59dc0248171186e0a0426b4095946653343c695ff0fd20bb41288049296a50b2024c04905ee071c7ae406180c20054025805b06421fa404a87e50802020413d405b80b656141ae878d1c5d024e00a804b0cbe0c843f480852a8609ea02dc78d12be1f9402d82ed01265334b9a92b881271f743f4806104d20072030c0150096600404295430125016e00a804b00b6)))) (q (q (ReplayFast.packedGroup 6 0x307c1fd841a806b1204abe4031a2fa41540eb8f88804f06e40df997c802f558c814401181a2024c06040098012064c00840138fd2004a008c0090032009c01a801117d653b454e4011802e108401a80432c4a130400495c905da00440278031004e005c13782d30fd2009431a82f309d6189c15880190c660bd424780752b2603ec03380ae80eb5ce41d2806781de22c2021c009009e00c401380190c6624e4ac98c62806300d400b826f05960b7c02780110fd2002401888e70a0e0092018c035001253b4008804f002e09bc15882d305b2009c00c8939015a564c4bb84210c66037c0ab8539059e073c0188042809f00d400b802700220024040804f2b261f9400c806700d753b449c4067810200643b08767312e00942e985b50a2a387a027c0170022020400487e514d21882021c04103aa2a6c2479078806b009c0088ea32b26009c00480191272009c00881a7004e0044c788017002200d404087e50846108401380091d4618841de8cb500f201c428a808a806b002400c8011004e3a8cac981a10c6a2efc21183d108420cd413b863302a63a9c12f87e9008600d428a80248087004400487e904de293401240358c4e00cc27580248067123c0de902d030a1cbc45984cd1db9005e01380170022002400c80352b2600cc0e24035804e3efc008403385760d4ca764027804e005c212909d1cfa0044004801922fa2b640ea95931f1253b433540278c720044214800927c64aa40608027084a03443f280350066049c31b92932ad21dac47a965e806b005c00480191c8a39e456e8ade8067002400b801101821094068842b003200cc2c9959318b60a643d381de8067002400b801101821094214802701a200d43f2879525524f8c215801901f253b428e8f57029a28dcb14960b00ea166479a8547091e09dc57b8add26ce3ff4019843b14f2290a013c4250012004406092a927c610ac00b8019004e010c31b8123252614240b593fb0b3201ac4f681d703a63d0a021c009002e00440608027006a1e5421584290032013c0798c5b043a3d5c0a6902f00ce280480f848f13da010c15793670b81019e0798f5729da594c3b087670b6a625a027c009002e00440608027006a1e54215842900320c4cacb804f043a671c7ab814d146e58a4b0581df1e6a151c247806700d66214327807504ee48d47fe85da80eb411484881d11ef501ae2159597066e1f94b1c8b510049019e24782ed0c7a407c157958b04ee202c0338ee6809f00242158313066e004421480170182009c01a82ed0f2a01c406d80f90c7a562c02787a70532236c50085c1203e0abc773848f04e205643d98a371016019e9c48883104e51b2027c0170022002400c81df2b261c2a01ac42b003201eccd2859b01e61eb40ef40278022034406040258c460444312401780120f9c0088019002e0aec7df835329da564c49c4017802e121400885f5004d005e31c80110012005c01281c11da1009e013812b0405009e1fc83eb0695009600880090032393c0df94ed1f6a42947a59593083d005e00c817b02fa15441fc8cdc80271f9404040118012006402e8af3069200440688017004a1dcc1f68013004e2dda009cb9700262e6a013c0110125009600b800903260044068805d15e60064231840b065a10548528e4701d60cb43ba801908c60d241d489cb0d6a189c2f8968f0c460e04a7583a6802f004404a4013882a258a008c02515e601740c380090032064c008801308c60ea420580b924720cb43f48171255200d400b8615071a048c297909880272bcc02e8187001200641f68a210d6a009c0b88b250be62e6c3c593fd0c2a004a013caf3002201740048019030e1fa4592879307da459c4918875154e24748f388a1124a23144748a210d6a1b543b9834904422e6c4c4940905221acc2b392df021e60f44a4860917010046004805d15e6009c3fc83ed02e21f9400840278fca00240c3805d15e600943fc8171006a00443118519096629a411699c6804b009c3fc802700ba2bcc1a4818700120064012860b0c12013c35a8067065a13ec110898513125da45c0877312920b6c5d6971d163d019e02e8349082a0b8c231840b01720f3a027c3491442118c2ba832c804b009c0c385cf15e6017400486430fd2013c03387930049019e00c86b5263a2884c37805f065900960c380270b9e002401285af0ece486c0c98643009e4d5c00c816704de10841cc94d700b100960c385cf0c86013c07b8497004a14144bd98ad28ae5dbc98e4025830e173c32184970282013c07b85051352035c033802501220ed412c94c4809f064c479402782e22bcc02e8187001200640138035164a288435a85f317361e2c9fe4035801200640c3805d0326118c01a80cf055500d602e81870f164ff435a84112149009e004819302e201745798349030e006400b80270a320fb405c846308161f9431184fb0aea1ad425994eb0ba639343158e40804f064c0b8805d030e00640088615101a166c01380138026165a013c19300ba006423180bd0c56426a00bc17100ba2bcc0c3800900320f9c13780990022185400981e9025d004e12587c122ce288449286b511562aac38d85f3016e2dd45b286fb297612a448a40118032128c1a48b2508c60f3a004c085162e061c02e800907ce004c00880170c1a05c401380350d69) (q (ReplayFast.packedGroup 6 0x18c4ff83e70762105437c85a10556173c3ad8757048a08cc02c84a90cae1bcc1d984e5015202ac2448702803b006c00e805d030e00d43fc87e908160cb41d4877531ee017c00c831730de105423186b5071a2244c344035803a061c00d98f7003a061c01b832d2c66006c01a8018806f00740c3801b0f9a63dc034401d8036012419680372a860ffc00e87f9007624c443488c5019100ee02480b706590076024832d2a8600dc00e84d108161dd401d852712dd00ee00d8049065a0ffc01d82ab2b0a017ccaa87152aee184437181992df900ee00d8087025d00de9f8801b8012550c05c800900922bcc03e9167123a46a401d86b50122006c1558627006e2c6c3ba9425003255b40db40378036024401d86b50dfa02e403e84d12ce200da00dcaf3017201f48b3891d2352024400d8008812300ec35a86fd15e602e403e9167124a2314994800900922c7c190935d06de19ec11880910ff25e4c0b898a316e1024601d86b515e602e403e9167124a23140048049163e4ca415f809b26ba19ec155809104964cf45b84091973617dc1648b7080772bcc05c807d22ce247446380090092024404e82ab007602ec5cd824b17022dc4257800926ee20545c79571329500ee0048049012201f404e80b90076092c5b88afb001100ee2688af322ce24940048049176e1c7401d80ae817749842118044815f24ac5d6409d8012012404887f904e90246004807d15e61be415380b922ce24748d48925118a134496f8091013a006e3fc8171308255b400d409da5b62ea2048c0b900fa134433f407d80fa102c0048049065a017c155809d015e0a9c04884232e5902be33d800900920cb41d3828b0d6902760048049065a01f402f83a7013a02bc05bd56d30820e7a057c6b50012012419680b912624ca4434836f046202bc00c841706062384580838c815f00243c892a106be471c466812e813b01f40048049065a52c402f407d80fa55b4004407d8012012419687f902e21be41d380b9073e61044989329118a01f435a801d06de4d74c5182310cf65e4c1c0407d8012222400480490ff202ec0e187c3084a108c31080b72e3e02bc38e83d92ec601f40c88feb013a1eba05dc39f0092006405d8423084a498405bc171071a14bc196839f308224c445583a90c3a12bc29084f502f202dc47940bb80920cb495a804502f2033a05cc00900920f9c05e80c709fa02ec05c839f055661044988869118a46dc06440cfa4c20ea463f838c819305c41d386f909a2012435a801d0f1e628c395838d0702149c25a80c9082e00640229577238649248d7810b15925342064cabd11c1031eaa18008817b00241f382f081772bcc1fb80092a8608ca05cc00900921fe4aa184fd0816017c05d80b9073d02ee004804909fa1dd41f383a70012024435a9585235e02ec00c9577031a61bc309812e8177509420b8931051a21a4181838c817300243fc954307ce012427e805f0122007420584d107ce00248d7817907521dd4667852112de0e0425498a0812300249c292b50e2e56143b5811f02f2212c097838115e20ea4667839e809f173495e96d4808f064c0144035838601240c98007006a011c7824035838601240c980070c4e2fbc30f400b8326001e05d8019000e02e456c40078052006407180f3009e53b401a85bb000e0f9c7a480910352002a048c00907ce006402e81870306515c1d483f108524de4589400b834a002c75b4035805202bc00c863f20ce013ca208035015e00a431f8007009e006416194ed1f3207548ca4035815e00a431f800700321fa48ca81d51f32024402e84152ed1001e0278029015e006431f8219043610ac05d80e329da02f4004836107620e5c84790212166001c768909502aa00bc07394d92ffa00d485a40bb8176002406780288177013ca209421017310940144091a5ae0d1a027c04f0f8600241b087c10ec200a405780191d12393c56f817d02f6105c5178a2b15c6609c1d8863f0856095c73b8e931ce61b7c0b084812ffa03bc3208e90809f1f0c02e87c100323a24727841515bd00a600c8beb00322a740149441009d00a6a768029015e00640048ea30fd2024c02e80630df250841f3806724722c4c57f83a88053013c05c802906ae550c05d85a50b5a26a49e0809109de0f8a05cc029157e02ba014c0c7005202f400440298192031c00494ed015e006432187e906ae5cbcca5816724ee477c96b802901725dfc6a180730f220934cf88ea308422bcc35a8eeb30b6105c5b840c9818e00248e880ba818f53b475180c3b2aa061a057c0af018e03245698018815f02bc06380c280d3002403482aa8187061c4ef8008815f032400c8a9d0192030c063944129da3cf40b8927725ae26540578a09147a294a064c0c9019f10948d740c98012030c06394410cb1031e3e18767001203240638beb003103263e1881f2cb2393a063d31508a604c42bd40c38186013c05e8009003210a407180f318b6669494e83868187109402740bd8f86006493b92d70d861b2402797b301c502be36486cf015e4efa05dc35707ca02e636486cf0b4e0a9c057ca090a3502763d4876c81330064310808b80f60292029c1630e4a014c3cd84b080cf1024033407b94b65f8203ad8f70011019e2008008809f2b540fb8018802f56b400b404380860fe41fa81b28087) (ReplayFast.packedGroup 6 0x10844758237010a109403380270c4e021c053933b31e25b7c089983f0196294a013d6090e45008e00b8085010e034200fc045084223ac11b86270102004c00b8067020d007634d997e802f011421088eb08da08da00ac1c303262efa008c009010a0064002c1c3000a655400891af24ee001c00d82ad002e03041dd84250029005e0089277055a46bc00280170842005200bc1c30c72001a00ac01b25ae652c0e187c3009225da008c011038600540518011258e005402682ab03861f0c00892c70036655400a80c1011653b4002803d002e10b401181ae802f070c3e18011258e006ccaa80150182022ca76800523f61084a8d40158386655400a842923f6006c00284210805005600892c703866554aa180052b0e0e5c00a8093002e009c00f82830039009e00d87c329da05b499a401f814a287402d86350e4a293a00ec01b01c2034cb3b807923fe4cd200bc397084609fc57e40158036070ccaa98e12a8659e400284250c7206ea008c015084a004200ac1c302121f0ca20801b000a4cd2008c1c302323d52002c7c3006e0074aa18357003e56148d791c3055a005400c8005258e1e1c1dd8011006a1224a5540158036021403f8014800b007400b81c332aa0014013805d0115009e0e1801f23860ab436791af2b0a0d5caa1801d006e046400887930052087c01384270069009e00e95430386007c8d795850232470c1568017009a042ccaa81288023009cb8380108053007c8e19585055a46bc08c802d038610e400f91af2a86007401b87c305e2524c0138011807a10b2002c01f23861b0c924803703861f0cb4e801d002e01340859955000a004400d40058386001200fc01d002e00dc02687c3008a006c00c80290062020401d808b27024e3c03982ab0842031402a80a1003d00ee3e18045288200a400d80170062020400e8082806300a402292c702121f0c02292c72882006c00b8357003a01340189a0b2676168c31040318f860114963869107760d5ca808b4a8053011400d801707fe0074ca5927700520ab44cd80c0803b1094ac28037003a003400d8c190109007621291c3235e10a400b803727c60154a454017806e00740278017000e38ac00d8019009a10942149543058e0d5c1ee948b023200c427e84170085007600b804f000e006401b801d0076022a00ec017009e001c00c811932aa00fc00e8190807f005c01f404587fe0112027c627009a063c00d403f806e006c04280070032109401f8069011500fe00d8085000e00eeae4805e806b56942164027ae0e00eca174017806a65543fc95430c6618d404986390c4e00dc00d8111007e013c00b95932e0e16ac21640178036005c08a91ff00ee2bf200bc0190ae257240138016809f550c01f801b32aa006401b84230842018c032958700b2013cae49677143a0384029805a80cb0464a17884500e259dc37584e480c7006ccaa9543006e0134b8580592b2650bc038938f0712057c651860305ad016600d9955006e561c02782530d09013e00c91ff00f201dc03880d3271e02c402d804f249500fe00d8019006e01343e1994b24ee46bc01286c30d920ab4211842109d600fcbd38ea3009351043d1991d127100fe93b86c30036655400c8037009a130446e95c9127202b429c80df2b265e2413b8f8b059e123c17b858902be282a01ac093009a019401a403b81fa10b201bd1b7084a4b5c00d804d009200dc0128059236e0d5c01d842319fe0cac31994bf1c5d00de8db8425236e108c00d92d72a8601243e1803f00be4ceca20803680b346dc21280492a864b5c8db801b2e3e016403a811b0656018a03ac04d05564b5c8db801b00925c7c02c93f1258e1094034d5930105016602493f1009a030401280590c4100763e18089011e0072031c01b0032022cb04816d2675017e047801b02d24cea02ec0c10035016638e87850846174c67f97630656145447d4049a7e20116042801a807f4fc400d80852c12042401b403ba7e2006c04291b725ae1f0ca2081130322023c2118037a7e2021400c804d19fe009403d40238036021402687c32882044c5439443013100760e1801b011651040d8401b8046006c00e840a803700fc011803b065a0ea43ba801b071a1c1425780370c465374003892f125a05e445092810bde11d42ae874f2755006e00d8037020212ca01fc03f0602002201fc01b0126006c01180d12ada102c1cf803f003600f4011803b065a62e493a838d0e0e498435a403f8046006c068840b002a2bcc3b8956d073e05c449788a125d619ec01f933d070100fe01182ff02e100ee00d8094804700dc011809f030d00561d880148047008cab68075003603ac01d95430c4e165a01dc01b01a200ec00c800900ba10545cb9435125a657401f403b803602545cd80238036024c01140378036024a00ec0d10037007402481870f82277c00d401d806a006c00e80c2806b00740c387c300364fc41ff9591008a56141d8941b18322aa4216401d803663dc00d801d32aa01a200ec7f900360074caa805c803b0aac2e7801b0c4e00642c1801d078e018c0c98415000e18e431a8133126223a401a86b507621e4c18b982702ba0a4c5d4896d049e3a1473a8e591d0625e448680ed0b9500d600e801b078e018c14b8415026624b48de86f90b4200d4489803e806b006c00e86d5078e))) (q (ReplayFast.packedGroup 4 0xaaa007d1a32036292a001c3b1085a0834142834f29660efc111800303f23cc407a83090bc60074c774003a9fe050c1d88787041a52cc111834f077e10b454f82ef032e014404b80032d220e7401a86990bc663ba001d4ff02860ec43c3820d31ee52cc11187e5085a00f41a7806f000603c440f81e300d9000e3c3842d007a0bec2eb8035022e2272000c425002e000406880930249000600b8013000600640028009069e108c210842500ce003c71798270002020401286210b462a2c0a085a926b61afc36286cb09660a0c29f8d0f0a3d000631a863302225c040ab800906c200640c980251d463e2c4bb83a52e7213acb04946123fa09dc29c82cf10f62204247804105ee20749618001017d003e00c83e70f0e1e4c3c880810c4e18d43198193004a003c00a801f2c121384751975d2e02192c0d0906c803f064c3b18761003224e4a20857a802b064c00c80152c4a02d4059893900e20084911401589d6064c00480191d4e097c751833507a205841c1970104ee068400a89390a2a00ca00bc0030032001421280468007108c210842500ce021402288eb06c20d3c11b8627002e007c01180290ec21f0440f982f0556012c013999b021a01840668e771ce638747498a1f22f2039423e8e95005e124c00193fe8053008c00f8017008a) (q (ReplayFast.packedGroup 3 0x65541eb800525324c540c980070c42159c54586bf0d96139425940058022000ccaa86390015000e00186270fd20af4caa80470006189c3f482bd32aa000408880390326006415d835300d5000e000800300320014004942107ae003c02381930c420d4c3c38d04801f00641558125000e42dc2bf81131aae510429b4003800202141d8842d007a01fc001800f05561f0404687dd03da0aec4fb87a4801f000404283b1085a00f403f8003041a50841a798f70fca52cc3c394ff077e187411181f1028607b40cc800f002613e428f849b076a00aa009c78706a60f7a007c6c5245e0f7a001c3b1085a00f4106800f0006) (ReplayFast.packedGroup 1 0x1b0002004410680030856001410b800d042a0c34a7f82870556015c4ce40058022000c000942102d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39695 : (runProg 6 (evenMask 217) (s39695,get4 s39695 0) p39695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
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
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h91 h95 h96 h106 h109 h114 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s39695 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,(R (R Z7142 u47 47) u95 95),(R u1 Z4 1)⟩,⟨Z759,Z4241,Z759,Z759⟩,⟨(R u96 Z1528 96),(R Z5029 u109 109),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u46 Z2364 46),Z5849,(R u46 Z2364 46),(R u46 Z2364 46)⟩⟩,⟨⟨(R u1 Z176 1),Z3585,Z7310,(R u1 Z176 1)⟩,⟨(R u68 Z1004 68),Z4546,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,Z5194,Z1818,Z1818⟩,⟨Z2673,(R Z6577 u95 95),Z2673,Z2673⟩⟩,⟨⟨(R u68 Z378 68),Z3832,Z7477,(R u68 Z378 68)⟩,⟨Z1152,(R Z4748 u78 78),Z1152,Z1152⟩,⟨Z2008,Z5388,Z2008,Z2008⟩,⟨(R u53 Z2818 53),Z6843,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z609,(R Z4043 u78 78),(R Z7751 u47 47),Z609⟩,⟨Z1326,(R Z4858 u78 78),Z1326,Z1326⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z5689,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u121 Z3026 121),(R Z6989 u47 47),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3385,(R Z7185 u47 47),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z4310,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5059,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R Z2450 u109 109),Z6040,(R Z2450 u109 109),(R Z2450 u109 109)⟩⟩,⟨⟨Z248,Z3641,(R Z7364 u95 95),Z248⟩,⟨(R u117 Z1058 117),(R Z4622 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1860 68),Z5256,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u114 Z2705 114),Z6731,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨(R u65 Z431 65),Z3875,Z7529,(R u65 Z431 65)⟩,⟨Z1186,(R Z4768 u78 78),Z1186,Z1186⟩,⟨Z2027,Z5416,Z2027,Z2027⟩,⟨Z2859,Z6891,Z2859,Z2859⟩⟩,⟨⟨(R u46 Z656 46),Z4088,(R Z7834 u47 47),(R u46 Z656 46)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z4886 u78 78),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2226,Z5734,Z2226,Z2226⟩,⟨(R Z3075 u64 64),Z7047,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3471,(R Z7229 u95 95),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u114 Z897 114),Z4416,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1734 u42 42),Z5108,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u128 Z2500 128),Z6236,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨Z310,Z3729,Z7411,Z310⟩,⟨Z1103,Z4666,Z1103,Z1103⟩,⟨Z1924,(R Z5289 u109 109),Z1924,Z1924⟩,⟨(R u117 Z2740 117),(R Z6761 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3971,Z7618,(R u91 Z529 91)⟩,⟨(R u96 Z1226 96),(R (R Z4791 u78 78) u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2061,(R Z5559 u109 109),Z2061,Z2061⟩,⟨(R u128 Z2902 128),Z6921,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u46 Z672 46),Z4120,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨(R u96 Z1433 96),Z4914,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2249,Z5797,Z2249,Z2249⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7073 u95 95),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3528,(R Z7269 u47 47),(R u68 Z160 68)⟩,⟨(R u91 Z958 91),Z4502,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1788,Z5164,Z1788,Z1788⟩,⟨Z2634,(R Z6337 u47 47),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z340 4),Z3763,(R Z7441 u47 47),(R u4 Z340 4)⟩,⟨Z1123,Z4724,Z1123,Z1123⟩,⟨(R Z1972 u110 110),Z5336,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 (R u114 Z2780 114) 117),Z6788,(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4019 u78 78) u109 109),(R Z7679 u47 47),(R u4 Z566 4)⟩,⟨Z1288,(R Z4838 u78 78),Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R Z5655 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2935 121),Z6947,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z733,Z4184,Z733,Z733⟩,⟨(R Z1497 u95 95),Z4972,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2281 106),(R Z5822 u109 109),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7109 u95 95),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3341,(R Z7155 u47 47),(R u1 Z11 1)⟩,⟨Z780,Z4248,Z780,Z780⟩,⟨(R u96 Z1537 96),(R Z5034 u109 109),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2432,Z5864,Z2432,Z2432⟩⟩,⟨⟨(R u65 Z206 65),Z3591,Z7333,(R u65 Z206 65)⟩,⟨(R u68 Z1012 68),Z4551,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),Z5206,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2690 u50 50),(R (R Z6592 u47 47) u95 95),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u1 Z389 1),Z3839,Z7501,(R u1 Z389 1)⟩,⟨Z1161,(R Z4752 u78 78),Z1161,Z1161⟩,⟨Z2012,(R Z5394 u109 109),Z2012,Z2012⟩,⟨(R u53 Z2822 53),(R (R Z6853 u47 47) u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z620,(R Z4047 u78 78),(R Z7766 u47 47),Z620⟩,⟨(R Z1338 u122 122),(R Z4872 u78 78),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2198,Z5700,Z2198,Z2198⟩,⟨(R u121 Z3036 121),(R Z6998 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3422,Z7192,(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4387,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5069,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u46 Z2465 46),Z6076,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z264,Z3683,(R Z7374 u47 47),Z264⟩,⟨(R u117 Z1065 117),(R Z4630 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,Z5264,Z1871,Z1871⟩,⟨(R u53 Z2721 53),Z6736,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z462 u42 42),Z3880,(R Z7543 u47 47),(R Z462 u42 42)⟩,⟨Z1198,(R Z4775 u78 78),Z1198,Z1198⟩,⟨Z2032,Z5525,Z2032,Z2032⟩,⟨(R Z2881 u64 64),Z6901,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z660,Z4094,Z660,Z660⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4895 u78 78),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2233,Z5746,Z2233,Z2233⟩,⟨(R u128 Z3084 128),Z7057,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3489,Z7242,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u114 Z905 114),Z4470,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u106 Z1743 106),Z5114,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6272,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z321,Z3735,(R Z7420 u47 47),Z321⟩,⟨Z1108,Z4672,Z1108,Z1108⟩,⟨(R u46 Z1935 46),Z5294,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2745 117),Z6769,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u91 Z538 91),(R Z3980 u78 78),(R Z7630 u47 47),(R u91 Z538 91)⟩,⟨(R u57 Z1242 57),(R Z4797 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2068,(R Z5564 u109 109),Z2068,Z2068⟩,⟨Z2908,Z6927,Z2908,Z2908⟩⟩,⟨⟨Z708,Z4135,Z708,Z708⟩,⟨Z1448,Z4920,Z1448,Z1448⟩,⟨(R Z2266 u42 42),Z5801,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u128 Z3199 128),(R Z7079 u47 47),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3540,(R Z7290 u47 47),(R u68 Z164 68)⟩,⟨(R u4 Z973 4),Z4510,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1796,(R Z5170 u109 109),Z1796,Z1796⟩,⟨Z2646,Z6379,Z2646,Z2646⟩⟩,⟨⟨(R u4 Z347 4),Z3789,Z7448,(R u4 Z347 4)⟩,⟨Z1127,Z4730,Z1127,Z1127⟩,⟨(R Z1976 u110 110),(R Z5355 u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 (R u114 Z2784 114) 117),Z6800,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4023 u78 78),(R Z7694 u47 47),(R u68 Z581 68)⟩,⟨Z1300,(R Z4844 u78 78),Z1300,Z1300⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5660,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2941 121),Z6961,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z740,Z4207,Z740,Z740⟩,⟨Z1505,Z4978,Z1505,Z1505⟩,⟨(R u46 Z2302 46),(R Z5831 u109 109),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z7119 u95 95),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R Z7170 u47 47),(R u1 Z18 1)⟩,⟨(R Z784 u32 32),Z4278,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1567,Z5040,Z1567,Z1567⟩,⟨Z2436,Z5869,Z2436,Z2436⟩⟩,⟨⟨(R u65 Z213 65),Z3596,Z7343,(R u65 Z213 65)⟩,⟨Z1023,Z4596,Z1023,Z1023⟩,⟨(R u4 Z1837 4),Z5228,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u114 Z2696 114),(R Z6664 u47 47),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u65 Z415 65),Z3859,(R Z7509 u47 47),(R u65 Z415 65)⟩,⟨Z1174,(R Z4759 u78 78),Z1174,Z1174⟩,⟨Z2018,Z5399,Z2018,Z2018⟩,⟨(R u117 Z2836 117),Z6869,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4056,(R (R Z7784 u47 47) u95 95),(R (R Z647 u78 78) u109 109)⟩,⟨(R u91 Z1377 91),(R (R Z4876 u78 78) u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2215 u47 47),Z5707,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7007 u95 95),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3441,Z7197,(R u4 (R u1 Z37 1) 4)⟩,⟨Z864,(R Z4392 u109 109),Z864,Z864⟩,⟨(R u1 Z1663 1),Z5077,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6108,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨Z277,Z3694,Z7386,Z277⟩,⟨Z1076,(R Z4640 u109 109),Z1076,Z1076⟩,⟨(R u53 Z1887 53),Z5278,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2728 53),Z6740,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u106 Z482 106),Z3884,(R Z7564 u47 47),(R u106 Z482 106)⟩,⟨(R u96 Z1210 96),(R Z4780 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2040,Z5535,Z2040,Z2040⟩,⟨(R u128 Z2890 128),(R Z6908 u95 95),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z664,Z4108,Z664,Z664⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z4899 u78 78),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2237,Z5751,Z2237,Z2237⟩,⟨(R u128 Z3097 128),Z7062,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3496,(R Z7248 u95 95),(R u4 Z144 4)⟩,⟨(R Z938 u27 27),(R Z4484 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u114 Z1750 114),Z5136,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u114 Z2605 114),Z6301,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z328,Z3741,Z7428,Z328⟩,⟨Z1115,Z4702,Z1115,Z1115⟩,⟨Z1951,Z5304,Z1951,Z1951⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z6776 u47 47),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z3988 u78 78),Z7644,(R u4 Z551 4)⟩,⟨(R u121 Z1268 121),(R Z4817 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2077,Z5569,Z2077,Z2077⟩,⟨(R u57 Z2918 57),Z6934,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z716,(R Z4158 u109 109),Z716,Z716⟩,⟨Z1471,Z4938,Z1471,Z1471⟩,⟨(R u106 Z2270 106),Z5813,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3233 u64 64),Z7085,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3548,Z7296,(R u68 Z168 68)⟩,⟨(R u4 Z982 4),Z4528,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1803,Z5176,Z1803,Z1803⟩,⟨Z2659,Z6471,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z361 68),Z3803,(R (R Z7458 u47 47) u95 95),(R u68 Z361 68)⟩,⟨Z1132,(R Z4737 u78 78),Z1132,Z1132⟩,⟨(R Z1998 u47 47),(R Z5365 u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2788 117),(R Z6820 u95 95),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4035 u78 78),(R Z7703 u95 95),(R u68 Z589 68)⟩,⟨Z1310,(R Z4848 u78 78),Z1310,Z1310⟩,⟨(R u106 Z2164 106),Z5673,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2950 57),Z6971,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z749,(R Z4222 u109 109),Z749,Z749⟩,⟨Z1509,Z5000,Z1509,Z1509⟩,⟨(R u46 Z2350 46),(R Z5835 u109 109),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7126,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7178,(R u65 Z24 65)⟩,⟨(R u96 Z803 96),Z4294,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5053,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2446,Z5972,Z2446,Z2446⟩⟩,⟨⟨Z225,Z3620,Z7356,Z225⟩,⟨(R u53 Z1041 53),Z4613,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1853 68),Z5247,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2700,Z6716,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z424 65),Z3866,Z7516,(R u65 Z424 65)⟩,⟨(R Z1179 u95 95),(R Z4764 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2023,Z5408,Z2023,Z2023⟩,⟨(R u117 Z2846 117),Z6885,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z651 u109 109),Z4068,(R Z7805 u47 47),(R Z651 u109 109)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R Z4881 u78 78) u109 109),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2221,(R Z5728 u109 109),Z2221,Z2221⟩,⟨Z3066,(R Z7028 u47 47),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3462,Z7220,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z888 u50 50),Z4407,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1694 65),Z5084,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u128 Z2490 128),Z6172,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨Z301,Z3721,Z7400,Z301⟩,⟨Z1092,(R Z4647 u109 109),Z1092,Z1092⟩,⟨(R u117 Z1907 117),Z5284,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2735 53),Z6746,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z515,Z3907,(R Z7594 u47 47),Z515⟩,⟨(R u96 Z1217 96),(R Z4785 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2057,Z5552,Z2057,Z2057⟩,⟨Z2895,Z6915,Z2895,Z2895⟩⟩,⟨⟨(R u46 Z668 46),Z4115,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z4903 u78 78),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2241,(R Z5792 u109 109),Z2241,Z2241⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7068,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3503,(R Z7259 u95 95),(R u4 Z152 4)⟩,⟨Z950,Z4494,Z950,Z950⟩,⟨Z1771,Z5147,Z1771,Z1771⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z6316 u95 95),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨Z333,Z3758,Z7434,Z333⟩,⟨Z1119,Z4718,Z1119,Z1119⟩,⟨Z1963,Z5311,Z1963,Z1963⟩,⟨(R u53 Z2757 53),Z6783,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4008 u78 78),(R Z7670 u47 47),(R u4 Z560 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4822 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2081,Z5582,Z2081,Z2081⟩,⟨(R u57 Z2926 57),Z6940,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z728 u47 47),Z4174,(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1479,Z4948,Z1479,Z1479⟩,⟨Z2276,(R Z5818 u109 109),Z2276,Z2276⟩,⟨(R u128 Z3242 128),(R Z7098 u95 95),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3570,Z7301,(R u68 Z172 68)⟩,⟨(R u4 Z989 4),Z4540,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,Z5188,Z1814,Z1814⟩,⟨(R Z2665 u113 113),(R Z6536 u95 95),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u68 Z371 68),Z3827,(R Z7471 u47 47),(R u68 Z371 68)⟩,⟨Z1138,(R (R Z4743 u78 78) u109 109),Z1138,Z1138⟩,⟨(R Z2003 u47 47),(R Z5382 u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2808 53),Z6833,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z599,(R Z4039 u78 78),(R Z7730 u47 47),Z599⟩,⟨Z1319,(R Z4854 u78 78),Z1319,Z1319⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z5683 u109 109),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u57 Z3002 57),(R Z6979 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z755 u95 95),Z4226,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨Z1519,Z5010,Z1519,Z1519⟩,⟨(R u46 Z2357 46),Z5845,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨(R u128 (R u96 Z3309 96) 128),Z7132,(R u128 (R u96 Z3309 96) 128),(R u128 (R u96 Z3309 96) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3321,(R Z7143 u95 95),(R u1 Z8 1)⟩,⟨Z760,Z4245,Z760,Z760⟩,⟨(R u96 Z1530 96),(R Z5031 u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u46 Z2368 46),Z5850,(R u46 Z2368 46),(R u46 Z2368 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3586,(R Z7317 u47 47),(R u1 Z180 1)⟩,⟨(R u68 Z1006 68),Z4547,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),Z5199,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2674,(R Z6580 u95 95),Z2674,Z2674⟩⟩,⟨⟨(R u68 Z379 68),Z3833,(R Z7480 u47 47),(R u68 Z379 68)⟩,⟨Z1153,(R Z4749 u78 78),Z1153,Z1153⟩,⟨Z2009,(R Z5390 u109 109),Z2009,Z2009⟩,⟨(R u53 Z2819 53),(R Z6845 u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z615,(R Z4044 u78 78),Z7754,Z615⟩,⟨Z1331,(R (R Z4868 u78 78) u109 109),Z1331,Z1331⟩,⟨Z2189,Z5690,Z2189,Z2189⟩,⟨(R u121 Z3027 121),(R Z6992 u95 95),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3413,Z7186,(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4311,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5061,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R Z2451 u109 109),Z6044,(R Z2451 u109 109),(R Z2451 u109 109)⟩⟩,⟨⟨Z249,Z3642,(R Z7365 u95 95),Z249⟩,⟨(R u117 Z1059 117),(R Z4623 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),Z5257,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u114 Z2706 114),Z6732,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z436,Z3876,(R Z7533 u95 95),Z436⟩,⟨Z1189,(R Z4770 u78 78),Z1189,Z1189⟩,⟨Z2028,Z5417,Z2028,Z2028⟩,⟨Z2871,(R Z6892 u95 95),Z2871,Z2871⟩⟩,⟨⟨Z657,(R Z4090 u109 109),Z657,Z657⟩,⟨Z1394,(R Z4887 u78 78),Z1394,Z1394⟩,⟨Z2228,Z5736,Z2228,Z2228⟩,⟨(R Z3077 u64 64),(R Z7050 u47 47),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3472,(R Z7235 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u114 Z899 114),Z4417,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R (R Z1736 u42 42) u50 50),Z5111,(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R Z2502 u110 110),Z6248,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z315,Z3730,Z7412,Z315⟩,⟨Z1104,Z4668,Z1104,Z1104⟩,⟨(R u46 Z1926 46),(R Z5290 u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u117 Z2741 117),Z6764,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u91 Z531 91),(R Z3976 u78 78),(R Z7620 u47 47),(R u91 Z531 91)⟩,⟨(R u96 Z1228 96),(R Z4792 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2062,(R Z5561 u109 109),Z2062,Z2062⟩,⟨(R u128 Z2903 128),Z6922,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z705,Z4123,Z705,Z705⟩,⟨(R u96 Z1438 96),Z4917,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2250,Z5798,Z2250,Z2250⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7075,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3531,(R Z7275 u47 47),(R u68 Z161 68)⟩,⟨(R u91 Z961 91),Z4503,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1789,(R Z5165 u109 109),Z1789,Z1789⟩,⟨Z2635,(R Z6339 u47 47),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z341 4),Z3784,Z7442,(R u4 Z341 4)⟩,⟨Z1124,Z4725,Z1124,Z1124⟩,⟨Z1973,Z5338,Z1973,Z1973⟩,⟨(R u117 Z2781 117),(R Z6790 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4020 u78 78) u109 109),(R Z7685 u47 47),(R u68 Z574 68)⟩,⟨Z1289,(R Z4840 u78 78),Z1289,Z1289⟩,⟨(R u57 Z2102 57),Z5656,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2937 121),Z6949,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z735,Z4186,Z735,Z735⟩,⟨Z1498,Z4975,Z1498,Z1498⟩,⟨(R u106 Z2282 106),(R Z5828 u109 109),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u128 Z3296 128),Z7112,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,Z7158,(R u1 Z12 1)⟩,⟨(R Z781 u32 32),Z4249,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u96 Z1539 96),(R Z5035 u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2433,Z5865,Z2433,Z2433⟩⟩,⟨⟨(R u65 Z207 65),Z3593,(R Z7334 u95 95),(R u65 Z207 65)⟩,⟨(R u68 Z1013 68),(R Z4592 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),Z5207,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u114 Z2693 114),Z6632,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u1 Z392 1),Z3840,Z7502,(R u1 Z392 1)⟩,⟨Z1162,(R Z4754 u78 78),Z1162,Z1162⟩,⟨Z2013,(R Z5395 u109 109),Z2013,Z2013⟩,⟨(R u117 Z2833 117),(R Z6854 u95 95),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z637,(R Z4048 u78 78),(R (R Z7773 u47 47) u95 95),Z637⟩,⟨(R u91 Z1369 91),(R Z4873 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2210 u47 47),Z5703,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3037 121),(R Z7003 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3424,(R Z7193 u95 95),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),(R Z4389 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5070,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨(R u46 Z2467 46),Z6077,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z270,Z3684,(R Z7380 u47 47),Z270⟩,⟨(R u117 Z1067 117),(R Z4634 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),Z5266,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2722 53),Z6737,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z466 u42 42),Z3881,(R Z7549 u47 47),(R Z466 u42 42)⟩,⟨(R Z1203 u32 32),(R (R Z4776 u78 78) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2033,Z5528,Z2033,Z2033⟩,⟨(R Z2883 u64 64),Z6902,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u46 Z661 46),Z4096,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1418 u27 27),(R Z4896 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2234,Z5748,Z2234,Z2234⟩,⟨(R u128 Z3085 128),Z7058,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3491,Z7243,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u114 Z908 114),Z4472,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u114 Z1744 114),(R Z5130 u109 109),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u114 Z2598 114),Z6273,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨Z322,Z3737,Z7421,Z322⟩,⟨Z1110,Z4694,Z1110,Z1110⟩,⟨Z1937,Z5296,Z1937,Z1937⟩,⟨(R u117 Z2749 117),(R Z6770 u95 95),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z541,(R Z3982 u78 78),Z7633,Z541⟩,⟨(R u57 Z1244 57),(R Z4798 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2070,(R Z5565 u109 109),Z2070,Z2070⟩,⟨(R u57 Z2914 57),(R Z6929 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z710,Z4142,Z710,Z710⟩,⟨Z1450,Z4921,Z1450,Z1450⟩,⟨Z2267,Z5807,Z2267,Z2267⟩,⟨(R (R Z3209 u110 110) u122 122),Z7080,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3545,Z7293,(R u68 Z165 68)⟩,⟨(R u4 Z976 4),Z4511,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1797,(R Z5171 u109 109),Z1797,Z1797⟩,⟨Z2648,(R Z6440 u47 47),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z351 4),Z3791,(R Z7450 u47 47),(R u4 Z351 4)⟩,⟨Z1128,Z4732,Z1128,Z1128⟩,⟨Z1977,Z5356,Z1977,Z1977⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z6803 u47 47),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4024 u78 78),Z7695,(R u68 Z583 68)⟩,⟨Z1302,(R Z4845 u78 78),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5661,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2944 121),Z6964,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z742,Z4211,Z742,Z742⟩,⟨Z1506,Z4991,Z1506,Z1506⟩,⟨(R u46 Z2304 46),(R Z5832 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u128 Z3301 128),Z7122,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,Z7173,(R u65 Z20 65)⟩,⟨(R u96 Z790 96),(R Z4282 u109 109),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1568,Z5041,Z1568,Z1568⟩,⟨Z2437,Z5871,Z2437,Z2437⟩⟩,⟨⟨(R u65 Z214 65),Z3603,(R Z7344 u95 95),(R u65 Z214 65)⟩,⟨(R u53 Z1027 53),Z4602,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1838 4),Z5231,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2697,(R Z6680 u47 47),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z418 65),Z3860,Z7510,(R u65 Z418 65)⟩,⟨(R Z1176 u95 95),(R (R Z4760 u78 78) u109 109),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2020,Z5400,Z2020,Z2020⟩,⟨(R u117 Z2843 117),(R Z6871 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4059,(R Z7785 u95 95),(R (R Z648 u78 78) u109 109)⟩,⟨(R u91 Z1381 91),(R (R Z4878 u78 78) u109 109),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2216,(R Z5717 u109 109),Z2216,Z2216⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7019 u47 47),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3443,(R Z7199 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨Z875,Z4394,Z875,Z875⟩,⟨(R u1 Z1674 1),Z5079,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u128 Z2486 128),Z6109,(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R Z279 u78 78),Z3696,(R Z7389 u47 47),(R Z279 u78 78)⟩,⟨Z1087,(R Z4642 u109 109),Z1087,Z1087⟩,⟨(R u53 Z1888 53),Z5281,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2729 53),Z6741,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3885,Z7568,(R Z487 u78 78)⟩,⟨Z1212,(R Z4781 u78 78),Z1212,Z1212⟩,⟨Z2044,Z5538,Z2044,Z2044⟩,⟨Z2891,Z6911,Z2891,Z2891⟩⟩,⟨⟨(R u46 Z665 46),Z4111,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u91 Z1422 91),(R Z4900 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2238,Z5752,Z2238,Z2238⟩,⟨Z3098,Z7063,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3498,Z7251,(R u4 Z145 4)⟩,⟨(R Z941 u27 27),Z4486,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u114 (R u106 Z1752 106) 114),(R Z5140 u109 109),(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),Z6304,(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨Z329,Z3742,Z7429,Z329⟩,⟨Z1116,Z4704,Z1116,Z1116⟩,⟨Z1954,Z5305,Z1954,Z1954⟩,⟨Z2753,Z6779,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z554 4),(R Z3996 u78 78),(R Z7649 u47 47),(R u4 Z554 4)⟩,⟨(R u121 Z1270 121),(R (R Z4818 u78 78) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2078,Z5570,Z2078,Z2078⟩,⟨(R u57 Z2920 57),Z6935,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z717,(R Z4160 u109 109),Z717,Z717⟩,⟨Z1472,Z4943,Z1472,Z1472⟩,⟨(R u106 Z2271 106),Z5814,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7086 u95 95),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3550,Z7297,(R u68 Z169 68)⟩,⟨(R u4 Z984 4),Z4534,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,Z5177,Z1805,Z1805⟩,⟨(R Z2660 u113 113),(R Z6484 u47 47),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u68 Z365 68),Z3806,(R Z7459 u95 95),(R u68 Z365 68)⟩,⟨Z1134,(R Z4739 u78 78),Z1134,Z1134⟩,⟨Z2000,Z5366,Z2000,Z2000⟩,⟨(R u117 Z2789 117),Z6823,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4036 u78 78),(R Z7715 u47 47),(R u68 Z590 68)⟩,⟨Z1313,(R Z4850 u78 78),Z1313,Z1313⟩,⟨(R u106 Z2166 106),Z5678,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2953 57),Z6972,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z752 u95 95),(R Z4223 u109 109),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1510,Z5001,Z1510,Z1510⟩,⟨(R u46 Z2351 46),(R Z5836 u109 109),(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7128 u95 95),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R Z7179 u95 95),(R u65 Z25 65)⟩,⟨(R u96 Z804 96),Z4298,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1578 u27 27) u32 32),Z5054,(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨Z2447,(R Z6017 u47 47),Z2447,Z2447⟩⟩,⟨⟨Z228,Z3633,Z7357,Z228⟩,⟨(R u53 Z1043 53),Z4614,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1854 68),(R Z5250 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2701,Z6719,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z427 65),Z3868,(R Z7522 u95 95),(R u65 Z427 65)⟩,⟨(R Z1180 u95 95),(R Z4765 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2024,Z5410,Z2024,Z2024⟩,⟨(R u117 Z2847 117),Z6886,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z653,Z4076,(R Z7820 u47 47),Z653⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R Z4882 u78 78) u109 109),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2222,(R Z5729 u109 109),Z2222,Z2222⟩,⟨Z3072,Z7038,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3465,(R Z7224 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z890 u50 50),Z4411,(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R u65 Z1698 65),Z5086,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u128 Z2497 128),Z6176,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨Z302,Z3722,Z7401,Z302⟩,⟨Z1093,(R Z4648 u109 109),Z1093,Z1093⟩,⟨(R u117 Z1909 117),(R Z5285 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2736 53),Z6748,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z518 u27 27),Z3911,(R (R Z7602 u47 47) u95 95),(R Z518 u27 27)⟩,⟨(R u96 Z1219 96),(R Z4787 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2058,Z5555,Z2058,Z2058⟩,⟨Z2897,Z6917,Z2897,Z2897⟩⟩,⟨⟨Z669,Z4116,Z669,Z669⟩,⟨(R u96 (R u91 Z1427 91) 96),Z4904,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2242,(R Z5793 u109 109),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7070,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3505,(R Z7260 u95 95),(R u4 Z153 4)⟩,⟨(R u91 Z952 91),Z4498,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1773,(R Z5157 u109 109),Z1773,Z1773⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z6324,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨Z334,Z3760,(R Z7435 u95 95),Z334⟩,⟨Z1120,Z4719,Z1120,Z1120⟩,⟨Z1966,Z5312,Z1966,Z1966⟩,⟨(R u53 Z2761 53),(R Z6784 u95 95),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4016 u78 78),Z7673,(R u4 Z561 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4823 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2082,Z5584,Z2082,Z2082⟩,⟨(R u57 Z2927 57),Z6941,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z729 u47 47),Z4175,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1481,Z4950,Z1481,Z1481⟩,⟨Z2278,(R Z5819 u109 109),Z2278,Z2278⟩,⟨(R u128 Z3243 128),Z7101,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3581,Z7302,(R u68 Z173 68)⟩,⟨(R u4 Z990 4),Z4541,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,Z5190,Z1815,Z1815⟩,⟨Z2666,(R Z6557 u47 47),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z372 68),Z3828,Z7472,(R u68 Z372 68)⟩,⟨Z1143,(R Z4744 u78 78),Z1143,Z1143⟩,⟨Z2004,Z5383,Z2004,Z2004⟩,⟨(R u53 Z2809 53),(R Z6836 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z602,(R Z4040 u78 78),(R Z7735 u95 95),Z602⟩,⟨Z1320,(R Z4855 u78 78),Z1320,Z1320⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5684 u109 109),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u57 Z3010 57),Z6982,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z756 u95 95),Z4227,(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1520,(R Z5021 u109 109),Z1520,Z1520⟩,⟨(R u46 Z2358 46),Z5846,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7134 u47 47),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3331,Z7146,(R u1 Z9 1)⟩,⟨Z762,Z4246,Z762,Z762⟩,⟨Z1533,(R Z5032 u109 109),Z1533,Z1533⟩,⟨(R u46 (R Z2370 u42 42) 46),Z5851,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩⟩,⟨⟨(R u1 Z186 1),Z3587,(R Z7323 u95 95),(R u1 Z186 1)⟩,⟨(R u68 Z1008 68),Z4548,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),(R Z5200 u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2683,(R Z6584 u95 95),Z2683,Z2683⟩⟩,⟨⟨Z384,Z3835,Z7481,Z384⟩,⟨Z1155,(R Z4750 u78 78),Z1155,Z1155⟩,⟨Z2010,(R Z5392 u109 109),Z2010,Z2010⟩,⟨(R u53 Z2820 53),Z6846,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z618,(R Z4045 u78 78),(R Z7756 u47 47),Z618⟩,⟨(R Z1336 u122 122),(R Z4869 u78 78),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2191,Z5691,Z2191,Z2191⟩,⟨(R u121 Z3028 121),Z6995,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3417,Z7190,(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4374,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5065 u109 109),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R Z2453 u109 109),Z6048,(R Z2453 u109 109),(R Z2453 u109 109)⟩⟩,⟨⟨Z250,Z3644,(R (R Z7367 u47 47) u95 95),Z250⟩,⟨(R u117 Z1062 117),(R Z4624 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),(R Z5260 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u114 Z2707 114),Z6733,(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨Z440,Z3877,(R (R Z7536 u47 47) u95 95),Z440⟩,⟨Z1192,(R Z4772 u78 78),Z1192,Z1192⟩,⟨Z2029,Z5521,Z2029,Z2029⟩,⟨Z2878,Z6895,Z2878,Z2878⟩⟩,⟨⟨Z658,(R Z4091 u109 109),Z658,Z658⟩,⟨Z1409,(R Z4888 u78 78),Z1409,Z1409⟩,⟨Z2230,Z5743,Z2230,Z2230⟩,⟨(R Z3078 u64 64),Z7053,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3473,Z7238,(R u4 (R u1 Z91 1) 4)⟩,⟨Z901,Z4418,Z901,Z901⟩,⟨(R (R Z1738 u42 42) u50 50),Z5112,(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6256,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z316,Z3732,Z7417,Z316⟩,⟨Z1105,Z4670,Z1105,Z1105⟩,⟨Z1928,(R Z5291 u109 109),Z1928,Z1928⟩,⟨(R u117 Z2743 117),Z6767,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z532,(R Z3977 u78 78),Z7621,Z532⟩,⟨Z1231,(R Z4795 u78 78),Z1231,Z1231⟩,⟨Z2065,(R Z5562 u109 109),Z2065,Z2065⟩,⟨Z2904,(R Z6923 u95 95),Z2904,Z2904⟩⟩,⟨⟨Z706,Z4126,Z706,Z706⟩,⟨(R u96 Z1439 96),Z4918,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2252,Z5799,Z2252,Z2252⟩,⟨Z3158,Z7076,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3534,(R Z7280 u47 47),(R u68 Z162 68)⟩,⟨Z966,Z4506,Z966,Z966⟩,⟨Z1790,(R Z5168 u109 109),Z1790,Z1790⟩,⟨Z2639,(R Z6340 u47 47),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z345 4),Z3786,(R Z7444 u95 95),(R u4 Z345 4)⟩,⟨Z1125,Z4726,Z1125,Z1125⟩,⟨(R Z1974 u110 110),Z5339,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2782 117),Z6791,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4021 u78 78),(R Z7688 u95 95),(R u68 Z577 68)⟩,⟨Z1290,(R (R Z4841 u78 78) u109 109),Z1290,Z1290⟩,⟨(R Z2105 u42 42),Z5658,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u121 Z2938 121),Z6953,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z736,Z4187,Z736,Z736⟩,⟨(R Z1499 u95 95),Z4976,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2284 106),(R Z5829 u109 109),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u128 (R u96 Z3297 96) 128),(R Z7115 u47 47),(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3353,(R Z7160 u47 47),(R u1 Z13 1)⟩,⟨(R Z782 u32 32),Z4250,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u96 Z1541 96),Z5038,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2434,Z5866,Z2434,Z2434⟩⟩,⟨⟨(R u65 Z208 65),Z3594,Z7337,(R u65 Z208 65)⟩,⟨(R u68 Z1015 68),Z4593,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z5223,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 Z2694 114),(R Z6644 u47 47),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u1 Z398 1),Z3854,(R Z7503 u95 95),(R u1 Z398 1)⟩,⟨Z1165,(R Z4756 u78 78),Z1165,Z1165⟩,⟨Z2014,(R Z5396 u109 109),Z2014,Z2014⟩,⟨(R u117 Z2834 117),(R Z6860 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z639,Z4051,(R (R Z7779 u47 47) u95 95),Z639⟩,⟨(R u91 Z1370 91),(R Z4874 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2212 u47 47),Z5704,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7004 u95 95),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3425,Z7195,(R u65 Z34 65)⟩,⟨(R u65 Z854 65),(R Z4390 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5071,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u46 Z2469 46),Z6080,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R Z275 u78 78),Z3691,Z7381,(R Z275 u78 78)⟩,⟨(R u117 Z1069 117),(R Z4636 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),Z5267,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2724 53),Z6738,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u106 Z470 106),Z3882,(R Z7554 u47 47),(R u106 Z470 106)⟩,⟨(R Z1207 u32 32),(R Z4777 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2036,Z5530,Z2036,Z2036⟩,⟨(R Z2884 u64 64),Z6905,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u46 Z662 46),Z4103,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4897 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2235,Z5749,Z2235,Z2235⟩,⟨(R u128 Z3095 128),(R Z7059 u95 95),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3493,(R Z7245 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨Z911,Z4478,Z911,Z911⟩,⟨(R u114 (R u106 Z1746 106) 114),Z5131,(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨(R u114 Z2599 114),Z6276,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨Z323,Z3738,Z7423,Z323⟩,⟨Z1113,Z4695,Z1113,Z1113⟩,⟨(R u46 Z1939 46),Z5297,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2750 117),Z6773,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z546,(R Z3984 u78 78),(R Z7634 u95 95),Z546⟩,⟨(R u57 Z1254 57),(R Z4814 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2071,Z5567,Z2071,Z2071⟩,⟨(R u57 Z2916 57),Z6930,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z711,Z4143,Z711,Z711⟩,⟨Z1469,Z4933,Z1469,Z1469⟩,⟨(R Z2268 u42 42),Z5809,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3211,Z7083,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3546,Z7294,(R u68 Z166 68)⟩,⟨(R u4 Z978 4),(R Z4524 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1799,Z5174,Z1799,Z1799⟩,⟨Z2649,Z6453,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z352 4),Z3794,(R Z7455 u95 95),(R u4 Z352 4)⟩,⟨Z1129,(R Z4733 u78 78),Z1129,Z1129⟩,⟨Z1978,Z5361,Z1978,Z1978⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z6815 u47 47),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4029 u78 78),(R Z7699 u95 95),(R u68 Z586 68)⟩,⟨Z1305,(R Z4846 u78 78),Z1305,Z1305⟩,⟨(R u121 Z2123 121),Z5662,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u122 122),Z6965,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩⟩,⟨⟨Z744,Z4217,Z744,Z744⟩,⟨Z1507,(R Z4994 u109 109),Z1507,Z1507⟩,⟨Z2313,(R Z5833 u109 109),Z2313,Z2313⟩,⟨(R u128 (R u96 Z3303 96) 128),Z7123,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,Z7176,(R u65 Z21 65)⟩,⟨(R u96 Z792 96),(R Z4283 u109 109),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1569,Z5049,Z1569,Z1569⟩,⟨Z2444,Z5872,Z2444,Z2444⟩⟩,⟨⟨(R u65 Z218 65),Z3609,(R Z7350 u47 47),(R u65 Z218 65)⟩,⟨(R u53 Z1032 53),Z4607,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1848 68),Z5232,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2698,(R Z6704 u47 47),Z2698,Z2698⟩⟩,⟨⟨(R u65 Z421 65),Z3861,Z7512,(R u65 Z421 65)⟩,⟨(R Z1177 u95 95),(R Z4761 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2021,Z5401,Z2021,Z2021⟩,⟨(R u117 Z2844 117),(R Z6875 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4060,(R (R Z7788 u47 47) u95 95),(R (R Z649 u78 78) u109 109)⟩,⟨(R u91 Z1387 91),(R (R Z4879 u78 78) u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2219,Z5723,Z2219,Z2219⟩,⟨Z3052,Z7022,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3445,Z7200,(R u4 (R u1 Z39 1) 4)⟩,⟨Z885,Z4395,Z885,Z885⟩,⟨(R u65 Z1689 65),(R Z5080 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u128 Z2488 128),Z6112,(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R Z280 u78 78),Z3697,(R Z7395 u47 47),(R Z280 u78 78)⟩,⟨Z1088,(R Z4644 u109 109),Z1088,Z1088⟩,⟨(R u117 Z1900 117),Z5282,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2731 53),Z6742,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z493,Z3886,(R Z7575 u47 47),Z493⟩,⟨(R u96 Z1213 96),(R Z4782 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2052,Z5540,Z2052,Z2052⟩,⟨(R u128 Z2893 128),Z6912,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z666,Z4112,Z666,Z666⟩,⟨(R u91 Z1424 91),(R Z4901 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2239,(R Z5789 u109 109),Z2239,Z2239⟩,⟨(R Z3102 u122 122),(R Z7065 u47 47),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3500,(R Z7254 u47 47),(R u4 Z146 4)⟩,⟨(R Z942 u27 27),Z4487,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u114 (R u106 Z1755 106) 114),Z5144,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),Z6309,(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨Z330,Z3745,(R Z7431 u47 47),Z330⟩,⟨Z1117,Z4714,Z1117,Z1117⟩,⟨Z1957,Z5308,Z1957,Z1957⟩,⟨(R u53 Z2755 53),Z6781,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4003 u78 78),Z7650,(R u4 Z555 4)⟩,⟨(R u121 Z1271 121),(R Z4819 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2079,Z5571,Z2079,Z2079⟩,⟨(R u57 Z2921 57),Z6936,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z719,Z4170,Z719,Z719⟩,⟨Z1473,(R Z4944 u109 109),Z1473,Z1473⟩,⟨(R u106 Z2272 106),Z5815,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7089,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3566,(R Z7298 u95 95),(R u68 Z170 68)⟩,⟨(R u4 Z986 4),Z4538,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,Z5183,Z1808,Z1808⟩,⟨(R Z2661 u113 113),(R Z6500 u95 95),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u68 Z366 68),Z3823,(R Z7465 u47 47),(R u68 Z366 68)⟩,⟨Z1135,(R Z4740 u78 78),Z1135,Z1135⟩,⟨(R Z2001 u47 47),Z5369,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2806,(R Z6826 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z592 68),(R Z4037 u78 78),(R Z7720 u47 47),(R u68 Z592 68)⟩,⟨Z1314,(R (R Z4851 u78 78) u109 109),Z1314,Z1314⟩,⟨(R u106 Z2171 106),Z5679,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3000 57),(R Z6973 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z753,(R Z4224 u109 109),Z753,Z753⟩,⟨Z1517,(R Z5004 u109 109),Z1517,Z1517⟩,⟨(R u46 Z2352 46),(R Z5837 u109 109),(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R u128 Z3307 128),Z7129,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,Z7182,(R u65 Z26 65)⟩,⟨(R Z806 u78 78),Z4306,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u96 Z1643 96),Z5056,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2448 u109 109),(R Z6020 u47 47),(R Z2448 u109 109),(R Z2448 u109 109)⟩⟩,⟨⟨Z238,Z3637,(R Z7359 u47 47),Z238⟩,⟨(R u117 Z1053 117),Z4615,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1857 68),Z5251,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u114 Z2703 114),Z6721,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u65 Z428 65),Z3873,Z7525,(R u65 Z428 65)⟩,⟨(R Z1181 u95 95),(R Z4766 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2025,Z5413,Z2025,Z2025⟩,⟨(R u117 Z2848 117),Z6888,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z654,Z4080,(R Z7824 u47 47),Z654⟩,⟨(R u91 Z1391 91),(R Z4884 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2224,(R Z5730 u109 109),Z2224,Z2224⟩,⟨(R Z3073 u64 64),Z7042,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3469,Z7227,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u114 Z894 114),Z4414,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u65 Z1700 65),Z5087,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,Z6188,Z2498,Z2498⟩⟩,⟨⟨Z303,Z3726,Z7405,Z303⟩,⟨Z1098,Z4653,Z1098,Z1098⟩,⟨(R u117 Z1913 117),(R Z5287 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),Z6749,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u91 Z525 91),Z3919,(R Z7609 u47 47),(R u91 Z525 91)⟩,⟨(R u96 Z1222 96),(R Z4788 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2059,Z5557,Z2059,Z2059⟩,⟨(R u128 Z2900 128),Z6919,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u46 Z670 46),Z4118,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u91 Z1429 91),Z4905,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2247,(R Z5794 u109 109),Z2247,Z2247⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7071,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3506,(R (R Z7262 u47 47) u95 95),(R u4 Z154 4)⟩,⟨(R u91 Z954 91),Z4499,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1782,Z5161,Z1782,Z1782⟩,⟨Z2613,Z6328,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z335 4),Z3761,Z7438,(R u4 Z335 4)⟩,⟨Z1121,Z4721,Z1121,Z1121⟩,⟨Z1969,(R Z5332 u109 109),Z1969,Z1969⟩,⟨(R u53 Z2762 53),Z6786,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4017 u78 78) u109 109),(R Z7675 u47 47),(R u4 Z563 4)⟩,⟨(R u121 Z1279 121),(R Z4824 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z5585,Z2083,Z2083⟩,⟨(R u57 Z2928 57),(R Z6943 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z731 u47 47),Z4181,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R Z1495 u95 95),Z4951,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u106 Z2279 106),(R Z5820 u109 109),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u128 Z3245 128),Z7107,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3582,(R Z7304 u47 47),(R u68 Z174 68)⟩,⟨(R u68 Z999 68),Z4544,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,Z5191,Z1816,Z1816⟩,⟨Z2671,(R Z6560 u47 47),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z373 68),Z3829,Z7474,(R u68 Z373 68)⟩,⟨Z1146,(R Z4746 u78 78),Z1146,Z1146⟩,⟨Z2005,Z5386,Z2005,Z2005⟩,⟨(R u53 Z2810 53),(R Z6839 u95 95),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z603,(R Z4041 u78 78),(R (R Z7738 u47 47) u95 95),Z603⟩,⟨Z1322,(R Z4856 u78 78),Z1322,Z1322⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5685 u109 109),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 Z3011 57),(R Z6983 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z757 u95 95),Z4228,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R Z1521 u32 32),Z5026,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u46 Z2362 46),Z5847,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u128 Z3311 128),Z7135,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3337,(R Z7149 u47 47),(R u1 Z10 1)⟩,⟨(R Z779 u32 32),Z4247,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1535,(R Z5033 u109 109),Z1535,Z1535⟩,⟨(R u46 (R Z2374 u42 42) 46),Z5852,(R u46 (R Z2374 u42 42) 46),(R u46 (R Z2374 u42 42) 46)⟩⟩,⟨⟨(R u65 Z202 65),Z3589,(R Z7329 u47 47),(R u65 Z202 65)⟩,⟨(R u68 Z1010 68),Z4549,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),Z5201,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2684,(R (R Z6589 u47 47) u95 95),Z2684,Z2684⟩⟩,⟨⟨Z387,Z3837,(R Z7486 u47 47),Z387⟩,⟨Z1158,(R Z4751 u78 78),Z1158,Z1158⟩,⟨Z2011,(R Z5393 u109 109),Z2011,Z2011⟩,⟨(R u53 Z2821 53),(R Z6850 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z619,(R Z4046 u78 78),(R Z7760 u47 47),Z619⟩,⟨(R Z1337 u122 122),(R Z4871 u78 78),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2193,Z5692,Z2193,Z2193⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6996,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3418,Z7191,(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4380,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5066,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2454,Z6056,Z2454,Z2454⟩⟩,⟨⟨Z251,Z3651,(R Z7368 u95 95),Z251⟩,⟨(R u117 Z1064 117),(R Z4629 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),Z5261,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2717,Z6734,Z2717,Z2717⟩⟩,⟨⟨Z461,Z3879,Z7540,Z461⟩,⟨Z1195,(R Z4773 u78 78),Z1195,Z1195⟩,⟨Z2030,(R Z5524 u109 109),Z2030,Z2030⟩,⟨(R Z2880 u64 64),(R Z6898 u47 47),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4092 u109 109),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1410,(R Z4894 u78 78),Z1410,Z1410⟩,⟨Z2232,Z5745,Z2232,Z2232⟩,⟨(R u128 Z3083 128),Z7056,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3488,(R Z7239 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u114 Z903 114),Z4419,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨Z1739,Z5113,Z1739,Z1739⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6260 u95 95),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z317,Z3733,Z7418,Z317⟩,⟨Z1107,Z4671,Z1107,Z1107⟩,⟨Z1931,Z5293,Z1931,Z1931⟩,⟨(R u117 Z2744 117),Z6768,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z3979 u78 78),(R Z7624 u47 47),(R u91 Z535 91)⟩,⟨Z1235,(R Z4796 u78 78),Z1235,Z1235⟩,⟨Z2067,(R Z5563 u109 109),Z2067,Z2067⟩,⟨(R u128 Z2905 128),Z6926,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z707,Z4134,Z707,Z707⟩,⟨Z1447,Z4919,Z1447,Z1447⟩,⟨(R Z2264 u42 42),Z5800,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3180 u64 64),Z7077,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3536,(R Z7284 u47 47),(R u68 Z163 68)⟩,⟨Z970,Z4507,Z970,Z970⟩,⟨Z1793,(R Z5169 u109 109),Z1793,Z1793⟩,⟨Z2645,Z6377,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z346 4),Z3787,Z7447,(R u4 Z346 4)⟩,⟨Z1126,Z4729,Z1126,Z1126⟩,⟨(R Z1975 u110 110),Z5352,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2783 117),Z6796,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4022 u78 78),Z7691,(R u68 Z580 68)⟩,⟨Z1299,(R Z4842 u78 78),Z1299,Z1299⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5659,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2940 121),(R Z6956 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z738,Z4206,Z738,Z738⟩,⟨Z1500,Z4977,Z1500,Z1500⟩,⟨Z2293,(R Z5830 u109 109),Z2293,Z2293⟩,⟨(R u128 (R u96 Z3299 96) 128),Z7118,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3355,(R Z7164 u47 47),(R u1 Z17 1)⟩,⟨(R Z783 u32 32),Z4251,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1551 u78 78),Z5039,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2435,Z5868,Z2435,Z2435⟩⟩,⟨⟨(R u65 Z212 65),Z3595,(R Z7340 u47 47),(R u65 Z212 65)⟩,⟨(R u68 Z1016 68),Z4595,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),(R Z5227 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 Z2695 114),(R Z6661 u47 47),(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u1 Z405 1),Z3858,Z7506,(R u1 Z405 1)⟩,⟨Z1167,(R Z4757 u78 78),Z1167,Z1167⟩,⟨Z2016,Z5398,Z2016,Z2016⟩,⟨(R u117 Z2835 117),(R Z6866 u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z646 u78 78),Z4055,(R Z7782 u95 95),(R Z646 u78 78)⟩,⟨(R u91 Z1375 91),(R Z4875 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2214 u47 47),Z5705,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3039 121),(R (R Z7006 u47 47) u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3428,Z7196,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z859 u113 113),(R Z4391 u109 109),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1659,Z5074,Z1659,Z1659⟩,⟨Z2472,(R Z6092 u47 47),Z2472,Z2472⟩⟩,⟨⟨(R Z276 u78 78),Z3692,(R Z7385 u47 47),(R Z276 u78 78)⟩,⟨Z1070,(R Z4638 u109 109),Z1070,Z1070⟩,⟨(R u53 Z1885 53),(R Z5277 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),(R Z6739 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u106 Z476 106),Z3883,(R Z7558 u47 47),(R u106 Z476 106)⟩,⟨(R Z1208 u32 32),(R Z4779 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2038,(R Z5534 u109 109),Z2038,Z2038⟩,⟨(R Z2885 u64 64),Z6907,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z663,Z4104,Z663,Z663⟩,⟨(R Z1420 u32 32),(R Z4898 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2236,Z5750,Z2236,Z2236⟩,⟨(R u128 Z3096 128),Z7061,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3495,Z7246,(R u68 (R u65 Z118 65) 68)⟩,⟨Z917,(R Z4482 u109 109),Z917,Z917⟩,⟨(R u106 Z1749 106),Z5134,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u114 Z2602 114),(R Z6284 u47 47),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z327,Z3739,(R Z7425 u95 95),Z327⟩,⟨Z1114,Z4701,Z1114,Z1114⟩,⟨(R u46 Z1942 46),Z5303,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2751 117),Z6774,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z548 4),(R Z3986 u78 78),(R Z7640 u47 47),(R u4 Z548 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4815 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2072,Z5568,Z2072,Z2072⟩,⟨(R u57 Z2917 57),Z6933,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z713,Z4154,Z713,Z713⟩,⟨Z1470,Z4935,Z1470,Z1470⟩,⟨(R u106 Z2269 106),Z5812,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7084,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3547,Z7295,(R u68 Z167 68)⟩,⟨(R u4 Z980 4),Z4526,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1802,Z5175,Z1802,Z1802⟩,⟨Z2658,Z6469,Z2658,Z2658⟩⟩,⟨⟨(R u4 Z353 4),Z3801,(R Z7456 u95 95),(R u4 Z353 4)⟩,⟨Z1130,(R Z4735 u78 78),Z1130,Z1130⟩,⟨Z1984,Z5362,Z1984,Z1984⟩,⟨(R u117 Z2787 117),Z6819,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4032 u78 78),(R (R Z7702 u47 47) u95 95),(R u68 Z587 68)⟩,⟨Z1308,(R Z4847 u78 78),Z1308,Z1308⟩,⟨(R u121 Z2125 121),(R Z5672 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),(R Z6968 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z746,Z4219,Z746,Z746⟩,⟨Z1508,Z4995,Z1508,Z1508⟩,⟨(R Z2321 u47 47),(R Z5834 u109 109),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 Z3304 128),(R Z7125 u47 47),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,Z7177,(R u65 Z22 65)⟩,⟨(R u96 Z794 96),Z4286,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1573,Z5052,Z1573,Z1573⟩,⟨Z2445,Z5968,Z2445,Z2445⟩⟩,⟨⟨(R u65 Z219 65),Z3613,(R Z7353 u95 95),(R u65 Z219 65)⟩,⟨(R u53 Z1038 53),Z4609,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1851 68),Z5233,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2699,Z6713,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z422 65),Z3862,(R Z7513 u95 95),(R u65 Z422 65)⟩,⟨Z1178,(R Z4763 u78 78),Z1178,Z1178⟩,⟨Z2022,Z5402,Z2022,Z2022⟩,⟨(R u117 Z2845 117),(R Z6881 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4067,(R (R Z7794 u47 47) u95 95),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R Z4880 u78 78) u109 109),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2220,(R Z5725 u109 109),Z2220,Z2220⟩,⟨Z3060,(R Z7024 u47 47),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3446,(R Z7212 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z887 u50 50),Z4396,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1692 65),Z5081,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2489,(R Z6160 u47 47),Z2489,Z2489⟩⟩,⟨⟨Z281,Z3719,Z7399,Z281⟩,⟨Z1090,(R Z4646 u109 109),Z1090,Z1090⟩,⟨(R u117 Z1903 117),Z5283,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2732 53),(R Z6745 u47 47),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3898,(R Z7585 u47 47),(R Z514 u27 27)⟩,⟨(R u96 Z1216 96),(R Z4783 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2056,(R Z5551 u109 109),Z2056,Z2056⟩,⟨(R u128 Z2894 128),(R Z6914 u47 47),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u46 Z667 46),Z4114,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4902 u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2240,(R Z5791 u109 109),Z2240,Z2240⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7066,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3501,Z7255,(R u4 Z147 4)⟩,⟨(R u91 Z948 91),Z4488,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1765,Z5146,Z1765,Z1765⟩,⟨(R u114 (R Z2609 u113 113) 114),Z6312,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨Z332,Z3756,Z7432,Z332⟩,⟨Z1118,Z4716,Z1118,Z1118⟩,⟨Z1962,Z5310,Z1962,Z1962⟩,⟨(R u53 Z2756 53),Z6782,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4004 u78 78),(R (R Z7657 u47 47) u95 95),(R u4 Z557 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4821 u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2080,Z5579,Z2080,Z2080⟩,⟨(R u57 Z2922 57),(R Z6937 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z722,Z4171,Z722,Z722⟩,⟨Z1478,Z4945,Z1478,Z1478⟩,⟨Z2275,Z5816,Z2275,Z2275⟩,⟨(R Z3237 u47 47),Z7093,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3568,Z7300,(R u68 Z171 68)⟩,⟨(R u4 Z987 4),Z4539,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,Z5184,Z1813,Z1813⟩,⟨(R Z2663 u113 113),(R Z6524 u47 47),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u68 Z367 68),Z3826,Z7468,(R u68 Z367 68)⟩,⟨Z1137,(R Z4742 u78 78),Z1137,Z1137⟩,⟨(R Z2002 u47 47),Z5371,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2807 53),Z6829,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z595,(R Z4038 u78 78),(R Z7724 u47 47),Z595⟩,⟨Z1317,(R Z4852 u78 78),Z1317,Z1317⟩,⟨(R u106 Z2177 106),(R Z5680 u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3001 57),Z6976,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z754 u95 95),Z4225,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1518,Z5005,Z1518,Z1518⟩,⟨(R u46 Z2356 46),Z5843,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u128 (R u96 Z3308 96) 128),Z7131,(R u128 (R u96 Z3308 96) 128),(R u128 (R u96 Z3308 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,Z7183,(R u65 Z27 65)⟩,⟨Z811,Z4308,Z811,Z811⟩,⟨(R u96 Z1644 96),Z5057,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2449 u109 109),Z6036,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨Z242,Z3639,Z7360,Z242⟩,⟨(R u117 Z1056 117),Z4618,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),Z5254,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u114 Z2704 114),Z6725,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R u65 Z430 65),Z3874,(R Z7528 u47 47),(R u65 Z430 65)⟩,⟨Z1182,(R Z4767 u78 78),Z1182,Z1182⟩,⟨Z2026,Z5415,Z2026,Z2026⟩,⟨Z2857,Z6889,Z2857,Z2857⟩⟩,⟨⟨Z655,Z4087,(R Z7830 u47 47),Z655⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z4885 u78 78),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2225,(R Z5731 u109 109),Z2225,Z2225⟩,⟨(R Z3074 u64 64),Z7043,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3470,Z7228,Z88⟩,⟨Z895,Z4415,Z895,Z895⟩,⟨(R Z1706 u113 113),(R Z5107 u109 109),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u128 Z2499 128),(R Z6224 u47 47),(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨Z304,Z3727,(R Z7408 u47 47),Z304⟩,⟨Z1100,Z4658,Z1100,Z1100⟩,⟨(R Z1919 u109 109),(R Z5288 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2739 117),Z6754,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z526,Z3959,(R Z7615 u47 47),Z526⟩,⟨(R u96 Z1223 96),(R Z4790 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2060,Z5558,Z2060,Z2060⟩,⟨Z2901,Z6920,Z2901,Z2901⟩⟩,⟨⟨(R u46 Z671 46),Z4119,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u91 Z1430 91),Z4907,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2248,(R Z5795 u109 109),Z2248,Z2248⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7072,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3527,(R Z7263 u95 95),(R u4 Z158 4)⟩,⟨Z956,Z4501,Z956,Z956⟩,⟨Z1787,Z5163,Z1787,Z1787⟩,⟨Z2623,Z6332,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z339 4),Z3762,Z7439,(R u4 Z339 4)⟩,⟨Z1122,Z4722,Z1122,Z1122⟩,⟨(R Z1971 u110 110),Z5333,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2763 53),Z6787,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4018 u78 78) u109 109),Z7676,(R u4 Z564 4)⟩,⟨(R u121 Z1280 121),(R Z4825 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z5586,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2929 57),Z6944,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z732,Z4182,Z732,Z732⟩,⟨(R Z1496 u95 95),(R Z4971 u109 109),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2280 106),(R Z5821 u109 109),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3263 u95 95),Z7108,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨Z175,Z3583,Z7305,Z175⟩,⟨(R u68 Z1002 68),Z4545,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,Z5192,Z1817,Z1817⟩,⟨Z2672,(R Z6576 u95 95),Z2672,Z2672⟩⟩,⟨⟨(R u68 Z377 68),Z3830,(R Z7476 u47 47),(R u68 Z377 68)⟩,⟨Z1151,(R Z4747 u78 78),Z1151,Z1151⟩,⟨Z2007,Z5387,Z2007,Z2007⟩,⟨(R u53 Z2817 53),Z6842,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z607,(R Z4042 u78 78),(R Z7739 u95 95),Z607⟩,⟨Z1325,(R Z4857 u78 78),Z1325,Z1325⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5686 u109 109),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u57 Z3013 57),Z6986,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,Z4239,Z758,Z758⟩,⟨(R u96 Z1527 96),Z5027,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u46 Z2363 46),Z5848,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3317,(R Z7139 u95 95),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39695 ok39695)
