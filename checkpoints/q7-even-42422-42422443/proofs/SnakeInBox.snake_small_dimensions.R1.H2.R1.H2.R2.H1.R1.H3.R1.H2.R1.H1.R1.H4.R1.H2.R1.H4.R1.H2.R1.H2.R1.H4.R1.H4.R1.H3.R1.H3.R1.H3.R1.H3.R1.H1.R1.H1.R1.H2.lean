import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s12890 : Store4 := (node (node (node (node (node (lf 1204363) (lf 13691846853) (lf 7986667575) (lf 123159664394326)) (node (lf 1252030384833749010) (lf 941365585509941392) (lf 3522861) (lf 7674638245168773726220)) (node (lf 33538393350181) (lf 1826911) (lf 3449251) (lf 8117504237917893689392)) (node (lf 136901614297257) (lf 136904835915945) (lf 113263388508236) (lf 136901614297257))) (node (node (lf 1812062219) (lf 15638012101) (lf 1121531563521933528) (lf 7527109346167288709164)) (node (lf 14564139161) (lf 1531274456747098180) (lf 3309887) (lf 8560280120191559106574)) (node (lf 8781505959783715651726) (lf 140202833862863) (lf 1753174) (lf 8117540274411494113342)) (node (lf 1548349) (lf 1859755) (lf 123159932829786) (lf 1548349))) (node (node (lf 113259362508938) (lf 44535388872717) (lf 1139548161054572732) (lf 8265060178308352278580)) (node (lf 12013854883) (lf 136904298930329) (lf 3227993) (lf 8191093041535610290198)) (node (lf 12550856883) (lf 123710025212121) (lf 126455380754476) (lf 12550856883)) (node (lf 1432179320012849198) (lf 16040911023) (lf 139649520484396) (lf 1432179320012849198))) (node (node (lf 1812111379) (lf 131405666967751) (lf 991329) (lf 9371909871923351961676)) (node (lf 11342766245) (lf 9224371956933029609626) (lf 3424615) (lf 7231952429390097743908)) (node (lf 9002857885867424645268) (lf 7046996005) (lf 126455917625396) (lf 9002857885867424645268)) (node (lf 12685090977) (lf 2023635) (lf 139650191573046) (lf 12685090977)))) (node (node (node (lf 1597587) (lf 127008023109831) (lf 16712130743) (lf 138553095848026)) (node (lf 963870386017198226) (lf 1728595) (lf 3375413) (lf 7305757406889440149516)) (node (lf 11068316686594672508964) (lf 53332690001999) (lf 3416479) (lf 8191210156016643063868)) (node (lf 16711622809) (lf 1117020816129196200) (lf 126457528238156) (lf 16711622809))) (node (node (lf 13624254603) (lf 5302231115) (lf 1121530463204868280) (lf 9371864818334892130348)) (node (lf 119857170497674) (lf 103367511432038939215151126) (lf 3457357) (lf 7231862348601457147924)) (node (lf 3288703017) (lf 140202699579599) (lf 2031736) (lf 8560280156475442823248)) (node (lf 12685107373) (lf 15906480301) (lf 139652607492186) (lf 12685107373))) (node (node (lf 9731956877) (lf 12249052438445024641036) (lf 8523735103) (lf 8264979114614571089974)) (node (lf 98967322140834) (lf 1117012018962432152) (lf 3473755) (lf 8560226083593100328986)) (node (lf 6863008549520194945170) (lf 123710025179297) (lf 112161863598126) (lf 6863008549520194945170)) (node (lf 17114325175) (lf 7449944145) (lf 138550143057966) (lf 17114325175))) (node (node (lf 14161191059) (lf 8781650092566125297806) (lf 3383707) (lf 9298194954321929224270)) (node (lf 15637749925) (lf 6510321755) (lf 3457387) (lf 8191210142822503530532)) (node (lf 105015777091735) (lf 13208400242012188368966) (lf 113261912113206) (lf 105015777091735)) (node (lf 104466222612640) (lf 16980582645) (lf 126456320278586) (lf 104466222612640)))) (node (node (node (lf 1253521) (lf 1646665) (lf 2039929) (lf 139654889193596)) (node (lf 2214797333) (lf 14698602707) (lf 3424567) (lf 8560136003903971360780)) (node (lf 8707709976289488486564) (lf 69825364451407) (lf 3506559) (lf 8191237177614407335996)) (node (lf 94905178115550791936065562) (lf 1958125) (lf 123159127523406) (lf 94905178115550791936065562))) (node (node (lf 1207006482650996746) (lf 13758980291) (lf 1007675) (lf 7527109347266800336942)) (node (lf 158336117121048) (lf 9076798002144061571222) (lf 3375445) (lf 7231970434992514236436)) (node (lf 797232803100295312) (lf 53332690051153) (lf 98967589650476) (lf 797232803100295312)) (node (lf 16980091061) (lf 909391) (lf 139653412798566) (lf 16980091061))) (node (node (lf 10805715085) (lf 8707854109071898132676) (lf 1148555360443678910) (lf 9298086854736732602422)) (node (lf 56628540203047) (lf 51133398278171) (lf 3514795) (lf 8560081971703559094304)) (node (lf 33538661720085) (lf 123709622460577) (lf 138550143057966) (lf 33538661720085)) (node (lf 140200551833775) (lf 663601) (lf 112162266251316) (lf 140200551833775))) (node (node (lf 12013756563) (lf 53331750412365) (lf 3195157) (lf 792724802137096230)) (node (lf 3959791659) (lf 6510321741) (lf 3482023) (lf 8191237164420267802660)) (node (lf 9076653869361651925142) (lf 9076870068535266394278) (lf 126456051843126) (lf 9076653869361651925142)) (node (lf 13356277955) (lf 8121147495) (lf 123158993305676) (lf 13356277955)))) (node (node (node (lf 1646745) (lf 14564270279) (lf 136905775325369) (lf 7896017206044386557996)) (node (lf 10805780629) (lf 5973368853) (lf 3440955) (lf 8191237151226128269324)) (node (lf 91277957943850287122169894) (lf 123710025195727) (lf 1490998) (lf 7969876249829001691198)) (node (lf 9224227824150620029098) (lf 1958115) (lf 123159664394326) (lf 9224227824150620029098))) (node (node (lf 112161729937549) (lf 13893197963) (lf 2056379) (lf 7527091336166825705524)) (node (lf 15100813457) (lf 8120901719) (lf 3359063) (lf 7231979442191768993812)) (node (lf 3959873587) (lf 6510288977) (lf 113261241024556) (lf 3959873587)) (node (lf 34638576148527) (lf 7449927727) (lf 113261241024556) (lf 34638576148527))) (node (node (lf 14027071633) (lf 44535523106831) (lf 1040505) (lf 9298086856935755857978)) (node (lf 1035923583082487970) (lf 104576584825608357357895706) (lf 3457381) (lf 8560226086891635212320)) (node (lf 103916265447573) (lf 1013430876934635680) (lf 113261777895476) (lf 103916265447573)) (node (lf 12819308721) (lf 2023669) (lf 102266795671606) (lf 12819308721))) (node (node (lf 10201768082) (lf 123709085573325) (lf 3244321) (lf 6936696424625011425292)) (node (lf 12550758563) (lf 139103053766861) (lf 3473779) (lf 8191201142220318539824)) (node (lf 66524279136309) (lf 8121032807) (lf 117660227125306) (lf 66524279136309)) (node (lf 630853) (lf 8523800663) (lf 136353267253326) (lf 630853))))) (node (node (node (node (lf 1335435) (lf 1630279) (lf 17114800375) (lf 138552827412566)) (node (lf 1252047977019793426) (lf 1008921229322190992) (lf 3408175) (lf 8117360102938608271372)) (node (lf 26941055082509) (lf 53332690034775) (lf 3187075) (lf 8560262124484747264048)) (node (lf 12416622761) (lf 136355080093896) (lf 117661435084876) (lf 12416622761))) (node (node (lf 9597722763) (lf 14564335817) (lf 1121531563521933496) (lf 7600896322462261133356)) (node (lf 1269787) (lf 52232775721031) (lf 3547567) (lf 6936651393026784149524)) (node (lf 8781505959233624260750) (lf 122610245099727) (lf 1785946) (lf 8560226107782356140102)) (node (lf 33539064504365) (lf 9224444023323630321834) (lf 126458467762266) (lf 33539064504365))) (node (node (lf 5435957263) (lf 51132727140365) (lf 1139548160517701820) (lf 9371864822732938641460)) (node (lf 3020234789) (lf 1117015867454570696) (lf 3359067) (lf 7674638252865355120666)) (node (lf 12282388643) (lf 123710025212113) (lf 139649520484396) (lf 12282388643)) (node (lf 12819325111) (lf 17114718415) (lf 98967723868206) (lf 12819325111))) (node (node (lf 1812127763) (lf 114912858267791) (lf 3416479) (lf 9371954907919625748556)) (node (lf 12416524455) (lf 9224362949183415074970) (lf 3457383) (lf 7231970443788607258660)) (node (lf 1499191) (lf 23891607620) (lf 139650057355316) (lf 1499191)) (node (lf 12685025441) (lf 2023603) (lf 112162668904506) (lf 12685025441)))) (node (node (node (lf 1597603) (lf 963883583378350274) (lf 17114783975) (lf 139652607492186)) (node (lf 117659959230615) (lf 712787) (lf 3424565) (lf 7674692288364302270476)) (node (lf 11068316684945203691532) (lf 69825498701911) (lf 3359103) (lf 7305793462074738245692)) (node (lf 9150418326558640242840) (lf 909387) (lf 138552156323916) (lf 9150418326558640242840))) (node (node (lf 10403045515) (lf 6107537483) (lf 1024123) (lf 6715425586424339398702)) (node (lf 119859250946194) (lf 122610110881943) (lf 3490125) (lf 8191093040436098662420)) (node (lf 3288702993) (lf 1144037465621479638) (lf 2064508) (lf 8560289163674697580624)) (node (lf 16980091067) (lf 1957999) (lf 126458870415456) (lf 16980091067))) (node (node (lf 10805715087) (lf 12249052440094493409292) (lf 8523604031) (lf 9371783759039157452854)) (node (lf 98967590576290) (lf 9150593986187843141784) (lf 3490139) (lf 8191327230915257237530)) (node (lf 31339638579221) (lf 123709890961617) (lf 113261375242286) (lf 31339638579221)) (node (lf 17114325167) (lf 7449944113) (lf 139649654702126) (lf 17114325167))) (node (node (lf 10403111059) (lf 8781650092566125265038) (lf 3227913) (lf 9371927891819419615318)) (node (lf 15637815465) (lf 53332555817037) (lf 3506539) (lf 7674728330355460833316)) (node (lf 135802102669463) (lf 13208400242012188368934) (lf 117659958689846) (lf 135802102669463)) (node (lf 104466222547104) (lf 16712114357) (lf 138550948364346) (lf 104466222547104)))) (node (node (node (lf 1384593) (lf 5973286983) (lf 8121032793) (lf 6715398563727063498796)) (node (lf 3825410069) (lf 14698569923) (lf 3211577) (lf 8117423153333391573004)) (node (lf 8707709976289488486540) (lf 69825364418639) (lf 1409068) (lf 8560172059089269456956)) (node (lf 94905178124557991190806554) (lf 1941731) (lf 126457662455886) (lf 94905178124557991190806554))) (node (node (lf 94567664820362) (lf 14698520779) (lf 2072827) (lf 8264979110216524578862)) (node (lf 1297089471455625232) (lf 9076798002144061472918) (lf 3424597) (lf 7305757411287486660628)) (node (lf 1466419) (lf 53332690051105) (lf 100067101294636) (lf 1466419)) (node (lf 16980091053) (lf 909359) (lf 98967589650476) (lf 16980091053))) (node (node (lf 11879456909) (lf 8117504253868195217548) (lf 1148555360443547838) (lf 9371954895824997842998)) (node (lf 100617059377319) (lf 52232909840411) (lf 3375461) (lf 7231970441589584003104)) (node (lf 11363464596172608782372) (lf 1013431976714764448) (lf 100067638165556) (lf 11363464596172608782372)) (node (lf 12819341497) (lf 1657385142991847472) (lf 117659824472116) (lf 12819341497))) (node (node (lf 14161240211) (lf 5436465229) (lf 3162391) (lf 936856482887630916)) (node (lf 3959808043) (lf 8389369933) (lf 3359091) (lf 8191291207615796346916)) (node (lf 9076653869361651826838) (lf 9076870067985174806694) (lf 139650191573046) (lf 9076653869361651826838)) (node (lf 14161584323) (lf 8121147479) (lf 138552156323916) (lf 14161584323)))) (node (node (node (lf 1646761) (lf 15638012103) (lf 136905641238745) (lf 8264952087519248678956)) (node (lf 12416393365) (lf 6241804309) (lf 3473723) (lf 8191327223218675843084)) (node (lf 91277957943849737030778894) (lf 140202833862875) (lf 1523770) (lf 8117450202418946539582)) (node (lf 9224227824150619963546) (lf 1958091) (lf 126458199326806) (lf 9224227824150619963546))) (node (node (lf 1216014781417381898) (lf 14698504387) (lf 1711436586065559612) (lf 7527109350565335220276)) (node (lf 123156108083344) (lf 103972048137830297584074776) (lf 3424599) (lf 8191210134026410508308)) (node (lf 12282405043) (lf 53332287299617) (lf 117659287601196) (lf 12282405043)) (node (lf 69823216705591) (lf 8523735119) (lf 117659287601196) (lf 69823216705591))) (node (node (lf 14027202705) (lf 52232238784527) (lf 1040481) (lf 9298140900131284402234)) (node (lf 1035927981128999074) (lf 104576584816600607743361050) (lf 3506533) (lf 8117540257918819696672)) (node (lf 6936804533563976614036) (lf 1892579) (lf 117659824472116) (lf 6936804533563976614036)) (node (lf 12819308705) (lf 2007251) (lf 117659958689846) (lf 12819308705))) (node (node (lf 12080816274) (lf 123709085573321) (lf 3375405) (lf 6936714439023520940044)) (node (lf 12550758539) (lf 139103322218701) (lf 3506547) (lf 7231979457584931782704)) (node (lf 11511308765289750265880) (lf 8121032807) (lf 119859250413626) (lf 11511308765289750265880)) (node (lf 112163609419970) (lf 8523800631) (lf 138552290541646) (lf 112163609419970))))) (node (node (node (node (lf 1597579) (lf 56630687948871) (lf 16712130791) (lf 139652339056726)) (node (lf 100065759912082) (lf 1008921229322158224) (lf 3440943) (lf 8191147079233580695564)) (node (lf 33538393350157) (lf 53332690034767) (lf 3219847) (lf 8560280138883256778800)) (node (lf 16711622837) (lf 136355080093864) (lf 119860458373196) (lf 16711622837))) (node (node (lf 10403029131) (lf 15638077641) (lf 1121531563521802424) (lf 7896044227642150830124)) (node (lf 120409073868939) (lf 48934106488855) (lf 3375437) (lf 6936669407425293664276)) (node (lf 1450033) (lf 140202699612375) (lf 1835104) (lf 8560280150977884684358)) (node (lf 68723570860085) (lf 16980484301) (lf 136354072559706) (lf 68723570860085))) (node (node (lf 2214731789) (lf 51132458639373) (lf 2089087) (lf 8265123228703135580212)) (node (lf 3557138469) (lf 1008925627905540248) (lf 3391835) (lf 8560081968405024210970)) (node (lf 12550824099) (lf 123710025212065) (lf 98967723868206) (lf 12550824099)) (node (lf 17114325179) (lf 17114718383) (lf 102266258800686) (lf 17114325179))) (node (node (lf 10403094675) (lf 8781650092566125297862) (lf 3482023) (lf 9371981929517390020684)) (node (lf 15637749927) (lf 9224371956382669815962) (lf 3359083) (lf 8191201135623248773156)) (node (lf 34638307581975) (lf 23891607588) (lf 102266795671606) (lf 34638307581975)) (node (lf 12416589985) (lf 1728691) (lf 117660227125306) (lf 12416589985)))) (node (node (node (lf 106663500726410) (lf 1035945575462789314) (lf 17114783959) (lf 139653010145376)) (node (lf 1677910037) (lf 745555) (lf 3473717) (lf 7969840193544191967244)) (node (lf 103915728511117) (lf 52232909938767) (lf 3383707) (lf 7674728343549600366652)) (node (lf 34638710399003) (lf 614443) (lf 139651667968076) (lf 34638710399003))) (node (node (lf 11476787339) (lf 6107553867) (lf 1040507) (lf 8264961095818015064110)) (node (lf 119859250946186) (lf 9076798002144061571270) (lf 3408207) (lf 8191147083631627206676)) (node (lf 11879702697) (lf 1144036915530088654) (lf 2080894) (lf 8560289170271767347292)) (node (lf 139100906021037) (lf 909415) (lf 136354877866086) (lf 139100906021037))) (node (node (lf 11879456911) (lf 121510062301325) (lf 115457101795695841518534718) (lf 8265060179407863906358)) (node (lf 98967590600869) (lf 1794139) (lf 3277151) (lf 6936723457217891975200)) (node (lf 33538661834789) (lf 123709890961569) (lf 119858445107246) (lf 33538661834789)) (node (lf 140200551866551) (lf 860241) (lf 100067638165556) (lf 140200551866551))) (node (node (lf 12013723795) (lf 8781650092016033906830) (lf 3195149) (lf 9298194960918998990938)) (node (lf 15637881001) (lf 6241869901) (lf 3285391) (lf 7969876235535350530084)) (node (lf 7010591510958326464662) (lf 13208400242012120989734) (lf 119858981978166) (lf 7010591510958326464662)) (node (lf 104465954111648) (lf 16980549813) (lf 139650460008506) (lf 104465954111648)))) (node (node (node (lf 1646737) (lf 13490512069) (lf 136905775456473) (lf 6715425585324827770924)) (node (lf 12416393367) (lf 14698569875) (lf 3359035) (lf 8191210129628363997196)) (node (lf 8707709974640019669132) (lf 12913288357932669026382) (lf 1425454) (lf 8191291220809935880252)) (node (lf 105016045559963) (lf 1941707) (lf 139651802185806) (lf 105016045559963))) (node (node (lf 112159850864778) (lf 13893198019) (lf 2089211) (lf 8486430111093989425198)) (node (lf 1297089471455625232) (lf 1777753) (lf 3473749) (lf 7969840197942238478356)) (node (lf 3691421747) (lf 53332689952801) (lf 102266124582956) (lf 3691421747)) (node (lf 139100905971885) (lf 8523735143) (lf 102266124582956) (lf 139100905971885))) (node (node (lf 14026940557) (lf 8707854109071898132620) (lf 1148555359906676926) (lf 8265060181606887161914)) (node (lf 127005875364007) (lf 104576584825608357357961290) (lf 3391845) (lf 8117423164328507850784)) (node (lf 11363464596172608782356) (lf 1013431976714698912) (lf 102266661453876) (lf 11363464596172608782356)) (node (lf 12819341489) (lf 974931) (lf 119858847760436) (lf 12819341489))) (node (node (lf 1243022086067363858) (lf 5436448841) (lf 3293463) (lf 6936642381429482881036)) (node (lf 11745468587) (lf 123709890977997) (lf 3391859) (lf 8191327236412815376420)) (node (lf 9076653868811560468630) (lf 1908841) (lf 112162668904506) (lf 9076653868811560468630)) (node (lf 8338874188302428700867) (lf 8121147447) (lf 117661569302606) (lf 8338874188302428700867)))) (node (node (node (lf 109962438312080) (lf 14027399365) (lf 136905641107641) (lf 8486313016404165951532)) (node (lf 14563877013) (lf 6241853461) (lf 3506491) (lf 8191093037137563779086)) (node (lf 105015240155279) (lf 123710025162959) (lf 1671244) (lf 8560172060188781084734)) (node (lf 9224218816401005428890) (lf 1958059) (lf 138552827412566) (lf 9224218816401005428890))) (node (node (lf 113811198713999) (lf 14698504331) (lf 1139548161054703836) (lf 7896125296833490157620)) (node (lf 11208532131) (lf 136904298930391) (lf 3473751) (lf 8191291198819703324692)) (node (lf 12550840499) (lf 6510288929) (lf 119858310889516) (lf 12550840499)) (node (lf 69823216705583) (lf 7449731119) (lf 119858310889516) (lf 69823216705583))) (node (node (lf 7674638256168252850316) (lf 43435743043599) (lf 1024121) (lf 9371954898024021098554)) (node (lf 1035927981531660455) (lf 122610379350171) (lf 3539301) (lf 8191102056431446442020)) (node (lf 9002857885867424759972) (lf 1859779) (lf 119858847760436) (lf 9002857885867424759972)) (node (lf 12819243169) (lf 2007219) (lf 123157516910646) (lf 12819243169))) (node (node (lf 12080840853) (lf 123709085573265) (lf 3440941) (lf 8191093036038052151308)) (node (lf 24741897609229) (lf 123160135155916) (lf 3539315) (lf 7674728336952530599984)) (node (lf 12416639157) (lf 991337) (lf 123157785346106) (lf 12416639157)) (node (lf 13423386818) (lf 7986798679) (lf 139651802185806) (lf 13423386818))))) (node (node (node (node (lf 1335443) (lf 118211393151171) (lf 16712130775) (lf 123159932829786)) (node (lf 117657945956498) (lf 1008921229187940496) (lf 3457327) (lf 7231970430594467725324)) (node (lf 33538124849165) (lf 69825498701915) (lf 3375485) (lf 8560289146082511536176)) (node (lf 16711622825) (lf 128108541313192) (lf 123158993305676) (lf 16711622825))) (node (node (lf 11476770955) (lf 15638143177) (lf 1121531562716496056) (lf 9371783753541599313964)) (node (lf 102264984453258) (lf 103367511432038939215151174) (lf 3440973) (lf 8191048004439824875540)) (node (lf 3288719405) (lf 140202699612367) (lf 1884262) (lf 8117540284307098763344)) (node (lf 12685107381) (lf 16980484269) (lf 138553095848026) (lf 12685107381))) (node (node (lf 5436088337) (lf 12249052440094493458500) (lf 8523800639) (lf 7527109351664846848054)) (node (lf 94569275629730) (lf 1117015867454570648) (lf 3440987) (lf 8191237158922709663770)) (node (lf 12550824083) (lf 123710025179345) (lf 100067235512366) (lf 12550824083)) (node (lf 12819292335) (lf 16040714415) (lf 112161863598126) (lf 12819292335))) (node (node (lf 12013707411) (lf 8191291231262545068174) (lf 3514795) (lf 9298140911126400680014)) (node (lf 11879653541) (lf 1810525) (lf 3391851) (lf 8560136017098110894116)) (node (lf 93696104730989123407855654) (lf 23891312676) (lf 112162400469046) (lf 93696104730989123407855654)) (node (lf 104466222612656) (lf 9224480056518695862450) (lf 123157785346106) (lf 104466222612656)))) (node (node (node (lf 1188989886728962064) (lf 1035945575865450695) (lf 17114783927) (lf 138553901154406)) (node (lf 5972893719) (lf 6107619411) (lf 3522869) (lf 8191201122429109239820)) (node (lf 130304007577741) (lf 69825364451415) (lf 3408255) (lf 7969876248729490063420)) (node (lf 94905178124558541550665770) (lf 1630370142699995178) (lf 119860592590926) (lf 94905178124558541550665770))) (node (node (lf 13624270987) (lf 13893214411) (lf 1007707) (lf 9371765740242601426990)) (node (lf 981886983751221386) (lf 8191327264458147414166) (lf 3440975) (lf 8560081965106489327636)) (node (lf 11879702673) (lf 1843297) (lf 95669054717996) (lf 11879702673)) (node (lf 12685058221) (lf 1040495) (lf 138553901154406) (lf 12685058221))) (node (node (lf 14026940559) (lf 130306155323533) (lf 1148555360443678942) (lf 9371864823832450269238)) (node (lf 1368103) (lf 52233044189211) (lf 3318163) (lf 7674638256163890004000)) (node (lf 33538661834773) (lf 123709890896033) (lf 123156980039726) (lf 33538661834773)) (node (lf 140200551866543) (lf 860209) (lf 102266661453876) (lf 140200551866543))) (node (node (lf 14161207443) (lf 1712209) (lf 3260687) (lf 882795695173042212)) (node (lf 3154485291) (lf 8389369947) (lf 3375473) (lf 8117450188125295378468)) (node (lf 9076653869361651925158) (lf 9076870068535266394310) (lf 123157516910646) (lf 9076653869361651925158)) (node (lf 103366442483872) (lf 2023543) (lf 117661435084876) (lf 103366442483872)))) (node (node (node (lf 1384601) (lf 14027399367) (lf 136905775456441) (lf 7527082324569524437036)) (node (lf 14563877015) (lf 981902380672499858) (lf 3391803) (lf 7674728317161321299980)) (node (lf 34637904994319) (lf 123710025195735) (lf 1474612) (lf 8191327249606954909756)) (node (lf 103916399648923) (lf 1941675) (lf 119861129461846) (lf 103916399648923))) (node (node (lf 112161729912970) (lf 14698537163) (lf 2056411) (lf 9371954891426951331886)) (node (lf 15100813465) (lf 6510288983) (lf 3490133) (lf 8191201126827155750932)) (node (lf 3959857203) (lf 53332555735073) (lf 112161729380396) (lf 3959857203)) (node (lf 1564735) (lf 7449927759) (lf 112161729380396) (lf 1564735))) (node (node (lf 11879587985) (lf 8707854109071898083468) (lf 1040509) (lf 9371864826031473524794)) (node (lf 819750800968704162) (lf 104576584825608357357961242) (lf 3424613) (lf 8117504229121800667168)) (node (lf 11363464594523139899412) (lf 1013431976446263456) (lf 112162266251316) (lf 11363464594523139899412)) (node (lf 12819341473) (lf 1666398940255895602) (lf 123157382692916) (lf 12819341473))) (node (node (lf 98966248267922) (lf 6510223437) (lf 3211553) (lf 8191020978444014092300)) (node (lf 12550774955) (lf 139103322218715) (lf 3424627) (lf 7674701309857208188966)) (node (lf 1515577) (lf 860263) (lf 113262180548666) (lf 1515577)) (node (lf 1613893) (lf 8523800679) (lf 119860592590926) (lf 1613893)))) (node (node (node (lf 1812045835) (lf 14564270277) (lf 136904835801273) (lf 9371756731943835041836)) (node (lf 14563942553) (lf 5973254165) (lf 3522875) (lf 8560081961807954444302)) (node (lf 8781505959783715651750) (lf 140202833862871) (lf 1687630) (lf 8117504245614475083838)) (node (lf 9224227823600260169882) (lf 1859787) (lf 139652339056726) (lf 9224227823600260169882))) (node (node (lf 95667176464522) (lf 51132727140421) (lf 1139548161054703804) (lf 8043699249423435006004)) (node (lf 12013838499) (lf 136904298930377) (lf 3178841) (lf 6936696430122569564182)) (node (lf 12148170915) (lf 6510223393) (lf 123156845821996) (lf 12148170915)) (node (lf 69823216672815) (lf 17114718439) (lf 123156845821996) (lf 69823216672815))) (node (node (lf 1543675923) (lf 100949364644900102929465414) (lf 1024097) (lf 9371873843126332932172)) (node (lf 7046766629) (lf 9224371956933029675210) (lf 3408231) (lf 8191147092427720228900)) (node (lf 9002857885867424759956) (lf 1859747) (lf 123157382692916) (lf 9002857885867424759956)) (node (lf 12685090993) (lf 2023651) (lf 138550679928886) (lf 12685090993))) (node (node (lf 1237015) (lf 1008921229322191048) (lf 3457325) (lf 7231916387398939181068)) (node (lf 33538124898317) (lf 138553499295948) (lf 3252619) (lf 8117450194722365145136)) (node (lf 16711622839) (lf 136904835915977) (lf 139650460008506) (lf 16711622839)) (node (lf 13691822274) (lf 7986798647) (lf 119861129461846) (lf 13691822274))))))
set_option maxRecDepth 524288 in
private def p12890 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfc11783c701e9095e1e0811e84a7095c1ca825284d7026403c426784ce09aa3d5c389002e0b2a3d4c01105951e9e02a828481eb0ea407a4173881e114a0b6c17307c605b23d2c071004a065c05747a389c612a23d0c12503d9133603883e688df11bc266479f804a00d2020c023009201023cec0e701911e6e204816e8f33027403e4797813e0b1400a80ba8f2b014401c419f828207340cf87908f2708ac124429787ce01cc14b8005015106b61d381ad087d1e4620781cd08a1067e1ce819e8edb0ad43b6478f874e06cc21f41c38282070c0cc4365818a0d9226ac1a509a91e360bf81e8897707140d583dd097610fa0e8c40f078a07423c5c17f07d210923c4c3ed036210fa0a1c14301b103d607a83a28f0f03140a94785851a0b5a3c1c1f906cd1df615e877c8eeb114c22a83e30ee91e06201845281c307140d38455073a03823bfc4050ef11df620387788ef7100c3bcc3eb030a10923b8c39d0ee11dde24783d681bb038c06e44bb87220e5c25d43dd87b20f742288775873a06623b9c011050d04f609e815e81ef03dc0cc4509846614223b8c1a701c11dbe20583bf089d0a9e23583628407080c153476d86ea10823b5c2b705160bc40fc82a1048e119425a475785f61d5a3b4c2bf06fe10823b3c0c101ad1d9623384f88eb307e43ac4763805600fa3b0c3e90a02089c212475f81da0e1a3aec0c509111d6e1bc84f08eb30bb4259825c8877143c24b825c82b7056c21d4757874a10f23aac3c50997100c227412d825e04b400e42eb85d608ac26541cb83960f1422a475386c61d1e15084b709b50be61d282f908791d0e2068504846f08dc17b82de8e670e9421f450d8786118a284c2f505bd141e1e18321089d14061f4842289fb0a3411682d489670a8425984c689f703ac1c344f183f20d8a276c40309af0f0c22744af895e12b415342678736099a12ec22b04b9046e1de811a871f08a41c744c587fa131211ec437047912ee21a84ba83a310d40e844d588621cca268c42d0a0d132e21784ca88e306e4238425d885e097225cc50909a9128e28684b888df13b4237448f8946123a240c4a3090112de26884b68957134425542c789e20b1a245c501091512ce28084b2899f140426b44a1899e12821ebc4fd07ad13e627d83d6895313e41eb418f8862063a0c9c431032506462188190887710ac21d444d885a113216cc42f05b10b5621782d485af10bc16b42db885e0b6a231c435095101a60298068887310cc23140e188721d4a05ec0e10179141621a874688a710d42294451886a114222ac43508a9113e21a844e85c310dc170419f8872067a172c43705c90b7e21b82de85c710dc1714441886611020fac35d03e90dce1ad837286e30d6c1b8436f86b60dba0ccc4390331066e21c819a833b10e40ce44438866110a21fc433087d10f6219843c805f10ac282402d807e00b401783a28e7b0c6c055465b85ba02aa282c42f0862196a084c0c5021110a600282390a09109e21383d908510b0615f82c08b17162c17685a68e730ee41ff80d106d5121624281188913134c244836502a60dd40bb8422839f100c0e7448d891a11fe278847e8a1708b4285473381e61cca283c28f061e0b5a281c43101e606e40c744ff82a6136626c84f1091911f626b850108f902c6058849a89eb1d0c1eb44e1880e0af421044c182fe102421144bf89c21404257446b89e21362007c4ff08d6003a059c0b309820aea239c4bf0a0611ca160c2c1003911e628484f507ad02d623c80b48a0b083413644918a02124227bc50109ee0f5a260c4c109fe11e2274c4e30935139e1fe82a70a0e0da2236c50508d905d604f8057003902b6027801c815702b400080aa80d705d40b7806b012a021a0e7c435078a073a261c43508160efc22844bb89861142256c50109750e3e1d88273071e12b412f449f8946127a271c4f109c511de21881bb08ed139626984a506ce041c12544cb851e0c0c16a44c5840a0da2256c4e70a1212b2154c28f0551130e1f18198858f13a41c7423d85ee11041ed82de81f7143426140a58872029411e873d087203ec052819c8587005400c80ba85670b0c00c82c6855f0acc1f082ae8953103422741cf839e11420e8c1d108a111a623484e5071d119e23384ca892f1424262428385061312241c0090151119627884a888c70bec39c425d851a0bb416a411b892e126c23184650906137c274811b06da09741c74485890a1404270472f8e5e0e3a383c20506d9141e27184f10979121e1c784c909e213a223bc139031d11c60798139032505861e883cd0e0d056e261850d0a0d02c6278848680eb056c1ee816080d3043401940618122018403a80b108e2141423b406780d2019c1f34753827a06623a8c13b02e102f605e80c68e9f038c00e407780ca01da3a6c065013601da3a5c21b00391b661e783d10db11d2621a84030e8f0f140e584508e8b061c0c4801c89e711a427983d68e8713dc28084988e83004416244eb89560e3c23384ea8e7f0a2c15b82a6892b143424a428388c6143a13fc27f002a0a0a39ec3e505c91cee261828d03f211a425882a08e730e942214737843e1082191c43705220c8c11b82e48e6b143c28484968e6704dc0c74731818a0d9a397c50909cd142e217828d05de0b521c2c50d0a150e0e1c1801b0709) (ReplayFast.packedGroup 6 0x13aa23bc1f909421e0a21dc42d027213d423b405b80b60a021f5c3eb0a510f761bb84f0834f07140d383dc85070c3c14184d087eb072422943db899e13c2124c0fd049108a613882290ed50eee12e87b30f050d8e1e1826481db0994045c2190419021611280ec80db022c042840700d90c5e1f4843c858f04343a842a784560b1a14dc42f0f2508de1fc83ba82ab0d9406284fe822711742d383db054e055411b831b0ede072c2f9860f0226172211bc2a702aa05e617685a682ab169c3fa82a705ee1e2418b82a707b611641fa8139086216342b1843b03f20d8c0bc828909b6137411b84ab091e16540aa829b07910c5e15383db08b20fd409c8431034208f418b85090b190de628184e906f1059e09c81670a050bb618d82f705da10f424883d907361ec2176c31b07220e543d883e105bd0a9e29183f5051a1544176843102720a9a2a8c3db0a391426302828b0fd50a9e3ed81f9054d1416229845507b20e4421f43db88ba169c282859d07b618242a843db8b3a1d5c1ed85090a4514162d3843107ea0a342ce81390a5610e43ab81a107b2141428a84f50a050f0607983c08b4f1184292459d88b214b22a8c139086216742d3828b0fa60c6c051876f039616bc3f485508c131eec30447f588b21842284c31b0a1113f607381ee88170fb43ab420388161dbc27e830104051e261f687888cd70a34145866a89cf07e427344eb845213aa273c27109cd140e09c85028fe703cc0c7443b8fd61632209c43b089908f617b823c86330dec18c42a78952104c15343bb87760c4c22643538fe202841a947e98fae1fa23f8c35302d60d5239cc7a30e711fbe27187388fb707e43ed4491892210f23adc28b09ed044e1bc81130eb51fb61cb843e840f004409841f5840e07d23f5c7cd06c512461ed82de82cf034424c849102cd1fa624c8470864b03cc19247e78f9a13c23f2c12706ca11f623e81088fc7026c03e81e882af03141b284d902ad0e9e1d3844285ab131c16a4601885a0ed43db43bd892a134a0b7c13b02fa05ba192c3bd045211a2158c22d056105761878600817b02f40ae41b587da0e9c0da843e85cb0874132429185220c9417247e18f9a1e0a3efc21b055d1e4e116879288c710341928452864f0c9c26b4305864a118a174c2e9060913f61df836e89d713ac2734305860a13f23acc28d0eb11f76186850a8e6f07e427342b1877a0b1a0b4c16905610dae1d6837b07e20daa03dc3fd0f6d019e033807a879309cc273424783f208ac176846b08ca0b1c27883c9048d128639b84a08fb70a8425b84f88fb30a441f34793876e11a2250c2ed0f250d8e0fc836288eb128423a47d787fa13da3eac3bf08160dc213cc3c304f10b6e17682da8f9f0bb411587ce84f308bc13c47d386360bd23e8c0050012029a3e5c2ed0f951f3e24382da84f309e413447cb83f21f2c16dc28d04560b6a3e6c4f309a51f2e3d983668073014c01c47c987220e6c1284483800a120a12bc0e301b1035606a82568f8f08540544479885e0a3423c47ab804a00da1c0c3d90701121606884850f551ea60778108873b1e441ce87a88f8b100c228437986f21ce23ddc2910f751ee60018007015108f6221839504791eae1bb8738882b04dc0d1841486e7087c100403187c60dca010c021006101261c980488527089c3d5409582721ee2044c095011108ee11d82928ed310143b4450d843e0b22262c09f0a190c661db84c4846f0c6411b4471886211c21aec21f06b91ee607881bb031d1ea60e687b885070a0c226479d80aa00e20b5c223059102260b5818b080e02223a8c053006504461c8839d02211d0607581308bfb013401644e78452091a266c3e90ead11be30285fd061a182a236c0150f510b3e1678250875307141ee4295852a0b7a198c17d0ea10a4e002800905260c5605382e285bb0144019c02500650b3e1d4803304a5096e102837909cd05a604a81690109007e236801e842b01cc26641fb869e02ea0f8c2dd05f9010e10d820c807707c410a81fa8063010c12d8331059e00ec2378314803f007c01840ed81da00722c5c3c308a9143611183510595019603281148973019c03c436d88f2137c1b643a384fa0b021d0c27905650d7e013802907450ca628f8523062214b2179c3290a1907ce0f981fe8557162c17782f30b09025e1a280ba810f025c1558086822b027403c40c9802a1d02024c3a106be012401a801300a6032408841138972137a024c3a1022a1e7408940238092008c01f479d86be1e7204cc21f03f901f604c807c8ea707e43a9435d86ba07f22d6c3770b59026e04d807c8f870ddc2d5436186c2054a3e0c019002e0e1a372c05b050904861c88397024103e60a280f903311a3e20187bc80b3016402d81ea82071a3c37281030df10bd611982f505c106b61f481ac8f7f04d420084f28f7b071422840b5838a1e02007c00f0169070e0d581c28f770c5c28447b9828206623dbc2c709511e2e204878a8f6b0c8427647b388d6132239bc4ab09b5088610082210e6d052e0a584f28f630c6c22747af81d203323d6c22104011e260d884408ecf0814273441581e2063a1e3c3a50f110f06078852e87030f8c0ae436386fa0d8a1b9c3810ece0dca143c27f050e013c136406f883610541f3406d80de01b41f340f58046012401980350082)) (q (ReplayFast.packedGroup 6 0x2061f4873303e2110202fc44b0d3a1b7c35586dd0d82045c0b2805f011a0202085c1b70cb602ac11e810a858706dc1f4843f072e066c135851a821702ec025812102161712135c1b703ce05fc1f4843f07221f1429681bb0a31084e10983d1079e1b22109c6c3079a1b12073c3e90e660fca05fc1b708fa02fc0668187042502fe23e81b7030a079c0f480e7018e001c05f826b02bd06f60de860b060618120dec30b060e17fa0bdc4070fbe10820abc5cd037e170a094c1290cba194c0dc8636825304a431981bf0c9104a60de81bb0c59024e0ab80930252024c2ec412b82161714095862d08b618ba0abc5c5025618ac0628612825706ec2e5410b8126042c094c1bf0bd9042e325845b0c91024e0de81b90bc1007e07781bb058603bc0dd83b707d213041f48375081203c40d18411018a059c244836502ae0554094812b092a13740498191090205ec085801f09250396204817f01c90c2606284890676139a161c45b0c9903be1db8437011e03bc2f18405082a12540d1813707d21d72077c43706120edc077813707ed03be04786570bd21d241e186310f8a049c07781c90586191a1fbc437076e0fa40d18415092a11d41fb866488eb0edc239c377071505161f481ab028910de22d85f087e70bf422043098be20edc1f483f3026e068c20a84950612116c32f83f788061d72184c3b707e6116c20a8495034604dc1f48309080e1d72184c415092a068c09b83e9061210243ae4309882a12642568495034604dc1f483f70c9e19842008309086e1992184c309040a1cfa21bc4050eb90fde3a485c7082a126c23f81a309790fce22d808f0bc50f5e22d808e876f11f42db4361826e0e2c20a837509361264213846b091605dc1b0438f8012002c0a4438d8a7e0da622d854286cf191c09a863a86770ddc1b24183818e060c27e42bb8e2a1af40a886f281c7038c06b40e58676079a071c0e301ca108a156c1f90e8e1e0a0e1c0c50f9616320a2c7ed038500361f18145028e0ab4006408f897614b200cc0190ee5020e04782bb08e6020a1afc205071d05b6139816c8327064c3b6875886770fa4280842502ea07a2186c695020e1ba20a7c151029e1f341b342ad807607cc1b982ac854f06ac21c425f885e0a9a122c1c50ee21a3a121c42b051a1d94285424187fa08141db830d045a0a3c257825e847f08fc121870104821bfa121c245048508fe3418681047e19fa08cc42f0231060604f818085070fe414142b1885e0ac211bc40d046d059e078843682a7068c0a9413b8372059a05ec13b017904f603f813c82bf01fc0af42d587ee1802169c42f0f9d0b0e1d68484848f10bc1234175844e03ac0ba421381ce079a0e0c38d085e0a3408c82d4832709743d984f083030b0c16540df851a0fec1d781bb08f20f5c3db850f093e11341698192808f084c023833b01bd05c60c0879a8103020423a81c0821f1e7401a810f06bd05b61f983b1040a0dec1b484bf04bd050e0b6814302e10c4e18985fe87db02741f644f581a21bda0fac6e30f5e1c4a006c3e503ea0032275c60d0bba06ec2f34083811e020a01cc69700721bf2274c3e906ea0ddc21084e7880a17a226ac71f0d26090438d44d18f2a00e40f5448d834a1354246849b079e1fba25ec1270f5112e620a83a7818a0e9a228c40f03921142246c0f3016105f6068817c8487090c37e447d87d21e3a21dc3fb087511ee0fc80c50ddd0d861b08730820b041436f445988d211ec084443786ca068c23e43f5857a1e2a0b4c2bd07d205a421243ed8f3201fc25c43eb881e141a1eac3ff0e7108de0e48236877b112c237411d809a047206fc0df001d0ee622d852c80f3006403c411d823a1d8a1d3c4950911056607280da8137056404d438b86ca0ef420a436b81ca03620a9c13701e20314084848d02a50cfe1138386850b088c142433181de1f92136c26d067e0cf4393426d8db60ce436b40ad844602b2117c3c3045e09b216bc2190446099212dc2f109cd02c61dc80b0846f0c7c22941b588021d6a0bec3fd04b5059e1ff816682df105439a823682330a3427b40bd839206d4207807f036205f405e816e816306e428180d10162046215cc0e9018d0aa607d838505b20b5c1c583d50899032e3dc80ca84b70edc38341b3886e1f620d3c1b3074d033e0e4817280ff0fac067807f0b4d033e1f5845907da0f6406784e9034e199c28385a6834f0f6422c832709d2033c1f583ed09a2196408986510392114c18d85a6819f13a406785a707d5033e1f581a705720a2c22c83ed07b213ac12d80cf06020fd212dc25b06360fd212dc4cf0cd901fe274807f09d5033e1db825a80ff11641ec8507034e0a2c1f583f305720fb40e4816f0662133c2298451019e01fc18083ab055212f4271836b04b6183a1b5c36b0cd113ae1f5845d07da177c26883eb07da13fa0d3c4f509d611641f581a70bca044c2ed44f587d6117422c83eb08c2149418f80e107d613ac1f684f489ff044c2f544f58bd6044c2ef44eb88b20724274845909d614941ec8453063e0fb430144eb88c20faa274c45d07d513460d3845987d6117422c432588620c9222cc3ed08b21842267c1c90985116622c83ea8943028c3c24249871a0922158c0f30561056e28582ef02b509c60fc82f104e11246178848f85160adc150427184e2) (q (ReplayFast.packedGroup 6 0x10fc1cb808d011e066c0ce83e307ca051c1f4845b03260c0418785d702d2174a046c05f011a03c400383e9087e0e4422082e7051a07e412384b509920a8412e82b506021e2c265842f0aa6158c09c80de811b001c2aa405f87d21ccc28e4059819a1ebc0c38426805703bc22d86408027001c00483e9087e0e4422082e70e66028c00982b500b200ac15e83410996158c02f863f012218f202fc08d0ab900ae02c80a3000e0fa422082e70e6611f404b805f0c36190401583af05b607e43e582d309921194124409780b2001c322805f88b600aa02cc3e908821ccc17e805907d2110400982b508fa028c17382bd00be023639d82da80bf165c29e828b018a0ab202cc3e9087e0e4402c83010996004c23e8733001203bc15e85850146017c0e1862880bf0c3c2f7405987d211040098065056a11f439987ab0146001c004843f072a0e44173808d01ce0d2c15e83410576132c02c805f0b1a1614048858280bf017c3ac853c80bf028c02f811d04d2025c139858e812f08ac16c84c908d60f341b24091875e0a0a046c00708fa032a044c1370107068c25c40138026039a040c00700120fa4399847d01de185a02bc3b307620eb431a4013802600ae04780aa802700ac1f484410026001c23e878b0e660024222830101460b9c19684e106ea015c15484d3094a02041b285590aae09cc39b4081888a018202bc2e70b0a07e427884db09560f242c7402b87d21104009878b0146002418e865b011e148c18082e7075e1e142338511050611341fd856a80270fa421f80570722004c2208733072e0e5417e8189030e02ac03c835704d2076c0158199028e02a203cc27d04f60072036c18900d901de20382af02f61084104875e80c70574303405787d210fc1c884cb000e11f40098187019a1d343c580090e661eac02b805903b2018402fc05f0205018629b85430a7a14cc1d783fb0825017e02f8101020e1a1202fc1050cf9016635d87090dd20c34046405787d210fc1c884cb0651011e2d485970aba14f42c7816f0af5010e0d1836080270fa422082e7087e0e441ca8009084a100c20384270026086c112804307de028c0558047011d010e051830104ca11bc1d780568027109c1f48425080a1f0420383ef0146002421f839507221104173838709f6004c0f780970176120c055834f0086023c13283af008e015e02b83130bed015e14183110be9011e1d7844d0a1e125c3c28522803f161c1398590800f06141f4843f0726110423e8433003e015c0af80470efe109c15c80e9070e001c03c405787c604fc15c8500808f007c08a83ed013a001c20380c70306006c1a682c4803f06141c0807507da1de2004c3e9087e0e4c21980bf001206141c0807507da1092007c137003d0026004800f011e011622d8524801f00241f481b701ca10fc1c887c5077213aa004c1b70fc6017c05f83e90e6611f4268843f07221f141cb839508820bdc00481e500ae0d341a78345016e109421383e3080e03ac3d6874b0332099405583bd001e011c02c829f0d5619dc02286a680b302ac34c86f1008a1b1a023c0ab0dea1a6c3658045820e06342da400f8e221adc14f8716801306dc04083e908820bdc21f83910f8a0e5c1738733001206dc2ab85670b1a161409a81bb088e112c08c8575098e12840cd4009801206dc04083e908820bdc23e843f07221f141cb800f008a023c0cc844b07c6064c2ae40458a6201dc2aa400f801206dc04083e908820bdc21f83910f8a0b9c23e800f008a08ac02c844b008e05341dd40598afe01dc2a14047851a10bc2238449089603e2022c5a90af606ec2b6400f83f200240db81e9030e02041f4844105ee1f8c02f80bf0e6611f421f8397011e0664216844708960f8c11081930ada06fc29e854d018a04bc35482c1029e0a64376400987d21104399843f072206dc3e2808101720bdc1cb82e70012190c31c863f085a111c22581bb051a18ec0cc819b0266028c27c84670f09002623e83e908821ccc21f81b709a2020405c81e90312061c17b832f0fc6017c05f8397082207e40238059016600ec1b98201044207fc108876907c60014004800b0332022406d80af008a003c2a986bf02ca1b32022c6a30d6a1acc3528063054a020a007c04501220184298855d001e030c3e540b38d621b8c369870d0122011429882750186003a02cc32f00b20d0c1a58131025a084410e82170d621b4c388870f0e16024402282a30165011e33d86750cf21a1c04887ad00760dcc10086910d121a3410e80470d1502e60db808107d2110417b873308fa10fc1c887c505ce06dc05c813503d205dc06b81f901b2150c29e842d088e1124225828d045603e60e087b681b31e1c26c873081af14dc2c685850f0e10b4223828d0eed02e6299856d0ae6159c062844b077502360a8853081030fa4220878b069a1e3203bc1a30ac606ec2a9405f87d206dc22081e703d6062402f805903f5017e0db81e703120b0c03b826b02fe061c0f580bf07d210fc1c887c5072e0e4c220843300da042c04780f903320f8c0a3808105ee0d341a280b901521084015801d06fe048406c805f02ad02061f4843f036e11041c887c5017e07ac0f3818902fe09ac161810b01f2023c1c9843300da01dc0c380bb009604840ab80d70102017e02f844b05760f4437c81510d59) (ReplayFast.packedGroup 6 0x77c0f083e9087a0e443e2800b082e10cc1c983e7071e00c429283a506fe1d140958121009e003c015403187220d64112875f010a01e4027820b024200c2005c00703a60fa421e83910f8a0e940bf81ab084210140058043015e00aa052c63b0bd20d9c0528620815f010c1f48421080a0112052c37702a9025e1e78154808b001c0e983e9087a0e443e2817f02ee06c40d581a108fa0114049c0a50aa9011603185710a66154c1bb804480c706ec09c8543012e158a021c3e90842101400381d302fe05dc0d881ab034211f403180430ac207e404940438086029629a8565026a025e0fc80d88087010c0fc854101270ddc38e406387d210f41d28007036206ac23e85570aea16242398536807700ec178806c80771b5419e87208057159c2c681bb0ae9007e00381d307d210f41c887c5074a07840bf800f0ace16340df85488017001c1f4843d074a06ac0ff823b0015003e178826c8017001c0d583e9087a0e940ff83970722077c0e9818702fe002c06d811f03c2080410e835908fa1f140d880cd072a002401d832b0056007c007809300c5007e094801e8123049406a408d81e60d7a007c47d06d2116c0078009000e06c40d585a90afe068404680f1031e127423382eb0b3d023e2c9854b027615a2046c1370071020e0d08155007101de28a83310a69003e00381b101de020c007406d800e06c40778556803f09fc00f856f0a9e13d42d5400f800e06c40d586410cc6003c32a40638de60ce437a403b837a018c30640398ac6116c2af401380020522004c0070362004c01d85d100ee11f400381b10012004c01d840707d20884040803905e601b201cc1f905e20cbc13f82770ce61bac01c80fd0ab20ec4138403983f2092c01c84a7079e0f6a01dc077065e004c0048407000e06841f4803b044202040468277011e09fc06281f90dd5023e2038221026e03c4047832301460e9c0c8408f85e20cbc17e847a811b101c01d8137001201dc1978013000e06841f480ef036e1d7407d808d05e6003c2c6408d8b020ba42c2845b08c61632040c007036211f406687af030e140201dc0770026002400381ab0aea03143c184db0956096c2bb82f3007501de00381ab00ee15f400381b10356173c15e840707d210940bb84e106ea0fd40048007035606842b2813502a901de0048407000e06841f4852509c20af41ba842502ee0034022c13702a9004e00381ab0026146a01dc45b0afd004e004800d07d20be400381a1086203c4009874905e6148c28a851f0766049c116845880271334022852c801b001c0d88516801311f4289400788fa0fa4220843f0722001c00982f70012003430d803b060a116c30f403b87d2110400982f70012020423e8007001a07e430d82e70c3201dc15b828b091e18543a984b108020dd41bb84a30c3a116c101861e801b11f400483e90882004c17b8081087e0e44173800d03f2023429d803b00ee0a2c24785330f7e12c2046c30506d101de1f4844100260bdc23e878b02fe130407281c701921e5c3a081ee80770fa4220801305ee0024040847d085a10c404786250c4e08a420183270c45003623e800907d2110400982f70a7d00261f4844100260bdc004800d007601dc2be838b011210143e140778076031400483e90882004c17b873301de01dc20a849b08d61e0a03bc0090026003401d83e908820bdc39980ef08b6031421f839103f21e0c2bf84db060a12dc2488578807700ec03b408388b6190a03bc00707d21ccc2e8403b801a0fa4220801305ee001c17387330aaa157c0fc82770076139422d85630e92100c2a28327064a156201dc55f007601b622d85628077100c110832704fe1c32015c03b05ca0802006c08f00260fa422082f7000e0024399800d0055017e2028500801b023c22d8145011e0fa4220801305ee001c004843f072a0e4c399855f085a0b9c062856f03f21e0c1d7813507f6134c26d84f3070a12ac145844d079216641808591080e06cc052800c802701b4046805f002600241f485a100ee0f5c2bd407788e6022420285a280bf01b4009808d00be001c00483e9087e0e4c399847d086601dc20383f509c20af411080670f5e0314021856d0af607e404786e30d521bb433783fb0532053a03bc3e900da004c046805f0012110417380c50b2e1e0c14584d308d60ab424a82b5082a1e2c2bd856d011e04d4200842d095101b6009847d0b79016622d853e8027004c1f4843f072e01640ce83e300be064c02c808f060e149402c808f061e0c0400983e9087e0e5c0ce814707ca0f8c0cd81690a41016602c806d085e023400483e900ee04dc20a808309320fbc201840709ee0a3c2cf407780da0234062805900be0fa421f839107760c04265857e80b301b402f822b085e023400383e908820b9c399847d00ee03141d7828d03f21e0c156847709a60ad4234805909d203fc37387ad03e901de004808d00be105424d847f01e2068c1c581090796097a036c05f012201b403b8009012201b423e844507d21ccc030407787d210240c9406d88fa0c1c187806d00ee14cc1fa85ba80ef11f42df406d861e0c4418083e90e6611040b182fd08fa0fa421f8393086614ec20382bd084a16e40368076812311f42e0805f07d210fc1c8840309960c040c9408d800e11f42d980070baa017c009800707d2)))) (q (q (ReplayFast.packedGroup 6 0x149a021c2ab003e1ca439286a104b2019a003c00706360c0415a8062800f01841598043000e0bfa021c2b300c2010c036c3e90881019e2fd845d0bf100760e8801c80c3018418082b505660c6c031401980320b2a02ec52908ba14aa00dc51f0036148c29082410a4d00e602e803880c3002403040638a461d6428e406180be0c6c19081a10602148c295815b0a3d01761e8805c80bf0024021405d879a1c1201cc701079e1ca2007c6d9001d00b61e18435002600b401f8395000a0b5c045803880b300b401f8395000a03b2027c1270161005e1ae8016808f0eb41d885928037147c139851c802f0e4c1cf8250802b006c00b4011802a00441644045844e0e2400bc0170591010e292803d88be14aa01dc0a103150036006851a80730f0c1438362805700ac2924037859e00d2018c219041d00ae015872b06661ca2015c335066e1cb2009c2670432004a00fc37d0b590076207814280270f0c1348267046a0832007c6cf079a1b42006c51503721462005c017040d002600480070016100c2808749036211f40d083750a2a144c19885168013002400e8031005600c4006847d000e06ac00e800f026e0684145805900261024202801e802700c41fc828b000e06ac006801d001e06841f48012806311f400381ab0012002c006801d001e0fa42a1859f051600c42d88405084a14043b08089058a0dd40db809f0f42059a018c13708620ff43e6833a8057116c2cc401f8862007c3eb845b0b55007e24c845b0ade025429f400f801e15fa00ec00d0012001c0d581a108fa0fa400f857f0a6a15e400e802b026604d42b2878b09820afc1ba838700ee034c0e3817080570fe4145842d07d213cc2698308803b001c0d5801f0afe00242bc83f9051610b41f487570aea11f429a800d001606c4219835b080a1094033808106e6031400e81f90d521b840a584d2803f0fa43ab800d0016002423e8431026e007c2a1853b0a6e0a2c1fc802b0a82101428083750fcd00ae1fc828b09e6134c1ee401f87d21d5c28e8009001600341f48757086204dc078801f05ce0bdc01580370b2e0a3411582d50062166a01bc01f05ee148c01b8009001600341f48757086204dc078801f05ce0bdc015828b04560b542934037800e0024005800d07d21d5c218813701e2007c17382f700560fe414581a1080a004a015c3e90b1a167c33585a9045600ac2d88031880a109428082b506ea1d4a015c3ad00f5007e078800d026e10c41f487570012001c0d0843d072e007c2c6859f03f20a2c39884d309ba12542798481082a0ff420084bd021206dc2d885730122145200fc0090a4200341f4800703420a2c1fc801f0812004e09b84310025007e1fc828b001a04dc21883e90eae007c2b380c50fc1007e14580f1000e068421d401d86ca0cec1ba805f0bd1002e00e80070016074c0bf81770012068423e801f00561d2426185330a8204ec297402b805614cc29d82cd07d2150c0dd830f071a1d5c030402b8a8614f417b8058803f00740788007001605fc00481b103420fa400f8519005600c42b0856300720ed404a875705ee126c2ab825f0ab900c60bb8139012e054a015c3e9080a00ac2ad859f03760222015c28b080204e40788431087613cc3ae8562803f00740788431000e074c0bf8177001206c40d083e90e92100c3e2845309860f0c180808f003e15ac2a985710a8e0a2c1af813707fa159c25482f9056215b200fc515027210c409d85030b3606d424c401d800e077c0e9817f001206c40d5847d003a1d243e284c301ba0eac1e185e90aaa15e429a85650a2a15dc14583fd024e04d406882050ce20db200ec47d000e06840d581b102ee05fc049857f0aea1334007c45b0af9002e00381d302fe05dc00481b10356068423e83e9087a0e441d287c500160a241f0800f005600742bf85550af214d42b2842d018a04d41fc84f30911007603185330aa607e409b80d8802713cc3ae400f800e06c423e809b07d210f41d2800b03e60f840e981df0356004c0fc86fb0d72003c14e8719083e0f3c38e4013807a15d2007c1f90e35002e00381d307d210f41c887c5036211f41d2839302fe06240bb8009035610cc00583730832107c1f38013006e0074162800f0432088c1b7803b00da0bc426a401d800e11f41f4843d074a06ac0d8817f08660e4c005841907ce0e3c0c3841f03a60e443e28397072a07840ef818902ee00240d082bf0062007c08f803b0a2a0074052803d8aae022429b401d87ce004c01b813306e600741608043068e02b416f803c808700dc1aa823f06020c54021401d857e0f9c009803702660dcc10a801d05c600f40568355047e0c04021c12700c100f602e83a3008e146c3f9808f0562126a01dc00707d210f41d281ab02fe074c1c887c5008a00aa009c003002500c61c8837106de03043a7820b01c600f4090400f82660b1410c836f001d007e06080da801f1f0c01d400b800e074c1f4843d07221f141c981e103be05fc0c4818702ee00240d881ab08fa10cc0058375082e0f9c099838f0062003c00f803b810614fa00fc3e9087a0e9400381e103a600ea007c009030e06240bf800703a6077c0f083e9087a002c2198393082e0f9c0d581b1071e00c41c883970a4a003c1c38225003e047c0608158801f001c0d581b10012061c0c4817f03a6) (q (ReplayFast.packedGroup 6 0x5e18f85a6800f10c429980bd08a214c41e181370a72001c29d8237002e14fa003c3f1000e0c6200dc0190226004a00cc4bb0a35000e25d80090005005e2308012802b0bec17b80150af6161421880090b4a044c2b683eb03a2033c26782370b1e145418085a3011a165a00ac2fb0a3a08ac00480030a520fac06784cf046e147c180852702da1482009c0090a5100460e884030f22067c0e68141077e1ee4035825706d6109a007c17d0a4d002e22b852a800f0a2c3d1400583721232000c0010ede001404e800709da0f0c008816b0592004c16b8239039600fa003c0250002001404e82b3002a001c02687f0800f00940028015056601f4205805c800b001400b8021003a0004005801b000e003c02984350002002c26b83df078600740108019021e0d5200cc4d707be1dbc00c81cb0059002e0118007003a0084000800f003e088c372800b00b60172005c1cb021a002c3f84023803a0004007804106aa0084159401b8742006a00fc00100370d54159400f804a001c000876f086a003c00d84d707be03d4009824d0065006e0078025009e0056012801a801f009400e800700021dbc02a800f04460054018826104c610a401a82790565005600782230002001c012801d00aa1dbc0e58023002a0f0c0134015801e00040038025003a015414282230502093c3b781cb00ba0a9c1e38443002a011c01d400f804a0074000876f06aa0a4c007801f0055009e11784290069009600087550ede13b402b8781001207140e485270a42147c28a852b0a3614641fe8205051610ac09c80d106d9008600084cb07360e4427680070eaa1e0418b81c500420b840174021804a02ac14a80a6803b007400081dd0ede162c018845507360e443c084c5000e027c0c0834d00421434128402183c6077422983e108aa0e6c1a682df0ede072c282858b0f02008c0ba8042803b009c00e8007000206041a68021004a0b7402580ab014e08cc14a4021803a00043b78045098a06041a680390396012401880070046111410980210a4e148428f801f040a1c8a013c00700a21e7c0008035005200740c0834d05c21dbc0e58049006d0076013809f000e014405d800109da0164265839b069a1e040e2801d05ea0e4412881f7001201e2013c0010996001c27680590f02075c004839b00a2027c3cf879501760b04088834d01d20b84013405b88720aca02cc22306a21e9a02ac46d00aa0d52003c007000a005e00b804f8566013617d805c809707140d48774800f00040e58017000a0acc00a8011000e0d4c0258131034e0172025c1cb0ede07b40f781c5008f07240274007813e131400340058002072c00b876f086a011c26b858b07860f641f183df081e06dc0e2804b03b207540af805b009a17f401f8395000a022c02c826480b7000402384d707c6162c02581d503b2057c3b78017039607140db840f07b2004c02cc03308820182027c1a10a52149c28a851906f2146a025c01700960064000804709ae00cc3b781cb0092162c0e2840f06a607bc0d0805d034e013a025c0010ede005c0e5804709ae0f7c1e184350026004402c402d88da00b2024c3c3098a004c025803f000a08e4076401b856600043b782b50035011e000876f002e0ad4159801b80360bb402e403b82e600ec0f640418446016a00cc223003100861e683d102c2008434f403384460d2c00c4017802e0614000801700fe00cc201876f00ea108c074833e8067005c0008781035e072412281a10ede1d540274027855600e200bc00900021dbc3c081b70eaa07140334001802e019400040178082005c0008027002200ca013c02706920c6c0008041004a02ac0548071008e0b1c0e280f6808f07140d481ea8083009c000831b09060d1c02383410081011e02380010e7a009a023c027038a0c84261831b006d009e15980178002017c18d80ab000201ec012805f06820d1c18d8403086a011c20e8027002e1f1a013c027008f000402f831b068e0d0403d8047004a100c00b84350092106c3e340498002017c18d83470682011c02484030752108a024c19509061f1404c87c8808f017c1a38063063601ec0008341008e10d4201813d083600943d580a900920852031c00100be0c6c1a3834100f6011c036879f0556014c01c4047804a10d416381950f4a1eac05487c5035a01cc1cc82ab00de00e2020c09904a5009e20f81cf083a017c000831b004e1ee4201839d01c61f541908037856a006a013c001083a0c6c2018435032a065c3e28399052d007601280370fa20262003c50d04a5000603b8001038a0724001c5290a32044c28d400180ee001c031831b06420d1c1a08081002200540208301056a130c0228047003a01a40018001010d007621c805c8007130c03481df021a000c013801d0262036c1e28122808f00e410985230a42147c023801f0a4e0b443b34077800e018c3a484cd06420d041a3831b056a01dc0e2802f805e14ac29185210a3e145428d87dd076208b4079848680ef13343e287c903ee01da040c06306820d1c190831b000e0ad412981f7043e01dc12983a504aa08c40fe407b80c6001c1a38341099a094c19081f7063601e615a80778a56148c290851f0fba0a3417784b280cf0724030406380be0aca027c51b0a32145428985270782013a030c5170a3614642958515091a) (ReplayFast.packedGroup 3 0xc295842b002a02d4067876f089e146c28c800d0a4e0e6c09c80f307fe0344121811b0a4611c40518290802b000c295831f000d004e001805c800f117c2924003800e0efc2288002800f149c009801b002e004c1bd80070036006400a8519017a11440e883c30a2a15640938166802b001c1d68013003203c400d8431002a15ac18c84df0e5e08b400e40158002001c0e88515024e11441c880bd00260dec00c80f109760024230852505da00542218383003e0d640f1807d0d5e1c0c14e8704803f0eb413783d309de0a6c2914007801214a400d80190976001c0d38461002a149200bc017019e146200ec1790ad9))) (q (ReplayFast.packedGroup 2 0x146409a81390a2e038428d4001800a000429080030a56003429283210636147c29187dd02b61174264852909c6100c3bd87490a2e14540d2851b00221ef428c83bf001d0036001803c800b004c001852b0e8614540068301016a033c3b7851b0a32149c00285170efa001a006c7430a2a004c179851f081a) (q (ReplayFast.packedGroup 1 0x12000c0030a560004002c007000a14843b7852707fa0eb414580030a5610ac0e580cf0a2a1464068800d07aa0db41bd82050a521ed428f400d819e) (ReplayFast.packedGroup 0 0x852d00160024294859d0003000c29580010602)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12890 : (runProg 5 (evenMask 217) (s12890,get4 s12890 0) p12890).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h56 h64 h78 h79 h96 h106 h114 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u2 := (R (R (R (R Z3973 u14 14) u15 15) u78 78) u79 79)
  have u66 := (R (R (R (R Z3974 u14 14) u15 15) u78 78) u79 79)
  have u3 := (R (R (R (R Z3975 u14 14) u15 15) u78 78) u79 79)
  have u67 := (R (R (R (R Z3976 u14 14) u15 15) u78 78) u79 79)
  have u42 := (R (R (R (R (R Z4741 u14 14) u15 15) u78 78) u79 79) u106 106)
  have u50 := (R (R (R (R (R Z4745 u14 14) u15 15) u78 78) u79 79) u114 114)
  have u49 := (R u57 (R u53 (R u50 Z2512 50) 53) 57)
  have u54 := (R u56 (R u53 (R u50 Z2754 50) 53) 56)
  have u58 := (R u57 (R u50 (R u42 Z2954 42) 50) 57)
  have good : Claims4 f s12890 := ⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1764 u66 66) u106 106) u114 114),(R u57 Z3015 57),(R (R Z5022 u15 15) u79 79)⟩,⟨(R (R Z514 u3 3) u15 15),(R Z2079 u120 120),Z3534,Z6823⟩,⟨Z1087,Z2401,Z3861,Z7674⟩,⟨Z1429,Z2701,(R (R Z4838 u14 14) u78 78),Z1429⟩⟩,⟨⟨(R u1 Z186 1),(R u68 Z1860 68),(R Z3099 u128 128),Z5103⟩,⟨(R u68 Z592 68),(R (R u42 Z2157 42) u58 58),Z3611,Z7032⟩,⟨Z1179,Z2435,(R (R (R (R Z4742 u14 14) u15 15) u78 78) u79 79),Z7787⟩,⟨Z1500,(R u117 Z2748 117),(R (R Z4876 u14 14) u78 78),Z1500⟩⟩,⟨⟨(R (R Z329 u67 67) u79 79),Z1937,(R Z3207 u128 128),Z5356⟩,⟨(R u65 Z851 65),Z2287,Z3727,Z7212⟩,⟨(R u121 Z1274 121),Z2481,(R (R Z4763 u14 14) u78 78),(R u121 Z1274 121)⟩,⟨(R (R Z1574 u15 15) u32 32),(R u117 Z2845 117),(R (R Z4920 u15 15) u79 79),(R (R Z1574 u15 15) u32 32)⟩⟩,⟨⟨(R u1 Z392 1),Z2009,(R u64 (R u56 Z3281 56) 64),Z5679⟩,⟨(R u68 Z999 68),Z2345,Z3787,Z7514⟩,⟨Z1340,(R u50 Z2576 50),(R (R Z4794 u14 14) u78 78),Z1340⟩,⟨(R u96 Z1644 96),(R u121 Z2937 121),(R (R Z4965 u15 15) u79 79),(R u96 Z1644 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1808,(R u121 Z3029 121),(R (R Z5034 u15 15) u79 79)⟩,⟨(R Z543 u67 67),Z2083,Z3563,Z6841⟩,⟨(R Z1098 u54 54),Z2406,Z3875,Z7738⟩,⟨(R u96 Z1439 96),(R Z2717 u120 120),(R (R Z4844 u14 14) u78 78),(R u96 Z1439 96)⟩⟩,⟨⟨(R u65 Z208 65),(R u53 Z1874 53),(R Z3104 u128 128),Z5137⟩,⟨(R (R Z647 u78 78) u79 79),Z2212,Z3675,Z7087⟩,⟨(R u56 Z1195 56),Z2444,(R (R (R (R Z4748 u14 14) u15 15) u78 78) u79 79),Z7838⟩,⟨(R u96 Z1528 96),(R u117 Z2789 117),(R (R Z4882 u14 14) u78 78),(R u96 Z1528 96)⟩⟩,⟨⟨(R u68 Z361 68),(R Z1949 u54 54),(R u64 Z3220 64),Z5424⟩,⟨(R (R Z914 u66 66) u114 114),(R Z2292 u106 106),Z3738,Z7386⟩,⟨Z1282,Z2487,(R (R Z4772 u14 14) u78 78),Z1282⟩,⟨(R u96 Z1586 96),(R u56 Z2865 56),(R (R Z4935 u15 15) u79 79),(R u96 Z1586 96)⟩⟩,⟨⟨(R u65 Z422 65),Z2027,Z3341,Z5745⟩,⟨(R u68 Z1012 68),(R u42 Z2349 42),Z3806,Z7536⟩,⟨Z1373,(R Z2634 u49 49),(R (R Z4802 u14 14) u78 78),Z1373⟩,⟨(R (R u96 Z1655 96) u128 128),(R u121 Z2973 121),(R (R Z4974 u15 15) u79 79),(R (R u96 Z1655 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z1818,Z3052,(R (R Z5056 u15 15) u79 79)⟩,⟨(R u4 Z557 4),(R u121 Z2121 121),Z3575,Z6846⟩,⟨Z1124,Z2415,Z3885,Z7745⟩,⟨Z1472,(R u117 Z2737 117),(R (R Z4852 u14 14) u78 78),Z1472⟩⟩,⟨⟨(R (R Z250 u2 2) u14 14),(R u117 Z1903 117),(R u57 (R u53 Z3123 53) 57),Z5223⟩,⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z2238,Z3707,Z7129⟩,⟨(R Z1231 u120 120),Z2456,(R (R Z4752 u14 14) u78 78),(R Z1231 u120 120)⟩,⟨(R u96 Z1539 96),(R u56 (R u53 Z2809 53) 56),(R (R Z4897 u14 14) u78 78),(R u96 Z1539 96)⟩⟩,⟨⟨(R u68 Z371 68),Z1971,(R Z3259 u128 128),Z5462⟩,⟨Z935,Z2302,Z3763,Z7432⟩,⟨Z1305,Z2498,(R (R Z4782 u14 14) u78 78),Z1305⟩,⟨Z1597,(R u64 (R u56 Z2879 56) 64),(R (R Z4940 u15 15) u79 79),Z1597⟩⟩,⟨⟨(R u65 Z430 65),Z2032,Z3413,Z6403⟩,⟨(R u53 Z1032 53),(R u42 Z2359 42),Z3830,Z7543⟩,⟨Z1390,Z2661,(R (R Z4808 u14 14) u78 78),Z1390⟩,⟨(R u65 Z1689 65),(R u57 Z3001 57),(R (R Z4995 u15 15) u79 79),(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R u68 Z1853 68),Z3088,Z5079⟩,⟨(R u68 Z583 68),(R u42 Z2140 42),Z3593,Z6860⟩,⟨Z1151,Z2429,(R (R (R (R Z4736 u14 14) u15 15) u78 78) u79 79),Z7771⟩,⟨Z1495,(R u117 Z2742 117),(R (R Z4869 u14 14) u78 78),Z1495⟩⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R u117 Z1913 117),(R u121 (R u117 Z3149 117) 121),Z5315⟩,⟨(R u96 Z804 96),(R u42 Z2245 42),Z3716,Z7137⟩,⟨(R u57 Z1248 57),(R u64 Z2471 64),(R (R Z4757 u14 14) u78 78),(R u57 Z1248 57)⟩,⟨Z1564,(R u53 Z2819 53),(R (R Z4910 u15 15) u79 79),Z1564⟩⟩,⟨⟨(R u68 Z378 68),Z1984,(R u64 (R u56 Z3269 56) 64),Z5540⟩,⟨(R Z966 u67 67),Z2319,Z3780,Z7477⟩,⟨Z1326,(R Z2506 u128 128),(R (R Z4788 u14 14) u78 78),Z1326⟩,⟨(R u96 Z1637 96),(R u121 Z2930 121),(R (R Z4952 u15 15) u79 79),(R u96 Z1637 96)⟩⟩,⟨⟨(R (R (R Z488 u66 66) u78 78) u106 106),Z2058,Z3471,Z6783⟩,⟨(R u117 Z1067 117),Z2382,Z3839,Z7649⟩,⟨Z1398,(R u50 Z2668 50),(R (R Z4817 u14 14) u78 78),Z1398⟩,⟨(R u50 (R u42 Z1729 42) 50),(R u57 Z3011 57),(R (R Z5009 u15 15) u79 79),(R u50 (R u42 Z1729 42) 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z1765,(R u121 Z3026 121),(R (R Z5027 u15 15) u79 79)⟩,⟨(R (R Z515 u3 3) u15 15),(R Z2080 u120 120),Z3538,Z6825⟩,⟨Z1088,Z2402,Z3866,Z7680⟩,⟨(R u96 Z1431 96),(R (R Z2713 u114 114) u120 120),(R (R Z4840 u14 14) u78 78),(R u96 Z1431 96)⟩⟩,⟨⟨(R u65 Z202 65),(R u68 Z1862 68),(R Z3100 u128 128),Z5104⟩,⟨Z599,Z2194,Z3620,Z7043⟩,⟨Z1181,Z2438,(R (R (R (R Z4743 u14 14) u15 15) u78 78) u79 79),Z7821⟩,⟨Z1505,(R u117 Z2752 117),(R (R Z4878 u14 14) u78 78),Z1505⟩⟩,⟨⟨(R u4 Z341 4),Z1939,(R Z3208 u128 128),Z5362⟩,⟨(R u50 Z877 50),(R Z2289 u106 106),Z3733,Z7337⟩,⟨(R u121 Z1276 121),Z2482,(R (R Z4767 u14 14) u78 78),(R u121 Z1276 121)⟩,⟨(R u96 Z1580 96),(R u117 Z2846 117),(R (R Z4921 u15 15) u79 79),(R u96 Z1580 96)⟩⟩,⟨⟨(R u1 Z398 1),Z2010,Z3331,Z5692⟩,⟨(R u68 Z1004 68),Z2346,Z3789,Z7523⟩,⟨Z1341,(R (R (R u50 (R Z2581 u49 49) 50) u54 54) u58 58),(R (R Z4798 u14 14) u78 78),Z1341⟩,⟨(R u96 Z1646 96),(R u121 Z2938 121),(R (R Z4967 u15 15) u79 79),(R u96 Z1646 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1813 u67 67),(R u121 Z3036 121),(R (R Z5035 u15 15) u79 79)⟩,⟨(R (R Z544 u67 67) u79 79),(R u57 (R u42 Z2086 42) 57),Z3566,Z6842⟩,⟨(R Z1101 u54 54),Z2407,Z3880,Z7741⟩,⟨Z1444,(R u53 Z2728 53),(R (R Z4847 u14 14) u78 78),Z1444⟩⟩,⟨⟨(R u65 Z212 65),(R u53 Z1879 53),(R u57 (R u53 Z3110 53) 57),Z5193⟩,⟨(R (R Z648 u78 78) u79 79),Z2222,Z3677,Z7092⟩,⟨(R u56 Z1198 56),(R Z2450 u79 79),(R (R (R (R Z4749 u14 14) u15 15) u78 78) u79 79),Z7840⟩,⟨(R u96 Z1530 96),Z2806,(R (R Z4884 u14 14) u78 78),(R u96 Z1530 96)⟩⟩,⟨⟨(R u68 Z365 68),(R Z1950 u54 54),(R u64 Z3221 64),Z5430⟩,⟨(R (R Z915 u66 66) u114 114),Z2293,Z3739,Z7389⟩,⟨Z1291,Z2491,(R (R Z4773 u14 14) u78 78),Z1291⟩,⟨(R u96 Z1588 96),(R u56 Z2866 56),(R (R Z4936 u15 15) u79 79),(R u96 Z1588 96)⟩⟩,⟨⟨(R u65 Z424 65),Z2028,Z3353,Z5795⟩,⟨(R u68 Z1015 68),Z2350,Z3808,Z7540⟩,⟨Z1377,(R Z2635 u49 49),(R (R Z4804 u14 14) u78 78),Z1377⟩,⟨(R (R u96 Z1656 96) u128 128),(R u121 Z2976 121),(R (R Z4977 u15 15) u79 79),(R (R u96 Z1656 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R u4 Z1827 4),(R u64 Z3069 64),Z5058⟩,⟨(R u4 Z560 4),(R u121 Z2126 121),Z3582,Z6852⟩,⟨Z1126,Z2418,(R (R (R (R Z4733 u14 14) u15 15) u78 78) u79 79),Z7746⟩,⟨Z1473,(R u117 Z2738 117),(R (R Z4854 u14 14) u78 78),Z1473⟩⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R u117 Z1905 117),(R u121 (R u117 Z3136 117) 121),Z5228⟩,⟨(R (R Z783 u15 15) u32 32),Z2240,Z3710,Z7130⟩,⟨Z1235,Z2458,(R (R Z4753 u14 14) u78 78),Z1235⟩,⟨(R u96 Z1541 96),(R u56 (R u53 Z2810 53) 56),(R (R Z4905 u15 15) u79 79),(R u96 Z1541 96)⟩⟩,⟨⟨(R u68 Z372 68),Z1972,(R Z3260 u128 128),Z5493⟩,⟨Z948,Z2310,Z3775,Z7445⟩,⟨(R Z1310 u58 58),(R Z2503 u128 128),(R (R Z4784 u14 14) u78 78),(R Z1310 u58 58)⟩,⟨(R u96 Z1633 96),(R u56 (R Z2882 u54 54) 56),(R (R Z4943 u15 15) u79 79),(R u96 Z1633 96)⟩⟩,⟨⟨(R u65 Z431 65),(R u56 Z2033 56),Z3422,Z6607⟩,⟨(R u53 Z1038 53),(R u42 Z2365 42),Z3833,Z7554⟩,⟨Z1392,Z2665,(R (R Z4812 u14 14) u78 78),Z1392⟩,⟨(R u65 Z1694 65),(R u57 Z3002 57),(R (R Z5000 u15 15) u79 79),(R u65 Z1694 65)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R u68 Z1854 68),Z3092,Z5081⟩,⟨(R u68 Z586 68),(R u42 Z2143 42),Z3594,Z6875⟩,⟨Z1155,Z2430,(R (R (R (R Z4737 u14 14) u15 15) u78 78) u79 79),Z7772⟩,⟨Z1497,(R u117 Z2744 117),(R (R Z4871 u14 14) u78 78),Z1497⟩⟩,⟨⟨(R (R Z303 u3 3) u15 15),(R u117 Z1914 117),(R (R Z3183 u54 54) u58 58),Z5328⟩,⟨(R (R Z806 u78 78) u79 79),Z2267,Z3719,Z7142⟩,⟨(R u121 Z1265 121),Z2472,(R (R Z4759 u14 14) u78 78),(R u121 Z1265 121)⟩,⟨Z1566,(R u53 Z2820 53),(R (R Z4912 u15 15) u79 79),Z1566⟩⟩,⟨⟨(R u68 Z379 68),Z1986,(R u64 (R u56 Z3272 56) 64),Z5564⟩,⟨(R Z967 u67 67),Z2320,Z3782,Z7479⟩,⟨Z1335,(R u121 (R u117 Z2544 117) 121),(R (R Z4790 u14 14) u78 78),Z1335⟩,⟨(R u96 Z1638 96),(R u121 Z2933 121),(R (R Z4957 u15 15) u79 79),(R u96 Z1638 96)⟩⟩,⟨⟨(R (R (R Z491 u66 66) u78 78) u106 106),Z2061,Z3527,Z6796⟩,⟨(R u117 Z1069 117),Z2388,Z3840,Z7652⟩,⟨(R Z1419 u32 32),(R u56 Z2671 56),(R (R Z4818 u14 14) u78 78),(R Z1419 u32 32)⟩,⟨(R (R Z1760 u66 66) u106 106),(R u57 Z3012 57),(R (R Z5010 u15 15) u79 79),(R (R Z1760 u66 66) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z1782,(R u121 Z3027 121),(R (R Z5028 u15 15) u79 79)⟩,⟨(R (R Z540 u67 67) u79 79),(R Z2081 u120 120),Z3539,Z6826⟩,⟨Z1090,Z2403,Z3868,Z7683⟩,⟨(R u96 Z1433 96),(R (R Z2714 u114 114) u120 120),(R (R Z4841 u14 14) u78 78),(R u96 Z1433 96)⟩⟩,⟨⟨(R u65 Z206 65),(R u68 Z1863 68),(R Z3101 u128 128),Z5106⟩,⟨Z645,Z2198,Z3671,Z7058⟩,⟨Z1182,Z2439,(R (R (R (R Z4744 u14 14) u15 15) u78 78) u79 79),Z7828⟩,⟨Z1507,(R u117 Z2787 117),(R (R Z4880 u14 14) u78 78),Z1507⟩⟩,⟨⟨(R u4 Z345 4),Z1942,Z3211,Z5390⟩,⟨(R u50 Z882 50),(R Z2290 u106 106),Z3735,Z7341⟩,⟨(R u121 Z1279 121),Z2484,(R (R Z4768 u14 14) u78 78),(R u121 Z1279 121)⟩,⟨(R u96 Z1583 96),(R u117 Z2847 117),(R (R Z4923 u15 15) u79 79),(R u96 Z1583 96)⟩⟩,⟨⟨(R u65 Z418 65),Z2024,Z3335,Z5701⟩,⟨(R u68 Z1006 68),Z2347,Z3801,Z7528⟩,⟨Z1358,(R (R (R u50 (R Z2582 u49 49) 50) u54 54) u58 58),(R (R Z4799 u14 14) u78 78),Z1358⟩,⟨(R u96 Z1649 96),(R u121 Z2944 121),(R (R Z4970 u15 15) u79 79),(R u96 Z1649 96)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z1815 u67 67),(R u121 Z3037 121),(R (R Z5041 u15 15) u79 79)⟩,⟨(R u4 Z548 4),(R u57 (R u42 Z2089 42) 57),Z3568,Z6843⟩,⟨Z1116,Z2412,Z3881,Z7742⟩,⟨Z1450,(R u53 Z2735 53),(R (R Z4848 u14 14) u78 78),Z1450⟩⟩,⟨⟨(R u65 Z213 65),(R u53 Z1885 53),(R u57 (R u53 Z3116 53) 57),Z5215⟩,⟨(R (R Z649 u78 78) u79 79),Z2236,Z3682,Z7115⟩,⟨(R u96 Z1213 96),(R Z2453 u79 79),(R (R (R (R Z4750 u14 14) u15 15) u78 78) u79 79),Z7849⟩,⟨Z1535,(R u56 (R u53 Z2807 53) 56),(R (R Z4895 u14 14) u78 78),Z1535⟩⟩,⟨⟨(R u68 Z366 68),Z1965,Z3237,Z5447⟩,⟨(R (R Z916 u66 66) u114 114),Z2295,Z3754,Z7413⟩,⟨Z1293,Z2493,(R (R Z4776 u14 14) u78 78),Z1293⟩,⟨Z1592,(R u64 (R u56 Z2876 56) 64),(R (R Z4937 u15 15) u79 79),Z1592⟩⟩,⟨⟨(R u65 Z427 65),Z2029,Z3373,Z5830⟩,⟨(R u68 Z1016 68),(R u42 Z2353 42),Z3823,Z7541⟩,⟨Z1388,(R Z2639 u49 49),(R (R Z4805 u14 14) u78 78),Z1388⟩,⟨(R (R u96 Z1657 96) u128 128),(R u121 Z2979 121),(R (R Z4978 u15 15) u79 79),(R (R u96 Z1657 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R u68 Z1848 68),Z3086,Z5073⟩,⟨(R u68 Z580 68),(R u121 Z2128 121),Z3589,Z6853⟩,⟨Z1127,(R Z2425 u15 15),(R (R (R (R Z4734 u14 14) u15 15) u78 78) u79 79),Z7756⟩,⟨Z1476,(R u117 Z2740 117),(R (R Z4858 u14 14) u78 78),Z1476⟩⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R u117 Z1909 117),(R u121 (R u117 Z3142 117) 121),Z5263⟩,⟨(R (R Z784 u14 14) u32 32),Z2242,Z3712,Z7132⟩,⟨(R u57 Z1239 57),Z2463,(R (R Z4754 u14 14) u78 78),(R u57 Z1239 57)⟩,⟨Z1544,(R u53 Z2817 53),(R (R Z4907 u15 15) u79 79),Z1544⟩⟩,⟨⟨(R u68 Z373 68),Z1974,(R Z3261 u128 128),Z5525⟩,⟨Z961,Z2316,Z3776,Z7457⟩,⟨(R Z1311 u58 58),(R Z2504 u128 128),(R (R Z4785 u14 14) u78 78),(R Z1311 u58 58)⟩,⟨(R u96 Z1634 96),(R u57 Z2921 57),(R (R Z4944 u15 15) u79 79),(R u96 Z1634 96)⟩⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R u56 Z2042 56),Z3428,Z6738⟩,⟨(R u117 Z1053 117),Z2376,Z3835,Z7558⟩,⟨Z1393,Z2666,(R (R Z4814 u14 14) u78 78),Z1393⟩,⟨Z1706,(R u57 Z3003 57),(R (R Z5003 u15 15) u79 79),Z1706⟩⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 Z1857 68),Z3094,Z5083⟩,⟨(R u68 Z587 68),(R u42 Z2149 42),Z3595,Z6956⟩,⟨Z1163,Z2432,(R (R (R (R Z4739 u14 14) u15 15) u78 78) u79 79),Z7774⟩,⟨Z1498,(R u117 Z2745 117),(R (R Z4874 u14 14) u78 78),Z1498⟩⟩,⟨⟨Z317,(R u117 Z1917 117),(R Z3205 u128 128),Z5354⟩,⟨(R u65 Z840 65),Z2274,Z3721,Z7160⟩,⟨(R u121 Z1268 121),(R u64 Z2473 64),(R (R Z4760 u14 14) u78 78),(R u121 Z1268 121)⟩,⟨Z1568,(R u53 Z2822 53),(R (R Z4913 u15 15) u79 79),Z1568⟩⟩,⟨⟨Z384,Z1990,(R u64 (R u56 Z3275 56) 64),Z5571⟩,⟨(R Z968 u67 67),Z2325,Z3783,Z7498⟩,⟨Z1336,(R u121 (R u117 Z2550 117) 121),(R (R Z4791 u14 14) u78 78),Z1336⟩,⟨(R u96 Z1640 96),(R u121 Z2934 121),(R (R Z4959 u15 15) u79 79),(R u96 Z1640 96)⟩⟩,⟨⟨(R (R (R Z492 u66 66) u78 78) u106 106),Z2065,Z3530,Z6803⟩,⟨Z1082,(R (R Z2396 u78 78) u106 106),Z3841,Z7661⟩,⟨(R u96 Z1421 96),(R u56 (R u50 Z2677 50) 56),(R (R Z4819 u14 14) u78 78),(R u96 Z1421 96)⟩,⟨(R (R (R Z1762 u66 66) u106 106) u114 114),(R u57 Z3013 57),(R (R Z5011 u15 15) u79 79),(R (R (R Z1762 u66 66) u106 106) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1802,(R u121 Z3028 121),(R (R Z5029 u15 15) u79 79)⟩,⟨(R (R Z541 u67 67) u79 79),(R Z2082 u120 120),Z3540,Z6840⟩,⟨Z1093,Z2404,Z3873,Z7685⟩,⟨(R u96 Z1438 96),(R (R Z2715 u114 114) u120 120),(R (R Z4842 u14 14) u78 78),(R u96 Z1438 96)⟩⟩,⟨⟨(R u65 Z207 65),(R u68 Z1864 68),(R Z3103 u128 128),Z5114⟩,⟨(R (R Z646 u78 78) u79 79),Z2210,Z3674,Z7065⟩,⟨(R u56 Z1186 56),Z2441,(R (R (R (R Z4746 u14 14) u15 15) u78 78) u79 79),Z7833⟩,⟨(R u96 Z1527 96),(R u117 Z2788 117),(R (R Z4881 u14 14) u78 78),(R u96 Z1527 96)⟩⟩,⟨⟨(R u4 Z352 4),(R Z1945 u54 54),(R u64 Z3218 64),Z5419⟩,⟨(R (R Z913 u66 66) u114 114),(R Z2291 u106 106),Z3737,Z7374⟩,⟨(R u121 Z1280 121),Z2485,(R (R Z4769 u14 14) u78 78),(R u121 Z1280 121)⟩,⟨(R u96 Z1584 96),(R u117 Z2848 117),(R (R Z4925 u15 15) u79 79),(R u96 Z1584 96)⟩⟩,⟨⟨(R u65 Z421 65),Z2025,Z3337,Z5730⟩,⟨(R u68 Z1008 68),Z2348,Z3803,Z7529⟩,⟨Z1363,(R (R (R u50 (R Z2585 u49 49) 50) u54 54) u58 58),(R (R Z4801 u14 14) u78 78),Z1363⟩,⟨(R (R u96 Z1654 96) u128 128),(R u121 Z2945 121),(R (R Z4972 u15 15) u79 79),(R (R u96 Z1654 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R Z1816 u67 67),(R u121 Z3038 121),(R (R Z5049 u15 15) u79 79)⟩,⟨(R u4 Z555 4),(R u57 Z2095 57),Z3570,Z6845⟩,⟨Z1118,Z2413,Z3882,Z7743⟩,⟨Z1469,(R (R u53 (R Z2736 u49 49) 53) u54 54),(R (R Z4851 u14 14) u78 78),Z1469⟩⟩,⟨⟨(R u65 Z214 65),(R u117 Z1900 117),(R u57 (R u53 Z3122 53) 57),Z5221⟩,⟨(R Z650 u78 78),Z2237,Z3683,Z7116⟩,⟨(R u96 Z1216 96),Z2454,(R (R Z4751 u14 14) u78 78),(R u96 Z1216 96)⟩,⟨(R u96 Z1537 96),(R u56 (R u53 Z2808 53) 56),(R (R Z4896 u14 14) u78 78),(R u96 Z1537 96)⟩⟩,⟨⟨(R u68 Z367 68),Z1966,(R Z3258 u128 128),Z5453⟩,⟨Z917,Z2299,Z3756,Z7428⟩,⟨Z1294,Z2495,(R (R Z4777 u14 14) u78 78),Z1294⟩,⟨Z1594,(R u64 (R u56 Z2877 56) 64),(R (R Z4938 u15 15) u79 79),Z1594⟩⟩,⟨⟨(R u65 Z428 65),Z2030,Z3386,Z6371⟩,⟨(R u53 Z1027 53),(R u42 Z2354 42),Z3826,Z7542⟩,⟨Z1389,Z2660,(R (R Z4806 u14 14) u78 78),Z1389⟩,⟨(R (R u96 Z1658 96) u128 128),Z2999,(R (R Z4993 u15 15) u79 79),(R (R u96 Z1658 96) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R u68 Z1851 68),Z3087,Z5076⟩,⟨(R u68 Z581 68),(R Z2131 u106 106),Z3591,Z6857⟩,⟨Z1137,Z2428,(R (R (R (R Z4735 u14 14) u15 15) u78 78) u79 79),Z7760⟩,⟨Z1479,(R u117 Z2741 117),(R (R Z4868 u14 14) u78 78),Z1479⟩⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R u117 Z1911 117),(R u121 (R u117 Z3148 117) 121),Z5297⟩,⟨(R u96 Z803 96),(R u42 Z2243 42),Z3713,Z7134⟩,⟨(R u57 Z1242 57),Z2469,(R (R Z4756 u14 14) u78 78),(R u57 Z1242 57)⟩,⟨Z1553,(R u53 Z2818 53),(R (R Z4909 u15 15) u79 79),Z1553⟩⟩,⟨⟨(R u68 Z377 68),Z1976,(R u64 (R u56 Z3266 56) 64),Z5531⟩,⟨(R Z964 u67 67),Z2318,Z3778,Z7475⟩,⟨(R Z1313 u58 58),(R Z2505 u128 128),(R (R Z4787 u14 14) u78 78),(R Z1313 u58 58)⟩,⟨(R u96 Z1635 96),(R (R u57 (R Z2929 u49 49) 57) u58 58),(R (R Z4945 u15 15) u79 79),(R u96 Z1635 96)⟩⟩,⟨⟨(R (R Z487 u66 66) u78 78),(R u56 Z2044 56),Z3470,Z6745⟩,⟨(R u117 Z1058 117),Z2377,Z3837,Z7599⟩,⟨Z1394,(R u56 (R u50 Z2667 50) 56),(R (R Z4815 u14 14) u78 78),Z1394⟩,⟨Z1712,(R u57 Z3010 57),(R (R Z5004 u15 15) u79 79),Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R u68 Z1859 68),Z3098,Z5087⟩,⟨(R u68 Z590 68),(R u42 Z2151 42),Z3596,Z6980⟩,⟨Z1177,Z2433,(R (R (R (R Z4740 u14 14) u15 15) u78 78) u79 79),Z7783⟩,⟨Z1499,(R u117 Z2747 117),(R (R Z4875 u14 14) u78 78),Z1499⟩⟩,⟨⟨(R (R Z328 u67 67) u79 79),Z1935,(R Z3206 u128 128),Z5355⟩,⟨(R u65 Z845 65),Z2285,Z3725,Z7192⟩,⟨(R u121 Z1270 121),(R u64 Z2474 64),(R (R Z4761 u14 14) u78 78),(R u121 Z1270 121)⟩,⟨Z1571,(R u117 Z2843 117),(R (R Z4914 u15 15) u79 79),Z1571⟩⟩,⟨⟨(R u1 Z389 1),Z1998,(R u64 (R u56 Z3278 56) 64),Z5662⟩,⟨(R u4 Z986 4),Z2342,Z3786,Z7509⟩,⟨Z1337,(R u121 (R u117 Z2551 117) 121),(R (R Z4792 u14 14) u78 78),Z1337⟩,⟨(R u96 Z1643 96),(R u121 Z2936 121),(R (R Z4964 u15 15) u79 79),(R u96 Z1643 96)⟩⟩,⟨⟨Z493,(R Z2077 u120 120),Z3531,Z6821⟩,⟨Z1084,(R (R Z2400 u78 78) u106 106),Z3854,Z7663⟩,⟨(R u96 Z1427 96),Z2700,(R (R Z4825 u14 14) u78 78),(R u96 Z1427 96)⟩,⟨(R (R (R Z1763 u66 66) u106 106) u114 114),(R u57 Z3014 57),(R (R Z5021 u15 15) u79 79),(R (R (R Z1763 u66 66) u106 106) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12890 ok12890)
