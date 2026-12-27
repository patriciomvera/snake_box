import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s19688 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10603626526) (lf 155653) (lf 155653)) (node (lf 3959791659) (lf 127552879132686) (lf 3959791659) (lf 3959791659)) (lf 122609439662223) (lf 3293461)) (node (node (lf 1006739467) (lf 786496) (lf 1006739467) (lf 1006739467)) (node (lf 91880723694654925561987088) (lf 114361021104176) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 52233044189211) (lf 3178841)) (node (node (lf 1243022085866012676) (lf 963857188119035934) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 69823350956079) (lf 130857387475110) (lf 524295)) (node (node (lf 105014031999119) (lf 139646433362010) (lf 105014031999119) (lf 105014031999119)) (lf 14027399367) (lf 13577312605488242360368) (lf 139646903238708))) (node (node (node (lf 1204359) (lf 11543248940) (lf 1204359) (lf 1204359)) (node (lf 59926672416781) (lf 84672461881366) (lf 59926672416781) (lf 59926672416781)) (lf 62128917192781) (lf 3195173)) (node (node (lf 81000834017446539126980612) (lf 13825212494) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819161239) (lf 118759872987196) (lf 12819161239) (lf 12819161239)) (lf 53332690034767) (lf 3391845)) (node (node (lf 3825410071) (lf 94566322274348) (lf 3825410071) (lf 3825410071)) (lf 140200551768223) (lf 909421) (lf 1089656)) (node (node (lf 1297089473536049176) (lf 11812167728) (lf 1297089473536049176) (lf 1297089473536049176)) (lf 13893198019) (lf 1693419988264484952) (lf 112159112429644))) (node (node (node (lf 122887) (lf 126455514972206) (lf 122887) (lf 122887)) (node (lf 8707709974640019669132) (lf 108861986488346) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1777813) (lf 3277113)) (node (node (lf 7600842263877932630150) (lf 917594) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550665770) (lf 118761215164496) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 69825364418591) (lf 3359091)) (node (node (lf 10404224882845061103626) (lf 1144016568389992506) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 1613893) (lf 7584194661) (lf 86870344990750)) (node (node (lf 1368103) (lf 103363488743436) (lf 1368103) (lf 1368103)) (lf 130306155323533) (lf 14093884496544365527102) (lf 117656670437462))) (node (node (node (lf 1187975) (lf 17046683700) (lf 1187975) (lf 1187975)) (node (lf 131403519221903) (lf 8560081975002093977638) (lf 131403519221903) (lf 131403519221903)) (lf 122609976533143) (lf 3293509)) (node (node (lf 11879456909) (lf 15436021862) (lf 11879456909) (lf 11879456909)) (lf 68723570860085) (lf 6510321745) (lf 3359103)) (node (node (lf 2080563215) (lf 9371909873022863589454) (lf 2080563215) (lf 2080563215)) (lf 7896134315035445444742) (lf 7449927759) (lf 963865986695086126)) (node (node (lf 3825541157) (lf 90169483231246) (lf 3825541157) (lf 3825541157)) (lf 52232104534031) (lf 3260681) (lf 139646903238752)))) (node (node (node (node (lf 155659) (lf 113260301500446) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 6936768486617095995412) (lf 11611234443) (lf 11611234443)) (lf 8191291231262545068174) (lf 3227927)) (node (node (lf 1812062219) (lf 983104) (lf 1812062219) (lf 1812062219)) (node (lf 97318457409704) (lf 127555160834096) (lf 97318457409704) (lf 97318457409704)) (lf 104576584825608357357895706) (lf 3342681)) (node (node (lf 10256524826167014998022) (lf 86869740830750) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 69823216705567) (lf 66528037642343) (lf 14362001413)) (node (node (lf 855771350710796430) (lf 139646433362020) (lf 855771350710796430) (lf 855771350710796430)) (lf 14564270277) (lf 974899) (lf 112159112134720))) (node (node (node (lf 1335443) (lf 11543511084) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 8191201127926667378710) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 114912791199944) (lf 3260711)) (node (node (lf 918813498284261508) (lf 13825441870) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 104465954029718) (lf 114361960628286) (lf 104465954029718) (lf 104465954029718)) (lf 69825498701911) (lf 3408231)) (node (node (lf 5972893717) (lf 95663954591790) (lf 5972893717) (lf 5972893717)) (lf 35738356228145) (lf 909387) (lf 1015815)) (node (node (lf 1335331) (lf 936853182742134846) (lf 1335331) (lf 1335331)) (lf 44535388872717) (lf 1040507) (lf 963883579015348302))) (node (node (node (lf 1171591) (lf 139649654702126) (lf 1171591) (lf 1171591)) (node (lf 26941189349391) (lf 127553684439066) (lf 26941189349391) (lf 26941189349391)) (lf 1613973) (lf 3440955)) (node (node (lf 1140973581) (lf 819296) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124557991190806554) (lf 120960775323736) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 140202699579551) (lf 3408249)) (node (node (lf 102815008776339) (lf 139646433181760) (lf 102815008776339) (lf 102815008776339)) (lf 918844288368394372) (lf 8389501029) (lf 1144001175831429150)) (node (node (lf 10847144907794660253702) (lf 114358605185036) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 8707800064226900869260) (lf 17114710206) (lf 117656670666838))) (node (node (node (lf 1187973) (lf 12482986042) (lf 1187973) (lf 1187973)) (node (lf 131404458745999) (lf 103365233573926) (lf 131404458745999) (lf 131404458745999)) (lf 999917878962077846) (lf 3260743)) (node (node (lf 1543675923) (lf 1015920) (lf 1543675923) (lf 1543675923)) (lf 68723839311917) (lf 843875) (lf 3473791)) (node (node (lf 6375596047) (lf 1144027563506270286) (lf 6375596047) (lf 6375596047)) (lf 1646665) (lf 7449731119) (lf 1035923580733145134)) (node (node (lf 7046897705) (lf 7674638246268285353998) (lf 7046897705) (lf 7046897705)) (lf 100949364581849158054887438) (lf 3195149) (lf 8926462052)))) (node (node (node (node (lf 548883) (lf 10604019742) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 101165002326036) (lf 12550758563) (lf 12550758563)) (lf 8781650092016033906830) (lf 3162395)) (node (node (lf 13624254603) (lf 117661435084876) (lf 13624254603) (lf 13624254603)) (node (lf 3959857203) (lf 114361557975096) (lf 3959857203) (lf 3959857203)) (lf 53332555817037) (lf 3539291)) (node (node (lf 10256777031044682629126) (lf 1035914782559731742) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12819325087) (lf 66527500738633) (lf 737287)) (node (node (lf 999903581552427150) (lf 8322482288) (lf 999903581552427150) (lf 999903581552427150)) (lf 15638143177) (lf 13651140118577370775602) (lf 8926396480))) (node (node (node (lf 106501) (lf 139649520484396) (lf 106501) (lf 106501)) (node (lf 103915728511141) (lf 114359276273686) (lf 103915728511141) (lf 103915728511141)) (lf 114912791167120) (lf 3522861)) (node (node (lf 43433863667727) (lf 14362116182) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524816023605) (lf 127556100358206) (lf 66524816023605) (lf 66524816023605)) (lf 69825498701855) (lf 3457387)) (node (node (lf 10268893333) (lf 1144009971320225838) (lf 10268893333) (lf 10268893333)) (lf 4362575929) (lf 109412288176133264657432618) (lf 783713205506916382)) (node (node (lf 1351717) (lf 7674512144379207122956) (lf 1351717) (lf 1351717)) (lf 121510062301387) (lf 1711436586065690684) (lf 113258623959118))) (node (node (node (lf 335879) (lf 14362001460) (lf 335879) (lf 335879)) (node (lf 34637770743823) (lf 96768029491236) (lf 34637770743823) (lf 34637770743823)) (lf 52232775720983) (lf 3350935)) (node (node (lf 139277) (lf 1015904) (lf 139277) (lf 139277)) (node (lf 104466222637210) (lf 127558247841886) (lf 104466222637210) (lf 104466222637210)) (lf 139652943757470) (lf 3219847)) (node (node (lf 102265185853586) (lf 8053882944) (lf 102265185853586) (lf 102265185853586)) (lf 56630151012419) (lf 7315497005) (lf 94566926254124)) (node (node (lf 15503515811) (lf 127552744914956) (lf 15503515811) (lf 15503515811)) (lf 1695823) (lf 3195139) (lf 8926396506))) (node (node (node (lf 1253521) (lf 12483166266) (lf 1253521) (lf 1253521)) (node (lf 8781505959783715651726) (lf 7674674293757002055728) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 66526426882121) (lf 3440975)) (node (node (lf 3422740499) (lf 17046683772) (lf 3422740499) (lf 3422740499)) (lf 12685099180) (lf 57731273252903) (lf 10603446279)) (node (node (lf 34636696870927) (lf 1144031961552732246) (lf 34636696870927) (lf 34636696870927)) (lf 7047028807) (lf 17114718415) (lf 1144009971790233646)) (node (node (lf 15637749927) (lf 104463134605326) (lf 15637749927) (lf 15637749927)) (lf 131405666967751) (lf 3162383) (lf 126452763656294)))) (node (node (node (node (lf 1204357) (lf 10604216350) (lf 1204357) (lf 1204357)) (node (lf 33538124898317) (lf 114359142055956) (lf 33538124898317) (lf 33538124898317)) (lf 53331750412361) (lf 3211553)) (node (node (lf 13624369291) (lf 13691224140) (lf 13624369291) (lf 13624369291)) (node (lf 33538661720085) (lf 104466221613116) (lf 33538661720085) (lf 33538661720085)) (lf 12839492374438441861196) (lf 3408225)) (node (node (lf 14429708439) (lf 9371729710346070769708) (lf 14429708439) (lf 14429708439)) (lf 140200551866527) (lf 128108541313192) (lf 1106016)) (node (node (lf 6510092313) (lf 936838889090973732) (lf 6510092313) (lf 6510092313)) (lf 6107553867) (lf 8523800679) (lf 927853682350473292))) (node (node (node (lf 1155205) (lf 117659421818926) (lf 1155205) (lf 1155205)) (node (lf 103915460010125) (lf 127553416003606) (lf 103915460010125) (lf 103915460010125)) (lf 1810649) (lf 3260721)) (node (node (lf 113810124955787) (lf 14362312790) (lf 113810124955787) (lf 113810124955787)) (node (lf 11511308769138242289688) (lf 114362497499206) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 69825364451407) (lf 3408241)) (node (node (lf 14563877013) (lf 8322285620) (lf 14563877013) (lf 14563877013)) (lf 1597507) (lf 1958091) (lf 86870344810526)) (node (node (lf 774711505958748292) (lf 90169349013516) (lf 774711505958748292) (lf 774711505958748292)) (lf 121510062301381) (lf 2089087) (lf 113258624155726))) (node (node (node (lf 335897) (lf 15435874356) (lf 335897) (lf 335897)) (node (lf 97318524510351) (lf 114360215797796) (lf 97318524510351) (lf 97318524510351)) (lf 103367511432038939215151126) (lf 3178821)) (node (node (lf 663569) (lf 983140) (lf 663569) (lf 663569)) (lf 35738222026805) (lf 53332690018385) (lf 3441021)) (node (node (lf 2080595991) (lf 139646433361984) (lf 2080595991) (lf 2080595991)) (lf 98531217821732469624815622) (lf 8523751535) (lf 837765197128482862)) (node (node (lf 2751782949) (lf 8559964868217642598414) (lf 2751782949) (lf 2751782949)) (lf 44535523106831) (lf 3383707) (lf 8926298208))) (node (node (node (lf 1646745) (lf 13690830912) (lf 1646745) (lf 1646745)) (node (lf 35737416622125) (lf 8560145030894435418160) (lf 35737416622125) (lf 35737416622125)) (lf 12691900407449987383320) (lf 3342673)) (node (node (lf 84672462880915) (lf 86867861569566) (lf 84672462880915) (lf 84672462880915)) (lf 35738356244527) (lf 128108608413863) (lf 1089588)) (node (node (lf 122606218076311) (lf 7516979290) (lf 122606218076311) (lf 122606218076311)) (lf 5973352521) (lf 62129454063665) (lf 8926265396)) (node (node (lf 12416589993) (lf 118756785979406) (lf 12416589993) (lf 12416589993)) (lf 131405666967695) (lf 3178773) (lf 8926494840))))) (node (node (node (node (node (lf 90119) (lf 102265185058846) (lf 90119) (lf 90119)) (node (lf 3959808043) (lf 5682272796012252938260) (lf 3959808043) (lf 3959808043)) (lf 131405532684431) (lf 3326229)) (node (node (lf 1812045835) (lf 819264) (lf 1812045835) (lf 1812045835)) (node (lf 91882494649641645491159056) (lf 118759067680816) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 52232909840411) (lf 3211609)) (node (node (lf 1243022086067363844) (lf 9371909846634584522782) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 69823350956063) (lf 1908841) (lf 1105984)) (node (node (lf 122606218043535) (lf 126450683117664) (lf 122606218043535) (lf 122606218043535)) (lf 14564270279) (lf 13577312604388730732592) (lf 102263507386426))) (node (node (node (lf 1204363) (lf 113261241024556) (lf 1204363) (lf 1204363)) (node (lf 33538124849165) (lf 96767089967126) (lf 33538124849165) (lf 33538124849165)) (lf 62128917192777) (lf 3227941)) (node (node (lf 9887797121270329483268) (lf 126457662455886) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12752191654) (lf 120958896275516) (lf 12752191654) (lf 12752191654)) (lf 69825498701915) (lf 3424613)) (node (node (lf 5972893719) (lf 94565517000748) (lf 5972893719) (lf 5972893719)) (lf 35738356260921) (lf 893027) (lf 1106040)) (node (node (lf 1297089473536049168) (lf 936849884207251512) (lf 1297089473536049168) (lf 1297089473536049168)) (lf 13893197963) (lf 1693419988264484920) (lf 112159112495180))) (node (node (node (lf 188423) (lf 11677859886) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 114359544709146) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1810629) (lf 3309881)) (node (node (lf 7600842271574581174406) (lf 983130) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 94905178124558541550665754) (lf 120960238452816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 69825364353055) (lf 3424627)) (node (node (lf 10404368998033136959498) (lf 113256140750912) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 11953832472922519257092) (lf 8389533805) (lf 86870345056286)) (node (node (lf 10846892702916925472774) (lf 104463000387596) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 121509793800333) (lf 115457101795695841518534718) (lf 117656670470230))) (node (node (node (lf 1253511) (lf 12482773050) (lf 1253511) (lf 1253511)) (node (lf 105015105904783) (lf 96768163708966) (lf 105015105904783) (lf 105015105904783)) (lf 122060287959238) (lf 3342661)) (node (node (lf 14026940557) (lf 15436054630) (lf 14026940557) (lf 14026940557)) (lf 68723570860077) (lf 6510288977) (lf 3383707)) (node (node (lf 4228112407) (lf 113256140849230) (lf 4228112407) (lf 4228112407)) (lf 8486430125394151096454) (lf 7449927727) (lf 95666437832750)) (node (node (lf 7046766629) (lf 7305658328797149446158) (lf 7046766629) (lf 7046766629)) (lf 52232104501263) (lf 3293449) (lf 139647037456480)))) (node (node (node (node (lf 286731) (lf 117658348077086) (lf 286731) (lf 286731)) (node (lf 11745452195) (lf 7674638249566820237332) (lf 11745452195) (lf 11745452195)) (lf 8781587041621250719886) (lf 3277079)) (node (node (lf 9597722763) (lf 1015872) (lf 9597722763) (lf 9597722763)) (node (lf 97318457409680) (lf 103366441533496) (lf 97318457409680) (lf 97318457409680)) (lf 104576584816600607743361050) (lf 3359067)) (node (node (lf 84023517438318590189256710) (lf 1144001175227154462) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216607263) (lf 62129454243913) (lf 14362001415)) (node (node (lf 999886538786652302) (lf 8322482276) (lf 999886538786652302) (lf 999886538786652302)) (lf 15638012101) (lf 811091) (lf 113258623778880))) (node (node (node (lf 1597587) (lf 11543642156) (lf 1597587) (lf 1597587)) (node (lf 103915728511147) (lf 103364159832086) (lf 103915728511147) (lf 103915728511147)) (lf 941365585509941392) (lf 3309863)) (node (node (lf 7527046280383705464964) (lf 139651802185806) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12752044182) (lf 118760007204926) (lf 12752044182) (lf 12752044182)) (lf 53332690001951) (lf 3424615)) (node (node (lf 466969) (lf 1144009971319963694) (lf 466969) (lf 466969)) (lf 4362592313) (lf 909355) (lf 1106044)) (node (node (lf 2617548835) (lf 6493893502061884063756) (lf 2617548835) (lf 2617548835)) (lf 51132727140365) (lf 1007707) (lf 113258623877198))) (node (node (node (lf 1237127) (lf 12482723892) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 7674593222366639472676) (lf 34637904994343) (lf 34637904994343)) (lf 120960776175764) (lf 3506491)) (node (node (lf 139279) (lf 15435874400) (lf 139279) (lf 139279)) (node (lf 105016045559963) (lf 122060286967896) (lf 105016045559963) (lf 105016045559963)) (lf 140202699514015) (lf 3424633)) (node (node (lf 102815008776331) (lf 8322285632) (lf 102815008776331) (lf 102815008776331)) (lf 1630279) (lf 7315693613) (lf 783720902088310828)) (node (node (lf 11745435815) (lf 118756651761676) (lf 11745435815) (lf 11745435815)) (lf 8707854109071898132620) (lf 17114579134) (lf 1144031962157006934))) (node (node (node (lf 1253509) (lf 12483035194) (lf 1253509) (lf 1253509)) (node (lf 7010555477762724118670) (lf 114360350015526) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 122060220711062) (lf 3342663)) (node (node (lf 1812111379) (lf 17046683760) (lf 1812111379) (lf 1812111379)) (lf 68723570810925) (lf 57731139018789) (lf 3506559)) (node (node (lf 6375858207) (lf 1035941172046774350) (lf 6375858207) (lf 6375858207)) (lf 4899528773) (lf 17114718439) (lf 95666438012974)) (node (node (lf 11342766245) (lf 96766553096206) (lf 11342766245) (lf 11342766245)) (lf 100949364644900102929465358) (lf 3244301) (lf 8053882887)))) (node (node (node (node (lf 548899) (lf 126454441230366) (lf 548899) (lf 548899)) (node (lf 12550758539) (lf 8191201126827155750932) (lf 12550758539) (lf 12550758539)) (lf 1712209) (lf 3244315)) (node (node (lf 10403045515) (lf 13690945612) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 120958627840056) (lf 33538930286629) (lf 33538930286629)) (lf 68725987057755) (lf 3342685)) (node (node (lf 118208171548823) (lf 86869472477214) (lf 118208171548823) (lf 118208171548823)) (lf 17114325179) (lf 66527500738601) (lf 1106010)) (node (node (lf 8191210140077751713934) (lf 139646433460336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1663051) (lf 8523817079) (lf 8053587973))) (node (node (node (lf 172037) (lf 102266258800686) (lf 172037) (lf 172037)) (node (lf 97318390243469) (lf 120956346138646) (lf 97318390243469) (lf 97318390243469)) (lf 114912656949392) (lf 3359023)) (node (node (lf 81604190059559036492267526) (lf 126458199326806) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 66524279119913) (lf 114362363281476) (lf 66524279119913) (lf 66524279119913)) (lf 52232909938767) (lf 3506539)) (node (node (lf 12416393367) (lf 95665834033198) (lf 12416393367) (lf 12416393367)) (lf 4362575921) (lf 1958125) (lf 86870344597534)) (node (node (lf 55528894341157) (lf 81373255860236) (lf 55528894341157) (lf 55528894341157)) (lf 114912724082829) (lf 1711436586065559612) (lf 1035941172919189582))) (node (node (node (lf 204817) (lf 737332) (lf 204817) (lf 204817)) (node (lf 34637770711055) (lf 103365099356196) (lf 34637770711055) (lf 34637770711055)) (lf 48934106488855) (lf 3375425)) (node (node (lf 3288473613) (lf 17046683744) (lf 3288473613) (lf 3288473613)) (lf 103366643761306) (lf 139652943691934) (lf 3375485)) (node (node (lf 102265185853578) (lf 126451354222656) (lf 102265185853578) (lf 102265185853578)) (lf 56630687948871) (lf 15906480301) (lf 94566926286892)) (node (node (lf 15503581351) (lf 5534689832924518449166) (lf 15503581351) (lf 15503581351)) (lf 52232238784587) (lf 3416479) (lf 8926462042))) (node (node (node (lf 1384593) (lf 12483231802) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715618958) (lf 8560118009296671146032) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 66526963769417) (lf 3457359)) (node (node (lf 10134659219) (lf 774706003769131038) (lf 10134659219) (lf 10134659219)) (lf 12685099180) (lf 108203214782563847118798918) (lf 10604306462)) (node (node (lf 52231030431771) (lf 117655261151318) (lf 52231030431771) (lf 52231030431771)) (lf 5436416069) (lf 17114718383) (lf 8926003252)) (node (node (lf 11879653541) (lf 107761669537806) (lf 11879653541) (lf 11879653541)) (lf 114912858267791) (lf 3211535) (lf 126452763689062)))) (node (node (node (node (lf 1335429) (lf 139648580960286) (lf 1335429) (lf 1335429)) (node (lf 33538393350181) (lf 120956211920916) (lf 33538393350181) (lf 33538393350181)) (lf 62127843434569) (lf 3244321)) (node (node (lf 1155085) (lf 139651667968076) (lf 1155085) (lf 1155085)) (node (lf 12819308711) (lf 107764756545596) (lf 12819308711) (lf 12819308711)) (lf 1810636) (lf 3473761)) (node (node (lf 7895918115861830975622) (lf 94562295382060) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819226783) (lf 128108541313192) (lf 15436144742)) (node (node (lf 6510092305) (lf 936838890701586468) (lf 6510092305) (lf 6510092305)) (lf 13893214411) (lf 8523800663) (lf 112159112249420))) (node (node (node (lf 1220741) (lf 11677679662) (lf 1220741) (lf 1220741)) (node (lf 6936768500368374268044) (lf 96767358402586) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14832836757) (lf 3309873)) (node (node (lf 113811198828687) (lf 139652339056726) (lf 113811198828687) (lf 113811198828687)) (node (lf 12416516248) (lf 120959567364166) (lf 12416516248) (lf 12416516248)) (lf 52232909873183) (lf 3441009)) (node (node (lf 14564139161) (lf 139646433361972) (lf 14564139161) (lf 14564139161)) (lf 4765294659) (lf 1958059) (lf 86870479028254)) (node (node (lf 774711505958748292) (lf 7674638245168773726220) (lf 774711505958748292) (lf 774711505958748292)) (lf 114912724033677) (lf 14093884496544902529118) (lf 1144027563976278094))) (node (node (node (lf 598041) (lf 917556) (lf 598041) (lf 598041)) (node (lf 105015240155303) (lf 122056797306916) (lf 105015240155303) (lf 105015240155303)) (lf 122610110881991) (lf 3195205)) (node (node (lf 9731956877) (lf 1015908) (lf 9731956877) (lf 9731956877)) (lf 35738222026797) (lf 6510338137) (lf 3473789)) (node (node (lf 2080595983) (lf 139646433460288) (lf 2080595983) (lf 2080595983)) (lf 127007486173379) (lf 7584211023) (lf 95666437619758)) (node (node (lf 3288670247) (lf 82472901722126) (lf 3288670247) (lf 3288670247)) (lf 61029271347279) (lf 3178761) (lf 9060515936))) (node (node (node (lf 1646761) (lf 13825065024) (lf 1646761) (lf 1646761)) (node (lf 62125695688749) (lf 104465416306736) (lf 62125695688749) (lf 62125695688749)) (lf 14564384969) (lf 3408215)) (node (node (lf 1220629) (lf 927828390697353246) (lf 1220629) (lf 1220629)) (lf 35738356244511) (lf 130857454854342) (lf 1105972)) (node (node (lf 105014032031887) (lf 139646433230938) (lf 105014032031887) (lf 105014032031887)) (lf 7047094345) (lf 13577312605488510992464) (lf 6711312391)) (node (node (lf 15637815465) (lf 120955809267726) (lf 15637815465) (lf 15637815465)) (lf 113813078204559) (lf 3195157) (lf 139646903238780))))) (node (node (node (node (node (lf 155655) (lf 10603724830) (lf 155655) (lf 155655)) (node (lf 11745468587) (lf 82473304375316) (lf 11745468587) (lf 11745468587)) (lf 131406606491791) (lf 3162391)) (node (node (lf 2885787659) (lf 15435874368) (lf 2885787659) (lf 2885787659)) (node (lf 97318524526761) (lf 120958090969136) (lf 97318524526761) (lf 97318524526761)) (lf 104576584825608357357961290) (lf 3227993)) (node (node (lf 83572884127876) (lf 86867861782558) (lf 83572884127876) (lf 83572884127876)) (lf 34638576082975) (lf 62129454243941) (lf 13825064965)) (node (node (lf 122608365592727) (lf 126452159529060) (lf 122608365592727) (lf 122608365592727)) (lf 15638012103) (lf 974947) (lf 102263507779642))) (node (node (node (lf 1335435) (lf 117659287601196) (lf 1335435) (lf 1335435)) (node (lf 59927477723149) (lf 8117396137233185439766) (lf 59927477723149) (lf 59927477723149)) (lf 101553310987325458780586000) (lf 3162407)) (node (node (lf 112711552835723) (lf 13825343566) (lf 112711552835723) (lf 112711552835723)) (node (lf 12752191638) (lf 122058407919676) (lf 12752191638) (lf 12752191638)) (lf 53332690034719) (lf 3457381)) (node (node (lf 204821) (lf 1144008871808729132) (lf 204821) (lf 204821)) (lf 35738356260913) (lf 893003) (lf 1015813)) (node (node (lf 10625756967207314849808) (lf 12617277500) (lf 10625756967207314849808) (lf 10625756967207314849808)) (lf 1679437) (lf 1693419988264353848) (lf 112159112527948))) (node (node (node (lf 319495) (lf 11677925422) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 120956614574106) (lf 1433647) (lf 1433647)) (lf 14832672917) (lf 3359035)) (node (node (lf 7600842271574514024582) (lf 1015898) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 94905178124558541550600218) (lf 122059750096976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 140202699579599) (lf 3252619)) (node (node (lf 10404369013426501148690) (lf 117654187327552) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 97926681079912863791333380) (lf 7584194637) (lf 86870345089054)) (node (node (lf 88859811084653856798556166) (lf 107761535320076) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8707854109071898132676) (lf 140203773386943) (lf 117656670568534))) (node (node (node (lf 1384583) (lf 113262180548666) (lf 1384583) (lf 1384583)) (node (lf 105015105872015) (lf 8560118003799113007142) (lf 105015105872015) (lf 105015105872015)) (lf 122060287959190) (lf 3162439)) (node (node (lf 14027202705) (lf 139653412798566) (lf 14027202705) (lf 14027202705)) (lf 35738221977645) (lf 12986944728738600517712) (lf 3408255)) (node (node (lf 6375596055) (lf 1144027563506221134) (lf 6375596055) (lf 6375596055)) (lf 8486466154191170060422) (lf 8523735119) (lf 95666437881902)) (node (node (lf 3825606697) (lf 7674593210272011567118) (lf 3825606697) (lf 3825606697)) (lf 61028197523471) (lf 3326217) (lf 126452763508836)))) (node (node (node (node (lf 548875) (lf 10603937822) (lf 548875) (lf 548875)) (node (lf 12550791339) (lf 96766955749396) (lf 12550791339) (lf 12550791339)) (lf 8781650092566125297806) (lf 3293463)) (node (node (lf 10403029131) (lf 17046683712) (lf 10403029131) (lf 10403029131)) (node (lf 97318457376912) (lf 8560145035292481929272) (lf 97318457376912) (lf 97318457376912)) (lf 104576584825607806998102042) (lf 3391835)) (node (node (lf 10256777027746147745798) (lf 86868130267166) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 11732417495893935505438) (lf 62129454243881) (lf 737285)) (node (node (lf 999903581552459926) (lf 126452159610982) (lf 999903581552459926) (lf 999903581552459926)) (lf 14564335817) (lf 811059) (lf 6442975239))) (node (node (node (lf 1597603) (lf 11543707692) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 104463671476246) (lf 97318390292621) (lf 97318390292621)) (lf 941365585509941392) (lf 3440941)) (node (node (lf 918828891648401540) (lf 14362034262) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1515577) (lf 120959030493246) (lf 1515577) (lf 1515577)) (lf 69825498701903) (lf 3457383)) (node (node (lf 729113) (lf 7896134300734210031662) (lf 729113) (lf 729113)) (lf 4362592305) (lf 811051) (lf 17046741118)) (node (node (lf 11208532131) (lf 7674485122781442850828) (lf 11208532131) (lf 11208532131)) (lf 51132458639373) (lf 1007675) (lf 113258758094926))) (node (node (node (lf 1368199) (lf 524340) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 6789194542823244169252) (lf 26941189316623) (lf 26941189316623)) (lf 1761367) (lf 3522875)) (node (node (lf 3288473615) (lf 917600) (lf 3288473615) (lf 3288473615)) (node (lf 103916399583387) (lf 122060555403356) (lf 103916399583387) (lf 103916399583387)) (lf 139652943757518) (lf 3449251)) (node (node (lf 837756402512576650) (lf 139646433230912) (lf 837756402512576650) (lf 837756402512576650)) (lf 47834058006599) (lf 8389501005) (lf 94566925991980)) (node (node (lf 11745419427) (lf 120955675049996) (lf 11745419427) (lf 11745419427)) (lf 8707854107422429315212) (lf 140203706269886) (lf 8926265434))) (node (node (node (lf 1384581) (lf 12483067962) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651750) (lf 122056931524646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1777753) (lf 3490125)) (node (node (lf 5570207763) (lf 1015928) (lf 5570207763) (lf 5570207763)) (lf 12685099180) (lf 13134568226422340206660) (lf 10603446277)) (node (node (lf 17044242358287) (lf 117654187360342) (lf 17044242358287) (lf 17044242358287)) (lf 5436416071) (lf 16040911055) (lf 95666438078510)) (node (node (lf 11879653543) (lf 101164599672846) (lf 11879653543) (lf 11879653543)) (lf 114912858300559) (lf 3260685) (lf 8926494820)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10604118046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 103364025614356) (lf 1417261) (lf 1417261)) (lf 53331750412365) (lf 3277083)) (node (node (lf 11476787339) (lf 13690994764) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 122058139484216) (lf 33538930286613) (lf 33538930286613)) (lf 68725718605901) (lf 3318163)) (node (node (lf 10671546515) (lf 86869740912670) (lf 10671546515) (lf 10671546515)) (lf 105015911243935) (lf 15638249672) (lf 1089632)) (node (node (lf 6509813777) (lf 936826794463068174) (lf 6509813777) (lf 6509813777)) (lf 5302231115) (lf 8121147495) (lf 8926494784))) (node (node (node (lf 303109) (lf 11677466670) (lf 303109) (lf 303109)) (node (lf 103915728511117) (lf 8560289131788860375062) (lf 103915728511117) (lf 103915728511117)) (lf 6107619411) (lf 3457327)) (node (node (lf 81605370651179753903570950) (lf 14362214486) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 66524816023593) (lf 120959433146436) (lf 66524816023593) (lf 66524816023593)) (lf 69825364451415) (lf 3285391)) (node (node (lf 14563877015) (lf 1144009971320356910) (lf 14563877015) (lf 14563877015)) (lf 4362543153) (lf 1941707) (lf 927828393583034398)) (node (node (lf 88255274378863047984037892) (lf 82472767504396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 112713566560397) (lf 14020088513050138345532) (lf 113258624057422))) (node (node (node (lf 335889) (lf 786484) (lf 335889) (lf 335889)) (node (lf 91277957943850287122169894) (lf 7674701308757696561188) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 52232641372183) (lf 3522881)) (node (node (lf 5435957261) (lf 15435874404) (lf 5435957261) (lf 5435957261)) (lf 104466155389082) (lf 1144036915261587614) (lf 3391869)) (node (node (lf 102264984453258) (lf 126451891093568) (lf 102264984453258) (lf 102264984453258)) (lf 98530627489893313900199942) (lf 1957999) (lf 94566926385196)) (node (node (lf 8486285992611741450374) (lf 5682263785514463297550) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 44535523139599) (lf 3514795) (lf 139646903238746))) (node (node (node (lf 1646737) (lf 12483264570) (lf 1646737) (lf 1646737)) (node (lf 8781505959233624260750) (lf 101166881374256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 12691792317210438467608) (lf 3244369)) (node (node (lf 10403094675) (lf 7600842271570151194654) (lf 10403094675) (lf 10403094675)) (lf 1548460) (lf 108203214782563847118798886) (lf 11543830572)) (node (node (lf 87421577519247) (lf 1144031961552781398) (lf 87421577519247) (lf 87421577519247)) (lf 5973286981) (lf 16040714415) (lf 112159112134708)) (node (node (lf 12416524453) (lf 108861181181966) (lf 12416524453) (lf 12416524453)) (lf 131406606508239) (lf 3244303) (lf 8926494832)))) (node (node (node (node (lf 1597573) (lf 11543150636) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 122055723565076) (lf 26941055082509) (lf 26941055082509)) (lf 62128917192783) (lf 3277089)) (node (node (lf 9887652990688889487364) (lf 117661569302606) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819308695) (lf 108864268189756) (lf 12819308695) (lf 12819308695)) (lf 1826911) (lf 3490145)) (node (node (lf 1677910037) (lf 94564442865708) (lf 1677910037) (lf 1677910037)) (lf 17114325167) (lf 128108541313192) (lf 1089648)) (node (node (lf 1297071879068254224) (lf 936839988602601510) (lf 1297071879068254224) (lf 1297071879068254224)) (lf 13758980291) (lf 7986798679) (lf 112159112298572))) (node (node (node (lf 1351813) (lf 11677728814) (lf 1351813) (lf 1351813)) (node (lf 8707655931444491223180) (lf 101165404979226) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1777861) (lf 3211577)) (node (node (lf 6420178585566483398790) (lf 786522) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1531963) (lf 122059079008326) (lf 1531963) (lf 1531963)) (lf 69825364451359) (lf 3457393)) (node (node (lf 1269787) (lf 102261024358458) (lf 1269787) (lf 1269787)) (lf 5033746499) (lf 1663147) (lf 86870344859678)) (node (node (lf 92370051022980) (lf 96766418878476) (lf 92370051022980) (lf 92370051022980)) (lf 130306960662733) (lf 14093884496544902529086) (lf 1144027564110495822))) (node (node (node (lf 598057) (lf 983092) (lf 598057) (lf 598057)) (node (lf 131403519221927) (lf 127554355527716) (lf 131403519221927) (lf 131403519221927)) (lf 122610110881943) (lf 3227973)) (node (node (lf 11879456911) (lf 17046683748) (lf 11879456911) (lf 11879456911)) (lf 68723839311931) (lf 6510338129) (lf 3506557)) (node (node (lf 4228112411) (lf 963883575995449422) (lf 4228112411) (lf 4228112411)) (lf 127008023044291) (lf 7584210991) (lf 918829990421299246)) (node (node (lf 3825541159) (lf 84671925010446) (lf 3825541159) (lf 3825541159)) (lf 52232238784527) (lf 3211529) (lf 8926396512))) (node (node (node (lf 7379454317793767374980) (lf 14362001472) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62126769446959) (lf 107763951239216) (lf 62126769446959) (lf 62126769446959)) (lf 14564384921) (lf 3424599)) (node (node (lf 1243006692703223812) (lf 927828391100006430) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 69823350956091) (lf 130857454854310) (lf 12483354682)) (node (node (lf 122606218076303) (lf 126450683117658) (lf 122606218076303) (lf 122606218076303)) (lf 7047159881) (lf 13577312605488510992432) (lf 8926396468)) (node (node (lf 15637881001) (lf 8560289127390813863950) (lf 15637881001) (lf 15637881001)) (lf 122609439694991) (lf 3227925) (lf 94568603549726))))) (node (node (node (node (node (lf 548871) (lf 112160789856286) (lf 548871) (lf 548871)) (node (lf 12550774955) (lf 84672327663636) (lf 12550774955) (lf 12550774955)) (lf 8781650092566125297862) (lf 3211543)) (node (node (lf 5033271307) (lf 917568) (lf 5033271307) (lf 5033271307)) (node (lf 97318524526737) (lf 122057602613296) (lf 97318524526737) (lf 97318524526737)) (lf 104576584825608357357961242) (lf 3277145)) (node (node (lf 1237015) (lf 86868130218014) (lf 1237015) (lf 1237015)) (lf 69823216705583) (lf 66527500755045) (lf 13825531982)) (node (node (lf 122608365592719) (lf 8322416740) (lf 122608365592719) (lf 122608365592719)) (lf 14027399365) (lf 974931) (lf 102263507845178))) (node (node (node (lf 1597579) (lf 11543461932) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 101165136543766) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 101553901350691461164236816) (lf 3227943)) (node (node (lf 774698310208405636) (lf 13825409102) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12349390998) (lf 127555966140476) (lf 12349390998) (lf 12349390998)) (lf 53332690001999) (lf 3359079)) (node (node (lf 3825410069) (lf 837765194645454894) (lf 3825410069) (lf 3825410069)) (lf 4362592317) (lf 892971) (lf 1089660)) (node (node (lf 1297089473536000016) (lf 12617474108) (lf 1297089473536000016) (lf 1297089473536000016)) (lf 51132727140421) (lf 1024123) (lf 963883578881130574))) (node (node (node (lf 581639) (lf 11677958190) (lf 581639) (lf 581639)) (node (lf 26941189349415) (lf 122056126218266) (lf 26941189349415) (lf 26941189349415)) (lf 1810581) (lf 3391803)) (node (node (lf 1187857) (lf 17046683738) (lf 1187857) (lf 1187857)) (node (lf 94905178115550791936065562) (lf 127557308317776) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 122609976598687) (lf 3375481)) (node (node (lf 10404369013426501148682) (lf 6443188288) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 11953940559313576148996) (lf 7584194605) (lf 1144001175697211422)) (node (node (lf 10847144904496058220550) (lf 108861046964236) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 8117504253868195217548) (lf 17114710238) (lf 117656670634070))) (node (node (node (lf 1646727) (lf 117660227125306) (lf 1646727) (lf 1646727)) (node (lf 131403384938639) (lf 101166210285606) (lf 131403384938639) (lf 131403384938639)) (lf 118761685827734) (lf 3211591)) (node (node (lf 1204243) (lf 983152) (lf 1204243) (lf 1204243)) (lf 68723839311925) (lf 827491) (lf 3441023)) (node (node (lf 4228112399) (lf 113257214640206) (lf 4228112399) (lf 4228112399)) (lf 8486466157489772093574) (lf 8523735087) (lf 95666437914670)) (node (node (lf 7046832169) (lf 91268994875406) (lf 7046832169) (lf 7046832169)) (lf 100949364644900102929465414) (lf 3178765) (lf 8926396516)))) (node (node (node (node (lf 286739) (lf 10603986974) (lf 286739) (lf 286739)) (node (lf 11745452171) (lf 8117396136133673811988) (lf 11745452171) (lf 11745452171)) (lf 8781650092566125265038) (lf 3326231)) (node (node (lf 11476770955) (lf 113263388508236) (lf 11476770955) (lf 11476770955)) (node (lf 97318323159184) (lf 104465953177656) (lf 97318323159184) (lf 97318323159184)) (lf 1810525) (lf 3490139)) (node (node (lf 10256777031044749778950) (lf 1144001175227203614) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 12819325103) (lf 66528037642341) (lf 1089626)) (node (node (lf 999903581552459918) (lf 126452159676518) (lf 999903581552459918) (lf 999903581552459918)) (lf 15638077641) (lf 679987) (lf 8926298176))) (node (node (node (lf 7158066364012550996100) (lf 11543740460) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 108861718052886) (lf 103915460059277) (lf 103915460059277)) (lf 114912791199888) (lf 3457325)) (node (node (lf 1171471) (lf 14362083414) (lf 1171471) (lf 1171471)) (node (lf 35737953542185) (lf 122058542137406) (lf 35737953542185) (lf 35737953542185)) (lf 53332689936415) (lf 3359083)) (node (node (lf 5973155865) (lf 95665028595758) (lf 5973155865) (lf 5973155865)) (lf 35738222010417) (lf 614443) (lf 17046757502)) (node (node (lf 93469629776035) (lf 78074720927756) (lf 93469629776035) (lf 93469629776035)) (lf 100344827939109294114947140) (lf 1711436586065690716) (lf 113258623926350))) (node (node (node (lf 1630343) (lf 13825065012) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 6936768495413189017636) (lf 34637904994319) (lf 34637904994319)) (lf 52232775721031) (lf 3277119)) (node (node (lf 5435957263) (lf 983136) (lf 5435957263) (lf 5435957263)) (node (lf 104466222637226) (lf 127558113624156) (lf 104466222637226) (lf 104466222637226)) (lf 122609909481630) (lf 3187075)) (node (node (lf 86871821664394) (lf 126450683117632) (lf 86871821664394) (lf 86871821664394)) (lf 56630687899719) (lf 8389500973) (lf 927836090164428844)) (node (node (lf 127005338427555) (lf 122055186694156) (lf 127005338427555) (lf 127005338427555)) (lf 8707854109071898083468) (lf 140203706269886) (lf 8926298202))) (node (node (node (lf 1646725) (lf 126456320278586) (lf 1646725) (lf 1646725)) (node (lf 8781442908838841073806) (lf 6936804530807277813808) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 66526963769431) (lf 3359055)) (node (node (lf 1812127763) (lf 17046683768) (lf 1812127763) (lf 1812127763)) (lf 1548474) (lf 13134568226422340206628) (lf 10604290078)) (node (node (lf 52228882915351) (lf 117655261102166) (lf 52228882915351) (lf 52228882915351)) (lf 5973286983) (lf 16040911023) (lf 95666438111278)) (node (node (lf 12416524455) (lf 103363622961166) (lf 12416524455) (lf 12416524455)) (lf 122609573945543) (lf 3326221) (lf 139646903238756)))) (node (node (node (node (lf 1138821) (lf 10604183582) (lf 1138821) (lf 1138821)) (node (lf 26941055131661) (lf 7674728321559367811092) (lf 26941055131661) (lf 26941055131661)) (lf 62127843434573) (lf 3178785)) (node (node (lf 13624270987) (lf 13691125836) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 127555697705016) (lf 31339638464533) (lf 31339638464533)) (lf 68725987057741) (lf 3375457)) (node (node (lf 14429642899) (lf 1035914783767707678) (lf 14429642899) (lf 14429642899)) (lf 140200551866543) (lf 15638249640) (lf 786439)) (node (node (lf 6510092319) (lf 936830092997951508) (lf 6510092319) (lf 6510092319)) (lf 6107537483) (lf 8121147479) (lf 139646903238720))) (node (node (node (lf 565253) (lf 113261375242286) (lf 565253) (lf 565253)) (node (lf 130304812916909) (lf 122055857782806) (lf 130304812916909) (lf 130304812916909)) (lf 14832836805) (lf 3211569)) (node (node (lf 81605370723237347941498886) (lf 14362280022) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11511056563710483300376) (lf 127556503011396) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 52232909938719) (lf 3375473)) (node (node (lf 12416393365) (lf 6442975284) (lf 12416393365) (lf 12416393365)) (lf 11806208975238779568176) (lf 1941675) (lf 963857190736281630)) (node (node (lf 88255274414891845003001860) (lf 7674584201973245181964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 121509793849485) (lf 14020088513050138345532) (lf 113258624122958))) (node (node (node (lf 598033) (lf 819252) (lf 598033) (lf 598033)) (node (lf 91277957943850287122169870) (lf 7674728330355460833316) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 103367511432038939215151174) (lf 3547567)) (node (node (lf 401425) (lf 917604) (lf 401425) (lf 401425)) (lf 1548349) (lf 6510338141) (lf 3416479)) (node (node (lf 1302559) (lf 126452159529024) (lf 1302559) (lf 1302559)) (lf 98531217785703672605851654) (lf 7584211047) (lf 94566926483500)) (node (node (lf 1384489) (lf 81373390077966) (lf 1384489) (lf 1384489)) (lf 52232238784583) (lf 3547567) (lf 139647037456474))) (node (node (node (lf 1384601) (lf 139650460008506) (lf 1384601) (lf 1384601)) (node (lf 1450033) (lf 103365904662576) (lf 1450033) (lf 1450033)) (lf 12691900403601495359512) (lf 3260753)) (node (node (lf 10403111059) (lf 7895990176750040891422) (lf 10403111059) (lf 10403111059)) (lf 1564735) (lf 108203214782563297027211302) (lf 11678048302)) (node (node (lf 105014032031895) (lf 1144031961552912470) (lf 105014032031895) (lf 105014032031895)) (lf 7047028805) (lf 1144045712428351662) (lf 8926216244)) (node (node (lf 15637749925) (lf 114358739402766) (lf 15637749925) (lf 15637749925)) (lf 122609573945487) (lf 3260687) (lf 139646903238768)))) (node (node (node (node (lf 1138823) (lf 102266124582956) (lf 1138823) (lf 1138823)) (node (lf 33538393350157) (lf 127553281785876) (lf 33538393350157) (lf 33538393350157)) (lf 62127843418185) (lf 3326241)) (node (node (lf 9887797105876965343236) (lf 13825163342) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12416508055) (lf 114361826410556) (lf 12416508055) (lf 12416508055)) (lf 53332690034775) (lf 3514795)) (node (node (lf 204823) (lf 1144008871808335916) (lf 204823) (lf 204823)) (lf 17114325151) (lf 15638003880) (lf 1106032)) (node (node (lf 1297089471254298640) (lf 11811971120) (lf 1297089471254298640) (lf 1297089471254298640)) (lf 13758980235) (lf 66527500640313) (lf 112159112331340))) (node (node (node (lf 1613957) (lf 11677761582) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486540) (lf 103364428267546) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14564237461) (lf 3227961)) (node (node (lf 7600770206283894702214) (lf 15435874394) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638576050203) (lf 127556637229126) (lf 34638576050203) (lf 34638576050203)) (lf 69825364418639) (lf 3482023)) (node (node (lf 50031738740763) (lf 102262903668794) (lf 50031738740763) (lf 50031738740763)) (lf 13356277955) (lf 130857723052202) (lf 86870344892446)) (node (node (lf 94569275629700) (lf 101164465455116) (lf 94569275629700) (lf 94569275629700)) (lf 121510062301325) (lf 14093884496544902398014) (lf 117656804606038))) (node (node (node (lf 79791760605869320014184452) (lf 1015860) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 6789194543922755797030) (lf 105015240155279) (lf 105015240155279)) (lf 119311441649815) (lf 3260741)) (node (node (lf 14026940559) (lf 15435956326) (lf 14026940559) (lf 14026940559)) (lf 33539064504365) (lf 6510321753) (lf 3539325)) (node (node (lf 6375596059) (lf 963883576398102606) (lf 6375596059) (lf 6375596059)) (lf 127008023109831) (lf 8523735143) (lf 927837189676056622)) (node (node (lf 7046766631) (lf 7674584203072756809742) (lf 7046766631) (lf 7046766631)) (lf 43435743043599) (lf 3227913) (lf 8926494816))) (node (node (node (lf 1138699) (lf 737344) (lf 1138699) (lf 1138699)) (node (lf 62126769446957) (lf 108863462883376) (lf 62126769446957) (lf 62126769446957)) (lf 119311374549144) (lf 3490135)) (node (node (lf 10182836929063844724740) (lf 963857187716382750) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 35738356146207) (lf 127558852591782) (lf 1089600)) (node (node (lf 122608365592731) (lf 126451891093594) (lf 122608365592731) (lf 122608365592731)) (lf 13490512069) (lf 13577312605488510795824) (lf 8053489671)) (node (node (lf 3154485291) (lf 122055320911886) (lf 3154485291) (lf 3154485291)) (lf 131406606491847) (lf 3277077) (lf 95668115193886))))))
set_option maxRecDepth 524288 in
private def p19688 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18e635a86388bef1ad42fb46698d6a19da32ec6b50cd1195e362865c8c4f1b1431346098d8a18222fec6c50bf918c632b86308cff1a7c33f45318d7e14c2344c6bf0d7919e636686ca8ca3194434946638ca2198a335c6510d11196e32886788c771944335462b8d2a18ea312c6950c55005636880148bcb1b4432d45e38d9e189202fc5e500bd17762f1805e8bb7177402f45d18bb6017a00ac5d100292cb62ab84e916591a762d4869c858316b416042c98b5a0b22161c5ad05850b1e2d682c68b5f169c2d745b58b4e16d22e1c5a90b8512262d58488891b16ac24644858b561212243c5ab090d122e2d5848a89df139c2774b5d80922e82593c04916b9029e07080a69607013c5814b1b8aea2c6a57ac565164d2bc601d8af48d8300ec3604ae1811a2bc20eac04d03a90d96027836486c7013c1b14361809e0d821b3c04f06cd02a601c80a8820b00ec08240c180920302062c0490189046e025811a8187012406140bd809202f205fc049017d02ae01c80aa815b00e405641b9807a06e20dfc03d037d06f601e81bc869300fc1a449b98b4e2b8210fc21f043626e25d4c0bd012a025e04b853e974f28040ad8a48974b2a7c2718aa097472a2c19a8a769743025c05f42278a9606cc1134b9f86222d0a5cec33515292d864458819032e234236acb610da919162d38644973715242d8c5a70b6118be35f862e9733294c50a8297151516ce2d385b295cb080c5724b97845614fa584c435096a121a322c5b116121912339c6bf0ce52e5625a85ba8d471b7c2eb83368c5b06cc273854b04f207fc17284ef044e1a8c366862c8c671b8c3194b8580be2e14051465395da194a345c68b0dc61a5c27246ab8d561b3433846a58d7e1a925c9c55f09e5177e36285df00bd187e33c819f0ca2187a342c6a30d9a1b6223cc6c50d0a11e25c8c13300f92e3e22d845f03211a0634086058d9e18125c6c49316692e2e0cf8b7996f218225c4c6830bf71b442fd4b8796f6069a5c2cb770bb92e0e30d81a692c303a4085495f92be127c25084a312c1257e4af8969096625d24afc4b50972257a5c0c963097e25b24aec971094e25922f4c4a9095a25720a3c1470bd11b0e025804d0555164636686c30b212dfe362868496fb185c2f8c6cf0be12dee3428b798d8a186a5bbc6d10bd11f6e3ec87db00f92dd623c85e180be178434346238d8a188a5b9c0df00f92b5e56b833682a704ec03e415182a6008c0a84b7185560a8c07b813302352dbe2a782e90b692cee2b98b3a8c9b193432b869096db15ac2e4467d8d9a19f25b5c0e500f91b8632b864c8d5b1afc35646458dc219142dec5a90b7a16241604b6995da1b4a56cc57d04ee09b2324c5ad05f604fc56c82c30a5e19225b3c435093e12125b2c5ad027e12942444b6380f60a3a56cc2fb15b12d8636b86988cdf1b8c3374b1189d22c425afc5990abe16ea5aec0dd017d2d6e1a984f296531a345944b5983f20aea5abc39b07891846367861096ab18745a9c5e100bd2d4630d863f8d8a18fa321c6950c852d3e21a84588d6315642dd45318d6214c22e9c5d30da92d3620b857e969702ec20645d98b561a342ec8b289693081c58745d98d16176436985ae968f1b8c3454b298b5612242438529165117062d485c0968b0d7c569469d8aca1702346c5a70dc21b942ec85d30da61a345a245d58baa1a725a2c4890a4a16ba168c31105a90a2e18882d085130a2c03982889687046415543a387460e840174b418b5216642af85bc89ef13a427b4b3f8ada0d7c2804b3d87362c8259dc3170b912ce618e85c88d5f17643578530966f14c436986e30d5d1a3e2ea868e966b12e42d485af0da6176434586e10ca92cce36b868c873b0e7c1ce802e885f10bc3464b318056053a597c25b05192cb628284f496572c543734b298b0e16ea593c59b097e16ea592c6d50dae1ae2591cad50d6d2c4e2a38b130afa18cc37186b69643154c57d4b1f8ab22c762d485bc963702ec106831504e12c6608c82a4962f2c243704b158d9a1aaa589c1ff04f60952588c35309ed2c3e18882ce8b7716a42dd4b0d82760aea585c68b16131b8c36946358d7e18d2583c0c50186008c038811a960b0ae402f86410bc31ad42f04b03867e0d8a580c03d03d606b40de40a7807208d40534aff8bf6051e3688618828b051c004814495fb03440ce41bb835a06ea57dc2070a7d2be62b6839b0a7d2bde02681ef00f92bd607a813702092bce1c083ef08612bc611c86648d8303d408246b385960532332c039014d188636886208c971b3c33245b78b4e191432585d90baa1b4c34784890a4a16da324c58f091514b61c7807c8a47148c2db86d30bb2191436082c10a5a1642291c5230a4e164416086c30d9a1922336c66d0a6217543594aef8aea1042576c6e30c8910be2e986e4885310a403a842e832704640c94ae78c121b142fa46558b5215941cc85bb0b0e12122ebc5d70ca92b862a782eb0b61191e2d48ae70bb21b4c57086470ba61b942e085210b612bae3728ae98dae191a573c5a90c8a1b8416185890b7d2b9614882c095c708341674ae1858a149c2d84adf8b521a2c34685d90ba61b4c37285af0a4216ea56ec46f0b2e2b6e15885a495b316ac09f82c495af194c56ac6e30dc12b4e2b781d30a01145e0388077051d145628a807b0a2d) (ReplayFast.packedGroup 6 0x6660508199074a108459c8c7318c22a0426d8ac1076211fa630cc7118c131ce03a807b051a2a0426d838d150531c6072843298c32a0426d84331506304e038847e833302840cc84dd09b6135c59c86cf8d9e304c03a807b071a0a345404c1388fe01dc038828d150a2a044e5c3bf08651b3e54186cf158124b607184308d9f0384144828d18be08b403d8571078210ca0ccc19b033224b21d8c0771825003e084800f038506660cc80a1032e137426d84d707620cc43678c711896272463089ca98e327dc4fc8c61871a04ec23f46cf93da312c4df43b18d9e312c4fb89f913f60ec44f746cf9392272c4e689c1076303941c6843308620ec41de85710a7e11fc1158516833303746378289051a07e40cc89bf066213744e089c9046e08ac62f83ed0ae214fa311c6230c4e06ac630419981ba31bc146807b01422f5c0cc84dd09b61b8c3674c6f8ae6097c2e646cf92c210c41b38ac1158e2ae423f804706e204ec28b8a91042a07a4367492d814226f40cb819909ba136c26b8a8115062a141c68c4b13d6037c218843307e60ee423f8a7f14fa10ec09a833b06d62834511834301d2180c07e48f5925a12ac47a4c6d8a6614e41e54bf18aa62fc2301c6630c0531ae5628c698af22b42633c07b00e610c2050c0a118cb065c13e85cb170a318e18f87fe81432e14371844d014210a462f83a5150e136c541838d0862031c06f80e313d626f40cb81990102027c2f585e70c1217c405a83e314fe117c0878a2281432e143718bd7014131860da8505038d02860508a8709ba2a02050c19b0332065c144821501420a3403d81d703f207ec0f981ed139e13745488ac714b229ac1988035008a2a7c11a8c6113920304013807f06c6027455c85eb06e2177a4e7c215033606645628a9514da10842118331008a1b3c5528235139d028607080dd18c22b144e789ff083a108404080a10169318622684dd09ae136c4e489f715862b04040809d0bd6179c30485f1016a0f8c55c845f14621af421d8a1898bf0394218807b051931762a182e70b61316e2b781d309f90f061d983c10a7d31660f08035008604845a94c5783fa2fea62ac0e901f9314e07f80090139314607580fc814331240504c4f87de11841b04c4d811a02a2625c081016a027c624cb770be5311e07f8c1d021502de04080b6985f30bc2fa461381de050c08586090c2531160a186110bcd310e04580db017d16f656a8aed0b792bae58e8aeb058131060f981bc987f125444a4c3d82c2047c61880ef0bea18240854c3b8cf2168a5eec4b517b930e62cb846f093e115a342c68509d930de2c482c0986b03bc0844c33826e0aea618c089016930be3048108985b080c12b46d186fe1b42615c6790dcd30a661482d905be2082614c81f05ca218a613c2e91099309617388209847153c2da4c21962e16d260fc56d03a2140260ec5fb0c0d306e046814e9833024c0a74c1783c62d4a5ffc31317fe300260ac5ed0bfd0b0e14882d90585304e038828c98230c3c10682d4981f2d4c607492f8ace24ba607c68708ed30360e982aa981703dc08d4c098b0e14a42424c078b8214842d74c05899e300e2b88c01862617225ffc53b05a92fbe5f7888697db164c5f64bfd8ada0d7c27d4bfb8722147a5fcc1b309dd2fde1858bf297eb0b8435f4bf38ace170259cc573167109c6102827097e3081429f42c7827e0b1a491c5490a9e248a5f7c19711992fb62d78b170b7d2f662b68bd897d7153c2d74be995be2ca25aacb5503392f9e2ef85f497cb0e6c2674be3859605425f0c5750a7d2f7e10382ce97bb164c5e94bdb8a9216ba5ecc35f080d2f5e2b585c697ab153c17485b097a72b7c24285250a5216bc58b85ba97a314842dd4bcf95aa121429485ba979b140c1a584fa97972c5c2d84bc9867e0d825e3c49716de10545adcb5b0db92f160b089fa978715ac28084fb03e2147a5e0c6670bca0d125dfc6dd0b5d2ef6599848497770d0c331805e977319dc363467b8ba619ea5dbc20d04e92ed604980bc9767174c3644bb18a0e168a5d7c1df0bbd2eb604980c48c5717743158282975717941a14ba981262c9a5d0c093017d2e4e24883970d412e162b985c696e315cc2e64b6f892e15342d74b138a9a12545898b0b0b5d030e06f80c296cf116c23f4b5b8baa1392589c435092a0e5c2424b0982c6276a583c39909092b9623785a08593080c164496183f61472371c5710b8d19c6338867d08ad1b5e06e80c2881314e420446d1867e0d92367c0311709148e2d385228d9b01245d446c38d862dc2365c27b162506ee01e81ba8d8b16745ad46558972195235fc5ad15c91af602189608d6b13a45c946a78b522c22350c5ab16cd1a7e2d38b6e8d2b012c58342c58b5a0b12276c4e709d913ce27484f2836b00d40da41b7806a06da1a2c03706890d0e01b8342868f00dc1a340a18062028204ec0310139027e018809e814700c4051410d80860432085c043021504460218110821f010c08741098086042207fc03301fd02ce02080b2816f010405b40b5808202d20e2c0450389071e02281c6838701140e141038066040a0e4c04503910406019810081fb00cc07e4357808e0d5a1acc04706b10d5602383548b7f16a42df44f589d213d2349c6d70d4119de37186a68cbf1ad432f46298d6a18a22f6c6b50bd9)) (q (ReplayFast.packedGroup 6 0xcec1b58342995732ac04f4d2f870601f267cc08919f134b601880d9023e05640218242994b060c6524b8987020fcc1b0447781fa2e2423b4d2b877602a2694cb530c3a067a653c0e3194d349e0ac819e84872d4c3058108847708ec29b82429a4b0fcc2184d23877610aa690c083013d33062628cc09a3f12044824d1d823e05645c5810a9a3707f403e4d19824207a408482b919af190c3064cc5823a335c66248f5875223d268bc081019202d268ac38306c1344e0be8c609a23022c06d80a8981705d46054d0f88aa0d523a4c7490e8e01f2686c1fd057500861c6847e80330064010807c803f005c00f807c9a170db41eb842499ff05e467f4c5396ee314a311c01100120eb4311809e9a130eb404f4d07808604743314d058012027a681c04706762eea680c165022102460928c50811f023c048853e99ff11746054cfd8066069c30c861b0bf6177c00280fc99f70f740b480b483d7094c05941bb83d606ea67cc3d9016933de0b68c308cc700cc3314cf5806604a41bc866299e70cec278835699e305ec5da4cef846e0a22605c135181533b6404880d0972206a675c0db0cc90fb61f683f90a7d33a61c684328ccf0dac19d8355068617943334cc18ae2173a203c0a10736101c636857519811afe16c82f90d7d16f617e82010b79339e26286e284c30964130853e99cb05e46054ce388a6042a07fc0eb052e03fa670c38b0a3d2dee0cf8b7b08e9337e09a845d0235337601a812300860df460b4cdb825203f45c4847499b310041b041b783b206ac0db4cd7983a03f266ac09504b20302669c19f15fe03f2668c37f08022f22296c0e50a59333e01b837516a5333604480b29997034405149e793ce232261ec0cb1879332614a812701fd331e08e8cc581d204224a7c509129d330e06d8cc1811602f2654cca9033932fe01e8039048132f60688cbb81060272653c3bf01512176653885c910722244418507110932e665b85da98a717ec6294cb78bf6040a65ac0dd04be0a32659c08b018132c60398071057532be03c807b05751a06085868108e932b62828954820b04c40824cab828e067a654c6170c0a0422653c8590a0e215a46ac5090a1e2352652c3f71885328e24f8435090d32865bb809c8df31be437d807c91b32364473850511c1327e26584c917030e34609843093e70e1c07183bb0865279e46585051199272e07189ca93c3038c21549d78b72257c5c0451980f201dc28c47eb871e1dfe07284308ef715c426585ce8da315642c98b1c8a37010c28d89da8bc3178423a451b808e27d402289e70a3613e4500829f160227b44f0877f13f210f422089f3193e275a28dc04513ce011c4fa829f13da1b4422f89f91602146c4f0877f14011b464f6804513ce011c4fa86d113e62c044f0851b14021dfc27589f90ef61104650451b83e20e1428d477f8fd6167c4f9877f0892328614b89d6820b03cc08247eb8b3e13ac3f54c9f852e13ac3bd4c9d83da07ec27f4c39886a30e264dc211059d32662a98240992f04e43604c73886a1232363cc730d8d18de31b88428d8b166c21a86c499232f2c2dd4c8f886a323a362c49317a513a627486c4991f124c585c5af16162c1a31bc83b191e20e421a88470a8618dc6484c9597aa2c946424c938b2e124c23788418b5e2ecc2d046378c6e212441d8399106e15c44238845191e20e42cb8543086a20f4249846f0b5e1b6433e8679187216841a585030a1213ec4204c91907a127c24985af16161212647c6371092323c2648c90891310741cc855b0a86124c2d786db0da619cc5a383eb02b61222648c83d0ffe065c41a4c8f8c6e2124646c3130b95322e27985a1069611b4231483f8a1e20fa33bc6770da52e562cd8b948c6f18dc41e4b838bbe2e0a63cc50f0b4131ae14984ee8c6f18dc2c988448c6f156463c85bb0dca174c63588468503034c140809d16ee18da349c6930b4132262d18c878cf21aea642c54704fe15f2641cc2b163932060fb81be98ff124c583868f0dba16d2329c653066d31f610082c098f7140c13b857c98f3128c41d4c7798ea1ba261dcc3b0dcd31ae2a18c6b0b5d13b628784ec8d271a4c3644c758d1215f2639cad50b7531be17085b098d7124c41d4c6584a6070a631c0cb0662056c0ce4c618116036c33280a9188602f45c3c39b0aea2fc24e7c56f04d923de09a845f02350f3e299853907910f1e1e78535078d187e06c861f0849180607f82b70c86180247ac36b067603f4301834284cf099c5f841c589e20712367c03101aa1742331c5db0bf603f231dc5370a7a0f2a207c38f0865016602e805900aa2e1c23a44098c76183a050c409081d01fe03f81970142198c54345cd89c62b2a050c0a100f601d412dcb390519028603f80a117ae1b3c56284e31596147423f8ad118d601dc038813b150e0a341478a950ae607a42e6825b139d1b3e03f8c65150e039437184308cc709f41968aaf1672318a311c3430cc617ba28ec51d033701dc23f407f814201fc13e8b390dc6172c18f88f5095e23d425388f683330c7c2e5407f8332107403f8b3918e501fe0cc83d101422f5c1b3807f0862039406f8a7f07c627aa03fc199083a0f440508a811572066c26d84d707c627dc06e8c6f01820a3414486cf00fe075c0fd81f303da08544e4809d158e296453586230bd5) (q (ReplayFast.packedGroup 6 0x1b5620e854309ca1b542d74dfd89262f6a6fdc119098e02ec18d819098db31b46fcc437079d37de1818876801f1824313800e9beb02040594d51846a3542547c32d151d2f861068be09be710d42598b069b0703a43314c778422360a5a6c2dd16992fe61808c76857307a415c46c589461b1227bc59909ed152e2a58bf89be304943314db79b6e03740c84def96661a826f6c50f1bd5321e05d8aee875f0e541d745418a82143c63c8c871bd7156c20e857a9bd3155c2bd4de78a1e2372623c0e9188d0b0610182c0932315144c84d8f8ab610746c74de585b2217a6f1c33f0691378620e857e8d0315642bd412382461a026efc539079916b62d68567040614c26eec57504e1376e23784e49bb314a424644e98a1213a26ebc35f08d509be102826e9bab149c5e54dd386ba14026e7c5331b9d30660be8c189ba3150c2d74dcf98da0f341c3843092cf15642b28966979b012c024818883470e542bd8bcd07cd06860d080530345073e10581ce8d270e3c21544ed8a1e1a4c2764dcd8a1213ca6e5c5930d611a9e353842f885e2e526e4c5591729371e1858b1c9b8b15a41ca86ae9b430e646d04dc38b92172c2b884ce8a772de4087423f8a7608fa27bc55f09ed370625a8900993724d464d81d49307143c4c1464785fa191a6dfcaa1154e167c5454d75826235d26dec3011b75064e18d819292db13044b6477b8ef623426ddc567163925a62ac85431795258e6d8886a924f0c0449348fd91fa25a426184bd12c525a64bd84bb12d136e62ac8d709b6f06440c68093018124860b489ee923b247449c82e51241247617382e9123923f64878905097223f26dac2fd05f224c26d9c4c90b951a8e15886a29b630b6442a4daf863e17223bdc2e710a90b36166853e8b9f0c7c26485ce86430c843bd4dad8ad613ea336c27d16610ebe33683ae9b4f15cc6d34dab84fa36aa6d3c4c91b4d36ae2ae857e9b5315cc6d3c3210b9d03e608b80f89b4b04cc5ac4da381ae079c6944c7b85a20a2c10382f4839f073c63d4da18ad214c26cfc3d709e52f9e618812b17cd3676026804f0a01366e0e186290c1530b613e855d058a056c616498d8aae26326cccb7d033d32ae04180d11955365e28485950b452f9e1bd8be69b2b156c2be4d9386363032162c2f904060b126c8c1190315363e2a0850f0af5194e16d865305bd090629a853d0481363601e803904752d3616d882e81c30e6c1e540ab81c202aa4c8c55b16992636284857c930f26444c385071319362e287898e9b13038405643c58a6614e41e24b318aba15f249ac30f15c524960138b3080bf017c32d8424923324d448c892486bb013c1ae802e83670b940d94d8783de075269dc0e31a75361609a811a939f074c4e7493584fe09e449a491984fa2462593c26d164e09d26c1cc8905a913d62ca85570a1213d45dc85a2969715d45a54d81841a0c5416a4d7f860612f42e04bbd972a10d425a8bbd0dc935f66428d7b8d5e1ada6bcc133023535de0e98c5b0546140c15685a298f715bc1368c7b09f931de13e8c76812b2eb4062809505a535d6079811a835f082c0e681ae89df15242774cf78aba33da6b9c5530799359e61d86d0995f32bc0fe851e98ef15642a086d10a1e31da64ccc010a76359a56cc56f18b6074c2818ad895d71b4c2958aea9883154c64c8c41047d32260128029029d31f6644857c8c630bac0ff827b1372089e11386310dbd2f2e5e58b1c98df31bc5b48bf485bf0a4416f8c7c99fb049467e447783f6147a094c12908ed340e1b58d0299a704946694c7f894231fa300c1270c010ae609782b89aab0df46aa4bd58a862f5267bc54319ed30be0b68c2e8b7b0b6c2de4d1d81de34726b8c593192134b60778d2c9a4f047c6934c638256318a28ec3910a39122625784888d97157436540ff824e03fa67cc0cf19f133ee0678cfa99e70ddc6794ce38246338a6b7c12501f9312e0648c4a838b077c0e24c3f892630fa612c2eb184935761fb8d5c9adb07dc0de4ce183ee33821c5c38b069113b62a084ec89d315842744c4f8702313a05bc0c9016d248e2a189228d7b047435e46b58b321ad2419c637106533ae0458cea99ab037466a451b8082146a659c0db196535ae18f877a97930dfc5e44b0386fe2c0a6b4c575017609d2351c2e704fa1a8c62e4d6786260b3a575caed0581149e290852715d5054e0fc815283e707cc0dc4d6581c602b26b1c38107de0d9a6b0c1751abe15d45da4d5f82ea2e8215cc59f057101d603d8075051935760c180c29ab7077c27581b5835606d204bc0dd0182335404b4d5981be0fdc6abc17d174135560f4812f0bbd354e01b86570bbe001c1a14d5181c234ea6a7c0dd1769353629d853d0821352e07183bf189935265e185149a8b12046a24d4782b63332640cd47042a32026a3cb7703ee015c1b480a3074a06f401683489a8b135c45e452d83f614b2695c0e31a55350e22d84ce9a8315cc19085c897630b9c1588b9b17662ec2366c0dd0d990ebe1ca83ae97ab09fc5ea8d3f964a15fa67bc27d0af930be67b80ef185d304e2f88605016a0024084427380ea304a135c2730a7609aa69ec55d04ad34ee0468664836706cc5274cc581d23312687c37306760f5c6874c55823a315269cc461023534de04080c9013d34d60d581c29a6700dc1b98b529a63) (ReplayFast.packedGroup 6 0x1b6c3448ded0e8115060aa87450fbe1ee43fc8da70f9211bc2cb87f50a821fb2377cc8f0f8914f621a8c7e897f150c3f344bb82aa1bba23bc5430b6905560aa86fe864b2d942978e1c83270b746f24155832e1c52027c5490a9e1d4a00fc08101922d446fa4019809e01f425d84bf003202ec00e849d003e074c1b2832501420e6c219401f81760c6c00e849d1ad209ac29e832508ee316a00cc4bb097e02ec027807d093a007c00c8155032512fe027807d097e013c03e849d170a1eec3f084a10fa912fe25f87cd095a1eaa0aacc7d02a91cee3ce84a30f351cde3c0877909461dda25fc4a309721eba25dc04f00fa12745c284bb0faa1ce425887cc8977013c03e84bb093a2e143a384a50fc112ee25e84a30e79013e24e8b850092013c25f84bb0f7a2bbc39b87d706361d2425287e2897712745c284bf009a12ec3a4831b16861f2c25987d68e6f0134024853d0a7209d225fc7370e7612fc3d484b50f5912fe25f84b90f7d1cee027804b093a11aa39bc04f009a0124025849d0aea353413a831b08d61cdc26084bd0f7d1cde39b84b50e7512ee25d87d698d7037c6354caf89c2187a1bfc37f1bc532a61c08d2498d70e041f9842c82e305c4666487182b2047c65444f783ca13da436c87110e6212c43182b110da0bbc43a850f05ce2a9c6578a8a9877143c2ac85490b261ac43748d7118761a94635463d9006065c43140578c7a0ada029c05300ae38b2717c18104be02f2716ce2d0215366e6cd81089c5b182c32e8354982b03440488c151a4138ae075815b19a538a61b68b5292fb03744be4d838bb62ddc6904d5781ba355a6b2c0eb0cc5326e0ad8cf898930cd45c14c4782b636646a3412381de048a61fc11d188d2ece1e884ad11f92ec608e8d82973f120422a861293af0b8c2da45e98bd2275a5b9c07108612d46624809c966b04e40104b2b987e23442488898923f03cc48f4b25877e35924c9c8c5092e224a4c7c61b0c7e262609381e1052e0ada4bfc081013925f612f8cf086b317ec048410181d60402009c1c509e2004c1ac496b81b2067a4adc2350511256611c8cea92af141c28288e692ab15f459286e09233185c0ce44679232119c4ac493b906221dc171893a92a72ecc2d1494983e2075249dc2db12b50846446821111a5180614b8600925700d40f08b82923f060c66f44f781ae2d4227ac5571929119e495827b123d0d7624f894884270e342184211832e206a0f7c8e511de1424475414b81a204de092819c81f32e7c1888b1903de04dc15d8c7d06222c645cf8119027603e40a5814906b904de1888db3026e22341088b9f06222c640f781c102322c342328467093a0d2c10943ff871a2dca108c13712a60c445cf8b1903de326c16b8137055a04644aa89570b2615642a186e11ae21b6424e86790b4a11b4232413798fa2e7c1888b1903de0ab40e081191c5201e409d813701f204f40a5814906ba326c71583ff0896119c232848f069612742638211042613d446f8dcb18761b942878b33130a2ca44be44f591ce263c4b5897f0a862cd2109cb5f165613da108c8ef11ca165427a899312762ec44c440f986222c6409b813b18fa2e7c0f7811905aa084407c821306bb07441ae84669c5713242324e29973e0c4458c81ef0575389e56184dd1599388e56484e31585359e542832d155908466c0821103a931f61888b9f163207bc03582ba98eb138426f8ac097bb09e413f876a96970b742da4abd886a2f7255cc9f712f30f8c55c4973958a2af41ec89fe865315ac6ce43259696388c64343238a8615642c9832912e60c8c1928c7c92e70ca42a185590b261b446b386e9065e31d2194c543065216c24b7c96f095212d44bc496f92e6128c4b74225844a0272581c333065a2a621ffc46508ce2c0c19f82f505de0d241ff8b3c9a5f013c6974e25826633926d0c5ab18fe162c6d046458ace1912711c38106c9170e2cd84c10b852c462ce8b109c4316642e14e0f863e36ca6bec2f914f52cde2a38d7c8b1b139c2a48b371735148e2c585850b1a148a6ecc2fd0c891b862a185b08d231a3c37586910dc2375617e852a8423084416a4bd3945605844f74b6995aa2d1c21a84b51bb22e52588c56116212bae21a84b50b362f4a2c3c58f0b0e0b74293c2fd0a4e375457585b092bb257c4ae44fd8a02383c27e445796d20b021abc457169e0d5c20481089c3f27b40b08a269c3b04fc163858f090d2b962cb8ae48ac7158c2794c8b8b2a322a4b2ca7d09d62942257c4af12c92ece5d985b0865315642c986db0db21b4c344867915aa15f42d183290da1371e2b38dc6979f2d1c5e74b518256069c5a882b69857164c6e58c2b18f12fce1808bf297ef12c45fb4c378b3622da60fc3070b812f661af8dd717b2307c08b83a28a5717042df852b186d386e1018da09c33036469449178a0a245a70bc51515a138562ac85c09bd314146f44d9f9b3e15ea709c5491615384620e8daa9c1f0e140fb851e908316542a18509108119065a98641056d380e1cc8e029877164c61d8dca9c1b1b6c3448cf69c172c945cd498b8a1214144c54e0982ce27ea5dfc38306c907360e6820b04d91a7660a8c548d1b1a3459485c10d1e14845df44c38606130c34e4d1b871e346a703c9ff02c228da702c2b10b45380e2b28bbc9c0312a46ffc59b0d61)))) (q (q (ReplayFast.packedGroup 6 0x2d1c34b8dda80db0cd4547406b866a056c57e406986ea0d0a027c5530412029411e403f806a305a01ecaff034d00ee29285b48073005c0258b90803700dc1d483731775005e00d801709ce1fe200bc017007205543cc87a10f1203c43ae85430d86317436d86891b5610743ce403981e205543618039009e00ec3aa874b0e9a1d3c62e86db0d1238443a8403b81e2055401d876b0ebe1d6c2ad8bd5083a1d9201dc6c3007600f4318878e807b1b0c01d855d02aa2f5431887b1083a1f6201dc03901e201a4036828d0d8600f43c887e717ba0bd40d9401b802e1b0c00d803b0f421e4401c87550c5a1f9a01dc01b002e1b0c2ae803b0f2a1e242a180390e9a0bac13d89548077006c00b86c3003a1e9401c87570c5a1fb201cc0f100d201b414684bf0c8900767068c5c803703c400b81550ede1dac3af875d0eb6156c64a874b097e0bbc120401782aa005c3c5815501e2005c3af87b50aba1ee42a686c318ba09f436d86890afe10843d7401781e200ec3b584170ab61dbc2a6839500d201bc0aa83a5085a089c361801b007a01b400b849d007e00e436d86730d120f9c2bd834b0a0600746d681d50ed213c4525403f807e2aca01cc54d0b6216bc1d68038803b03c42758766802f03c401d876b082e01a40378155074a10b4113801d17ae0d8c00b89791589005e078801700d2055406089f680771c74034806f02aa0e942168227002e03c4060803d082e091c01d89991336277c058874500d60c7c52a406b8a8a093c12889911b8a1ada01dc06b01e201a401d806d051a1e5413e8a0a80d71b0c078806900da0a5c035828d0f2a09f4538406b80d601b415d4247882e1514034806f02aa0e9421686c3007600f401f85a7048e16c42d78039075a295c14c8a16807300ec01c803d13620a644db4247882e15142b4839500d201bc0aa83a5085a089c00b80f101821b0c00d806d0db61b4c33986890afe15ec281824907d226541a58dc51b5a091c0ea89e48493105c2a2803b007a093c124824d1b8a26744d4899713320a6c14b89a282ab0554113c2270f2e1fdc3fd80f10ee21b0c62e86db0d1233dc11387f70f2e03c43b8827d00d201b4146803d007e25943f741558d8603c435c86bf1ad605543b787310eca1d6c1e682e718ba1b4c5a38aed0df233043b0876309262e4c324875d097e1d6237cc0f102aa1afc3ad86b904ee00e401e83cd04760c4c17741558d721afc13e8d6b02aa1cca35fc6bf0f211ae635c87910df21bfc36186b901e21d6c2a182f718de0c4c3c146ff8ae2172237cc7950d7335ac35c8745032e1f7a35fc7dd1ad6065c3a046b98d8603c4034806d051a01ac15d86b90d7e239a35cc06d00d60aec36180f100d20a3435c876d0d7f0ac453a46b98d8631743698aed00da01ac15d80f100d20a3435f8a750ae21b0c1588c010f0d19161778d8c891710d4245422394ee26f41118a50879b03c45ee827d0e95089e11387268483154c2a18039007a00fc11d824104ee0f341e4848f082634fc6e844bf81e201a401c803d00da154c103828d04790cf61838644844f1c5419e86d315aa089c38784a31b961c8219ec33d091e3744113433d844e01ac034806d00de0cf41d284330a3e12fc25d86ff119d12ee24b842115850cf619e82270f461dd43cf873b18750cf611385590b7201ac0348039007e01b403783c7082610c437c851f0e6e1ae419e84bb0dff143c3ed46b98a8600ec01e857b143e297435c82990ba61b8237cc06900de00fc01c83c708620f4401d844b08da01ac036847f0a3e113437c8ad1156e2bcc3338abe8df3089c035806900da01bc19e84bb18561f6a113c77d01e21dac2b382270fba2dbc3698ad515da1be43c2872d0f8a166c37f472d81e21dac07c88e70e82164c6e34227844e1e843be87550aa61f9c2a487350e5a164c473473581e21dac18087908e5b03c43b5856718de2f2c3c282d7040e32fa322c2030c89089e078876b0efa1e440ff82e7137209e411387e68dff12a42dd46f9860e2fd2358c6b1162e3742295caed15aa12c4184852a8d031ba434486808ddf2b5c2e046d58ab215f2362c20d061e273a361c06b00d201b403786f88b231564642454184ee2c6a288c0431761141e2ac85431921139e3f6850f0fe912fe01c803f13a22adc1d48ac686af08346088b4503a635a43614321968a21ba078c0f10642140c19e83570fda141c62d87f286af03c4190833d06ae1f6428787dc86af03c4190833d09760d5c0788503097e15242838b8d18b61eca25fc0f10f6212fc5c644bb867a140c1ab8493157a12ec3e187e717fa14243f244bb8a06143c28387c517fa237a1abc7d10a1e1f3a19ec503119e1fa43fc833d12ae1fc45fe87c70d8a1f4a19ec7f90fd2152446787b7171a1f4a190c72100da01bc28f871d007a297401d8a1f0e4e03c42c9854306461dcc14c829712a503c639680f1064212ea078c54102aa01ac01d803f00de1bfc6d38da908fe1274225848f067a03c43e387b70fd21f4c2a48c8e867b1f043e687af0fb210d470940f18dfe36a424e8da701e21ec43e1846f0daa1f9a078c5a709ce2f6c36c86d30cfa19e45a386ef0f4e1eac2378597086a2b9461c86a108b216442888507067a047c07883568ddf2f6c36d86890a9237b437787d08dff1d0c39c87350e7a1cfc249854917b6) (ReplayFast.packedGroup 6 0x124c42047ad8a1e245a3d5c0890ed91ea62878cac881b2e142068d6b19851dd6479827f11f1103606d808b0eea310a1d0c571081a02841d083648f17035c3c544ed919e24042cb88cf09da243229dc11f0a7606723d3c0eb19a5007e13f827d003d1e96040816115fa02cc30c827b194102de12485f1016d1e8e02681ed00f91e764f5816114451c760ac8a228d7f1c744f881611459173635f85cc8ef31e743bc47a1806632e23c4c789119d1e7e4e4897f13ed1cd602487348c8b28ec4de864514f91e760ad815913a505be0b78b9e8f37034406c89ba8f33034406c80cb1359004e1b880128f2f288451889db193628ba3caca73065629e23c8c9f702c228c23c7c04901b601f23c5c0cb01b227a23c4c509130500f6092803d02051a7606880cb1355160e5068a23137a1a7404089ea8b03160c29085808f0f138454047858a8625521e6ca85150213844f58a0d079a28ea342c68517351dc65088a27137e1dc44f6478384ee0ccc5d147818ade36723beca4302b228c23bcc9d502c2280a0e1c1a903851dde0ad8d16821b03a408647759b5203023b9ca3902c228023b8c0810d391dbe0b4816114691db605a85f112311dae50f876114711da607184328ecf124c46347658952127c4634007824a02446b285ff000e197c1a1476382b233123b0c47f089a1d7e35e875d983a31523adc38308be1d6609a847e8eaf181466344af894a12ba20ac0d50ba2177c2f885eb1a2e105404f40ab846602aa0f3c7570eb2079c0ed8a648eb31d5c52f81df14e51d5e0ee81e903ca2982301ca6703b629d2059c19d16fa02ca175c60305d51d56095892a8ea704d439b42b7823a331c66b82b685b730a4425881d05b62132004c24d00111d46407881500fe20123a7c84d1002065c42a469d8d3a02723a6c16d19890eb61d6874d139a0e9c4e2474d87520eac55a43ad956627241d68ac287bb27ac1ec8a7e844725cc1ee83d713e9087e0f081e514a1000e1b98002843b088c10f821c84372a0452c8a9104362a7a345c4a108de1a2c6f945a7894622b2298c54f03fe169c1cc85690e9a14c436d8bea8e9b162c585474b962e2faa3a4c8871112220443e887f00de21e23a3c38708651d162848c8a8e870e7459042298452312c12b40178092005a091c3790245004e2f1864b00251d0607183871a451cfe0968b7a8e7b03dc6bc473b81d23402293c29105b2149a22cc11f025a116239cc8af096a22f239ac0dd00f91b7e435813f117912de36f8735121e25d425b897a8e6b1cd44b689048e6b12f46e045cd8b9a2b1238ac421082a229220bc8cd112a105c45046eb9476290c2bc8a488dbf1b7c25884ab094a25c236fc6df1216127c48146df8952128c47f46bf89ba136c56045e992be17a2346c6bf094612c447d45e98bd225744bd46738b263812338c309096204fc3464601946e0a7454a45d783ca3122291c2770ddd0d5e2b7820d061e074c6088357164e024c13a429385d208046ec411583a6045210dc21b065e0a4c48d450181a21bfa1eac0eb0c010d6e0748cc8866f00c40698b52860b0cac0d28b790e290b162c984a30b75082e2cd88b2801f166c2cc800f01f222ca007c5991025002e25182c50b7e17043478c088013076c00785f5016600240058d9a819303246cc8672822b15b4280835b01760c6c13a820f041600bc08a8d92858b128c37585bf09461bac2e0859b09461bac70a82c511be159418288a5168a22d2182c4a30dd63854182856712650c1637586dd0946124c60342c58abe388212ac2f909260b74067420395ce345a0e8cbfd167e07c40e8835f0ada367439a84631bae045c09a83a3002e1042067c5230406169c2a1855d04fa16d436d86d30dbe18d4344853115da175c69e82551b5619b41628305066e033c1ea81df17cd12ce13d8b3087ff150c6108e0087cf16741a9856109660e6421a867107cd005e00b83fe8e6f005c6974735802e2f62399c0171ba5054e00b81528a5b005c29643a3802e0e8a1cec01707391cc600b8af6805f005c017407d802e01f210ec9c1043a294a396c2cb05dd1c9e1398ce88e43005c1c68b6a8e3b059c584471582420422387c49f191d1926023864880d704ac03546ff81de21c22c6c5a70b191be62d58e1a80df124403746c38a9e275a35fc5b91765090606f82408d7303747174357861e0d5a355c1d91a691a5e0658d468ce703246fa4305860a30b229cc5391b9d197601b8d02803733ec26e8b7d04a1000e1d48d530bd6027c001800d0035192606c8e288c8b0ea40aa46318c622abc0b389fe8c6305ac0b489f08c5b0cac545431d863a15cc13845278b36149a2fbcbc5146516be0ac8a328a6b14cc29a840a8aff04b409585a48af710141fe853e8a9b061408d44f38112032c0af85f90bf617c430886191862050c250825089d7037c21844e7802e346a25fc4551a39068619381a0889703745da80bf07360982216c0311b050fa60ac810a879b032c71543958196311a1b1c8db11e2222c4748bf9108d0d566128c2710390d1e2fb865d016a00341aa42eb86760dac1a3425182d2067a124c03101921742123cd2b194e112a120c3f3017d089e15881028413370c26841b389e61aac1f341a3817615d418a8bb682ab034469040f18b2e11bc63c40a58ab61a243398417034501be2108b93093e)) (q (ReplayFast.packedGroup 6 0x7a257c4d71a3d08be47e868d095d023e047822e8b8b0bec6fb45a781f20bba1a0c3d117fa1f342d389d0866732c4218401f8682273454289fb003e0cca20dcabf0cce2ada147c78b15262a1419a85c50c2e17c428d8ac314362a4c542828f0cf600cc0f2841b16a919ee5228c3113f501ae3328213095a01ac29c853308ba2e72332c9bd141a305451d4147898e028422f818a80d70d0452289fb15262a144e68d21028e01aa0c7c18908ba063a101c7cd0ed505b64e68a1b13f628cc10186bc80db01b40b68a7a8427037c10945c5826e06740958a0e8003000408844ad8b8a12b445584a3113d12b625084ad118d18ee446887b095a22022e2c8d3114212e445e45a7989628022c1c4e112d514e6440853790fe124c4454533868209fc2c1422f845e199228fcac518d22a1a066c0a10199000e06880028a3b2c7c59186d484db14cc29b826c878f154c1e3863b19c208f228bc5431ae111fe446887f096a21f2143c287050a01f2206c40d11a61d9445d440d8e721d942d3440b8256047c51243e79032206c40b85431b710e8643c84211101096e06f8bb48437086c0ac815f146d03361d68223111d01be2208b390f66033409a8021019a04d412d806f17ae0f9c0ab8d850b96103414e82a10056039c5df87b90f16147423f87f303ce0da46f8439187222582066c06f0dc601bc5eb851507ce102c06683a10ede2f5c3db44ed82d205944ed440b80de1b8c5c0806f04b60f9c0668bd70a3a31842bc43e7819a01bc3a8422384462ae44b940098fd2002212dc06f04b6171c21e843907cd0e863a48b710dad09ce31887ac84b7096c39380cd00de0e841398b390dc61a52139c0cd074201bc5eb82730a3a13b43f9879b0efa1bac205807f0f8513b659c8bb4874310e40378bd707421fd206ac0d301aa2a02265c5110f7e289a205c79b0fe61e9c37543c58a86151444c434181ae1a72199c7a514650a66092811f14090a3e092812b1421086e5108165148d066e21487f4819b0664037c44100de0ccc689806f06660234066819b099e09cc62681510cca15c459e419b82fe2db428e40cd88720334199806f0a2e2f940cd838d125a15c41e28d3a83370d042e280cd0a2e2f940cd827300de33fc2678be308161ec409d83c5051e1fbc0df82990af2086c2708774878b154c57d81508683145c066806f19fe11b45b683c506821afc3d684ed159e138456340cd80de132c0bf8c9f0a2e0f141c4847f02762db423687cd152e2ac419580cc866701bc199817d012609cc05e8b3b02a10cce28f806f0a2e14e40a887df071a11fc09d87b5178633fc33d86bf05960c5c3d983330f521dca29cc517193e132c13985391b5d1e561c88d488a2f01bc39387950936145c0a847cf9446058c53d47958f2a30123c8c7c709361f9a2bcc7730f3a15e43c8477994461d4e6628a0c86672e8c199879c853328343c38299126e24745d1451789961fd2278c2350ee10f2e5a6881f05d221d2117c553045e14fa1a5c4f1151105b61958a7480df11040378795099e145c1a5838d08fe04ec09a806f0f2a133c1fb839b0ae20f2c3a9877902da387c14a874e8ea72004402881905ce2e8a1e5c7cf05e90d2e3ca83cb18c20d2a33dc7dd1022152440c434b833609cc0378795099e0e6c2b8840b0ea60d2c0b08817100a2004406880b1032203c62e867b1871145e3d98b870a2d0f2e3ef806e8793154c1e5843707910f161e285c88fef274450f8c1514911e5618f87948a7337e429c479596da132c6a087b30a3a066c2368b0d0f9a1e5406647d79472288c2bc8a3089e3298c2788a7e87cf14cc6ef40cd8fae0f9a004ca8114d62a4451889f7019a00220b6c9ef145605b451f47e993ee290c0b68a308f071f345d3406f887201ba3a4c25f0dad0cc63c18ba3066229d2037c7e90fee1f1c5518a4500de1d240ae815906622ab4519829d15251fde265872708721fd225dc819100e12ec407477d8dd605643be871d0af228e212dc19b04e6096a3f9c7f314191fd63e387e68fe7287c2bc8a188f4b047c4e687a513f51fc60f28b548fdf2b0c5428579159d1f9611a8d8882c31f944ee816114411fb64b28a888fd32ffc17747e7882e2b0a3f2c15b02b2276a3b8c28916760bc238ec71d1475160e2c183350ee116be2d78a448fc71eec50647e185aa0bc23efc4390f911f7640887dd0a1f143c40b47dd902e203c406880b192620623eac49310191dbe3b787d513b1002609080088fb720644078809178e201a3ecc355105e0b9442f43e7910a21fc43d83e710f91f5e440841d10f51f1e5958993117909ee13e827b10410a663e38299052a29323eac16513f91f4e11b8b968fa30b9c43a419b80f6066a3e7cb2105dd1c560fd873480df205c403880d101e01bc405423f8a6608fa20bc4170e2a107444747cd91aa23623e5c38306cd1f2621e83c68f670ec403a847e8f2b1ecc3ca43cb8aa60f2a3e3ca4f14de0a5c50447c586260a923e1c1370f832bfc04847bf824e198a3dec98b1b1626123ddc1251ac91ee602380450082278a3dbc7a90f12065c3d647b588b609cc57947b3865a0cd4546451f8722147c6a480770f611ea63d4894f12a1145e28b87b28f37035c3cd47b384e62d8c23f43a181420e0c1d047ad8f5a244c28489108f630e0c5b347af921a245448989071222) (q (ReplayFast.packedGroup 6 0xa1c6a7401f812e002423e847b01721c5406e8049019a01d400f80e107f6100c053825904e503860708407078d038621b828f093502e6066809719ce01d416b80b9093a117419940cd812e11f423d800900ea007c07080dd04be25f438a8289198602f45fe80cd004e0d242208439075a106a070c09719ce01d416b80b9093a11745f1816107cd02e604b8ce700ea007c16b80a108be066c11183e6814f1f4c1444075812e007c00484c700ea0e7406e80bb01720a3414480a703da07ec59f80cd0936084c3e38789159d03361cd83c880eb002404b84c702ae007c17880cd01ba02ec0c08cb50d0a0ec403a8cef03f62cfc101843b087e038410983ad1129033604b801f0e5a051a04bc00908f611f404b8299012e033422e8009003e05b435f849d08da1f6c26985c909e231b20b6c09717c6025c066845d093a11b40b087db019a1174004809708b6007c22683a509a61dc42788441042a08aa04bc0cd08b6002423e847b099205b466a81871aae1cd43f08285193a08dc04b416d819a055c22d845d0012007c2268315031e1f7c24d87c7088205b218ac009003e0bc41a0879085e308d44ad831505e10d0600f87de819b11f423d8009019a0d0414cc0490e9233545d482988683033416b834117c6172c3188ced07cd0d06066801f0682126c1e34341819a002400f8341046a0bd21a0cc6d0b8e10e410988fd101e27fc0ad8a46819b002423e847b019a012406e834112fa357c6db8287850e0bd21a0c00908fa11ec066873503ae012406e81530f461c5466a801f06821f941a38db3031a1f8422f8237050e13fc04bc577012d0d1e06e825f0302030401383490f8e126c4e68ac3156a102c001434199aa037402483410fc208d41e48287073e03021a0c0dd04be0a244ad83410181033600f80091b2235441a3872d171e126c21e80cc868f35443ef4341873e0f2214cc6d704e70a1c3f0422b82c21e6414c84fb079a179c0cf822b0975063e6a8818e84571e7c051836d083a26cc4da8347135d05b64fd8abb15860f640b642139c4e138426b8ac480d7150c2ec401f80d600241c6877f05ae084c660822b04e6127400f83338d7e0f9a139c22b00120e343bf821300d60b5c1a0838d0efe31c41cd841304ee11b435f833304e61ebc2c08e0b16c10cce1af856d082108ae004838d0efe084c03584c706820642109c009071a1dfc0728685167e01ac1e8844d0456084c1c88be30f6e28e41998a48845700241c6877f01ca1a1459f806b18e2131c115834187e611aa115c0090722131c0ab83a5031635441a0421384be0fe467786cc80d7002409a804b0e42117c64e852d071a31c41d2822b0a3e1104109806b0835147e004838d0efe04d4025845f0a5a31c41dc828e845700241c6877f08be1174638839b190e0a2411b822b07da00241c68c710efe0e6c22f845d190e0a2411a8157026a012c29683a50681143e14b8a50856f29d451182b7141913ee14c85f10c0a1e5c08586bd01de281a276c0df19d112ee5208d21138d0f3630b86190c0a2ddc25d8d37079a276a25dc9b30d7a26d220dc7b70fed002621c8008868f1af41a3860a879b185c30c860516ee3414085424981de09221cecb8f0141088e34e867a84271d6c22e847b05ae11b4226892d0ed20f445fe83a50742084c630878284271ebc3d68ad1157e29245678667090219c448441f189f61f320cdc4ed1c0d007e1fb82128013002422e875b003e088c0cd8d1101421fd20cdc39d03e2066a1e3c7c70d1a12ea0cdc22303350e761118009003e169c22e851f0fde11ec26b839d112a24941a483ac8447002422e801f0b4e1f241e381f10742310c3ad8223020a315c1e688a110f620243ca869517390f1e2d387ef08ba147c26b839d074303dc60d439d8dc6203a00fc6650012117400f842919d2037c2d38bfd0f8e2b3c4fd8acd02d21eb200fc0090eb60e342d3801f13e624b4332828f87a20e942268bfd0f6e106a00fc3a5001211742d3810500d6199400f406b809603dc644839d087a35cc17a401f8fee1edc5fe8bd700d50026220801f0012169c25d828f0f8e054456182cb1ace0e82147c7c70b5d043662a85f90c0a0432004c47d08f6169c00f800903e21fcc3eb8bfd0ec21edc287816302a20b2c55841f197f614cc28a400988fa11ec2d3801f074a00240a882cb03e2315c15241f18fde1fcc3eb8c550ec214e42ff857902c61f3c13f85ed18c2332c4e140098b4e143c5fd8c5703e20bd41e38c4302c2002414784e1101d143e3be850e803f110400f4333987a280200fc5a7003e1994375847d071a0ccc0a887270d7e143a393c21307f22cf417a450f9022143c3b5401f871a1da467480df0f8e007a375c6650b4e2f8c19946658a2a2fec633853383e22cfa199c47d071a0ccc4968bfd0f9a31843b9876a86670e941c686650fee1f345fe8431042632c400f85330a7101ae1c6833300d51b8e375877d02be117428f469d8d2a234c25e88bc8d2b129425888c684a3032c128401b81b2006a27bc33509ed1a160f68b2e8ce31524342456181a23472259c4930ce10fa62a384b28493047c1f441d9808209220d0c15d0341043608e810c836b07640da41b38ac206ca216c0d108590c96252832482e729ec51d8173150d1a36566815f148919ee406881b0946203a00fca33178a) (ReplayFast.packedGroup 6 0xd74079402f95060de427180d9026629d46ba8a0d006601c434080bd017e100453f8047005e0a8403680ff03732c0410f40ff81b228340198b82805f29fc0238ad3048a2a0c1bc8a6306ba177431281c90a320d2a012c157018a046c038804b004a29ec0ae8167147627ac0498d61176a073401740258d0a2a0c1bc84e301b2055c062811b026629d46ba8a0d006601c403b804b0d020a84531835d008a17742ef8b530c4a17ac2ff802513d6056c51d80f381b228340198b8309f60cc2012ca0d01e600940458093137a28ec65d80ff042a06e452840f3817a00bc12281c2818b1a1454181570d02008c07b8a3b02b605744f58a7b018e03141fb8401150229fc1bc8047053a29d40798a0d01ce00a433181d7037a087a062c0f71476056c4f580f3141a039c01186851506055c05f80c501be2a04271837909aa113466d468582ae1a14345868d14f629d467f8cdf08ba28ec01180e701e60a840ad8a0d14c60d744f58045018e1a4406284d596721352348c3f708022a0453f836d0f7d031e06380d9017e0fdc540468d8d0a29ec3458157150e05a40af89eb147603dc47b82a1088231844de80d1141a0d74543816913d6057c51d809314ea055c4de868d0d660cc2346c03314fe011c340868d034e2e0c30c898f06e20dac5288a89190229f2346c4d708722a12345c685053a29ea342c15d02d628ec67f8a868d0304b40928a830882283233dc1570cf619fe63089ea8cf7055c057815b0f3a0e8451d42e189ae0942117c22f19d9096612c82e506aa217a0c7c2e1031d0b7616e870285c30b74170884c8cef0eac65543d581020104068803107aa34a2338c167065a093c059431d815e0c7225ccaed15aa0b7425c8dd48ccf155c1e345d58b2625a2192c49306490bc634785d50cfe328c27282f1169d199641a883b10661954424883d0076211a32ac843107620f432a8ce71c1e20dc3ff8489108d195641d8839108a20f44238543107e324a327cb6d030a2f5a323c55b0d5d18de1f3828e890b0ac4242462987320a3a2cac5771176165c477439d8b2a0e722e3c5c70435180e5578165145917661be873e8b930b7419e45ad860e16b42c28b1e8b8f2ed40cd425b84b6066a2e2c0f910c916be07c88b88b4f0d5c31b420b8b762d7c10545a3902612f445f459f85fa21a2260c4c1101612d440643fb87f616542cf45a181ea3062260c4bd098222b206ecb3b0c6d007e06e801e8b3f155c6e645878fb209622bcc80110320b9c40245778b2630da184c56d0b8a0c24431456d900a0bf4401428f896a0a3a182c11f0609105616e864680770b7401d43d580821052059c0cb01650c160b18304819f0b740674227824a089a1a1c369068507860f083d48a8b3694155415381ca0e340a945339032200c16e88048a4f08e4592430b86020c2c402451f830a35d2287caa909c62aaa27dc17f17c513c61fb842886bb0d7430144bb837a08ea061c3f701850f361e682a4813302640a7443188621722246c3bf13c1013e0de804e890b164c64185a485db0b2c176436581b234ca15bc2b706ca283223ec4f9129111ee2cf8d1888db18a432740018086185c30d86050002177a235c0df195111962718122889f1284298443188860f3a217c1050876119220dc3810861104620e868a881f2b9464986c90a4a37ba205c5930d61101e17a8a7686cb143c53a428f886a0a3a016c02d06c910162ad85091b3d0fee5dc8d9687f31ef44c341158f0204521d6c5931b75072e34786dd0b6505b60b68d6b115e05b41d688cd114223441fc88cb119e13a435485d303950fe618c8b6c8397072c37043ad919a23442a183ad119621ac45088af110236c446784e90cee16c21d6c16d063e2db40b640cf85f2033a0b6c16d18f60fe20b6c8d110aa234c457813d117a0eb4414816d13710eb645783f9081a0fec2a988d111a6166c46683ad0a86072c64843fb91a222bc44a840d162622f21fcc8d110aa234c457886b0a4e22021f3c13d05a10f366c382aa875b259c1d6839b17c10f265508a2b08a22a92052c545014906ce1a981b2878f14243c2439d8a8615643708c910db61b6435686790a121ad422785a087230e441ce8db5124d0eb62ac892e873f1a3c36e8476816f010405b439d927a25341838928872324c44a682f912810cae19586fe85030204126828086bf056c625435d83ba0794531407980f22dca140c1e505010d260418089135d08ce1208027171107ce072840e815702ac119802503e50c9e5818a77064e29ea0fdc15b03f50d1e5578163146d0d065be8c3086670c2c5f6431580e606f2178c0d90dfd0b2618382c883e3140c0f842d98d023852154c0cb0ed90a663ab86168527164c36385a2851f1564217848c850f12a41ae42858ab21a9a115cc751c45064e0c9822a84e7153c149425986aa222a115cac909b62b32101c4df1555064e26b819283f7032c3d541cb8ef622020c9c4df1595063e0c9888a82db2da4369416182c2258c49e82e1126d058649f893905b2252a0a3c11901c30c6c15440cd83960aa201dc493007502e618c8db2814f124c04b403b8b0e0bf4251800b0d221b9424285d30075025e2d986d3168e2b5432a40758dca002a00fcb5d04c10026004809708f611f405c8049003e10141fe8287014d007e004847d08f602e40248075003e))))) (q (q (q (ReplayFast.packedGroup 6 0x25920dbc583150906d653a81fd020205cc0fa8a51006a01cc03d80770e62298c02281c7150203640eb82690bb618840ab81b716aa06d41728215080d09a608f812d14461d6c54141c7820201ec4968a7503ea07f408089f30fda29f40b98a8900e601ec03b873114c60f4421983a5038e29fc19d8bc119e5071e53a81fd020227cc0fa807b00e6272c54287ed15e62a1c26b88c882e72a241bd8377150227cc53e410194ea07d4528803500e601ec03b873114c601140fe8a89137a05cc0e38101150e06140bf8187144628ec4f5826906f60df41bb837115022a0c53e8a7f08b603fa134c0d103ae01cc03d85d11a5a10b42f88a81074a1ddc1e8842a820329d44de80d103ea294401a807300f601dc3988a63008a07f454481d702ae0e2c541810106ee29f421f8a0d04d228ec0758437150a135c6694269886e021a080c15703ae29d40fe8a8900e601ec03b873114c601140fa8a51006a26f4068838b150605cc0e382f716a6176c6948b550bfe18545bb84d7150a040451d81770876288c2888a0c820326f40418cbd0876283407581010ca605020e3c11f053a288a0b9c9bd01a207d4528803500e601ec03b873114c606ac02281fd1512075c0ab8a7b04d227ac1708a23030605d45438a3b01060e2c541834b038e0494506843f14fa0acc2f3861108762a14311817286970dec1bb8371150229f453f83f3067e117c68a41c784d227ac0688a63008a17442168d290bc60e9426e81c7150231ac1a5438b825a0df426d8d2885c3055c0eb807300f601dc39881fd03ea294453181ab137a29ec13489eb01a22a2408f82e115063374305835b821e30d42288a3b068305f454342e1823e041c4de80d103fa2a24039807b00ee1cc453181f503ae1de45288035008a10fc53e837716a6182c61a8af114750ace4de808301a2342421d8a8484d30344531808103d617d43138c6484c70fdc2754227887628320b9ca3b150e05cc24081428433032c1a08250839b186c1598478839300940cf41bd837a17d20e1c44514f906f65bf8474837310fc0d6cc55141906360c6818b1966098c13483c0832b34444f5414d81aa020c1d58c45013d046e0438a3a81ff0fbc5e440c5818a186207aca7d087e2832073c3271009031e06c80cb1502005c4f540a3853a0a7c60580f514f5021e0428025010e29ec0518a23018e039c14f8c0b01eb298c4f5826b04a61992073cc5708be0a7c1a584ff1686204a063c0850146288c54280251506137c063829f1686203a063c16d0e79028e0428af10145021e0428af1141a0a74511875d010d03162fd8c54810f0094042829d14462bc404340a3941a00946624087998e2832042c085010e0cc45f1808514ea04ac542802502f605dc0bf89eb14462a1c06582e10c2e06643028a871826043c1e8844d0bd1021e0428a85004a20140bf8a8709ae2202042c02500da20140428a0d010e05e45438119033211fa043c025198a288a042c06d150a325c54184df110100960ab80250e3a1e7408d8a2302ca2a1c6ac8a81017e024c06380430f9e1a044d0899f018a028c0738a850f0e2e0c33d81a7029a26f430c861d07562ddc3348ccb013e10942138547010e02146ca855b1af5039e012879d02ae03fc0128a230e3a1e740b28a870b42283405180c5004a1e7438e8a2302ca2a1c6ac8a8102ae024c063868101d231542fd8619034e138c541813b0f6210dc53f88f514f9028e06280250f3a288c0b28a870e3a356454080bf02ae024c06387cf1342267c0cb867b137a13ec60c892514ee039c07a8a0d032a05345448d6f0bfe028c1d283a9071629f20cac0250e3a1e745118165150e306407a8a0d01ce055c6ac8a81017e024c0638d06814717b433480a3084a109c04f82190ab6021c59b414d83be0a6c53140c5804a288c0b28a870f3a055c38e811b029a031419884fb0f9d053653a8157004a1c743ce811b144605945438d59150202fc04980c700861f3c34084e30f0e2a0c542843b09f6283453b835b0bfe31645a98a5106ba07a40d68d6d1511046e01880ff98c226f2062c157004a288c0b28a870f3a1c7404980c70d0229d46ac8a81017e010c3aa8a5117062c041ae40bf86f20db41b98a8314fe29f4200845b179100960ab8025150e05a40af816b13d628ec53d810501ee0a740498a0d14ea05341658a7706620a54426402581e61a14541802508c229fc1b780470d0202fc51d8105141a03142718a811ab227ac0b38a7b053a13ec53a8a77052a01c43d040c58d0a2a0c012844d08c229fc0828a0d006603cc1b780470d0203142f040f381b203440658a81137a32944f540c5818a29d40dc835c818b04cc14f8a6303be343454440bf8d0a2a0c012846114fe0dbc023844d02ae1a040ad815d13d629ec14e8071017e28342238449150a29f426f80370bc20344063808b137902fe541836f008e02fc0ca87ba817f2a0c1b780bd81d6336a038c2a106b900960ab8025150201c41fb84d51ab901c63428a83004a2a0405e81571aea031408d813314ea283401986810a3627ac065815b02ce28ec53d82a106ba01c40cb8641052a13ec53b40bd86ea0dbc53e8a7f067e313a038ca7500661a04017cb53170617fc1138b74804b055c6ba80c5023604cc3428a830d02138c1bc8025004e00bc28d89eb02b6059c51d8a7b0542) (ReplayFast.packedGroup 6 0x1a451d808701762a046a589bd010200c404f8a8702fe29ec0bc8a23150604b4020800102ae0f442668b390caa2db41298d6314c629fc0ea845303520a94459810f15e20d443038a0d01d2005205dca830196055c271837901521cfa04fca83025a136c128861b16fe027c1bc80ba813f2a0c09684db04a2186c5bf861916ee185c2f880691476021c24780cb02ae26844cf8a811a9626f4040809f013a032468b855103fe15a41d78375017711d4054c44d02d901a605480bb144604f4057818b00d2047c065831f185e0f4426640698176288c0ab844d0492047c06586050c2e0674034800118660cc4511844d0492181c5bb860b14ea288c08f80cb00820a9c224808514fa110410f8ccf150502ee0548185150e01a42238d45150902a6034813d015e04140c4406980d202240658157141a049407580a9144602b42fc85fb09e6184430c8a87028204dc0c28d7c815b024450640a9941a02a41ac86068153055c01a40a182ae182401a406982ae1a5c2fa860900d2023e01a8a22810b06ec03dc215047232f44de406980d20a8403486970be2185c0658157053e29d4036812b033901a60578665063609aa01ac11f186900b61c2847d09f200b2013c33900d1001e22884d90245000603d8027141a001c5418001147600d415681d702ae01b40428a8702f2288c15b80e903ee11ec5444085800228ec003808700f600d4156806d004e28340198a83025e075c039815709b61e34042817513d6032c0d2861b0c3a177c667837914fa2a041dc8746810b001c54184db00f600d4156806d1446114458c894480f7009c5068035000e2a0c09780011476055c0bb817f02f6288c54389eb08a2136c0658b8b0e75009e0008a3b00ee1b02003c0011476001c5118035055a021400dc43b141a00360ab8cc4800f1d6c0064001804e00040068073000e0efc542801b09ae2bcc543401b804e000400383bb14fa00dc03d89eb0196146c01a812b001a075c0ab816d1a5211341ba8d1d1506117c511400780f627ac06580350256009c000800d1502006c54083a503ae1e1c2718a8515060f0c53e83730876001c506401b82da11340658089003634745438461144501ee01a812b004e000400682ad03ae01cc0ab8ceb0aa611ac54080a100f632cc2008403150e023c26e83311101028606c83b7076a2a1453e84e1006e0dcc38b8d2880f702ec0068035055a01ec5f882670ade051c1b3405f877e0f0c540836514f9009e00083a5006a0ab40ab89bd0106009c0958155195617ac2f38b770c12184430c8afd00da06040c38a23150e03bc088849f0285009e4f5851b137a00041d2800d006a075c039815702560d7c655842d07a2106420d8a808003003401a807300f6055c02f851b13d604ac000842b0ed20f441f789bd1a2e2a1c10c85f309ae136c5428a8308760282000c0cb0256075c039807b150202fc013800107a230c42fa85f10bbe185c0198037036e070c506402787aa26f2000ca810256022405680a9004e0d8422680011446118422f8a87150617340de8cfa8003032c09580ef022200043058c6318b229dc11c8a50817f0dcc1bf8a7c80bf00346358a811a2226f401a81d702ae02fc26e8a870306017a05fcd11025631ac4de80d500622a0465587171a52107c46640a186b2283202fca23017e34b2029c04703ae014c5a9400d801a017c3e38a8480bf003424d405386de0dac541843714f9003653f8035055a075c0ab83a500be2a14006812b00a628ec0ba817702f227ac0368a8701960f8c26b8c4b128603044de80a1077629f2029c03502562a141d282ad03ae055c02980cd09ae137c5438a83030a01b432e87c301e903360ab8cab033e26f430b861d0be219a40608a7d13e62a0467c8d0b13d6060c54340c1808e00dc1b58d2880a72a1406580f313d62a1c0c084d7090201b44a3400d80be2a141d28a7f006a055c5118121010e28ec07780c1150e135c22a816f195612fc00689bd01b2014c54083d1031903060ab8035055a0e945428a230242021c51d810113d601cc0c38a7b00da0cac28080d9137a2a0404583f7019a0302080ca2303ae032c0808249187a347430383d10f0e2ddc32e815514fa1d044de4101944603bc02381d708a62a0c32e8a7d037210fc2fc8a0d0be2132c1a68c3080bf04044de83a514fe00d40eb812b01a2017c54083b90cba29f202fc0d1006229fc023815706da10b43678a3b0be205cc02f8d1709ba0d044f5417394fe0f741eb834082030e9453f8035077e0f0c5408a7d025603640eb865c806b075c03b807300f6055c53a873103ea07f45318a51151206ac0808173038e2a040da8a7f032a0e9401a83c314fa1fb419d83450cc21964312864b038a33cc12283d119660f7201aca8101b2294401a8a63008a089a0caca8101b207f40b981f514a200d4039807b00ee1cc4531804503ae0654113ca850f0e1a04694419583ae01cc6268a3b032a04b409282271505065606c8035008a17442f88c9b032906d653a81c7150203640fe810102e607d4528803500e601ec03b873114c601140eb815704d22d4c2ed861d0c4206dc0da8c4d14760acc22287e285672a245288a7d1ab6085405641b582ae29d40e38a8104d207d4528803503ae07f4080817300e601ec03b873114c6011406c8b530c3a06dc54481b50786)) (q (ReplayFast.packedGroup 6 0x2a0c008801b150a1e1c59a801b150a135c54380071506004421f8a7d002a27ac0448681004a113422e845b144629fc077810b0c260cec1b5860709222eaa00dc007150610ec00840158022001c541843b002a2a040038a8300021a040128a850f0e19dc4de843f188629f41e88373074e187a00ac00715060094000838d04c62a1c21d84af150900460038a830d020094506803301d6024466985f90bfe17c4302861100222a1400a8a8709e613744f58a810092037c1c684eb07e629fc4e589bd0106050c24f80530ebe01f409a8a22802b283407580250f86334c04885f90be2181430880110bfe17b40198001002a2a0401f801b0106022401ac67f1379006e0008681004a006c4f584cf080229fc32480351446082414e8070807f001c5418025089a1174051401b800e2a0c0128001193602d453f83d11a85005624e8a85000e2a0c012899f08260e3427282630d361a644f58b3315d2022405a86970282050c1e88b0705f21be4246858f058208944de4011800e2a0c01280010f0e135c1c68a8704c627ac04480b507a2133c22e808e800f00040038025102d001e0038a77004a000440780e708de0044506875f14460a7453a8295100100460008025101e137c2238a84800f00043408025002226f401880d1000e203c3788105102e11bc2398a23021e1a04012860b0c0a2d4c30b81d7033a0ad46198a74800f283416b8007093a0094000880f0de2205c26f846f08e61d7c51180151ade0244076880d090e072c40c4015802226f406880310d0200942ff85fb16a618640eb819d056a29d409982ba80230094000880f09c6137c5408a8513e6149c4e5838f0fda2042003ca8709b600944078001802a27ac0038a8108d600045418011144600544f5803f147605f4543845109b6006c4de80d102ae29fc1b7873e807f00544f580071502037c00d89bd01a200c40208b7700022a0c0088a23023e010c0ab80ef02aa0e946358a7f06de114c67185610c16181426d8b530c2e2a1c0ce818707ee0c9c3498a89007e077c528808514c5001e00d804116ee00045418011144600544f5815700aa28ec3228465000e11342298a8719a229fa02ac00115060de4271801b137a03440088a23002a27ac0ab817d150e114439f401b80022a0c00d8a8109c6015200dc01513d6006c2268001150600445118451150e114c53f8cd114fa01042f28c6b1712009e1d2802680ab02a400dc01513d6344400d860f0cd6000454180111446047c0ab80551476119454089f3077e29f4542837509be11d202ac01b0c1e19ac305800115060044511811f008600544f5817d010e2a1c02f84db00ba11d2020c6070037000454180111446047c00a89eb02ae0d6a000c0111446047c00a89eb02ae006c0008a8109ba2a1c0be8a3b01de010430381088083006c0008787150a10ec2fd801513d6006c0008a8109ba2a1c0be80ad1475000600d8011144600544f5800102ae005c09c813b141a29d4074804100da331c30686070c0a190c2fd8617131233240a58a5114ee25644de4041941a0044511801513d605ec0c38a3b150e135c542804118d60e941df89bd02aa02842f540418022288c000815714fe115435e8c3f0c0e0a5414b8b7714ee294403d81be80370044511801513d600040ab801b1502005c09c813b141a331c0088a23141a03a453a801513d6037c30386050bf6185c6648a770082015406889bd00b6024451d405b802200544f5815702f62b8403682b68083004451180e9002a27ac1828d2714f605ec51d401b8022288c00d8a0d01b2047c06281c8803703640088a23002a27ac00d8a8702fa28ec0548d1c8037006c51d843b010d006e09c80111446047c0ab801b137a32ac1d4843f14f9006e0088a23002a27ac00080db0f1e1cdc1c48a7f14fa115468784090491004600a89eb0002060c543801b141a04c402080c7002e2a0426e843b150a004406d878f0e6e0da41c48a7f14fa0f5c19d83a7084a19d432b8342802300544f58183150e05d451d81810036283402081310002005c54084dd08762a1424080c714f6055c4de86770756053402d8155002217ac2f385ef16ee10fc32b86110cb6194430c8a7d028a109424c81a1068a0afc1ed83d30b190106541801513d6060c54384db023205b200dc01513d603ec00d80d901a22a044de808b048e000409a80c68037006c00a89eb024a060c54381810002055c09b819f00da136c26e81331506005c540401b802a27ac0ba87c1147500560ab80cb00d228ec00a808708762834020809f150e006c5118177064e04dc440861709ba17c45408d4b137a345c1e885cb0c75027e020806914760054043843b141a032c0ab8cff02fe288c1938299026d01060348a3b002a021c21d8a0d02ae0104226809f19fe028e3af8a22813f0104226806914760054043843b141a049406580af02ae2a1c04f8a2303221af4303860516ee185c0cf84dd05da2a0410a8d4b12fe26f204fc119008300540348a3b02da006c511817702f2028c543806d03320a1c43e401b80d228ec043801b002b005422680691476027c54381791446032c0ab853b00d228ec04f8a8702fe05e4511815700da2bc43a9401580d228ec04380bb1502352c4de8081013e2a1c0bc8a2302fe2a0c0968157002a0aa468b806d0bea2bc42fe81ac802b) (q (ReplayFast.packedGroup 6 0x166c02040358ab2027c01a85c1014612740e840358b720c0401a83088147028c5a088bf0946232a051ce1516be028a04fc09f1b96385417e8872813f16e425640538ab2014c0078303098635fc2e188ad113e156400783030b8212745a081d10b45014e2ac8053172a03e405f816c80a703e44568dff1c021ce2020cdc90b3e2c7200cc019042a010200cc0190a06316c3e640198a8e09fc36a86b715aa014c261800f013e006405280f910e5027e57a80c680a7027c2a3827f0daa1adc56a801900a60c0c00780c9017622746e4889e81770c0c0078559022a02ec1054053813e151c13f86d50d6e2b5400c851d1c2a2d042cd80c700a6219445185c506ad014e6fd8052819337ec2e2409f8a8e09fc36a80a50d6e2b5433283011b7a1b2c0e086330ab207fc12b8bf30b52161459b83e1013e15dc59f88a6814b032400c80a48193032410a80410a12140c1e580cd0baa316c47140cd98b6028a064c21504b208542dc80410a12140c2a3855918b6238c2ea8d710606031600780c181f21032052c5930a8e09fc36a851d06461adc1818ad5001e372c43a80f9118a12d4063402188de165c226802105ae029436c867911ba03c447540a58ece16ca010c88d00420b9c4304021911a0084158886080432a842d28a8b0d9204ec2e980210b66138454f404b809622d203dc543092612846e88b0b0db6162c37c404b80f6219c45d88af117221f4052804b092622b203dc8af018a22d2025c8b90a861c2438580cd1696033c33786db0caa1a2445780c1104a09fc0cb807b009635ac44e40c1970a12742b98b8717e222741c9855b083a01ec1f582770639029645c80c10db61a242a187090e16224406480cf0caa22c42b98b85093a22bc21081971bd2012c4598d6b014a2272064c891019222e2066c6d30181032624b88ae818f22bc062c0bf0dca174c45c887d0183317442840bf8b7202fc2068e14817f02fc332830110f902fe05a85590176082c08a88b9113a150c5c688ac817716e420640b5801e065c43e40af8b560e6432340ad892616ca020c27f008102a642982b11185028e43782fd1109027e3688b4111c102460f187ba810f25bc4c0849f12ed00662ac801880ab150c27483530d522c541fd85d30d761b84197898c806b37ec332400f9032012c40d8815010e1b4c56a88171b961304025881b102a206404386d315aa205c36882f71b9601544098559001e1ff42a786db0d12024401a86648123015440988190096205400787fd010e1b6c34480a907d1015640c80870da62b54025881b013e2d7a007c0910cca003c4018819010e1b4c56a804b00aa206a048c00f1006024440c80870da62bb456a86db0096206c18388150a8616b46dd85890592120c406400f902a02bc40c80870da62b54025881b001e1b140568664801f02bc0518805040e206404386d315aa1b6c35686a50096206c409800f168236f417b86651022141459684ef038206c4136823c815f2064025881b04ee02bc409855f0af220541e38816815f169c40c80870da62b54025881b015b0c2c1d688168147012c40d88190146199404386d315aa20146de800f0122012c40d8819010e1b4c56a88051b7a166c40586db0d12205467b80a98a062ff467640a398c2024440c80870db61a24356804b10360d5c18789351026003c11a88151bba150c4048405102d024640c80870da62bb456a804b1036024440188050a663752050c567183d024640c804b1036021c3698ad5012219945f9880481232064025881b010e1b4c56a8b5f0121027e025822281230d5c4094087901e1f545ed88108097206437686f1010e15c4407880d100a02441cd804b16422e1c401866504aa2052025c0870ae2024404f83a50ea2203c40c8805101a124c262880b07a21ff42a7869f0db61b4c3178635168e1a84297852916720824332804b05ee08a204fc805103214cc1748b3d0ff902463a8808710321314405880d093a2c4c403408f8926103a045c3350fe1021e40488191022203c40688171bfa1b6c3448d8f10290046008815280cf00443a1406580221c82031c01109cd0186008852c809b00441d1404b8ffa09e4332404987be35ea00cc5bd0d6e1642008c72b0e061c7c00c80870e5e004437983031c2a1b942e98c5d0df5006600886f3010e1cbc25e871280231c7c3818011009204f400c86fd0e261c7c2a180870e5e01340d18707171a1c6200cc7030e3e150c043872f00c6018403280670b92105400c86f68093021c397871f0ab2150c0318061009a0124025806500ce1c0c04586fd05ba0bf42e486f70636038400c826b055a148a045c3111799021e38f8703010e00460088664810f1c8c194871b0a121c0c27a86f50aae01340248573040a09bc13a8277062e0f1c16e86fc80230184032824504fa0042042c56504e5020e2a7833d0cc901f65ad85b480f7156c6f0407192422a92036c28908ce0002034c2791055017e13d866480bb0e6c2a9853e80b704ac06b85d680ab2bb415e85330b722014406856d097237545a08809096e014e5a285a2808b28f40af8a9480830a24000403f88ae16c201acad903a615bc0e7820f0e66045c6064025872e0a3a00dc16d101d005617580fc80230a340004007808a2eba000c007150610e408d800100220344065803480230004012880f000e) (ReplayFast.packedGroup 6 0x33f2009c45f153a000c552836b153610dc008caa309ae006a003c0d101ba2702002c1db14d1000e0388005000600445508ba509be2a8c07280131c4a0a7451f8a99005e0054099812d13de02243388a770072018454d8aa7006e00b40b885f5000e033a009c011154204b40018ba500e22a2c00f8013147e008c0c281831532146c4f7862d0112067415486710c360f4453b87eb154e36fc3c98d548047007c00740138006004455084df15462e9400281790025007e00180111542137c5518ba5000a055c00f801399ca352c6ac89c109a2004c59c83b0803f00140ab8d750006065c0088ba51542137c55180e5147e056c4f78ca5003e270438080808023000c002807119fe28fc008891f0306016450a8cdf153a00a4011804700562a2c007819702ba078454c8a5305421ae46b6835d154e0dc43dd402b8022060c67f8076802333fc51f807113de056c044875b153a110450a8033024a00ac14e8a990ce229dc0088a9f06da33e42fa8c57053e2a9c0038a6880571d6c54e8cff147e27bc0ad813500922a640c2800e8007001401e8a9d0006389414e8a3f153200ac02c89ef006204942208a1480630e54016c253019d00ae00280031c4a28fc017829d153201c4550812d033e185c2f8801513de02240f580ce802b060c0074003807a2a740028071151604ac0158aa1006200b4200818319a208cc6218d7515362a7c4e0801500a2000a016c03d153a00ac5508031151604ac00280710a3627bc00a81311aea147c6728157153228fc0cf862d072a186c12282530c7e29a415c802d154d00ae545812b007a2a740028071026a33fc51f803f033e185c2f8805913de0e54618824507a21f2c68a802b11ee1534145864f07222a6202cc383030633640158cde807f33fc51f8383000a055c0ad8cdf007e27ba01ec047007a33fc51f8441142a00cc02c8a8b00c6055c0ad815d19be27bc54c802900461ae4000805b09ee0dc45cc8d6d154d018e01e8cff147e110450a80eb00e2334a02cc03d19fe28fc2208a1501d601c40178cd280930224545862d025607ec059867107b2094c53b8a9f00ca29a201ec00500e22a84096803d026235d428f8ce502ae060c54c8a3f033e27bc30b861b072a17c431f824f04a6326c53b8a69153e0a7c0308a8b0c5a0ae4553403d95420dbc023800500e2285400a8e25147e1e9c017c15d0135005650a8aa100662a2c096802f151604b40ee8a6905422a6431681a7039a00f2002c071089a11742308aa1153a04b4023836f020a285401980151516012400289c100c6178423a80590d060abc65b406395420dbc023812d174a137c5518081003e018c4f783a5077234dc54d85eb0cae34c2040caa1174a2a2c50a812d0002004c0f283371ab217fc6288a3e80c72a2c50a8033154207cc5538dbf03d2303a002c0151516041450a803308ba2a842308a9d06de011c096844d00e200145d284df194a2a8c4f783bf1a9628fc075815b011629dc0f98dbf025100165458a1515420dbc096844d0009012600a8105142a00cc03881130091005600a811900c60e8451f406380c6041450a845d1542118454e836f089a02f2031c015020a11745508461153a0dbc023812d00e22e9426f8ca5154627bc1df8d4b147e022403180010ce2026a031c13301c6018c5538a150156024452940158266041450a845d1542118454e836f008e04b422680710102055c0bc8185030628fc54c89ef06921cfc0758671174a29dc01c806115362a9c00a87bb0a2604a2040c9c108ba006c5d2808100ef01dc04dc29d153102060998105142a00cc22e8aa108c22a741b7812d00e20a746ac8a99053e27bc5348167010207ac33885f514ee001c0308aa680ef28fc0ae800e80e3036406880cb153e270465289ee80932a2c22e8aa108c22a741b78047025a11340ab81850e7e022c54c8ba514ee18b40308b5503d22a9a018c379019a313c54f401393de146c54583310002269c4d2809b013a055c0ad8bd300e228fc07b8cdf1542039c5348281042a08740098a9d1a7201dc0df40138502088410b824d0062079409580d706de030c0ec862b016e2c1423780131bd60f9402440e7800204ac040867105422a6204ec0810136000409580d7033a02cc30c824d16ee29a404e821503760872072c37506de136c54d8a9d154a0ee41f7842881c303bc021815901b2090a06ec0d901ae032c54f8a7701b727bc6888ceb0aa60ecc11683ed04c232ca06acd1713dd033e14f8a68819b0dbc1ba8a9d067e2a6a061c04706de016a01cc1f900710016019847519b61a0c3438b7f000a17ec30d8b5302060abc0d34039870e039401c406583da019200fc4f101860fdc1de801e807f00ac66c401b819a21ac00d866510aa0a444688161119a150c01f82f91101006e066816110aa21ac46688d1019e006c37086d315da220417d86df0585033e4688855119a234c05188808037203c6d3801a80a7014c20640cd819a234c06e88d11102233406688d310aa317436d868919ee0c4c5b689e6819b233444088d10146215204ac9ff05ae0252064c05f110d02fe05f887e814b0e9421480a5074a126c3e38ac2818f14140d940bf904e006446340bb9b4e003a052c3a5082d028e62e8b170069027e4548b1111c5014e1118dfb0959010607c85e8806b156402980350096)))) (q (q (ReplayFast.packedGroup 6 0x81c630857b000e2e8418a823c807300541778003031e1f444314037899a00ce557832d0001008e011800e80632b5c2df402f82d60d1a016c54911ad00ae644806680533564049824108d1007e449889b111e18a444b401980e612ea009c0190476004c5808105054d004e00c823f0476085458084fd0a2a079c00983f910ba00a444140138002000c54b89d1143e004c00f80d3024e314c02b402985ce000a00fc003052a287a00cc207059e0a745a48935001e32c42e3401380020cbc54b400b8032002c00988c68033006417a835500050066476800b11e2006400d848f16c200ac2d740198016006c247801911e2007c02588ed0052003c015cd6b115210444744029832e222a00fc019001623c400f88a91ad62d8200fc2db0032002c478801b073212842268875105e0804247801505e60a4400f800f099204642178a290ebe284a00fcb650c9a0b1a00cc00b0036123c00c8029003e24ec41888ab0a9e08042d98c7f0da6162c05788ea803f00a400c801b091e00ac2a782e3003e012c24f802f0b66165c047846f005a1b6436986dd00fa1c1433e8679168e0dec5a785a519460bc408f82b501c100be025801b0a7a229a00fc01f001e0804171854f1b4e1994017844f114d00be6d38665099216cc36d86d90d5a368433c85cf0aaa15ac4518745114900ae01480190036208c0168825005620aa016c9230e1d00ae03d848901761992014c0190016207c43b8865003612842a7848f0e1e14c402586651b4e18f200cc86d091e002c00c801b05c6007c0078d6b11de16cc01086db11761a9426381d103de23742a58014803f0b8c252813f0b6e0c9434786dd0d8500664188d6b001e006c0cb882080170064005801b091e007c0158665005a128c0148873182204f403588e68053153c5c684a30b262af40148be90abe04f460888650642012a016c02b0cca16e443488c3061e164c5f586d90da619e456a8d77117e014c5af402b803616e42b3802b10d2230c2c98beb0da62b545fb80c50b7500ae2b3802910e6159c0148aeb17d622dc36980f915aa2fdc00740298e960b1200fc827105a207c2518593157a2b7c5948825027a03e4608800f12460ccc332401991d2005e41780191115002e00d8017118a20bc247801f00161b9457482df0029007e00b82fd1115005e00b848f003e006c259800f0076128c00b82bd091e0b6c15e8027009600a43698ad5014219946fd887a8053308c23b882a804f166c21a8bcf0da616d429085251779007e00d85b9104e227c171808318461b4c56a852b001e37ec08a840d16be22fa00bc48f002e209c042887e802f0af416d8096802b217c429885b002a218400b884f0a862e3400d40178036216c429801510c2217c249801f0b32166c6e8801710b22144369800f168a2b545fb8664803f216c00a886110be214c25184930d61005e4298493002a21842518aeb0d6221442cc84c703a2216200ac74f002a35ac42740158036216c00a8851083a129c18f8b6d10a621641cc859d018e215a00ac84d0036216c03f84c90e9d004e59c801185120004332805f00d20322006c02901ee0f32003c093089500166f388ee8007001c00f800d1542001400184db1549000e002800d00222a745d2800d1542000c51584531ab228fc0098a15000600545154011800a00340098a15000628ac0088ba51ab228fc00ac1590ebd0046200800d1542000c5158013142a03a408e844d19a22a6c07e85ff0cbe2e9406f83811712009c2154005800a000c5158013021a2852002c00d1542000c5158013142a03a408e8043089a0f242298a9d01fa17fc0028cf5199e005454f4005800628ac0098a1501d2334c0068aa1000628ac2298a9d0792055c5e9815902c6100451f8a99000a2eb2006c013142a000c515800d002e2a940088a9f000628ac0b284dd101d005e016802b00222a7c0018a2b00262854074811d0066005c0ab8bd302c6353c5d68a990002100407e8a9d0bfe19240ed81e514d20a6c545402d800628ac009802d142900ae0158011153e000c5158013142a03a408e80d900622f4c0174031800628ac0098a1501b20914074811d008603f401785ff0bf6058c31c86191532069c12f8265000229a40ed8df108460a0a017c0fd15fe04da016c763147d00ae0098a15000628ac6628023832e006a008c011147e0e3401589cb1382000c5158013142a03a408e815901fa30542fc83a50be2008a015c011147e2a8c009801b09ae2a940018a2b02b2003c003802b15160cac54c818713de1d3450a402b871a00440098a3f000628ac0ac8a1502761d82011c38d0ed210a427689c107a20352008c0111ab2007e0018bd3002f004c50a8003198a28aa008c0110036352c4e08aa5000628ac0098a1501d2047400b801f02ca2a7424f84a701fa17e42f88d1713de0fcc44f401f800628ac0b280130ebe285200bc003145605940098a1508aa1d7a008c011154900163a48265000a0002009c44715461104009401581fe2a6a009caa109be006a001c01b0026000c55284dd09b62a7c550838d0eb1004e0018aa500262a8426d801a8027000c5528013153e137400d40138026035c06880cb14ee036c4e0401380062a9400984d708722a8a009c013023204d40018aa5101e24840b5815f002e2a6451f81d708820a744be8a150662) (ReplayFast.packedGroup 5 0x118c1f88b3c800f084c21c85cc80070004002800f000e066c08283a1000a0034000800f000e066c14e82cb0006004c0218045002a006c14a84b11439001e1658c6100b5001600d800d040e0b54000800f005e081c16a82cf001e13442698005004e002400380f707423064005849b088600ac1fa83ce801708ac02583f516421f1a003c00f000e1afc014822a800b003c04c83fd01ee1afa000c00d040e0b4409e8b0f05ae0c4407c80010462001433289cf00162234444888510fa222c1038b0f05ae0e74013400b8622081c5878001046203e416b82d1027a00143328b1b008200da002c595002a055c206800b0042159c01885251922159c2dd86e70cf2222c39288ed0e520c0456e82b10ce615fc56d801f0ddd000607c8595040e2c3c16b80150182000433280270aba00142dd86e50ba61b841b188ec8063159c2dd86e70dca19e45998c7310fe2314461870d0e2202a4180803b0ce615fc56d8031003f11c46d1400b90fa22dc45c88bb115a0c0402782b10ace1bbc242829301ae1762002c88d11e2001400e4001800203040e0820705a2052409e8b0f05ae0c4407c81af03a6002c00f80330aaa009c0268059041623bc44688f11156015447240598dd21b9435685d30dc2027a026c8b71172145c45d403384e2306402f8026803f009c12e80a500ce007c448400b82922c6c2ba804d046e0b32000c31101f2002c23f85e90346009c332827d00c20002005c311057a01640ab8a6d155e296c0308001049600cc00540618a8a0a8a02fc7cd1c2d0166103831105a205e415540578cda1992028c5150f0500ee56e84a90cf200ea027c49300a1003659d8665009e081c03082d100c20c640068027048a300c02c801b00de05e402f806300ae143c127800107622d643e2406380f2319c15d82a480c3300c00684cf1919013e1228010801b02e46738027048a0c4c5ff8c99191a2db4644800d00be053c004800f0036004404680610096126c2188c6718be013a030c20305fe14da01dc03f0075009e5f7800f004e00b607c8038804f003c0138d6b0059009e475816d1182021c4748493116a009c01f8886805b23a401688b500362294460870f11d1011654a804502d225f44f6405f82fa2eb202dc97d0025016618c85ca80a300fc0288074805f18c4049814f01ee00bc301405793f2138c4fb402d8a8600b2029c4b1081501462e980ac80973824556404984b6086a023c2f50b0e000a021c8f1111a00fe17380148043008400d403d872e12541cf848a8077164c36c86e717a216c2010c8f1004223ba005c6ab08da0c32003c151001631dc00386bf001d001e24d855302a2)) (q (ReplayFast.packedGroup 4 0x4f446284b5086a0a1414780250a4a0e6444c88a90aa62be45c388e30cca14342858dab08b2138470c400380062d82003c03917be2b8c0084003800a006c05a801b001e12ac0038dff0dca174c0018dd0800f00e40068210800b00e40008011001200b40078005097a156401c80070a8624d416b80231ae22222002c0390002003441888ef005a001c446806d007e09fc3338004801300e4000800d017d001e003800d0071001e4788017000200e2002c35711c9000e011853880030004007800d000a0c3c00184d3045e2d84011887b0cca006c43f888d016202540534003800a0c3c17b800d0002003c001800709a2009c00a8665003600241098197091e222c0298888801323bc44686a311e1001e001800d000a0c3c000800f081a008c2688b61002a14e40248107020a180450e8027003621f4446829507fd000e0068001000a0bdc1038003093a001c20983ef07ea009c02e83c503e2008c16c888c800f000c00d8001000a003c103800705963224004800b0936009c2a98af90a2a1f3462083a10ee5002e007822b19fe116c2fb85350f8e10f45ab4009800a0b2c187800118c225f400c8cf0800f006c10382d3000e08ac0048026800f000c000800f040e126c2a9802715f215ec02840038036000c10382d3000e009c00481930936) (q (ReplayFast.packedGroup 3 0x2e1c47186650ac609f41a7858108b232ba004c007118a222c0028039001a23c401a86e90d12156400b88b90002380c5de88a90a4a2e1c02b4007800a00e4003887d001a223443f853915d5001e0238039007e005437086d3168e028c003820d00060f9c0028039001a231c00788ba800f0004332801d0029000601c800700020042003c00b000e0b5c0048003000a00e40068d81027a011c00a86e101461b4c45d88c7168e003e01e889b081a2e1c63983991155002e002887d00720034446859b000e0b5c004847f0a0d00260028039001a23c444580350dce19f43748689002e081c45c859b0e4a1ca4001815705aa) (ReplayFast.packedGroup 2 0x9c01c80030622000c01c800d0002001c478888b0ab200d43748689000a00241e2866d0afa15043324005800a001c45c88c5007200344788017040e000c45483990c6d002600480050072003400388f1002e154c1d288b9118a12d421a888b006a1b9c33e86e90d121ab4103859b0002000c0ab83d115f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19688 : (runProg 6 (evenMask 217) (s19688,get4 s19688 0) p19688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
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
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h64 h78 h91 h96 h106 h109 h112 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s19688 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u53 Z1032 53),(R (R Z7036 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2021,Z3418⟩,⟨⟨(R u1 Z176 1),(R (R (R (R Z4831 u14 14) u78 78) u96 96) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1203,(R (R Z7677 u64 64) u128 128),Z1203,Z1203⟩,Z2299,Z3725⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z5022 u112 112),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,Z1562,(R (R Z2665 u113 113) u123 123),(R (R (R Z3999 u14 14) u78 78) u96 96)⟩,⟨⟨Z748,(R (R Z5834 u109 109) u120 120),Z748,Z748⟩,(R u68 Z1851 68),(R Z2884 u64 64),(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4755 u14 14) u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1092,(R (R Z7187 u64 64) u128 128),Z1092,Z1092⟩,Z2044,Z3489⟩,⟨⟨Z251,(R (R (R Z4852 u14 14) u78 78) u112 112),Z251,Z251⟩,⟨(R u91 Z1384 91),(R (R Z7762 u64 64) u128 128),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2403,Z3776⟩,⟨⟨(R u4 Z554 4),(R (R Z5176 u112 112) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1599,(R u53 Z2721 53),(R (R (R Z4038 u14 14) u78 78) u124 124)⟩,⟨⟨(R u16 (R Z781 u14 14) 16),(R (R Z6491 u64 64) u128 128),(R u16 (R Z781 u14 14) 16),(R u16 (R Z781 u14 14) 16)⟩,(R u117 Z1909 117),(R (R Z3073 u58 58) u64 64),(R Z4498 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4779 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1127,(R (R Z7382 u64 64) u128 128),Z1127,Z1127⟩,(R u122 (R u106 Z2178 106) 122),Z3585⟩,⟨⟨Z330,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z330,Z330⟩,⟨Z1469,(R (R Z7836 u64 64) u128 128),Z1469,Z1469⟩,Z2420,Z3833⟩,⟨⟨(R Z620 u14 14),(R Z5571 u112 112),(R Z620 u14 14),(R Z620 u14 14)⟩,Z1712,(R u53 Z2754 53),(R Z4106 u120 120)⟩,⟨⟨Z917,(R (R Z6847 u64 64) u128 128),Z917,Z917⟩,Z1966,(R Z3235 u64 64),(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4798 u14 14) u78 78) u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1165,Z7576,Z1165,Z1165⟩,Z2233,Z3639⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4895 u14 14) u78 78) u124 124),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1507,(R u16 Z2469 16),Z3880⟩,⟨⟨(R u16 Z710 16),Z5724,(R u16 Z710 16),(R u16 Z710 16)⟩,Z1813,(R u53 Z2818 53),Z4218⟩,⟨⟨(R u4 Z984 4),(R (R Z6958 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z1992,Z3355,(R Z4670 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4740 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),Z7108,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2025,Z3425⟩,⟨⟨(R u1 Z186 1),(R (R (R (R Z4835 u14 14) u78 78) u96 96) u124 124),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z7687 u64 64) u128 128),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,Z2319,Z3732⟩,⟨⟨(R Z514 u27 27),(R (R Z5034 u109 109) u126 126),(R Z514 u27 27),(R Z514 u27 27)⟩,Z1569,Z2671,(R (R Z4013 u14 14) u78 78)⟩,⟨⟨(R Z752 u80 80),(R (R Z5859 u114 114) u120 120),(R Z752 u80 80),(R Z752 u80 80)⟩,(R u68 Z1859 68),(R u57 Z2922 57),(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4761 u14 14) u78 78) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,Z7254,Z1100,Z1100⟩,(R (R Z2077 u112 112) u120 120),Z3503⟩,⟨⟨(R Z276 u78 78),(R (R (R Z4857 u14 14) u78 78) u126 126),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z7786 u64 64) u128 128),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,Z2407,Z3786⟩,⟨⟨(R u4 Z561 4),(R (R Z5240 u96 96) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1611,(R u53 Z2728 53),(R (R (R Z4043 u14 14) u78 78) u126 126)⟩,⟨⟨Z811,Z6577,Z811,Z811⟩,Z1937,(R u57 (R u53 Z3116 53) 57),Z4520⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4783 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1132,(R (R Z7397 u64 64) u128 128),Z1132,Z1132⟩,(R u122 (R u106 Z2182 106) 122),Z3593⟩,⟨⟨(R u4 Z335 4),(R (R (R (R Z4883 u14 14) u78 78) u112 112) u114 114),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1473,(R (R Z7845 u64 64) u128 128),Z1473,Z1473⟩,Z2446,Z3859⟩,⟨⟨Z637,(R (R Z5631 u96 96) u109 109),Z637,Z637⟩,(R Z1761 u114 114),(R u53 Z2758 53),Z4120⟩,⟨⟨(R Z942 u27 27),(R (R Z6873 u64 64) u128 128),(R Z942 u27 27),(R Z942 u27 27)⟩,Z1973,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4614 u126 126)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4818 u14 14) u78 78) u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1175,(R (R Z7596 u64 64) u128 128),Z1175,Z1175⟩,(R Z2240 u123 123),Z3647⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z4899 u14 14) u78 78) u120 120) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1515,(R u57 (R u53 Z2518 53) 57),Z3884⟩,⟨⟨(R u16 Z714 16),(R Z5737 u112 112),(R u16 Z714 16),(R u16 Z714 16)⟩,Z1818,(R u53 Z2822 53),Z4234⟩,⟨⟨(R u4 Z990 4),Z6976,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2000,Z3373,(R (R Z4682 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4745 u14 14) u78 78) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),(R (R Z7127 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2029,Z3441⟩,⟨⟨(R u65 Z208 65),(R (R Z4840 u14 14) u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1242 57),(R (R Z7722 u64 64) u128 128),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2350,Z3741⟩,⟨⟨(R Z519 u27 27),(R Z5042 u114 114),(R Z519 u27 27),(R Z519 u27 27)⟩,(R u91 Z1591 91),Z2680,(R (R (R Z4019 u14 14) u78 78) u109 109)⟩,⟨⟨(R Z756 u80 80),(R (R (R Z5869 u120 120) u124 124) u126 126),(R Z756 u80 80),(R Z756 u80 80)⟩,(R u68 Z1864 68),(R (R u57 Z2929 57) u58 58),(R (R Z4454 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4767 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1113,(R (R Z7282 u64 64) u128 128),Z1113,Z1113⟩,(R (R Z2081 u112 112) u120 120),Z3534⟩,⟨⟨Z301,(R (R (R Z4870 u14 14) u78 78) u114 114),Z301,Z301⟩,⟨Z1407,(R (R Z7796 u64 64) u128 128),Z1407,Z1407⟩,Z2411,Z3806⟩,⟨⟨(R u68 Z574 68),(R Z5297 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u16 Z1618 16),(R u53 Z2736 53),Z4054⟩,⟨⟨Z864,Z6742,Z864,Z864⟩,Z1952,(R (R Z3180 u58 58) u64 64),(R Z4530 u114 114)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z4790 u14 14) u78 78) u90 90),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1143,(R (R Z7511 u64 64) u128 128),Z1143,Z1143⟩,Z2196,Z3613⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R (R (R Z4887 u14 14) u78 78) u112 112) u126 126),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z7852 u64 64) u128 128),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R (R Z2450 u109 109) u112 112),Z3868⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z5640 u96 96) u114 114) u124 124),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,Z1777,(R u53 Z2763 53),(R Z4162 u112 112)⟩,⟨⟨(R u91 Z958 91),(R (R Z6883 u64 64) u128 128),(R u91 Z958 91),(R u91 Z958 91)⟩,Z1977,Z3319,(R (R Z4634 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1179,Z7637,Z1179,Z1179⟩,Z2250,Z3683⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4903 u14 14) u78 78) u126 126),(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R Z1550 u78 78) u96 96) u126 126),Z2623,(R (R Z3975 u14 14) u78 78)⟩,⟨⟨Z719,(R Z5795 u109 109),Z719,Z719⟩,(R u4 Z1828 4),(R u117 Z2846 117),Z4250⟩,⟨⟨(R u68 Z1006 68),(R (R Z7008 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2009,Z3382,(R Z4698 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4749 u14 14) u78 78) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1084,(R (R Z7162 u64 64) u128 128),Z1084,Z1084⟩,Z2035,Z3470⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4847 u14 14) u78 78) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1305,(R (R Z7740 u64 64) u128 128),Z1305,Z1305⟩,(R Z2372 u14 14),Z3759⟩,⟨⟨(R u91 Z538 91),Z5072,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1595,(R (R Z2715 u114 114) u120 120),(R (R (R Z4024 u14 14) u78 78) u112 112)⟩,⟨⟨(R u16 Z777 16),Z6377,(R u16 Z777 16),(R u16 Z777 16)⟩,(R u53 Z1885 53),(R u57 Z3010 57),Z4470⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4775 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1119,(R (R Z7292 u64 64) u128 128),Z1119,Z1119⟩,(R u122 (R u106 Z2174 106) 122),Z3548⟩,⟨⟨Z322,(R (R (R Z4874 u14 14) u78 78) u126 126),Z322,Z322⟩,⟨(R Z1419 u27 27),(R (R Z7822 u64 64) u128 128),(R Z1419 u27 27),(R Z1419 u27 27)⟩,Z2415,Z3827⟩,⟨⟨(R u68 Z587 68),(R (R (R Z5401 u90 90) u112 112) u126 126),(R u68 Z587 68),(R u68 Z587 68)⟩,Z1659,(R u117 Z2744 117),(R Z4090 u109 109)⟩,⟨⟨(R Z911 u90 90),(R (R Z6805 u64 64) u128 128),(R Z911 u90 90),(R Z911 u90 90)⟩,Z1961,Z3211,(R Z4546 u126 126)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4794 u14 14) u78 78) u90 90),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1158,(R (R Z7556 u64 64) u128 128),Z1158,Z1158⟩,Z2212,Z3632⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R (R (R Z4891 u14 14) u78 78) u114 114) u124 124),(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,Z1501,Z2459,Z3876⟩,⟨⟨(R u16 Z706 16),(R (R Z5649 u96 96) u120 120),(R u16 Z706 16),(R u16 Z706 16)⟩,Z1789,(R u53 Z2808 53),Z4198⟩,⟨⟨(R u4 Z973 4),Z6915,(R u4 Z973 4),(R u4 Z973 4)⟩,Z1984,Z3341,(R (R Z4650 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4826 u14 14) u78 78) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1184,Z7658,Z1184,Z1184⟩,(R Z2268 u42 42),Z3696⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4984 u96 96) u112 112),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1555,Z2649,(R (R (R Z3986 u14 14) u78 78) u90 90)⟩,⟨⟨Z744,(R (R (R Z5819 u109 109) u112 112) u120 120),Z744,Z744⟩,(R u4 Z1836 4),Z2878,(R (R Z4286 u90 90) u112 112)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7030 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2013,Z3412,(R (R Z4722 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4737 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1038 53),Z7037,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2022,Z3420⟩,⟨⟨(R u1 Z180 1),(R (R (R (R Z4832 u14 14) u78 78) u96 96) u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1207,(R (R Z7681 u64 64) u128 128),Z1207,Z1207⟩,Z2310,Z3726⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5028,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,Z1563,Z2666,(R (R (R Z4000 u14 14) u78 78) u96 96)⟩,⟨⟨Z749,(R (R Z5838 u112 112) u114 114),Z749,Z749⟩,(R u68 Z1853 68),(R Z2885 u64 64),(R Z4370 u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4757 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1093,(R (R Z7237 u64 64) u128 128),Z1093,Z1093⟩,Z2047,Z3491⟩,⟨⟨(R Z254 u14 14),(R (R Z4854 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R Z7765 u64 64) u128 128),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,Z2404,Z3778⟩,⟨⟨(R u4 Z555 4),(R (R Z5179 u114 114) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1607,(R u53 Z2722 53),(R (R (R Z4040 u14 14) u78 78) u124 124)⟩,⟨⟨(R u16 (R Z782 u14 14) 16),Z6509,(R u16 (R Z782 u14 14) 16),(R u16 (R Z782 u14 14) 16)⟩,(R u117 Z1913 117),(R (R Z3074 u58 58) u64 64),(R Z4502 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4780 u14 14) u78 78) u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1128,(R (R Z7387 u64 64) u128 128),Z1128,Z1128⟩,(R u122 (R u106 Z2179 106) 122),Z3586⟩,⟨⟨Z332,(R (R (R (R Z4880 u14 14) u78 78) u109 109) u124 124),Z332,Z332⟩,⟨Z1470,(R (R Z7839 u64 64) u128 128),Z1470,Z1470⟩,Z2421,Z3837⟩,⟨⟨(R Z621 u14 14),(R (R Z5601 u96 96) u112 112),(R Z621 u14 14),(R Z621 u14 14)⟩,(R Z1734 u42 42),(R u53 Z2755 53),(R Z4110 u124 124)⟩,⟨⟨(R Z938 u27 27),(R (R Z6855 u64 64) u128 128),(R Z938 u27 27),(R Z938 u27 27)⟩,Z1968,Z3237,(R Z4598 u114 114)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4813 u14 14) u78 78) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1169,(R (R Z7577 u64 64) u128 128),Z1169,Z1169⟩,(R (R Z2236 u105 105) u123 123),Z3641⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4896 u14 14) u78 78) u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1509,(R u16 Z2472 16),Z3881⟩,⟨⟨(R u16 Z711 16),(R (R Z5725 u109 109) u112 112),(R u16 Z711 16),(R u16 Z711 16)⟩,Z1814,(R u53 Z2819 53),(R Z4222 u109 109)⟩,⟨⟨(R u4 Z986 4),Z6964,(R u4 Z986 4),(R u4 Z986 4)⟩,Z1995,Z3357,(R Z4672 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4742 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1062 117),Z7112,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2026,Z3427⟩,⟨⟨(R u65 Z202 65),(R (R (R (R Z4836 u14 14) u78 78) u96 96) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z7696 u64 64) u128 128),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,Z2320,Z3733⟩,⟨⟨Z515,(R Z5035 u109 109),Z515,Z515⟩,Z1573,Z2672,(R (R Z4015 u14 14) u78 78)⟩,⟨⟨(R Z753 u80 80),(R (R (R Z5860 u114 114) u124 124) u126 126),(R Z753 u80 80),(R Z753 u80 80)⟩,(R u68 Z1860 68),(R u57 Z2926 57),(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4764 u14 14) u78 78) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1104,(R (R Z7256 u64 64) u128 128),Z1104,Z1104⟩,(R Z2078 u112 112),Z3505⟩,⟨⟨Z277,(R (R Z4858 u14 14) u78 78),Z277,Z277⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7790 u64 64) u128 128),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2408,Z3787⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z5246 u96 96),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,(R u16 Z1612 16),(R u53 Z2729 53),(R (R (R Z4044 u14 14) u78 78) u126 126)⟩,⟨⟨(R u1 Z814 1),Z6719,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1939,(R u57 (R u53 Z3122 53) 57),(R Z4522 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z4785 u14 14) u78 78) u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,Z7495,Z1134,Z1134⟩,(R u106 (R Z2184 u105 105) 106),Z3595⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1476,(R (R Z7847 u64 64) u128 128),Z1476,Z1476⟩,Z2447,Z3860⟩,⟨⟨Z639,(R (R (R Z5636 u96 96) u112 112) u126 126),Z639,Z639⟩,Z1765,(R u53 Z2760 53),Z4122⟩,⟨⟨(R u91 Z948 91),(R (R Z6877 u64 64) u128 128),(R u91 Z948 91),(R u91 Z948 91)⟩,Z1974,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4620⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4819 u14 14) u78 78) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1176,(R (R Z7622 u64 64) u128 128),Z1176,Z1176⟩,(R (R Z2241 u105 105) u123 123),Z3651⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1518,Z2576,Z3885⟩,⟨⟨(R u16 Z715 16),(R Z5744 u124 124),(R u16 Z715 16),(R u16 Z715 16)⟩,(R u4 Z1822 4),(R u117 Z2843 117),(R Z4238 u120 120)⟩,⟨⟨(R u68 Z999 68),(R (R Z6981 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2001,Z3375,(R (R Z4683 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4746 u14 14) u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1069 117),Z7134,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2030,Z3445⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1299,(R (R Z7729 u64 64) u128 128),Z1299,Z1299⟩,Z2351,Z3749⟩,⟨⟨Z526,(R (R Z5044 u114 114) u124 124),Z526,Z526⟩,(R u91 Z1592 91),Z2681,(R (R (R Z4020 u14 14) u78 78) u109 109)⟩,⟨⟨Z757,(R (R Z5871 u120 120) u126 126),Z757,Z757⟩,Z1871,(R u57 Z3000 57),(R (R Z4457 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4770 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1114,(R (R Z7289 u64 64) u128 128),Z1114,Z1114⟩,(R (R Z2082 u112 112) u120 120),Z3536⟩,⟨⟨Z302,(R (R Z4871 u14 14) u78 78),Z302,Z302⟩,⟨Z1409,(R (R Z7807 u64 64) u128 128),Z1409,Z1409⟩,Z2412,Z3808⟩,⟨⟨(R u68 Z580 68),(R (R Z5308 u120 120) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,(R u16 Z1620 16),(R u117 Z2737 117),(R Z4070 u96 96)⟩,⟨⟨Z882,(R (R Z6747 u64 64) u128 128),Z882,Z882⟩,Z1954,(R (R Z3181 u58 58) u64 64),Z4534⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R (R Z4791 u14 14) u78 78) u90 90) u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1146,(R (R Z7530 u64 64) u128 128),Z1146,Z1146⟩,Z2198,Z3614⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4888 u14 14) u78 78) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,(R (R Z1498 u89 89) u125 125),(R (R Z2451 u109 109) u112 112),Z3873⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5643 u96 96) u120 120),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z1782,(R u117 Z2789 117),(R Z4166 u114 114)⟩,⟨⟨(R u91 Z961 91),Z6884,(R u91 Z961 91),(R u91 Z961 91)⟩,Z1979,Z3331,(R (R Z4638 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1180,Z7641,Z1180,Z1180⟩,Z2259,Z3684⟩,⟨⟨(R u65 Z415 65),(R Z4914 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1551 u78 78) u90 90) u126 126),Z2634,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨Z721,(R (R Z5798 u112 112) u120 120),Z721,Z721⟩,(R u4 Z1831 4),(R u117 Z2847 117),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7015 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2010,Z3384,(R Z4702 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4750 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1087,(R (R Z7169 u64 64) u128 128),Z1087,Z1087⟩,Z2036,Z3471⟩,⟨⟨Z228,(R (R Z4848 u14 14) u78 78),Z228,Z228⟩,⟨(R u91 Z1372 91),(R (R Z7747 u64 64) u128 128),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R (R (R Z2398 u78 78) u109 109) u112 112) u126 126),Z3761⟩,⟨⟨Z541,(R (R Z5075 u90 90) u96 96),Z541,Z541⟩,(R u91 Z1596 91),(R (R Z2716 u114 114) u124 124),(R (R Z4032 u14 14) u78 78)⟩,⟨⟨(R u16 Z778 16),Z6379,(R u16 Z778 16),(R u16 Z778 16)⟩,(R u117 Z1900 117),(R u57 Z3011 57),(R Z4482 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4776 u14 14) u78 78) u109 109),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1123,(R (R Z7342 u64 64) u128 128),Z1123,Z1123⟩,(R u106 Z2175 106),Z3550⟩,⟨⟨Z327,(R (R Z4875 u14 14) u78 78),Z327,Z327⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R Z7829 u64 64) u128 128),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,Z2416,Z3828⟩,⟨⟨(R u68 Z592 68),(R (R Z5414 u90 90) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u1 Z1663 1),(R u117 Z2745 117),(R Z4092 u109 109)⟩,⟨⟨(R Z913 u114 114),Z6823,(R Z913 u114 114),(R Z913 u114 114)⟩,Z1963,(R Z3232 u64 64),Z4550⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R (R Z4795 u14 14) u78 78) u90 90) u120 120),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1160,(R (R Z7565 u64 64) u128 128),Z1160,Z1160⟩,Z2220,Z3633⟩,⟨⟨(R u68 Z361 68),(R (R (R (R Z4892 u14 14) u78 78) u114 114) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,Z1502,(R u16 Z2461 16),Z3877⟩,⟨⟨(R u16 Z707 16),(R (R Z5652 u96 96) u126 126),(R u16 Z707 16),(R u16 Z707 16)⟩,Z1803,(R u53 Z2809 53),(R Z4202 u96 96)⟩,⟨⟨(R u4 Z976 4),(R (R Z6916 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z1985,Z3351,(R (R Z4652 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4827 u14 14) u78 78) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1186,(R (R Z7659 u64 64) u128 128),Z1186,Z1186⟩,(R u106 Z2270 106),Z3718⟩,⟨⟨Z440,(R Z5004 u109 109),Z440,Z440⟩,Z1556,(R (R Z2660 u113 113) u123 123),(R (R (R Z3988 u14 14) u78 78) u90 90)⟩,⟨⟨Z745,(R (R Z5822 u109 109) u112 112),Z745,Z745⟩,(R u4 Z1837 4),(R Z2880 u64 64),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7033 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2016,Z3413,(R Z4730 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4738 u14 14) u78 78) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1053 117),(R (R Z7052 u64 64) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2023,Z3422⟩,⟨⟨(R u1 Z181 1),(R (R (R Z4833 u14 14) u78 78) u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1209,(R (R Z7684 u64 64) u128 128),Z1209,Z1209⟩,Z2316,Z3727⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5029 u109 109) u112 112),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,Z1567,Z2667,(R (R Z4005 u14 14) u78 78)⟩,⟨⟨Z750,(R (R Z5855 u114 114) u126 126),Z750,Z750⟩,(R u68 Z1854 68),(R u57 Z2920 57),(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4759 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,Z7244,Z1096,Z1096⟩,Z2052,Z3498⟩,⟨⟨Z264,(R (R (R Z4855 u14 14) u78 78) u120 120),Z264,Z264⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z7767 u64 64) u128 128),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,Z2405,Z3780⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z5189 u120 120),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,Z1608,(R u53 Z2724 53),(R (R (R Z4041 u14 14) u78 78) u126 126)⟩,⟨⟨(R u16 Z783 16),(R (R Z6565 u64 64) u128 128),(R u16 Z783 16),(R u16 Z783 16)⟩,Z1924,(R (R Z3075 u58 58) u64 64),(R Z4506 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,(R (R Z7394 u64 64) u128 128),Z1129,Z1129⟩,(R u106 Z2180 106),Z3589⟩,⟨⟨Z333,(R (R (R (R Z4881 u14 14) u78 78) u109 109) u126 126),Z333,Z333⟩,⟨Z1471,(R (R Z7841 u64 64) u128 128),Z1471,Z1471⟩,Z2444,Z3854⟩,⟨⟨(R Z622 u14 14),(R (R Z5618 u96 96) u112 112),(R Z622 u14 14),(R Z622 u14 14)⟩,Z1735,(R u53 Z2756 53),(R Z4114 u126 126)⟩,⟨⟨Z940,(R (R Z6862 u64 64) u128 128),Z940,Z940⟩,Z1971,Z3257,(R Z4606 u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4815 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1172,Z7586,Z1172,Z1172⟩,(R (R Z2238 u105 105) u123 123),Z3642⟩,⟨⟨(R u68 Z379 68),(R (R Z4897 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1511,(R Z2475 u64 64),Z3882⟩,⟨⟨(R u16 Z712 16),(R Z5731 u109 109),(R u16 Z712 16),(R u16 Z712 16)⟩,Z1815,(R u53 Z2820 53),(R Z4226 u112 112)⟩,⟨⟨(R u4 Z987 4),Z6965,(R u4 Z987 4),(R u4 Z987 4)⟩,Z1996,Z3359,(R Z4674 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4743 u14 14) u78 78) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),(R (R Z7117 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2027,Z3428⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4837 u14 14) u78 78) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z7703,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,Z2321,Z3735⟩,⟨⟨(R Z517 u27 27),(R (R Z5036 u112 112) u114 114),(R Z517 u27 27),(R Z517 u27 27)⟩,(R Z1574 u27 27),Z2673,(R (R (R Z4017 u14 14) u78 78) u109 109)⟩,⟨⟨(R Z754 u80 80),(R (R Z5864 u120 120) u126 126),(R Z754 u80 80),(R Z754 u80 80)⟩,(R u68 Z1862 68),(R u57 Z2927 57),(R (R Z4443 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,(R (R Z7264 u64 64) u128 128),Z1105,Z1105⟩,(R Z2079 u120 120),Z3530⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4868 u14 14) u78 78) u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1394,(R (R Z7793 u64 64) u128 128),Z1394,Z1394⟩,Z2409,Z3789⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z5259,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,(R u16 Z1614 16),(R u53 Z2732 53),(R (R Z4046 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),Z6725,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1942,(R u57 (R u53 Z3123 53) 57),(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R (R Z4786 u14 14) u78 78) u90 90) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,Z7501,Z1135,Z1135⟩,Z2189,Z3596⟩,⟨⟨(R u4 Z340 4),(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1481,(R (R Z7850 u64 64) u128 128),Z1481,Z1481⟩,(R (R Z2448 u109 109) u112 112),Z3861⟩,⟨⟨(R Z646 u78 78),(R (R Z5637 u96 96) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1770,(R u53 Z2761 53),(R Z4138 u96 96)⟩,⟨⟨(R u91 Z954 91),(R (R Z6880 u64 64) u128 128),(R u91 Z954 91),(R u91 Z954 91)⟩,Z1975,(R (R Z3261 u125 125) u128 128),(R (R Z4622 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4820 u14 14) u78 78) u114 114),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1177,(R (R Z7631 u64 64) u128 128),Z1177,Z1177⟩,Z2242,Z3677⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z4901 u14 14) u78 78) u124 124) u126 126),(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z2581 u58 58),(R (R Z3973 u14 14) u78 78)⟩,⟨⟨Z716,(R (R Z5789 u109 109) u112 112),Z716,Z716⟩,(R u4 Z1825 4),(R u117 Z2844 117),(R Z4242 u124 124)⟩,⟨⟨(R u68 Z1002 68),(R (R Z6991 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2007,Z3376,(R (R Z4686 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4747 u14 14) u78 78) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z7136 u64 64) u128 128),Z1076,Z1076⟩,Z2032,Z3446⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4842 u14 14) u78 78) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1300,(R (R Z7731 u64 64) u128 128),Z1300,Z1300⟩,Z2356,Z3756⟩,⟨⟨(R u91 Z531 91),(R (R Z5045 u114 114) u126 126),(R u91 Z531 91),(R u91 Z531 91)⟩,Z1593,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z4022 u14 14) u78 78) u112 112)⟩,⟨⟨(R u16 Z767 16),Z6077,(R u16 Z767 16),(R u16 Z767 16)⟩,(R u53 Z1874 53),(R u57 Z3001 57),(R (R Z4462 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4771 u14 14) u78 78) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1116,Z7290,Z1116,Z1116⟩,(R u57 Z2095 57),Z3540⟩,⟨⟨Z303,(R (R (R Z4872 u14 14) u78 78) u120 120),Z303,Z303⟩,⟨Z1412,(R (R Z7814 u64 64) u128 128),Z1412,Z1412⟩,Z2413,Z3823⟩,⟨⟨(R u68 Z581 68),(R Z5309 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,(R u16 Z1623 16),(R u117 Z2740 117),Z4078⟩,⟨⟨Z887,(R (R Z6763 u64 64) u128 128),Z887,Z887⟩,Z1957,(R Z3182 u64 64),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R (R Z4792 u14 14) u78 78) u90 90) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1151,Z7533,Z1151,Z1151⟩,Z2207,Z3619⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4889 u14 14) u78 78) u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R Z1499 u89 89) u125 125),(R Z2452 u112 112),Z3874⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5644 u96 96) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z1787,Z2806,(R Z4174 u120 120)⟩,⟨⟨Z966,Z6885,Z966,Z966⟩,Z1981,Z3337,(R Z4646 u109 109)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4824 u14 14) u78 78) u126 126),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1181,(R (R Z7642 u64 64) u128 128),Z1181,Z1181⟩,(R Z2264 u42 42),Z3691⟩,⟨⟨(R u65 Z418 65),Z4926,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z2635,(R (R Z3980 u14 14) u78 78)⟩,⟨⟨Z742,(R Z5801 u112 112),Z742,Z742⟩,(R u4 Z1833 4),(R u117 Z2848 117),(R Z4266 u90 90)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7021 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2011,Z3385,(R (R Z4714 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4752 u14 14) u78 78) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R (R Z7171 u64 64) u128 128),Z1088,Z1088⟩,Z2038,Z3472⟩,⟨⟨(R Z249 u14 14),(R (R Z4850 u14 14) u78 78),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u91 Z1373 91),(R (R Z7753 u64 64) u128 128),(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2401,Z3762⟩,⟨⟨(R u4 Z548 4),(R (R Z5081 u90 90) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u91 Z1597 91),(R (R Z2717 u120 120) u124 124),(R (R (R Z4034 u14 14) u78 78) u120 120)⟩,⟨⟨(R u16 (R Z779 u14 14) 16),Z6425,(R u16 (R Z779 u14 14) 16),(R u16 (R Z779 u14 14) 16)⟩,(R u117 Z1903 117),(R u57 Z3013 57),(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4777 u14 14) u78 78) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1125,(R (R Z7352 u64 64) u128 128),Z1125,Z1125⟩,(R u122 (R u106 Z2176 106) 122),Z3582⟩,⟨⟨Z328,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z328,Z328⟩,⟨Z1447,(R (R Z7831 u64 64) u128 128),Z1447,Z1447⟩,Z2417,Z3829⟩,⟨⟨Z599,(R (R Z5514 u96 96) u112 112),Z599,Z599⟩,(R u1 Z1672 1),(R u117 Z2751 117),(R Z4094 u112 112)⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z6828 u64 64) u128 128),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z1964,(R Z3233 u64 64),Z4552⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R (R Z4796 u14 14) u78 78) u90 90) u124 124),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1162,(R (R Z7566 u64 64) u128 128),Z1162,Z1162⟩,Z2222,Z3635⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4893 u14 14) u78 78) u114 114),(R u68 Z366 68),(R u68 Z366 68)⟩,Z1504,(R u16 Z2463 16),Z3878⟩,⟨⟨(R u16 Z708 16),(R Z5717 u109 109),(R u16 Z708 16),(R u16 Z708 16)⟩,Z1805,(R u53 Z2810 53),Z4206⟩,⟨⟨(R u4 Z978 4),(R (R Z6931 u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,Z1986,Z3352,(R (R Z4658 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4829 u14 14) u78 78) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1191,(R (R Z7666 u64 64) u128 128),Z1191,Z1191⟩,(R u106 Z2272 106),Z3719⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z5005 u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,Z1557,(R (R Z2661 u113 113) u123 123),(R (R Z3996 u14 14) u78 78)⟩,⟨⟨Z746,(R (R Z5823 u109 109) u114 114),Z746,Z746⟩,(R u4 Z1838 4),(R Z2881 u64 64),(R (R Z4298 u90 90) u120 120)⟩,⟨⟨(R u68 Z1016 68),Z7034,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2018,Z3415,(R (R Z4733 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4739 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1058 117),(R (R Z7067 u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2024,Z3424⟩,⟨⟨(R u1 Z182 1),(R (R (R (R Z4834 u14 14) u78 78) u96 96) u120 120),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1211,(R (R Z7686 u64 64) u128 128),Z1211,Z1211⟩,Z2318,Z3729⟩,⟨⟨Z493,(R (R Z5030 u109 109) u114 114),Z493,Z493⟩,Z1568,Z2668,(R (R Z4008 u14 14) u78 78)⟩,⟨⟨Z751,(R (R (R Z5858 u114 114) u120 120) u126 126),Z751,Z751⟩,(R u68 Z1857 68),(R u57 Z2921 57),(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4760 u14 14) u78 78) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1098,(R (R Z7247 u64 64) u128 128),Z1098,Z1098⟩,Z2056,Z3501⟩,⟨⟨(R Z275 u78 78),(R (R (R Z4856 u14 14) u78 78) u124 124),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R Z7768 u64 64) u128 128),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,Z2406,Z3784⟩,⟨⟨(R u4 Z560 4),(R Z5228 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u16 Z1609 16),(R u53 Z2725 53),(R (R (R Z4042 u14 14) u78 78) u126 126)⟩,⟨⟨(R u16 (R Z784 u14 14) 16),(R (R Z6567 u64 64) u128 128),(R u16 (R Z784 u14 14) 16),(R u16 (R Z784 u14 14) 16)⟩,Z1935,(R u57 (R u53 Z3110 53) 57),Z4518⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4782 u14 14) u78 78) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1130,(R (R Z7396 u64 64) u128 128),Z1130,Z1130⟩,(R u122 (R u106 Z2181 106) 122),Z3591⟩,⟨⟨Z334,(R (R (R Z4882 u14 14) u78 78) u109 109),Z334,Z334⟩,⟨Z1472,(R (R Z7842 u64 64) u128 128),Z1472,Z1472⟩,Z2445,Z3858⟩,⟨⟨(R Z623 u14 14),(R (R (R Z5625 u96 96) u109 109) u112 112),(R Z623 u14 14),(R Z623 u14 14)⟩,(R Z1736 u42 42),(R u53 Z2757 53),Z4118⟩,⟨⟨(R Z941 u27 27),(R (R Z6868 u64 64) u128 128),(R Z941 u27 27),(R Z941 u27 27)⟩,Z1972,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4610 u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4817 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1174,(R (R Z7587 u64 64) u128 128),Z1174,Z1174⟩,(R (R Z2239 u105 105) u123 123),Z3644⟩,⟨⟨Z387,(R (R (R (R Z4898 u14 14) u78 78) u120 120) u124 124),Z387,Z387⟩,Z1513,(R u57 (R u53 Z2512 53) 57),Z3883⟩,⟨⟨(R u16 Z713 16),(R (R Z5734 u112 112) u120 120),(R u16 Z713 16),(R u16 Z713 16)⟩,Z1816,(R u53 Z2821 53),(R Z4230 u114 114)⟩,⟨⟨(R u4 Z989 4),(R (R Z6970 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,Z1998,Z3372,(R (R Z4678 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4744 u14 14) u78 78) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1065 117),Z7124,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2028,Z3430⟩,⟨⟨(R u65 Z207 65),(R (R Z4838 u14 14) u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z7704 u64 64) u128 128),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,Z2348,Z3739⟩,⟨⟨(R Z518 u27 27),(R Z5041 u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,(R u91 Z1590 91),Z2677,(R (R (R Z4018 u14 14) u78 78) u109 109)⟩,⟨⟨(R Z755 u80 80),(R (R Z5866 u124 124) u126 126),(R Z755 u80 80),(R Z755 u80 80)⟩,(R u68 Z1863 68),(R u57 Z2928 57),(R (R Z4446 u96 96) u114 114)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4766 u14 14) u78 78) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,(R (R Z7277 u64 64) u128 128),Z1110,Z1110⟩,(R (R Z2080 u112 112) u120 120),Z3531⟩,⟨⟨Z281,(R (R (R Z4869 u14 14) u78 78) u112 112),Z281,Z281⟩,⟨Z1405,(R (R Z7795 u64 64) u128 128),Z1405,Z1405⟩,Z2410,Z3801⟩,⟨⟨(R u4 Z566 4),(R (R Z5294 u112 112) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1617,(R u53 Z2735 53),(R (R Z4048 u14 14) u78 78)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z6730 u64 64) u128 128),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1945,(R (R Z3179 u58 58) u64 64),(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4788 u14 14) u78 78) u90 90),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,Z7502,Z1137,Z1137⟩,Z2194,Z3610⟩,⟨⟨(R u4 Z341 4),(R (R (R (R Z4886 u14 14) u78 78) u112 112) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z7851 u64 64) u128 128),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R (R Z2449 u109 109) u112 112),Z3866⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5638 u96 96) u114 114),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,Z1773,(R u53 Z2762 53),Z4146⟩,⟨⟨Z956,(R (R Z6882 u64 64) u128 128),Z956,Z956⟩,Z1976,(R (R Z3263 u123 123) u125 125),(R (R Z4626 u109 109) u114 114)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4821 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1178,Z7633,Z1178,Z1178⟩,Z2248,Z3680⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),(R Z2582 u58 58),(R (R Z3974 u14 14) u78 78)⟩,⟨⟨Z718,(R (R Z5792 u109 109) u120 120),Z718,Z718⟩,(R u4 Z1827 4),(R u117 Z2845 117),(R Z4246 u126 126)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7000 u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2008,Z3380,(R Z4690 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4748 u14 14) u78 78) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1079,Z7146,Z1079,Z1079⟩,Z2033,Z3469⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,(R (R Z7732 u64 64) u128 128),Z1302,Z1302⟩,Z2362,Z3758⟩,⟨⟨(R u91 Z535 91),(R Z5048 u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,Z1594,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z4023 u14 14) u78 78) u112 112)⟩,⟨⟨(R u16 Z768 16),Z6145,(R u16 Z768 16),(R u16 Z768 16)⟩,(R u53 Z1879 53),(R u57 Z3002 57),(R Z4466 u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4773 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1117,(R (R Z7291 u64 64) u128 128),Z1117,Z1117⟩,(R u106 Z2173 106),Z3546⟩,⟨⟨Z304,(R (R (R Z4873 u14 14) u78 78) u124 124),Z304,Z304⟩,⟨(R Z1415 u27 27),(R (R Z7817 u64 64) u128 128),(R Z1415 u27 27),(R Z1415 u27 27)⟩,Z2414,Z3826⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5345 u90 90) u96 96) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,(R Z1628 u64 64),(R u117 Z2741 117),Z4088⟩,⟨⟨Z888,Z6800,Z888,Z888⟩,Z1959,(R Z3183 u58 58),(R Z4542 u124 124)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R (R Z4793 u14 14) u78 78) u90 90) u114 114),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1153,Z7540,Z1153,Z1153⟩,Z2210,Z3620⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120),(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,Z1500,(R u16 Z2458 16),Z3875⟩,⟨⟨Z705,(R (R Z5645 u96 96) u126 126),Z705,Z705⟩,Z1788,(R u53 Z2807 53),(R Z4182 u126 126)⟩,⟨⟨Z970,(R (R Z6900 u64 64) u128 128),Z970,Z970⟩,Z1982,Z3339,(R Z4648 u109 109)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4825 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1182,(R (R Z7651 u64 64) u128 128),Z1182,Z1182⟩,(R Z2266 u42 42),Z3692⟩,⟨⟨(R u65 Z424 65),Z4928,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1553,Z2639,(R (R Z3984 u14 14) u78 78)⟩,⟨⟨Z743,(R Z5813 u120 120),Z743,Z743⟩,(R u4 Z1834 4),(R Z2857 u120 120),(R (R Z4282 u90 90) u109 109)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7026 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2012,Z3386,(R Z4718 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4754 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1090,(R (R Z7172 u64 64) u128 128),Z1090,Z1090⟩,Z2042,Z3475⟩,⟨⟨(R Z250 u14 14),(R (R (R Z4851 u14 14) u78 78) u109 109),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u91 Z1375 91),(R (R Z7758 u64 64) u128 128),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2402,Z3763⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R Z5126 u96 96),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,(R u91 Z1598 91),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z4036 u14 14) u78 78) u120 120)⟩,⟨⟨(R u16 (R Z780 u14 14) 16),(R (R Z6489 u64 64) u128 128),(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,(R u117 Z1907 117),Z3072,(R Z4490 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4778 u14 14) u78 78) u114 114),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1126,(R (R Z7361 u64 64) u128 128),Z1126,Z1126⟩,(R u106 Z2177 106),Z3583⟩,⟨⟨Z329,(R (R (R Z4878 u14 14) u78 78) u109 109),Z329,Z329⟩,⟨Z1461,(R (R Z7832 u64 64) u128 128),Z1461,Z1461⟩,Z2418,Z3830⟩,⟨⟨Z615,(R (R Z5570 u112 112) u126 126),Z615,Z615⟩,(R u65 Z1689 65),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4098 u114 114)⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z6838 u64 64) u128 128),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,Z1965,(R Z3234 u64 64),(R Z4592 u109 109)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R (R Z4797 u14 14) u78 78) u90 90) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1163,Z7567,Z1163,Z1163⟩,Z2224,Z3637⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1505,(R u16 Z2467 16),Z3879⟩,⟨⟨(R u16 Z709 16),(R Z5718 u112 112),(R u16 Z709 16),(R u16 Z709 16)⟩,Z1808,(R u53 Z2817 53),Z4210⟩,⟨⟨(R u4 Z980 4),Z6953,(R u4 Z980 4),(R u4 Z980 4)⟩,Z1990,Z3353,(R (R Z4666 u112 112) u126 126)⟩⟩,⟨⟨⟨Z175,(R (R (R (R Z4830 u14 14) u78 78) u96 96) u109 109),Z175,Z175⟩,⟨Z1197,(R (R Z7672 u64 64) u128 128),Z1197,Z1197⟩,(R (R Z2293 u112 112) u124 124),Z3722⟩,⟨⟨(R Z464 u42 42),(R Z5021 u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,Z1561,(R (R Z2663 u113 113) u123 123),(R (R (R Z3998 u14 14) u78 78) u96 96)⟩,⟨⟨Z747,(R (R Z5829 u109 109) u124 124),Z747,Z747⟩,(R u68 Z1848 68),(R Z2883 u64 64),(R (R Z4303 u90 90) u124 124)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7035 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2020,Z3417,(R (R Z4734 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19688 ok19688)
