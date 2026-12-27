import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s23932 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 17046757502) (lf 155659) (lf 155659)) (node (lf 11611234443) (lf 136353804124246) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434573) (lf 6789122479731647971354) (lf 62127843434573) (lf 62127843434573)) (lf 2072701)) (node (node (lf 7453250302387237781643) (lf 981897974504865820) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1080961229026328744) (lf 1135026961187029076) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 68725718605853) (lf 8560262115688654241824) (lf 68725718605853) (lf 68725718605853)) (lf 3522861)) (node (node (lf 3825410071) (lf 11677630510) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550600218) (lf 7969714092754625363980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15369535652) (lf 3375461)) (node (node (lf 1564815) (lf 1144014369366638646) (lf 1564815) (lf 1564815)) (node (lf 1026930679425286276) (lf 7969687075554907602964) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175194319) (lf 136348368306204))) (node (node (node (lf 1597603) (lf 1080983766262743130) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 126459138850916) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726246480931749908) (lf 8117360110635189665818) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8523817073)) (node (node (lf 11745239183) (lf 1035947767908483100) (lf 11745239183) (lf 11745239183)) (node (lf 64324987297813) (lf 9372081016405773746266) (lf 64324987297813) (lf 64324987297813)) (node (lf 138553499295962) (lf 7010591501604692099110) (lf 138553499295962) (lf 138553499295962)) (lf 3211577)) (node (node (lf 14564139161) (lf 9371981913024715604014) (lf 14564139161) (lf 14564139161)) (node (lf 33539064438813) (lf 846753701128798220) (lf 33539064438813) (lf 33539064438813)) (lf 136905372803303) (lf 3408241)) (node (node (lf 29140078338083) (lf 9371864826031473524794) (lf 29140078338083) (lf 29140078338083)) (node (lf 5973352521) (lf 7010510426915794632724) (lf 5973352521) (lf 5973352521)) (lf 132507192074417) (lf 981880385204600878))) (node (node (node (lf 1368199) (lf 1026920777309929500) (lf 1368199) (lf 1368199)) (node (lf 34637904994319) (lf 9371873843126332932172) (lf 34637904994319) (lf 34637904994319)) (node (lf 66526426882133) (lf 990876586591518746) (lf 66526426882133) (lf 66526426882133)) (lf 3383707)) (node (node (lf 9731956877) (lf 9150422824656682041388) (lf 9731956877) (lf 9731956877)) (node (lf 34638307680295) (lf 5903597691702104670220) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794255) (lf 855780691592855600) (lf 1794255) (lf 1794255)) (lf 3260741)) (node (node (lf 51129505521691) (lf 126455917625396) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564735) (lf 8117243010447808053262) (lf 1564735) (lf 1564735)) (lf 909355) (lf 3391869)) (node (node (lf 6715398561535624495238) (lf 117661435084876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980291) (lf 7969876226739257507860) (lf 13758980291) (lf 13758980291)) (lf 8121131061) (lf 1080963975053443126))) (node (node (node (lf 1646745) (lf 15033171996) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 8043744299713359953998) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12765696388745191309338) (lf 828750297735561248) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3162395)) (node (node (lf 46731190542357) (lf 9371873825534146887724) (lf 46731190542357) (lf 46731190542357)) (node (lf 94300641405253634983526424) (lf 8117234002149041668108) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510223393) (lf 7969849227131725791292) (lf 6510223393) (lf 6510223393)) (lf 3473749)) (node (node (lf 51131384569869) (lf 112162400469046) (lf 51131384569869) (lf 51131384569869)) (node (lf 1597507) (lf 8117423154432903200782) (lf 1597507) (lf 1597507)) (lf 8389501005) (lf 95666437472284)) (node (node (lf 11879653541) (lf 138552290541646) (lf 11879653541) (lf 11879653541)) (node (lf 121509793849485) (lf 747680006884605974) (lf 121509793849485) (lf 121509793849485)) (lf 1761463) (lf 15301910628)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080976069681348684) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758563) (lf 125358956118106) (lf 12550758563) (lf 12550758563)) (node (lf 62127843434513) (lf 7969714100451206758426) (lf 62127843434513) (lf 62127843434513)) (lf 2072796)) (node (node (lf 80999653353768227677749252) (lf 1144027563506122780) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080961228892078224) (lf 1135033558256894036) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 68725987057741) (lf 7010510435711887654948) (lf 68725987057741) (lf 68725987057741)) (lf 3178801)) (node (node (lf 5972893717) (lf 125356003328046) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 6936714439023520940044) (lf 105016045559963) (lf 105016045559963)) (lf 13208364209366475784230) (lf 3359079)) (node (node (lf 53328528777233) (lf 12482936890) (lf 53328528777233) (lf 53328528777233)) (node (lf 56630687948871) (lf 6789122476433113088020) (lf 56630687948871) (lf 56630687948871)) (lf 17114718383) (lf 11543814188))) (node (node (node (lf 303109) (lf 1144050653720461432) (lf 303109) (lf 303109)) (node (lf 103915728511141) (lf 139653278580836) (lf 103915728511141) (lf 103915728511141)) (node (lf 47834326425623) (lf 7969822186842263846938) (lf 47834326425623) (lf 47834326425623)) (lf 8389599329)) (node (node (lf 7600842263877932630150) (lf 1144039658134208540) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447589) (lf 9372026979807314968678) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101288663) (lf 8560118003799113007142) (lf 15101288663) (lf 15101288663)) (lf 3359035)) (node (node (lf 32437539397643) (lf 102266661453876) (lf 32437539397643) (lf 32437539397643)) (node (lf 68723570810925) (lf 7969849200743446724620) (lf 68723570810925) (lf 68723570810925)) (lf 136905372803273) (lf 3391859)) (node (node (lf 88253503491431971867082756) (lf 9371873833230728282170) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 792714903646765076) (lf 15638012103) (lf 15638012103)) (lf 16175186096) (lf 12080021509))) (node (node (node (lf 1187975) (lf 1144014369366392860) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 1135019264605585484) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526963769429) (lf 6125057710773940551712) (lf 66526963769429) (lf 66526963769429)) (lf 3260681)) (node (node (lf 11879456909) (lf 11543412780) (lf 11879456909) (lf 11879456909)) (node (lf 11437260579116744491030) (lf 7969633027961332547596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2089167) (lf 972874282441506864) (lf 2089167) (lf 2089167)) (lf 3490125)) (node (node (lf 33537051025421) (lf 139650057355316) (lf 33537051025421) (lf 33537051025421)) (node (lf 69823216672815) (lf 693632413309550606) (lf 69823216672815) (lf 69823216672815)) (lf 109412288176133264657432618) (lf 3506557)) (node (node (lf 8486322024707295297670) (lf 131955086458956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 990873288056635412) (lf 14698537163) (lf 14698537163)) (lf 7852564565) (lf 13825515598))) (node (node (node (lf 1812045835) (lf 16643981340) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 9371927887421373104206) (lf 1450033) (lf 1450033)) (node (lf 14832853147) (lf 846764696245076000) (lf 14832853147) (lf 14832853147)) (lf 3522845)) (node (node (lf 83572884127876) (lf 98967723868206) (lf 83572884127876) (lf 83572884127876)) (node (lf 136901614280857) (lf 6493947545257412608012) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709823844512) (lf 972880879511273532) (lf 123709823844512) (lf 123709823844512)) (lf 3408215)) (node (node (lf 85837127663781805736230924) (lf 119858981978166) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13624729795) (lf 6124994653782087483412) (lf 13624729795) (lf 13624729795)) (lf 7584211047) (lf 1089564)) (node (node (lf 15637815465) (lf 15033172052) (lf 15637815465) (lf 15637815465)) (node (lf 120960038027404) (lf 6936804516513626652694) (lf 120960038027404) (lf 120960038027404)) (lf 8121032761) (lf 16107217008)))) (node (node (node (node (lf 1138823) (lf 123154228576340) (lf 1138823) (lf 1138823)) (node (lf 24741897609229) (lf 138553095848026) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 7969732114849716273178) (lf 5839167571) (lf 5839167571)) (lf 8523735103)) (node (node (lf 918813498284261508) (lf 126450682986524) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3557187603) (lf 1144052852273938516) (lf 3557187603) (lf 3557187603)) (node (lf 51132995575837) (lf 6936804524210208047140) (lf 51132995575837) (lf 51132995575837)) (lf 3424565)) (node (node (lf 10268893333) (lf 138550143057966) (lf 10268893333) (lf 10268893333)) (node (lf 104466222637210) (lf 792710505600253964) (lf 104466222637210) (lf 104466222637210)) (lf 62129454243941) (lf 3309929)) (node (node (lf 15100813465) (lf 125356808634426) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489772093574) (lf 7969714097152671875092) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 62129856716849) (lf 963864887183458348))) (node (node (node (lf 1351813) (lf 11677319196) (lf 1351813) (lf 1351813)) (node (lf 846773498580123812) (lf 139653412798566) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1540278906820018198) (lf 7969840201240773361690) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 3162371)) (node (node (lf 3288473615) (lf 1144050653250650140) (lf 3288473615) (lf 3288473615)) (node (lf 103366442524836) (lf 972865487086747680) (lf 103366442524836) (lf 103366442524836)) (node (lf 15101255887) (lf 7969849215037097885734) (lf 15101255887) (lf 15101255887)) (lf 3506491)) (node (node (lf 12550627475) (lf 9371783757939645825076) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021045) (lf 1044912086343876620) (lf 139100906021045) (lf 139100906021045)) (lf 9150666052579047833768) (lf 3252619)) (node (node (lf 125906229436579) (lf 9371909862027747311674) (lf 125906229436579) (lf 125906229436579)) (node (lf 1044953874296258756) (lf 7010591491709087449108) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 958515) (lf 98964972666932))) (node (node (node (lf 1187973) (lf 963872580610506780) (lf 1187973) (lf 1187973)) (node (lf 105015240155307) (lf 9150566957436944203852) (lf 105015240155307) (lf 105015240155307)) (node (lf 1008925627905540248) (lf 7969741125347505913888) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3162383)) (node (node (lf 1812111379) (lf 125355869110316) (lf 1812111379) (lf 1812111379)) (node (lf 855785096552431766) (lf 6051198665889813790732) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 6510321753) (lf 8117414170323392626744) (lf 6510321753) (lf 6510321753)) (lf 3440975)) (node (node (lf 33537319477269) (lf 1144013269855010868) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819325111) (lf 8117288046444081840142) (lf 12819325111) (lf 12819325111)) (lf 15973564586) (lf 3441023)) (node (node (lf 3288670245) (lf 13825114190) (lf 3288670245) (lf 3288670245)) (node (lf 8043708269824413548682) (lf 7969687076654419230742) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2040039) (lf 1106004))) (node (node (node (lf 10403029131) (lf 112155823800348) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 9371981930616901648462) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332555817037) (lf 855771895499833376) (lf 53332555817037) (lf 53332555817037)) (lf 3326241)) (node (node (lf 10256632912558071889926) (lf 8264961095818015064110) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1116994424628641944) (lf 693631313797922828) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 57731139018789) (lf 8117459209618201296958) (lf 57731139018789) (lf 57731139018789)) (lf 3359067)) (node (node (lf 1319063) (lf 136351656640566) (lf 1319063) (lf 1319063)) (node (lf 55531042021443) (lf 5903651739295679725588) (lf 55531042021443) (lf 55531042021443)) (lf 8523735143) (lf 8926167068)) (node (node (lf 3020251171) (lf 16643981396) (lf 3020251171) (lf 3020251171)) (node (lf 44535523106831) (lf 7010609507207108591638) (lf 44535523106831) (lf 44535523106831)) (lf 16712016057) (lf 16644087928)))) (node (node (node (node (lf 1335435) (lf 139646903238740) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651620) (lf 131956428636256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933972369429) (lf 8117315074638915878938) (lf 48933972369429) (lf 48933972369429)) (lf 17114718399)) (node (node (lf 43433863553039) (lf 1117010363385823260) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959840787) (lf 9298167939321234718810) (lf 3959840787) (lf 3959840787)) (node (lf 139103322218715) (lf 8117450188125295378468) (lf 139103322218715) (lf 139103322218715)) (lf 3408183)) (node (node (lf 12416393365) (lf 1135002771931168814) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 7010591487311040937996) (lf 1548349) (lf 1548349)) (lf 66528037642341) (lf 3457387)) (node (node (lf 11476967587) (lf 138550948364346) (lf 11476967587) (lf 11476967587)) (node (lf 5436416071) (lf 6936714443421567451156) (lf 5436416071) (lf 5436416071)) (lf 7584161841) (lf 1116987274514333740))) (node (node (node (lf 319495) (lf 12214255644) (lf 319495) (lf 319495)) (node (lf 846773498580074636) (lf 138555109113976) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1761431) (lf 8117423161029972967450) (lf 1761431) (lf 1761431)) (lf 3416479)) (node (node (lf 5435957261) (lf 98967589650476) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 972878682836893752) (lf 1499191) (lf 1499191)) (node (lf 2089185) (lf 8117396151526836600880) (lf 2089185) (lf 2089185)) (lf 3309887)) (node (node (lf 981886983751221386) (lf 117659824472116) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1135011022429913260) (lf 6124985643284297842702) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 893003) (lf 3539321)) (node (node (lf 1368103) (lf 9372026955618059157562) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 8117414150532183326740) (lf 6107553867) (lf 6107553867)) (lf 13651140117477859147826) (lf 1026919680013271092))) (node (node (node (lf 1253521) (lf 13825064988) (lf 1253521) (lf 1253521)) (node (lf 131403519221903) (lf 963883575726997582) (lf 131403519221903) (lf 131403519221903)) (node (lf 1117015867454455960) (lf 7969786161343779700768) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3211543)) (node (node (lf 10134659219) (lf 138550008840236) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 7010429357724455305228) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321697) (lf 972878680488017976) (lf 6510321697) (lf 6510321697)) (lf 3293521)) (node (node (lf 51131384602653) (lf 9371981916323250487348) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819292335) (lf 7010609502809062080526) (lf 12819292335) (lf 12819292335)) (lf 7584194605) (lf 3178881)) (node (node (lf 11342766245) (lf 125358150811726) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 7969714098252183502870) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2089175) (lf 15033171973))) (node (node (node (lf 11476787339) (lf 1117004865827602460) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849681) (lf 1080981565829988436) (lf 132503030849681) (lf 132503030849681)) (node (lf 68725718605909) (lf 972865486348484640) (lf 68725718605909) (lf 68725718605909)) (lf 3375405)) (node (node (lf 7896026202252887867526) (lf 102266258800686) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638576115755) (lf 6789122472035066576908) (lf 34638576115755) (lf 34638576115755)) (node (lf 128108474179749) (lf 8560280146579838173246) (lf 128108474179749) (lf 128108474179749)) (lf 3490139)) (node (node (lf 1269903) (lf 8265060179407863906358) (lf 1269903) (lf 1269903)) (node (lf 97926681079912863791333380) (lf 6936669407425293664276) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 8523735087) (lf 123154228576284)) (node (node (lf 3959775243) (lf 123159664394326) (lf 3959775243) (lf 3959775243)) (node (lf 13893197967) (lf 8117423158830949711894) (lf 13893197967) (lf 13893197967)) (lf 1024123) (lf 16912539772))))) (node (node (node (node (node (lf 286731) (lf 112159112200268) (lf 286731) (lf 286731)) (node (lf 11745452195) (lf 138552827412566) (lf 11745452195) (lf 11745452195)) (node (lf 44535523155985) (lf 6936696432321592819738) (lf 44535523155985) (lf 44535523155985)) (lf 8389566525)) (node (node (lf 1155085) (lf 1080977167783411740) (lf 1155085) (lf 1155085)) (node (lf 8855234388183685070992) (lf 1144034160575987796) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53332555767885) (lf 6494001601647080685604) (lf 53332555767885) (lf 53332555767885)) (lf 3359023)) (node (node (lf 5972893719) (lf 117659421818926) (lf 5972893719) (lf 5972893719)) (node (lf 94905178115550791936065562) (lf 8117288045344570212364) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1892455) (lf 3424613)) (node (node (lf 855771900466610318) (lf 9371927874227233570870) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1026932878448541828) (lf 8117261028144852451348) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16175194287) (lf 139647037456412))) (node (node (node (lf 7158066364012550996100) (lf 1117012563281772634) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915728511147) (lf 131956697071716) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974726248130400518164) (lf 8560081968405024210970) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8523817057)) (node (node (lf 13892722831) (lf 1135026961187029020) (lf 13892722831) (lf 13892722831)) (node (lf 93091568025198314593337380) (lf 9372081019704308629600) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1135030266232520908) (lf 7231952430489609371686) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3227961)) (node (node (lf 1269787) (lf 100067638165556) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 7969840193544191967244) (lf 68723570860077) (lf 68723570860077)) (lf 132506789404873) (lf 3457393)) (node (node (lf 29140078370853) (lf 8412643141396086767674) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094345) (lf 747678907372978196) (lf 7047094345) (lf 7047094345)) (lf 16175186152) (lf 1080959577006932014))) (node (node (node (lf 1630343) (lf 1035927976698888220) (lf 1630343) (lf 1630343)) (node (lf 25841409253391) (lf 963882476215369804) (lf 25841409253391) (lf 25841409253391)) (node (lf 48934106603545) (lf 1044919782925271066) (lf 48934106603545) (lf 48934106603545)) (lf 3178761)) (node (node (lf 10805715087) (lf 9371783753541599313964) (lf 10805715087) (lf 10805715087)) (node (lf 30239992635415) (lf 6124958620587021942796) (lf 30239992635415) (lf 30239992635415)) (node (lf 2089179) (lf 7969849220534656024624) (lf 2089179) (lf 2089179)) (lf 3375437)) (node (node (lf 15944730714125) (lf 131953475846196) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576148527) (lf 5903651735997144842254) (lf 34638576148527) (lf 34638576148527)) (lf 811083) (lf 3416479)) (node (node (lf 8486285992611741450374) (lf 119860458373196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14698520779) (lf 8117450179329202356244) (lf 14698520779) (lf 14698520779)) (lf 8389566565) (lf 12483338298))) (node (node (node (lf 1646761) (lf 15301640220) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 9150548944137946316878) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 104576584816600607743361050) (lf 7969822190140798730272) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3375389)) (node (node (lf 46732801187861) (lf 1144008871808499756) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511308765289616048152) (lf 7010438364923710062604) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101305049) (lf 8117423179721670639676) (lf 15101305049) (lf 15101305049)) (lf 3490133)) (node (node (lf 85837127663781805736280084) (lf 113261912113206) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4765294659) (lf 972855590743834638) (lf 4765294659) (lf 4765294659)) (lf 8389500973) (lf 95666571690012)) (node (node (lf 12416524453) (lf 139651802185806) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 8117315072439892623382) (lf 121509793800333) (lf 121509793800333)) (lf 1144050660230742198) (lf 15301640199)))) (node (node (node (node (lf 1138821) (lf 1117004866700378188) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 126458467762266) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192781) (lf 8117288053041151606810) (lf 62128917192781) (lf 62128917192781)) (lf 2072764)) (node (node (lf 81000834017446539126980612) (lf 117653516222492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1144040757645852756) (lf 3691421747) (lf 3691421747)) (node (lf 53332555702301) (lf 7231916400593078714404) (lf 53332555702301) (lf 53332555702301)) (lf 3244337)) (node (node (lf 3825475609) (lf 126455514972206) (lf 3825475609) (lf 3825475609)) (node (lf 103916399583387) (lf 7010510422517748121612) (lf 103916399583387) (lf 103916399583387)) (lf 131407277777063) (lf 3408231)) (node (node (lf 1297089471455658008) (lf 117660227125306) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 7896134315035445444742) (lf 6936696429023057936404) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040714415) (lf 11543085063))) (node (node (node (lf 565253) (lf 11543085084) (lf 565253) (lf 565253)) (node (lf 97318390243469) (lf 131956831289446) (lf 97318390243469) (lf 97318390243469)) (node (lf 1540279456911474758) (lf 8117396139432208695322) (lf 1540279456911474758) (lf 1540279456911474758)) (lf 8389533793)) (node (node (lf 1187857) (lf 1135033558256893980) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 666609717308719116) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101288655) (lf 7010609516003201613862) (lf 15101288655) (lf 15101288655)) (lf 3391803)) (node (node (lf 50029725442059) (lf 7527109350565335220276) (lf 50029725442059) (lf 50029725442059)) (node (lf 68723570810909) (lf 8117423153333391573004) (lf 68723570810909) (lf 68723570810909)) (lf 136905372803241) (lf 3424627)) (node (node (lf 125905424130211) (lf 1008908577555513402) (lf 125905424130211) (lf 125905424130211)) (node (lf 14564270277) (lf 7969786154746709934100) (lf 14564270277) (lf 14564270277)) (lf 16175136944) (lf 12080685108))) (node (node (node (lf 1253511) (lf 12482723868) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169870) (lf 1144026463994544204) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 136904298930377) (lf 7969732118148251156512) (lf 136904298930377) (lf 136904298930377)) (lf 3293449)) (node (node (lf 11879587985) (lf 117659287601196) (lf 11879587985) (lf 11879587985)) (node (lf 12819308727) (lf 8117206980551277395980) (lf 12819308727) (lf 12819308727)) (node (lf 1144037465285902542) (lf 8560262124484747264048) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3539277)) (node (node (lf 51129237069837) (lf 8043699249423435006004) (lf 51129237069837) (lf 51129237069837)) (node (lf 1432179320012849198) (lf 6493974567954688507918) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 1958091) (lf 3359103)) (node (node (lf 3288670247) (lf 136353133035596) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 1044916484390387732) (lf 13893197963) (lf 13893197963)) (lf 7852564533) (lf 13825531982))) (node (node (node (lf 2885787659) (lf 16912449564) (lf 2885787659) (lf 2885787659)) (node (lf 26941189365777) (lf 8855446074954330406990) (lf 26941189365777) (lf 26941189365777)) (node (lf 120960977551514) (lf 7969840204539308245024) (lf 120960977551514) (lf 120960977551514)) (lf 3178785)) (node (node (lf 98966046916740) (lf 6863008546213539004462) (lf 98966046916740) (lf 98966046916740)) (node (lf 833265998702641304) (lf 6789095450437302304780) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 827491) (lf 990895278289190972) (lf 827491) (lf 827491)) (lf 3424599)) (node (node (lf 12819112091) (lf 123157516910646) (lf 12819112091) (lf 12819112091)) (node (lf 111063963566275) (lf 6789077440436839301140) (lf 111063963566275) (lf 111063963566275)) (lf 8523751535) (lf 1105948)) (node (node (lf 15637881001) (lf 15301640276) (lf 15637881001) (lf 15637881001)) (node (lf 990904631520952460) (lf 828744800177422358) (lf 990904631520952460) (lf 990904631520952460)) (lf 8120901689) (lf 16107044871)))) (node (node (node (node (lf 1204359) (lf 125353251864660) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 139652607492186) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 8117306067439661121562) (lf 6107603027) (lf 6107603027)) (lf 1720444884832075838)) (node (node (lf 918828891447050372) (lf 138546787287068) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3959873587) (lf 9298140915524447191126) (lf 3959873587) (lf 3959873587)) (node (lf 68725718556701) (lf 8117396144929766834212) (lf 68725718556701) (lf 68725718556701)) (lf 3473717)) (node (node (lf 10805780631) (lf 139649654702126) (lf 10805780631) (lf 10805780631)) (node (lf 855787295844155546) (lf 7969786150348663422988) (lf 855787295844155546) (lf 855787295844155546)) (lf 66527500755045) (lf 3359083)) (node (node (lf 15100813457) (lf 126456320278586) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 8117288049742616723476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 62129722695761) (lf 981879285692973100))) (node (node (node (lf 1613957) (lf 12080021532) (lf 1613957) (lf 1613957)) (node (lf 792728653582860428) (lf 136355548954736) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777879) (lf 8117414153830718210074) (lf 1777879) (lf 1777879)) (lf 3195139)) (node (node (lf 5435957263) (lf 1144052852273938460) (lf 5435957263) (lf 5435957263)) (node (lf 103366442524820) (lf 846773493613166640) (lf 103366442524820) (lf 103366442524820)) (node (lf 17114603735) (lf 8117423167627042734118) (lf 17114603735) (lf 17114603735)) (lf 3522875)) (node (node (lf 12550627467) (lf 112162266251316) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021037) (lf 8117540246923703418892) (lf 139100906021037) (lf 139100906021037)) (lf 9150666052578913616040) (lf 3424633)) (node (node (lf 125906229502117) (lf 9371927876426256826426) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 7969822183543728963604) (lf 1663051) (lf 1663051)) (lf 811091) (lf 963869285229969460))) (node (node (node (lf 1253509) (lf 1116994970222805020) (lf 1253509) (lf 1253509)) (node (lf 97318524510351) (lf 9298140910026889052236) (lf 97318524510351) (lf 97318524510351)) (node (lf 1117015867454570648) (lf 8117315077937450762272) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3244303)) (node (node (lf 1812127763) (lf 126455380754476) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 6493920523659648335884) (lf 1515577) (lf 1515577)) (node (lf 53332555800609) (lf 855785089639366712) (lf 53332555800609) (lf 53332555800609)) (lf 3457359)) (node (node (lf 51129505521685) (lf 9371909858729212428340) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819325103) (lf 7969741115451901263886) (lf 12819325103) (lf 12819325103)) (lf 7584194661) (lf 3473791)) (node (node (lf 3825541157) (lf 117661569302606) (lf 3825541157) (lf 3825541157)) (node (lf 59928820162573) (lf 8117261029244364079126) (lf 59928820162573) (lf 59928820162573)) (lf 2040023) (lf 14362386518))) (node (node (node (lf 11476770955) (lf 963882476215304220) (lf 11476770955) (lf 11476770955)) (node (lf 11216124826914660876304) (lf 9372062995410194464846) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 68725987057755) (lf 7969849211738563002400) (lf 68725987057755) (lf 68725987057755)) (lf 3195173)) (node (node (lf 10256777027746147745798) (lf 8855256906177794457646) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1116994424494424216) (lf 7969687071156861091852) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 107598678076773038304280644) (lf 972881979022901310) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391835)) (node (node (lf 1319055) (lf 138550679928886) (lf 1319055) (lf 1319055)) (node (lf 46734412161093) (lf 6051225691885624573972) (lf 46734412161093) (lf 46734412161093)) (lf 7449927759) (lf 117656670355484)) (node (node (lf 3959791659) (lf 16912449620) (lf 3959791659) (lf 3959791659)) (node (lf 12322920481182758551622) (lf 8117414151631694954518) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 16711884985) (lf 16912449541)))) (node (node (node (node (lf 1597579) (lf 981902375437156438) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 136354475212896) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51133264076821) (lf 7010555466210603302938) (lf 51133264076821) (lf 51133264076821)) (lf 8523849849)) (node (node (lf 9961448974183116652550) (lf 1135024762163740700) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 9371972930014716657754) (lf 1482805) (lf 1482805)) (node (lf 139103053766861) (lf 8560172045895129923620) (lf 139103053766861) (lf 139103053766861)) (lf 3424567)) (node (node (lf 14563877013) (lf 9298140893534214635566) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504365) (lf 7969822179145682452492) (lf 33539064504365) (lf 33539064504365)) (lf 108807751488355205353373736) (lf 3506539)) (node (node (lf 11476983971) (lf 139650460008506) (lf 11476983971) (lf 11476983971)) (node (lf 5973286983) (lf 7231862348601457147924) (lf 5973286983) (lf 5973286983)) (lf 62129454063665) (lf 11678031918))) (node (node (node (lf 581639) (lf 918834384642424860) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (node (lf 1777753) (lf 882790194729222170) (lf 1777753) (lf 1777753)) (lf 3449251)) (node (node (lf 3288604689) (lf 100067101294636) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930791) (lf 972881979761164350) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698602703) (lf 7010609521500759752752) (lf 14698602703) (lf 14698602703)) (lf 3350935)) (node (node (lf 18143888236565) (lf 119858847760436) (lf 18143888236565) (lf 18143888236565)) (node (lf 138551150198964) (lf 7010429358823966933006) (lf 138551150198964) (lf 138551150198964)) (lf 892971) (lf 3187075)) (node (node (lf 56628540203047) (lf 9372062984415078187066) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107521091) (lf 855765298430066708) (lf 6107521091) (lf 6107521091)) (lf 8389599349) (lf 1080962875541815348))) (node (node (node (lf 1384593) (lf 688156) (lf 1384593) (lf 1384593)) (node (lf 96218744414351) (lf 981897974504915022) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 8117360113933724549152) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 10403094675) (lf 139649520484396) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 7305577262904345001996) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510288977) (lf 990893079265935416) (lf 6510288977) (lf 6510288977)) (lf 3375445)) (node (node (lf 33537050976269) (lf 9372026952319524274228) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325175) (lf 8117414147233648443406) (lf 17114325175) (lf 17114325175)) (lf 8389501029) (lf 3277185)) (node (node (lf 11879653543) (lf 126457662455886) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939107644646129676) (lf 8117288050842128351254) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 2089143) (lf 15033475168))) (node (node (node (lf 13624270987) (lf 1135019264605519900) (lf 13624270987) (lf 13624270987)) (node (lf 132503030833321) (lf 1135024762163740756) (lf 132503030833321) (lf 132503030833321)) (node (lf 51133398294557) (lf 990879885126402080) (lf 51133398294557) (lf 51133398294557)) (lf 3440941)) (node (node (lf 1253401) (lf 9371783754641110941742) (lf 1253401) (lf 1253401)) (node (lf 34638576115739) (lf 6936696424625011425292) (lf 34638576115739) (lf 34638576115739)) (node (lf 15571132612) (lf 8117459212916736180292) (lf 15571132612) (lf 15571132612)) (lf 3539291)) (node (node (lf 1564827) (lf 9371873831031705026614) (lf 1564827) (lf 1564827)) (node (lf 125907840311491) (lf 7010456383720266088468) (lf 125907840311491) (lf 125907840311491)) (lf 7449731119) (lf 125353251864604)) (node (node (lf 11745468587) (lf 125358687682646) (lf 11745468587) (lf 11745468587)) (node (lf 16040714383) (lf 972859988790345750) (lf 16040714383) (lf 16040714383)) (lf 1040507) (lf 17046683653))))) (node (node (node (node (node (lf 548875) (lf 963882479369502796) (lf 548875) (lf 548875)) (node (lf 12550791339) (lf 139652339056726) (lf 12550791339) (lf 12550791339)) (node (lf 62127843434569) (lf 7010483408616565243930) (lf 62127843434569) (lf 62127843434569)) (lf 8389369917)) (node (node (lf 24740957921293) (lf 1117005965339246620) (lf 24740957921293) (lf 24740957921293)) (node (lf 1080961229026328720) (lf 1135030259721961556) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 68725987057749) (lf 6789149506826970382372) (lf 68725987057749) (lf 68725987057749)) (lf 3457327)) (node (node (lf 2214797333) (lf 119858445107246) (lf 2214797333) (lf 2214797333)) (node (lf 94905178124557991190806554) (lf 6125057699778824273932) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 13208364209916567371846) (lf 3457381)) (node (node (lf 1318945) (lf 112162668904506) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 6051252713483388846100) (lf 1630279) (lf 1630279)) (lf 16040911055) (lf 810742499852582956))) (node (node (node (lf 106501) (lf 1026943869269082208) (lf 106501) (lf 106501)) (node (lf 97318390292621) (lf 136354743648356) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 7010591495007622332442) (lf 1761367) (lf 1761367)) (lf 8523751521)) (node (node (lf 113811198697611) (lf 1135030259721961500) (lf 113811198697611) (lf 113811198697611)) (node (lf 93091568025198314593337364) (lf 9371981942711529554020) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138553297944780) (lf 828753596270444582) (lf 138553297944780) (lf 138553297944780)) (lf 3277113)) (node (node (lf 32437539397651) (lf 8043600170231632674868) (lf 32437539397651) (lf 32437539397651)) (node (lf 68723570860061) (lf 8117414146134136815628) (lf 68723570860061) (lf 68723570860061)) (lf 136905372803301) (lf 3482023)) (node (node (lf 55528357437477) (lf 8855364999165921312826) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 7010555462912068419604) (lf 13490512069) (lf 13490512069)) (lf 132507124957360) (lf 1116988374025961518))) (node (node (node (lf 79791760605869320014184452) (lf 1116992771199516700) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637770743823) (lf 981896874993287244) (lf 34637770743823) (lf 34637770743823)) (node (lf 53332287348809) (lf 8117540254620284813338) (lf 53332287348809) (lf 53332287348809)) (lf 3211529)) (node (node (lf 11879456911) (lf 112161729380396) (lf 11879456911) (lf 11879456911)) (node (lf 34638307581975) (lf 6493893502061884063756) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761487) (lf 8117423173124600873008) (lf 1761487) (lf 1761487)) (lf 3440973)) (node (node (lf 33537051025429) (lf 136351522422836) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823216705591) (lf 6125012664882062114830) (lf 69823216705591) (lf 69823216705591)) (lf 811051) (lf 3441021)) (node (node (lf 8486322021408760414342) (lf 123158993305676) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 8560172037099036901396) (lf 13758980235) (lf 13758980235)) (lf 8389566549) (lf 1080966174076698682))) (node (node (node (lf 7379454317793767374980) (lf 15435874332) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 9371909873022863589454) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12765696388194831515674) (lf 8117396142730743578656) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3473693)) (node (node (lf 83417800140907063963435012) (lf 9150566939844758159404) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136901614297269) (lf 7969669056758351577100) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304993) (lf 8117450201319434911804) (lf 15101304993) (lf 15101304993)) (lf 3539285)) (node (node (lf 85837127663781805736280076) (lf 12214501430) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13356277955) (lf 990869989521752078) (lf 13356277955) (lf 13356277955)) (lf 7315497005) (lf 98964972404764)) (node (node (lf 15637749925) (lf 14362001492) (lf 15637749925) (lf 15637749925)) (node (lf 120960038027460) (lf 7010555464011580047382) (lf 120960038027460) (lf 120960038027460)) (lf 2039929) (lf 15436128358)))) (node (node (node (node (lf 1204357) (lf 1144026464464650316) (lf 1204357) (lf 1204357)) (node (lf 6862972516324592599178) (lf 131956025983066) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553901350691461298454544) (lf 6125057707475405668378) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16980345020)) (node (node (lf 112711552835723) (lf 119852807913500) (lf 112711552835723) (lf 112711552835723)) (node (lf 3959857203) (lf 1144046255204073556) (lf 3959857203) (lf 3959857203)) (node (lf 68725987057693) (lf 8117360116132747804708) (lf 68725987057693) (lf 68725987057693)) (lf 3309873)) (node (node (lf 5972959257) (lf 131953073193006) (lf 5972959257) (lf 5972959257)) (node (lf 105015911211163) (lf 7010555458514021908492) (lf 105015911211163) (lf 105015911211163)) (lf 15503777959) (lf 3424615)) (node (node (lf 1297089471455625232) (lf 119859250413626) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 8486430125394151096454) (lf 7010483405318030360596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1974385) (lf 918828890909671468))) (node (node (node (lf 1155205) (lf 1116987273641295900) (lf 1155205) (lf 1155205)) (node (lf 103915728511117) (lf 136354877866086) (lf 103915728511117) (lf 103915728511117)) (node (lf 1540279456911474710) (lf 7010609509406131847194) (lf 1540279456911474710) (lf 1540279456911474710)) (lf 8121098337)) (node (node (lf 1140973581) (lf 1144040757645852700) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 972854491970469900) (lf 101716973625493) (lf 101716973625493)) (node (lf 17114603739) (lf 8117414160427787976742) (lf 17114603739) (lf 17114603739)) (lf 3440955)) (node (node (lf 50031738724379) (lf 8412553066105004310580) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723570745373) (lf 972854491232206860) (lf 68723570745373) (lf 68723570745373)) (lf 8855486620552901755048) (lf 3473779)) (node (node (lf 99517413499043) (lf 1080966172667183162) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638012101) (lf 8117360107336654782484) (lf 15638012101) (lf 15638012101)) (lf 958563) (lf 12080021511))) (node (node (node (lf 1384583) (lf 918836583665713180) (lf 1384583) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 8265123241897275113548) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 136904298930329) (lf 8117306070738196004896) (lf 136904298930329) (lf 136904298930329)) (lf 3195149)) (node (node (lf 1204243) (lf 119858310889516) (lf 1204243) (lf 1204243)) (node (lf 12416639143) (lf 5682263784414951669772) (lf 12416639143) (lf 12416639143)) (node (lf 1843297) (lf 8560280138883256778800) (lf 1843297) (lf 1843297)) (lf 3359055)) (node (node (lf 51131384569883) (lf 7896134304032744914996) (lf 51131384569883) (lf 51131384569883)) (node (lf 1432213954964701238) (lf 720654011073822734) (lf 1432213954964701238) (lf 1432213954964701238)) (lf 1958059) (lf 3383707)) (node (node (lf 3825541159) (lf 138552156323916) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 8117540251321749930004) (lf 14698504387) (lf 14698504387)) (lf 7852433461) (lf 688133))) (node (node (node (lf 1812062219) (lf 17046683676) (lf 1812062219) (lf 1812062219)) (node (lf 62125695688749) (lf 9298167932724164952142) (lf 62125695688749) (lf 62125695688749)) (node (lf 1810525) (lf 8117414157129253093408) (lf 1810525) (lf 1810525)) (lf 3211553)) (node (node (lf 98966248267908) (lf 100067235512366) (lf 98966248267908) (lf 98966248267908)) (node (lf 1116994424628740264) (lf 6936669403027247153164) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 843875) (lf 8117540273311982485564) (lf 843875) (lf 843875)) (lf 3473751)) (node (node (lf 1319067) (lf 126456051843126) (lf 1319067) (lf 1319067)) (node (lf 1613893) (lf 7010438369321756573716) (lf 1613893) (lf 1613893)) (lf 7584211023) (lf 112159112134684)) (node (node (lf 1400875) (lf 15435874388) (lf 1400875) (lf 1400875)) (node (lf 120960037978252) (lf 7969822184643240591382) (lf 120960037978252) (lf 120960037978252)) (lf 13872496542763149099064) (lf 16107233392)))) (node (node (node (node (lf 1597575) (lf 131950321729620) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 125359358771296) (lf 59926403915789) (lf 59926403915789)) (node (lf 6107619411) (lf 7010510430214329516058) (lf 6107619411) (lf 6107619411)) (lf 2089199)) (node (node (lf 918828891648401540) (lf 139646433132572) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691405331) (lf 9371927891819419615318) (lf 3691405331) (lf 3691405331)) (node (lf 68725718491165) (lf 7010609514903689986084) (lf 68725718491165) (lf 68725718491165)) (lf 3506485)) (node (node (lf 14563877015) (lf 8265069182209072152622) (lf 14563877015) (lf 14563877015)) (node (lf 103366643761306) (lf 8117360102938608271372) (lf 103366643761306) (lf 103366643761306)) (lf 66528037642343) (lf 3391851)) (node (node (lf 123156108083344) (lf 131953878499386) (lf 123156108083344) (lf 123156108083344)) (node (lf 1646665) (lf 6125057704176870785044) (lf 1646665) (lf 1646665)) (lf 7584194609) (lf 1008900883457245228))) (node (node (node (lf 122887) (lf 1026919677798285340) (lf 122887) (lf 122887)) (node (lf 846773498580123788) (lf 138554572243056) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14564384919) (lf 855768596964950042) (lf 14564384919) (lf 14564384919)) (lf 3227907)) (node (node (lf 2214731789) (lf 6715398563727063498796) (lf 2214731789) (lf 2214731789)) (node (lf 101167217803412) (lf 855785090914435128) (lf 101167217803412) (lf 101167217803412)) (node (lf 1843415) (lf 972868784883367974) (lf 1843415) (lf 1843415)) (lf 3162431)) (node (node (lf 14698373275) (lf 113261777895476) (lf 14698373275) (lf 14698373275)) (node (lf 139100905971885) (lf 8560262104693537964044) (lf 139100905971885) (lf 139100905971885)) (lf 909421) (lf 3449251)) (node (node (lf 6641602578041397330052) (lf 9150611983537613340730) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302231115) (lf 7010609506107596963860) (lf 5302231115) (lf 5302231115)) (lf 811059) (lf 981883683739484212))) (node (node (node (lf 1384581) (lf 1144016568389681180) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 9371927886321861476428) (lf 97318524477583) (lf 97318524477583)) (node (lf 1117012018962432152) (lf 7010555469509138186272) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3195157)) (node (node (lf 3422740499) (lf 131952938975276) (lf 3422740499) (lf 3422740499)) (node (lf 31339772813337) (lf 6789068428839538032652) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321745) (lf 7969849224932702535736) (lf 6510321745) (lf 6510321745)) (lf 3244369)) (node (node (lf 33537319477261) (lf 9150566944242804670516) (lf 33537319477261) (lf 33537319477261)) (node (lf 140200551866543) (lf 7010555459613533536270) (lf 140200551866543) (lf 140200551866543)) (lf 8389533805) (lf 3506559)) (node (node (lf 3825606697) (lf 119860592590926) (lf 3825606697) (lf 3825606697)) (node (lf 100344827939109294114947140) (lf 6789122477532624715798) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2039991) (lf 14362402902))) (node (node (node (lf 13624254603) (lf 981896874993221660) (lf 13624254603) (lf 13624254603)) (node (lf 132503030849709) (lf 9372081009808703979598) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332555816989) (lf 8117423164328507850784) (lf 53332555816989) (lf 53332555816989)) (lf 3227943)) (node (node (lf 84023517546404981246148614) (lf 9297978763947629002798) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 8117261023746805940236) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 990896377800818750) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3440987)) (node (node (lf 1564833) (lf 139650191573046) (lf 1564833) (lf 1564833)) (node (lf 55530505183301) (lf 6493947549655459119124) (lf 55530505183301) (lf 55530505183301)) (lf 7449927727) (lf 117656804573212)) (node (node (lf 3020251147) (lf 17046683732) (lf 3020251147) (lf 3020251147)) (node (lf 12322920481182758551566) (lf 855766397941694486) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 136904835801273) (lf 16912523388)))) (node (node (node (node (lf 1335443) (lf 1080981567239487574) (lf 1335443) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 138553498501216) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726248130400632900) (lf 792718202181648410) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523849841)) (node (node (lf 9961593089371192508422) (lf 1144031961552699420) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 29140480991253) (lf 9371981937213971415130) (lf 29140480991253) (lf 29140480991253)) (node (lf 139103322218701) (lf 7010555472807673069606) (lf 139103322218701) (lf 139103322218701)) (lf 3522871)) (node (node (lf 12416458905) (lf 9371927869829187059758) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504349) (lf 8117396131735627300876) (lf 33539064504349) (lf 33539064504349)) (lf 132506789404901) (lf 3539307)) (node (node (lf 93469629776035) (lf 7600977394952135344186) (lf 93469629776035) (lf 93469629776035)) (node (lf 7047028807) (lf 8117306064141126238228) (lf 7047028807) (lf 7047028807)) (lf 7583965233) (lf 918829990421299246))) (node (node (node (lf 1171591) (lf 927841584031383580) (lf 1171591) (lf 1171591)) (node (lf 34637904994343) (lf 139654889193596) (lf 34637904994343) (lf 34637904994343)) (node (lf 53332287348821) (lf 7969876230037792391194) (lf 53332287348821) (lf 53332287348821)) (lf 3514795)) (node (node (lf 5436088337) (lf 8043600165833586163756) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930775) (lf 1044942873944719428) (lf 34638441930775) (lf 34638441930775)) (node (lf 17114554583) (lf 8117414165925346115632) (lf 17114554583) (lf 17114554583)) (lf 3547567)) (node (node (lf 18143888236557) (lf 123157382692916) (lf 18143888236557) (lf 18143888236557)) (node (lf 138551150198956) (lf 7969660050658608447502) (lf 138551150198956) (lf 138551150198956)) (lf 909411) (lf 3219847)) (node (node (lf 88858040197222780681601030) (lf 113263388508236) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107521035) (lf 7969849205141493235732) (lf 6107521035) (lf 6107521035)) (lf 8121131109) (lf 1116991672560844852))) (node (node (node (lf 1646737) (lf 14362001436) (lf 1646737) (lf 1646737)) (node (lf 131403384938639) (lf 1135020364117213262) (lf 131403384938639) (lf 131403384938639)) (node (lf 12765696388745191374922) (lf 8560081971703559094304) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3277079)) (node (node (lf 84672462880915) (lf 8265060173910305767468) (lf 84672462880915) (lf 84672462880915)) (node (lf 11511025036863824265240) (lf 666609716033650700) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287299617) (lf 8117540271112959230008) (lf 53332287299617) (lf 53332287299617)) (lf 3391829)) (node (node (lf 51129237020685) (lf 9372062981116543303732) (lf 51129237020685) (lf 51129237020685)) (node (lf 17114325167) (lf 855761999895183374) (lf 17114325167) (lf 17114325167)) (lf 7315693645) (lf 3342721)) (node (node (lf 12416524455) (lf 131955220676686) (lf 12416524455) (lf 12416524455)) (node (lf 100344827939109294114897932) (lf 6936714444521079078934) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1892567) (lf 15033171975))) (node (node (node (lf 11476885643) (lf 1144026463994478620) (lf 11476885643) (lf 11476885643)) (node (lf 132503030833297) (lf 1144031961552699476) (lf 132503030833297) (lf 132503030833297)) (node (lf 68725718605901) (lf 1044923081460154400) (lf 68725718605901) (lf 68725718605901)) (lf 3457325)) (node (node (lf 1677910037) (lf 112161863598126) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124558541550665770) (lf 7010483400919983849484) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15571132580) (lf 8560262135479863541828) (lf 15571132580) (lf 15571132580)) (lf 3318163)) (node (node (lf 1237135) (lf 1008906378532257846) (lf 1237135) (lf 1237135)) (node (lf 125907840344261) (lf 7231817312605183361044) (lf 125907840344261) (lf 125907840344261)) (lf 16175194343) (lf 126452897726492)) (node (node (lf 11611234467) (lf 126458199326806) (lf 11611234467) (lf 11611234467)) (node (lf 1071970524325265550) (lf 6051252716781923729434) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1007707) (lf 17046741118))))) (node (node (node (node (node (lf 286739) (lf 1026932874152804428) (lf 286739) (lf 286739)) (node (lf 11745452171) (lf 123159932829786) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192783) (lf 720660608143589402) (lf 62128917192783) (lf 62128917192783)) (lf 114852565098911132447113276)) (node (node (lf 42334217805837) (lf 1135020364117164060) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080961229026295952) (lf 1144037459110920276) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332555767837) (lf 6936723459416915230756) (lf 53332555767837) (lf 53332555767837)) (lf 3522863)) (node (node (lf 3825410069) (lf 123156980039726) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559979) (lf 6493992581253686394892) (lf 105016045559979) (lf 105016045559979)) (lf 13208364209916567371814) (lf 3506533)) (node (node (lf 53328528777241) (lf 113262180548666) (lf 53328528777241) (lf 53328528777241)) (node (lf 47834057990211) (lf 6493974571253223391252) (lf 47834057990211) (lf 47834057990211)) (lf 16040911023) (lf 11543085061))) (node (node (node (lf 172037) (lf 1080990363332509798) (lf 172037) (lf 172037)) (node (lf 103915460059277) (lf 138553766936676) (lf 103915460059277) (lf 103915460059277)) (node (lf 48934106488855) (lf 828746999200677914) (lf 48934106488855) (lf 48934106488855)) (lf 8389599345)) (node (node (lf 13892968591) (lf 1144037459110920220) (lf 13892968591) (lf 13892968591)) (node (lf 93091568025196665124454420) (lf 9372026978707803340900) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 138553499295948) (lf 8117396146029278461990) (lf 138553499295948) (lf 138553499295948)) (lf 3309881)) (node (node (lf 50029725442067) (lf 8264961099116549947444) (lf 50029725442067) (lf 50029725442067)) (node (lf 33538661785629) (lf 855760900383555596) (lf 33538661785629) (lf 33538661785629)) (lf 132506789388489) (lf 3359091)) (node (node (lf 55528894341157) (lf 9150512904345811009594) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 7231916391796985692180) (lf 14564270279) (lf 14564270279)) (lf 132507124957360) (lf 1144009971790233646))) (node (node (node (lf 1106053) (lf 1135007169977434140) (lf 1106053) (lf 1106053)) (node (lf 34637770711055) (lf 1008918473160163404) (lf 34637770711055) (lf 34637770711055)) (node (lf 66526963769431) (lf 8560262112390119358490) (lf 66526963769431) (lf 66526963769431)) (lf 3227913)) (node (node (lf 10805715085) (lf 113261241024556) (lf 10805715085) (lf 10805715085)) (node (lf 11437260579666835947558) (lf 7010402336126691033100) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 2089175) (lf 8117450194722365145136) (lf 2089175) (lf 2089175)) (lf 3457357)) (node (node (lf 51129237069845) (lf 138550545711156) (lf 51129237069845) (lf 51129237069845)) (node (lf 69823216705583) (lf 7010456380421731205134) (lf 69823216705583) (lf 69823216705583)) (lf 614443) (lf 3473789)) (node (node (lf 8486322024707362447494) (lf 126457528238156) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13893198019) (lf 972858889278717972) (lf 13893198019) (lf 13893198019)) (lf 8389566517) (lf 13691297868))) (node (node (node (lf 1006739467) (lf 16107044892) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 9298140911126400680014) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853195) (lf 7010609512704666730528) (lf 14832853195) (lf 14832853195)) (lf 3490077)) (node (node (lf 810731505810817156) (lf 8855446056262632734764) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 136901614280873) (lf 5903651734897633214476) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101272225) (lf 8117459208518689669180) (lf 15101272225) (lf 15101272225)) (lf 3359063)) (node (node (lf 85837127663780156267462668) (lf 117659958689846) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624713411) (lf 8117540248023215046670) (lf 13624713411) (lf 13624713411)) (lf 1957999) (lf 100064618266652)) (node (node (lf 12416589993) (lf 14630469716) (lf 12416589993) (lf 12416589993)) (node (lf 112713499443340) (lf 8117360108436166410262) (lf 112713499443340) (lf 112713499443340)) (lf 8121032793) (lf 15436144742)))) (node (node (node (node (lf 1335429) (lf 119855693643860) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 136354072559706) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461164236816) (lf 738675006653104154) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2089087)) (node (node (lf 774698310208405636) (lf 123151745450012) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187619) (lf 1144050653250650196) (lf 3557187619) (lf 3557187619)) (node (lf 68725718556749) (lf 8560081973902582349860) (lf 68725718556749) (lf 68725718556749)) (lf 3375413)) (node (node (lf 5973155865) (lf 136351119769646) (lf 5973155865) (lf 5973155865)) (node (lf 104466222637226) (lf 7231916387398939181068) (lf 104466222637226) (lf 104466222637226)) (lf 1908841) (lf 3457383)) (node (node (lf 10625756950164750401552) (lf 123157785346106) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 8486466154191170060422) (lf 720657309608706068) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7584210993) (lf 94566926155820))) (node (node (node (lf 1220741) (lf 1144008871808172060) (lf 1220741) (lf 1220741)) (node (lf 103915460010125) (lf 138553901154406) (lf 103915460010125) (lf 103915460010125)) (node (lf 12617969311018801217558) (lf 846761397710192666) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 1729450434685173856)) (node (node (lf 2214731791) (lf 1144046255204073500) (lf 2214731791) (lf 2214731791)) (node (lf 103915996881045) (lf 720657310883774484) (lf 103915996881045) (lf 103915996881045)) (node (lf 1843419) (lf 855775194034716710) (lf 1843419) (lf 1843419)) (lf 3473723)) (node (node (lf 10404224881745549475850) (lf 9150422829054728552500) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 103916399665325) (lf 990868890010124300) (lf 103916399665325) (lf 103916399665325)) (lf 9150634525732254580904) (lf 3506547)) (node (node (lf 125905692565667) (lf 1144016568389894202) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638143177) (lf 8560081965106489327636) (lf 15638143177) (lf 15638143177)) (lf 958547) (lf 918833288956182580))) (node (node (node (lf 1646727) (lf 927843783054671900) (lf 1646727) (lf 1646727)) (node (lf 97318524510375) (lf 8486484170782192386124) (lf 97318524510375) (lf 97318524510375)) (node (lf 1117015867454570696) (lf 747685504442744864) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3244301)) (node (node (lf 1543675923) (lf 123156845821996) (lf 1543675923) (lf 1543675923)) (node (lf 12819292327) (lf 5903624713299868942348) (lf 12819292327) (lf 12819292327)) (node (lf 53332555800657) (lf 7010609525898806263864) (lf 53332555800657) (lf 53332555800657)) (lf 3408207)) (node (node (lf 18143888187405) (lf 9371873829932193398836) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309487) (lf 7969714093854136991758) (lf 105015911309487) (lf 105015911309487)) (lf 1663147) (lf 3408255)) (node (node (lf 7046766631) (lf 139651667968076) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 7010456384819777716246) (lf 14698504331) (lf 14698504331)) (lf 2089209) (lf 1089620))) (node (node (node (lf 9597722763) (lf 927853678659469340) (lf 9597722763) (lf 9597722763)) (node (lf 11215841098488869093392) (lf 9371954909019137376334) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332555817045) (lf 7305766425083811184672) (lf 53332555817045) (lf 53332555817045)) (lf 3244321)) (node (node (lf 1237015) (lf 7527091332868290822190) (lf 1237015) (lf 1237015)) (node (lf 1116994424628740248) (lf 7010456379322219577356) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1876069) (lf 8560280145480326545468) (lf 1876069) (lf 1876069)) (lf 3490135)) (node (node (lf 12819112087) (lf 131953610063926) (lf 12819112087) (lf 12819112087)) (node (lf 55530505150531) (lf 8117243013746342936596) (lf 55530505150531) (lf 55530505150531)) (lf 7584210991) (lf 113258757996572)) (node (node (lf 3154485291) (lf 16107044948) (lf 3154485291) (lf 3154485291)) (node (lf 1695823) (lf 8117396137233185439766) (lf 1695823) (lf 1695823)) (lf 16712016089) (lf 16643981317)))) (node (node (node (node (lf 1204363) (lf 136348368306260) (lf 1204363) (lf 1204363)) (node (lf 90671650296583557193433100) (lf 126458870415456) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107586579) (lf 747682205907861530) (lf 6107586579) (lf 6107586579)) (lf 2089151)) (node (node (lf 1171471) (lf 981902372551442460) (lf 1171471) (lf 1171471)) (node (lf 3959840803) (lf 9372062999808240975958) (lf 3959840803) (lf 3959840803)) (node (lf 123709890977997) (lf 8117414159328276348964) (lf 123709890977997) (lf 123709890977997)) (lf 3522869)) (node (node (lf 10805780629) (lf 9298086850338686091310) (lf 10805780629) (lf 10805780629)) (node (lf 104466155389082) (lf 8560081960708442816524) (lf 104466155389082) (lf 104466155389082)) (lf 62129454243881) (lf 3441003)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (node (lf 4899528773) (lf 6493992585651732906004) (lf 4899528773) (lf 4899528773)) (lf 7584161873) (lf 1026915281966759980))) (node (node (node (lf 188423) (lf 1144013269854748700) (lf 188423) (lf 188423)) (node (lf 846771849111306380) (lf 139654083887216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1761479) (lf 7969849208440028119066) (lf 1761479) (lf 1761479)) (lf 3260675)) (node (node (lf 3288473613) (lf 95669054717996) (lf 3288473613) (lf 3288473613)) (node (lf 103366241058964) (lf 972878681226281016) (lf 103366241058964) (lf 103366241058964)) (node (lf 1843407) (lf 7010591507102250238000) (lf 1843407) (lf 1843407)) (lf 3277119)) (node (node (lf 120409073868947) (lf 12080283700) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916332548268) (lf 5903624714399380570126) (lf 103916332548268) (lf 103916332548268)) (lf 893027) (lf 3506553)) (node (node (lf 8412490009117514285188) (lf 9371972912422530613306) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6107537483) (lf 846758099175309332) (lf 6107537483) (lf 6107537483)) (lf 679987) (lf 1008905281503756340))) (node (node (node (lf 1646725) (lf 13690830876) (lf 1646725) (lf 1646725)) (node (lf 131404458762415) (lf 9298167931624653324364) (lf 131404458762415) (lf 131404458762415)) (node (lf 9150593986187843141784) (lf 792721500716531744) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3162391)) (node (node (lf 5570224147) (lf 136350985551916) (lf 5570224147) (lf 5570224147)) (node (lf 66524279136309) (lf 6936642381429482881036) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555735073) (lf 8117423177522647384120) (lf 53332555735073) (lf 53332555735073)) (lf 3260753)) (node (node (lf 51129505521677) (lf 9371927873127721943092) (lf 51129505521677) (lf 51129505521677)) (node (lf 17114325179) (lf 7969786151448175050766) (lf 17114325179) (lf 17114325179)) (lf 7584194637) (lf 3539327)) (node (node (lf 7046897705) (lf 123159127523406) (lf 7046897705) (lf 7046897705)) (node (lf 100344237589254090412032012) (lf 7010483406417541988374) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2089191) (lf 14630821978))) (node (node (node (lf 10403045515) (lf 1035940071326973980) (lf 10403045515) (lf 10403045515)) (node (lf 132503030849705) (lf 981902372551442516) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133398294605) (lf 7969885240535582031904) (lf 51133398294605) (lf 51133398294605)) (lf 3260711)) (node (node (lf 10256777044238889312262) (lf 9371765740242601426990) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638710399003) (lf 6493974566855176880140) (lf 34638710399003) (lf 34638710399003)) (node (lf 107598678076771388835266596) (lf 8117540274411494113342) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473755)) (node (node (lf 1269911) (lf 8043699250522946633782) (lf 1269911) (lf 1269911)) (node (lf 55531042086981) (lf 6789095454835348815892) (lf 55531042086981) (lf 55531042086981)) (lf 8523735119) (lf 119855693643804)) (node (node (lf 3959808043) (lf 119861129461846) (lf 3959808043) (lf 3959808043)) (node (lf 12322920480632667160590) (lf 7969849206241004863510) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 136904768684216) (lf 16912449543)))) (node (node (node (node (lf 1597587) (lf 1026940570734198874) (lf 1597587) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 139653010145376) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102762974726248130400632852) (lf 7969786158045244817434) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523849825)) (node (node (lf 81605370723237347941498886) (lf 1008926169741606940) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 9372026973210245202010) (lf 31339638464533) (lf 31339638464533)) (node (lf 123160135155916) (lf 6936804525309719674918) (lf 123160135155916) (lf 123160135155916)) (lf 3178809)) (node (node (lf 14563942553) (lf 8855446057362144362542) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860085) (lf 7010609501709550452748) (lf 68723570860085) (lf 68723570860085)) (lf 136904835916005) (lf 3285391)) (node (node (lf 1351717) (lf 9150503897146556252218) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 6789149498030877360148) (lf 5436416069) (lf 5436416069)) (lf 111225344864161882050265136) (lf 95666437783598))) (node (node (node (lf 1237127) (lf 963870381587218460) (lf 1237127) (lf 1237127)) (node (lf 26941189316623) (lf 8855365009061525962828) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106603593) (lf 972862187813601306) (lf 48934106603593) (lf 48934106603593)) (lf 3547567)) (node (node (lf 5436219409) (lf 102266124582956) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 5460875833932270125068) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794263) (lf 7305766433879904206896) (lf 1794263) (lf 1794263)) (lf 3195205)) (node (node (lf 33537319477275) (lf 125356405981236) (lf 33537319477275) (lf 33537319477275)) (node (lf 138551150149804) (lf 8117234003248553295886) (lf 138551150149804) (lf 138551150149804)) (lf 909387) (lf 3375485)) (node (node (lf 127005338427555) (lf 13690896460) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893214411) (lf 8117423157731438084116) (lf 13893214411) (lf 13893214411)) (lf 8121131093) (lf 12214902838))) (node (node (node (lf 1384601) (lf 14630469660) (lf 1384601) (lf 1384601)) (node (lf 7010555477762724118670) (lf 1144027563506171982) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12765696388745191374874) (lf 7010591498306157215776) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3293463)) (node (node (lf 29139004465171) (lf 8265069181109560524844) (lf 29139004465171) (lf 29139004465171)) (node (lf 11511308765289750364184) (lf 7969660049559096819724) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6510288929) (lf 7305766440476973973564) (lf 6510288929) (lf 6510288929)) (lf 3424597)) (node (node (lf 51131384569877) (lf 102266795671606) (lf 51131384569877) (lf 51131384569877)) (node (lf 1144019321196298414) (lf 7969849201842958352398) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 7315693613) (lf 94566925828124)) (node (node (lf 15637749927) (lf 136353267253326) (lf 15637749927) (lf 15637749927)) (node (lf 112713566560397) (lf 6936723451720333836310) (lf 112713566560397) (lf 112713566560397)) (lf 1892535) (lf 15033491552))) (node (node (node (lf 13624369291) (lf 113255335444508) (lf 13624369291) (lf 13624369291)) (node (lf 797232803100295312) (lf 1008926169741606996) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 51133398229021) (lf 8117540257918819696672) (lf 51133398229021) (lf 51133398229021)) (lf 3506477)) (node (node (lf 2214797335) (lf 113261375242286) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665754) (lf 720652911562194956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 127558718357668) (lf 990910671452045392) (lf 127558718357668) (lf 127558718357668)) (lf 3514795)) (node (node (lf 1564823) (lf 1135007169977679926) (lf 1564823) (lf 1564823)) (node (lf 918844288368394372) (lf 693635711844433940) (lf 918844288368394372) (lf 918844288368394372)) (lf 17114734831) (lf 131950321729564)) (node (node (lf 12550774955) (lf 131955757547606) (lf 12550774955) (lf 12550774955)) (node (lf 53331750412365) (lf 6493974574551758274586) (lf 53331750412365) (lf 53331750412365)) (lf 1007675) (lf 17046683655))))))
set_option maxRecDepth 524288 in
private def p23932 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x375c19c87e10f561e242ad85c319521efc37887c303e60c8c2e787fd1bde358a378c0331b9a1f842e1855b0bf2081409783190ed23784303873f0e9a1bc41a98317024604d43eb8de31613174c3e94b059a6e05e41334339808e375c2c187f50bf200cc6e6802f005a00c414d85c70fc21e242ad8329034e2c1419c87c317322c2414681f3172a1d34354830302861da25cac4eb0e0219e427a82190a1e09a42d24b058536011c6eb87f50f120ca40198dcd0fc2069c1028b050f7e014c02a82eb172a0cfc0188c910626325415e817717b92e561a98046960b08146eb8dd88d0f1a4c33ec7250cf91986016803307d90c261dc8d06808f1fd40238df10bf200cc6e687e10f361eac2ad85c30af232a409787bf06320d24343418f8b021692097c02f00620ada068cbff170e050c57b40478fea00cc6e68053005e011c007803100aa0a6c2ea81c105d617446f8818f01a21e6c3df87e5069206ec0ba812e831f183c029829b00aa0bac023800f038200bc018835f0f361f0c3df87e5068e06ec09740d180a60a6c02a82eb008e003c0e0802f00621f843cd87bf0fca0d240dd80d1025f32845d0829f191103463df879b0fca06ec2ad82f5008e015400781c10b8e0144017802d006237cc13f87890652069c6418b9518922c14643861f017604140a78309031e3034335806901a219840974df3869215e42fc802d006207fc11b83190d0d342e0fb8d0a9be3173c3fe4def8d521d3439f86071bc21da26f6c2230aa137ae2908de98afa168a6f3c5810b5137962be85a49bc7105422f46d38e4a1b4a343c7690d0e3786016803308da12541f687c69bbf377457d81431805377609d814f15d9376e2ff81f706860bf2382c2a30e0a1c943494dd9869e0cfc1874dd7805a00c46eac27503f608ca6e9c2190e071c0c39a867a9ba315342d44dcf8d0a1aba695cd2b0b7132a6017803119511a0e3a6868299530b9415a4ca380a2015413f4c85806200cc6428ca909e2328a386c70d0e6a1b426e6c52509f5372e39287049b930acc11482b49b8f15c42824dc5821a0632323c7310c8e01126d1c40d1b46011232bc73b0cad370e22680649b830e244e34dad823a36b2394c7430e5216e232ac73d0ca936fe337818c948f11cc5234dbd94fe123c5264a4788fa11e45234dbb9b76295e6de8a5708ee2a126dec46f08e229226ddca9914a6120c5404db9947a0d1c4884db79b6628f234dc7350d3536d62e5872b8e6a1cac2dc46518e7619426d9c999068a25ca6d8c70f0d5d193639e864c9b5f047c6d6c0cb00c936ae29285a29b5314a42d14da79452187c50a4da58db6107a343c6070d0e184a34cc6ab0d31368e32387310da91be620a845f0df21bfc3588755060215043094d178af2345a6d0c22d0679367e13a8d9d8b06098a6cdc30108ca366635986bd0df51bae39a86ea9a6317fc096847f1a61365e35e86b28e1f1c943874d638bfe0d146b14d9580c60a22366c74d0d9935a62768d689b270e242824d1b891615940438d1a9b2305040a98b7a9b1f079c1794d8d810e0ddc1ed4d8b977e054463a4d89875a01926c3cd830629361620a845c8cc31cec33046498c9201126c1c54f08d51a8e39886a28d4f1bf43534d81882a10b2320c6410cf11d062c185a88e331c642a446398c721d026bfc2050aa135f63a686f09af716042d1445386a20c42227c44f00c2114a142c1e904fd0a06142805b0501062e09d818a878f0f2c1e380228a1313b42844d79877e352a6bbc1df03b213f2389c6410e26152233fc6c90dfe19fa31ec63d0df11bce3a186f2826f01fc09b83cd004535d61e283c10045347668e86f29ae70ccc1184d719ada1d42363c7250d8d35be2ac8401076a021c1ec4d59882611dc22e474b814e08141a982628d0f35643a5463f8c7e1a1a6b6c7350e1935ae0fb824885df0bbc2a44d69871214226abc6131aae09226b3c5490dee1c9438c4d6586a20c3a68bc5fd03ee0d1c0968d170c25358e14982fc9ac307dc14983049abf10442154d5d88ba0f64378874d0d85356e3788d598e9a1cfa342c7250d09355e34287250ea535560e085870389192638f8648871b0d941c64d5381960652047c02d045a023a0c5c10501a203940c586550e7a19b26a8c583011e01d410385509a9f065c0db436980860da41df838a9a9b066c1064d4b83fe15426a4c5851a8f0efc2a84d4583aa0b72073c0db0232039a6a1cd3b012235060fd8d3f8786154263ec5990b3a31f269ec22d051134ee016808e8ce71cf43394d37808234da69cc1d90082065c0e24d37838a003c0324d358082076c0e34d338bf21aa435886410c7a1cfc37c845f08c216bc29c86069a630c0c2db84628c77069c193863a9a5f34bc303873f0c821aa439382fd0a8a16e2697c5370a7634b62dc82fd1a571cac39a86ac9a530364075463b89220ddc2e4808709d613dc381863b0cf61b14693cd0d0a8e0f6a692c05908a1348e36485490c7a1c6a690c411087a10aa68fc74d0d51347631c874e9a370ffc68cc3b507b134362b28d0c9a2f343c1804d15833e09a410c4d13878611aa688c37b0045343e3a786ab8e861aaa686c0870439342e14682fc8e2b15243a782ef8e861c52176c2ef00be0bb2684c2930605341e2fe841308f21172682c74d0e95340e1da838907e5340602c805f0511) (q (ReplayFast.packedGroup 6 0x13ca2c2c38f07160da42c24eb3877e3ac62c58e549d5f0f842a84ead822e03a2755c25d1ca93aa632b80f08c6f009405c86369d4f016422b4ea581e2001c0de4ea3823a0652750c54b07d13a7e08f84569d3b153c11840e583a600a401b81010c910226072800101113a6e27e83809d33036c0744e9780e2024274ac3651a16147c1c04e938c36188c50e4e918c5228f2747c9df13ae188c4f14d8980663622746c44708551bf61498bdc80db01b404e46d98dfa1b62745c119056d011602286fd0a353a2620a841115052576744895d0b9a2a3a744c5bf0b822542685c3a51a153a1e195882a9d0b187c51a4e83823603b2147c1ff0625068614781a1054d3a0621e80e30822107a73fc0c7012916162c285509cfb15e43094e7b81c60a9273cc28b1c6d1cf61ff8d1b0e7a1b343614e7386aa39ca73bc32d1bc317146f04e758aba39421a7c34f1ce7081418b4e71876e0f6a737c0e30841247e2bc891e8cc735f43314e6d89d634ba735c3330c1539a617282b29ccf0cc43054e65833e0db42804e6380b203a2681c5791a0522be07188ae9cc3069c2e584f49cbf151c1824e5d89d61caa72dc31f0e6139660fd82349caf07ec1314e5583f61542729c41308bd39461bb84f69c9f06cc15b4e4d83aa0b8a725c3b90af60fda724c62914650f1e1e385509c8f1a2c35182e29c8b150c22e4e398b8e158c71c46dd8dba1ba2721c12d0df138262e38e089c830a2c2e38e36885b11042164e3f8882107271ec5611bc538ee0d984fc9c730ca43034e3789da1caa697c57b1a5d28fe1dc83b7147d38d62a28e0094f310542098a789c670a4c17f4e31818e0f9a717c1dd038d38b628784fc9c5704741784e078822381a714c1b30a01389e02c84589c4b162c2a84e2383fe0c3a710c0731a75387e0d682309c3b17343954e1b9b9613ca70cc63d08bd385e1b2838a9c2b157421e85c90822120c1bb841d07aa384e36386e09c2316f420a84411bfd383e24e86089c1b077c0e04e0b8632182a704c32b0c0d381e220842a86fb0df427d4e058632181a701c20504cd380631e85b89bff0ddc6ae4dfd83ce0baa6fdc26304ca080c0e24df988561bac37a468d8d1a01126fbc205061d37d66f184609be7144c6a8c55d1aa1357623b8d5d0e3d37be3a786f30e3d378e6ad86069bc3158c3034c47985217a46234ddd8cae18da6ecc7530ea21c3c375872f0856143c21d85f69b8f11c41db87249b87107437187069b5b127c3044da9893618226cfc3ff0e79366e36986f69b0b105423e83b708b935ce2098d61877211726aec41d1ab31b7c37a4d57876e11826a8c37709e5350e2ad86069a7b07dc1824d3188221b4636886eb085534be0f787189a170d941c7471f876e1c7a650c03b194134262ff8d9a9a0717ec6ab4c838bfa35725eec5f91a5d1d761db8d308df317fc37c474d805a35423a1c02d1a851cf62b98d028e7717ec641473582a62f72399c1511bb91cc62ff8d0a8e5f13b46e3472d83ce36b2393c5fb1bc51c962fe8d848e470d0c6b0471f8bfa356238bc0c91a790c062ff830089e713ac27940e5804e0392282c4ed0a0906a601481a886f300ac1bc408b804a022a044c025011103d601b80f481e700dc07940f7806e03da078c03701e1026e01a809a813f00d404f409d806a02720dec03903791c262ff8d088a0f13b428346dd8e861b7237fc74d0e2d1b9e3a687088daf1d3437340098e3e0022360c71f0d8119de38f86768d7b1c7c36b46358e6218d233ac7310ce9196e398865a8d3b1af434e46978d7a1a5a340c6bd0d0119a635e86688ddf1bfc37746e38dfe1b8a364c6ff0d91199e37f86668e331c9438c471d8e4a1c8a388c7350e651a4639a86908dbf1cd436f46bb8d761d7237ec6fd0e211ae637e86b88d1b1bf434646338e7a18ca35fc73d0d7d18c639d86308d6b1cec35a45b98e5e16e238dc72d0b711c5e39385b88a931c742a4464b8e361522322c7170a91011632580448c87191402246378c860112004c637001118d631a80088c6718cc00446b38d661af43ab861285fb17fc17e43058bfe0c1217fc5ff05fd0c0e2ff83028c0f17e430346138bf6184a230c5fd08c111962fe846488bb17f422e445f8bfa117a231c5fd08c513d627584f489ef13ac27b463b8aca18ea6aac1fb1b3d353e0208d54811f0324047438d80860e3269bc1ff1ae51d2e2c5874a9a5307646a740e7805e039a0e0c0410381070e02081c2838b01040e241c9808207221c7c043071d0e4e02183928717010c1c5439180860e420e3c041038d06de01881b6812700b40494091805a0242075c02f01d503a601780e8815300f40544ce9805e34a207cc03f01f10256016809481db00bc07641b5806206d21bfc03306fd0e0e0198382870300cc1c04aa18bf22a82318c631001132861cc8da280f701ec2a84c95946a244413688d89923324463484db18d5324627084df19d1322600f801707a1321e2af81a704312a862fe85fb1541320e2ba8612989309f46f34c0d96562efc0a78c749493047c0ca48a38896370a43dc8a310f6292423d8a5297bb04ec0a78af4973328bc1c48a02972b2bf45c6815d18e92a060b684e89147228c248847f1501228e449847711451bc62c08da88d5313b42ba81bb0a0d190613485aa8673190435440478fea17e40198dcd008e) (ReplayFast.packedGroup 6 0x11e47294fb382862c0a452c37711493ec61da87189eff15ec38c4677825a145232ec54f046506f60de86770cb914562098f7e832f065c0e145078ad214542834faf804e00ac2104fad880222927d5c70f1ced13ce2af84f29f53002432e46c98d923e727d3c41d1f4b1b8c2dc4fa389da15cc38c4fa1825a3db46cc83009f3f15cc3894f9d88ee39c27cdc4630a8e0c027ccc4111c7d3d462df8f509f2f162c1e485509d6b0ddc75a4f6d825a3db2331cf6d0cc6059a35cc6b90cbd3cde79b8f6c9f2b1ab47c9c4630a861caa7c8c413025a3e347b64f5189da3d427c7c441083d3e362ff86f50df61cac6cb854506093db623b8f6c9eff0ee42314f0588ee0edc7bf41bf83fa3c120cec203037e06727c5c031005a08e21d6c50109fa0eb41bf4f89877e0fa27c3c5b50e313e16043856504353e0e02f805904fd3e061da83da9eff359c7b64f7d97722c940a78c6c9ef7159438c4f7983ce09fa7bbc15b02ba31b21b3c36707a13dd60ff832f06293dce1978e229ee30ee42324f6f80b6016417843df87be154227bc5c906ee13dc7b6c4131ed52c766158c65027a2c727b5c3b708c508de6de8090846308c403882369ebf11dc7af4f698dfe1c0227bcec509ed3d9e06480949ec3079c1784f5f8b92154c28c841306ee0edc2798ec508c530367af8f6102a63032688c4fb1a2213f27aacf491eaa0dfa7b2c3531bed3d8e28f84fc981b3d840a38bfe972b30345ca815302ae2b627b0cb7502822e1a7afcc5b175a04ec6104f5d9ace118a6cac05d1b293d6e248847b14a93d6611a8f0d1cad22be457895a9eaf104c2ac847b010e10046414d779aee071276bced70a6213ea090c455022a04841684f559e92018c1d681b509f93d4e2ac821a9ea317f420987289e9f0bc415a4f4d80be077407482b49e97099c0628288882f13b41c484170b720b1437784309a2306c46884f498a023b5c0da4f4786a20c5a7a2c2750e951d761028353062d15261db85490e32365c37b875c9e8718f42304f4180e2024a70fc1fd1c3d3cfe2ad85c309e93c160d6819c9dfb07bc6434eed8aba13ac0d381ef064e1c4c33c8d0c9beb144c354447d876e11f46fa4313812601cc189441789da3bf206ac41701a90b8608082e099070edc6414e9581fe3c126aec4131ab937fe2e48dfe8317009c0c54e598526396207ac10301e9142e0ef850a9d0b18947424e87875a3a526c9c3291d0d13e62b98d9283cb079427c4ecd86621832046c3c501193ad62a98eb49cef15cc7664723892639da38bc5ff0e451a260f3871684e302c41388eed0d112236037888c9d73076475c4f01818a3c0277ac0c11de9385e1d28e16871b0e941c64d29806234a279ec58b014e099a72cc1f3068a0bf2293c2751cb10df6293837c9e7704b42304f39866a182a79bcd9906053cd668e86129e6707840da44f9875a13e207ac42701a603d2798c0370206191a797c06300ba09fc2c1828880f703140548f0100f53cb62c583fc9d4f03244494d4780fe01f42a84a858b02351a34cc29305921a6417e4a7f8a8e1504369870f07e6165c28248a5876a0f52132c05d1d4d097e132854d04bd092e2b7824a913f045c74c846a912701c469d488f911e11bc23a84731125080644f8a7f09262a62046c08d04020202447ca85114a11e44474a85890211ec54242e185c23aa6754869e9e57017c02d81949e5300ac1cf86489e4f174c6924435886a113a792c29f05c53c8e23484a09e4300740e08f1f8bbe070a285c50b0386160c29844f989f214ba78ec5d103893c6e09082f09e330eb41c04f1787520e3a78ac0c71a753c4e1d584509e231a9c32f4f0f8a4a1692786c06f01820242785c0db1e053c26006801300c93c1e005801100c93bf6394870b0a113b760f5852e81cf0aac0734dbd80e601d42a84dbb83b23b72446c0c11a7521ee01680c700c921d619a860c90e321c46dd8dbd091312142448a4490e3291c6dd425990f609644388493091e21d2438c259111a12545224259890211e423e887084a7094c12c8550843f073477e4217842e14ec10f4f0583a60af416e4f03823603a2692c05d1a4936fe05d8dbe81ab034c06a8e0108c53c0603c825301511cce3998acd027e2b5a118c231046e03240484eff931e0d144b540cf81fa033c0784efd85760b720d4c5151441001e00381a89df700c401682369df3046c22c4ef787560e02745c11101b203a232ac12d132d190e1768e8b05e1022632386430c9e19540444ef580de02a2779c11701d93bc606d80ea9ddf1444516493f926e24fc1bb89329ddb194404d46c18d821972775c47513cd3ba62a384629dcf356420f4ee5882a117a3b1c27d0b511d863b0876300c93b8e08c80ec9b7f191c6df468d8d1a09ba770c2750b493b7e37d8d9705fd1f8e1dc84608f5b07740e2478b8f5a1e2c0d387e29dbb065c0da4edb819234ea746c4151d193b66104830e9daf14040f284fa9d6b16f475a4ed581920f9a769c51d09f53b460bd83149d9f14842d14e3d9b0a11f471e4ecd89da364a74fc59707e5292674f805d14910c4e03883129d97078413f4ec98aca19f432082189bd314746f44ec78e321c6a762cdcb0ded3b0e27983d50d931b243834ec185161bfa75fc6d307e53af629284fd055a17da75dc19f0a013ae60cb81c09d6f06cc1184eb58a32))) (q (ReplayFast.packedGroup 6 0x12f418c8a17089e27e415284ed0822110455c868e8cb3179409581a310c2399c49e80e3019e25ac16b82ed0cb22ec41998ef31de203ac0768c5f184a005c02c813d1a762c6232cc5e50256068c2838861019e25ac32c893d05da0b5c0718bb11de20c4232ccecd08d20c42283c1a30256033c4b585bf140e104c733893d05ae0a2c430847b01c6141c3478e0b0549141e2fe8d7d1c8a3b020d1c98f019e25ac0d18a1f068a0a4c2ff812b0b7e179432c844f13f210442208abb0e561ab428388608fbb17fc0f983b51ef51f66067896b052617fc2df87d9142e141c356872b09d637a450a45079c16033c4b58345052617fc2df8fb71cb21bfc467868f0a0d1f6670580cf12d60a4c2ff85bf09da38dc37f86ad0d1e1f6232cc659097e281a3ecce59119e141e79c85068cb304ac4c781a30826033c4b58a1f068a0a4c2df85e50cb2113c4fc84411ffe04b443046598c6613144eb4633882615dc309874f0de63f546b9831908da1832283c93d05ae39ea27cc5bf1be5068e4c781a30986281a0d1c0cf12d60a4c20985d7142e3d4437481a2842b06ec28341a3898e13244fc8fc313ad04ae50e812b0c36287a095c4c3140e068c4c785d913f211042088a1d0b7e0854374842b0bae285c1c4812a842b11e437986391a0e3ed429c81231c0a0c420d1c4c3140e033c4b582930bb227e42088a1d0bf216fc2eb8a171c6e1bd4184812b8992275a07dc211042a1c62067c0cf131e0d44067898f0fba1f640d1886108f6104c7fd82b90b7e17947e788cf0bc2113c4fc844109f224f40718327083e1b6c3728d7d0dae1a5c6b981a113ae132450f872708ba36040958127077618cc32c862101e2286407d81011bce03b46c78bb289f3033c27c898e872f157c32543718e5618f42a1846285f3351c09c40cf819e068c20985fd10c224f4096847b063a3fbc22f40cf8bc227e422081a310c211ec09687dd0fb2104c2fe8ffb057216fc1cb84eb0bb6287c39386f70dea1b7c375872b083e10746c08299052e0dc43058319066a1be446782f9019e157c2ef8659142e18cc2b883bd0e311b0623d8e52872f218423d812d13f2104c15c8a150bb6287c39386f70dea19f436f86eb083e10746c0842b06da0e5c1b185011c52067c467832103e6343406786c106f1328619081f30ab23e1a643c55304da3984381c703190d1cde19b860a8347068c2ed83738c42287a0d1c1a31ff2281c1b98ffb131e1cdc48ac3511f9d1cde7fd8861119e13e449e863b1fc2271227cce671ff511ae1e1846a86e717ec2758ffb1432218427c8f39127a038c1468737138a12441b9473790c23ce449e831d05ea126c6a08fd7120e24541a386b30e6113e67fd88610b7e233c19081f31b5218244e2846d06ee17844fc84110882107437082fb9b9619f46a88f850a1e190216dc2d30bd909ae3a786128347401c18c8ffb0b7e1f6450c8861140e285417d898f06660cc42f088cf127a27e407184110882176c50f90051b5218244e2846d010e159420f86e10dca1b8c363867d0e1e19a439b816702460d3c48381ef1a1a3e140cf81a304d613f4280850f0a3a0db42f68a1707ba0b6c27684f91942141217dc8610bfe403c23682fb127a038c14685df142e13b41b9cda50bc227e217dca191ff6176c50f9005201e126c4e2846d10c20c642df85e50bc20cd44fc844f119e104422081f31d8e404407082fb06e53b1e3a987510cfa1b7c6dfcd0d1cca10721b9c9c510c2233c04381f308da1f743ec8ec7120e0d1c18086af0d5a1ac433e86df0cce34347c2841d02ca07441b98dbe9d8f160c7b4846915e50bee17d8907068e184a17dc9c5119e1594430808703e617fc2c183591ed22ca455682fb1d8e13041da89d6a0232714208841f0dc219f43878d0d033e13f4287851d142e130427684f913ad403e3048ffa9b4b16fc20884410dfe3692806c72b20171bd422e4d59883e356422e50098a9e098a801c5fb2005401e3058ffaa00b15c42ef8a16a00713b42b88ec6a003025c1334fff8bfe2aec7c6872b08ca1ab472f4ffb9ff6287228acd670a291c4e2bd83b50e2534b655d8d2c9ffb0c944304f7f87723dfa7fdc61b1ff3176c50f4ff7882616fc146812d063a3fbc23185470a8634ac1814ff58a9a08d27f9c37b06d53e7e2768f9e9fe307dc1814fef851a16fc7f6c6fb0c7a365c18185450b713fae2a987189ed33d9c2d44e518aba3da47284fe98afe1c7c37b8dcb1aa23f9e28785a29eb307ec13a8f589fcb04d43ae4509837614227f1c6f31c893f861e1813508d7126c2354fd58bfe1aac7ea46f9825a11ec37c4fdf83b2070a48ac579122935062c18d409fbb34746b049158aee24526bfc5831afd39562c18e549fb713b41dc8f9e95732ae47604fd9825a34227ebcde70c1a3e2411683369f773eec18b4fd59f6e1ca27e9c51d0b4d38fe1b68e3e9fa30efc1f34e2d833e38b27e7c3331c4503ce6ee80f29f8711047e1415b82b62b9a7e6cf6f1d453f2e1aa8df69f9311bc6b94fc78866113a7e2c0330062140275ac5bf06ee370c75a4dff882637fa7c7c4111f1d3f0e1c4842a885b10442164fc18d8e0f527dfc4ed0ae60ee438c4d158b4e345427e4fbd9b7a024a5eec2930b8a2f727ddc1ff067d3e1e7c383029f7317142fc84111c6d3ede2a285b505f92f762088bdc9f6b) (q (ReplayFast.packedGroup 6 0x121c5018fa708221cac37a8f9509862842696c12b089218b42df85e50bfe36a479c86090c1611b418c8ff9141a217c46684c703e6113c4fb84111a5a24141a18ec709d613b45048de9141534b626389f7052617fc1ae84c90bae34b44ea841714153fe62df8fd788260a4c2ff84c90bae3f5c096845f1fbb1bd437d872b1b2e15143844fd7882621644328fc91c6e1bd21b8cfd304d60dc451e8da914250dc6095846f082616fc13582930bfe28f44368f390c1604b446d831903e61c2435683710d613f4e25c8e0f04d628f27e7c47b0922270a44dca9308f6226a7e1c46f090e217a7d8ca1108f621aa7d3c4ed0bae28ba7cac12d1ca510be01d8037085d3e4e20984111529123e7c98493091e215a241c4870906215a7c9c9cd092221aa19cce3b09fa236c0cf81f30642343419c82fc9c4f01747134f9183e63cda7c3cd970605376e1498dda906f28a476089ce905f20bc79c88369ed709d41af41fd83fa070272fc6ab0de6397a770c5831dc139962c083fc878f16041e3440988120fca01cc039006e0b2272fce5f08c9386e2b08fb08e2f399468646338bfe07cc2ac8718834704b40d144b1896205840ac8afc896331d40aa8b2a84d709ac30d8e1b1422188c50e83451aae1c5c6cb8e330eae280c25886328e2f09ac30d8e1b1aae21ac3108a351b1e1c5c46c89111caf160c7c341a38bfe16fc20981a29c37186c1358623095e28726f7cdef0c252ad67ee8f8e84d709ac305471b8b16395a135c26b1d26186c1358319068a2ad42558e1b156a186c13584ab14220d14435812d0e3638ce6cb87570d6218f420a86130a7e119255ac61b04d60c641a284af156a386e7198d57942204b44354ab58c362ad268cc0870aca346255acd970eae18ce7c789e087a7160c13042ff893227a2135c62304d618cc4f4862104d60c641a2860f0bca0a4c2ff82f50572355c14d82d705da386c42d89e713de04b417f8d970eae3e3c4e88de704ea088c116835f12022a1458c8ab519a615e40fb89bf07a6152270dc29b1f9d355e6ab8f39126d355e18c89e7119239643588e0f0c12216c31e89bf08da04b46ab4ab1825a11fc7b546338c4609ac25789e884d709ac18c85bf0c360d141498e930c6628442098fd50e9e3e3c4f0886b0df21c6e2588a028c6709ac2578e9285f71c6c2f38e1a84d709ac17d85bf068a0a4c3118621019e283470788671f222722135c26b0c4612ac067426b8c660bec2df8319068a0a4c31089dd141a104c1354633895e3e9a17dc3191f2a0cd417d86330b7e3e9c1498d7b1c1e379c304850f04d211b4558885f1056215c20981f31cb20edc2b290030d5e21946e5851d1aa2218a558c34505262ac44668f9111892ac614985ff1cb22ac435686b1138618f4209812d1f2518ce30484991f4d0bee7ca833506323e9c2df86091c1e12647eb8fc31cb21abc358863d1fa615dc31989c30fba2ac417d84ed04d2282475a8a0a9fa726f47b689d49f2b3e9c2f282b905da0c641a2860f05260bd47e78f950b02379c13a822306be2a142a883c91fa60b5c55a8ff70d5a38cc3988831025a24127fbc5bf052617fc348872b1dd2104c42f4fd3927620cc4748933025a07dc79b4f959f2a16fc1a28fd31fae3ba43478d051a3e358c7f7c5410c253f5e42f863310b13f4e49d863312693e5625485bf068a0a4c2ff8f951ac63edc2a086130ea21a4439584111fa53e562df8345052617fc3568d970d221d5c7ca8fd390ba3ba449c4fcf85ea0cda7e1c8cd0c66231a7d3c623025509ae7ea857704d53e6e23d86769f2b1044395853d0c253e3e2bb86129dd316fc1498ee8956307cc5588d8e922f15e448b4f8d83f609827bdcf0d04c12ac619c8f84922f15dc48b418b83162ac2760c4eb06ee3e9a345c68b04dd12f65c681591769044608880f8819f033c095896a854b0c9c0f7826d1f0904ae09584bd06ae3dec25e85bf143e17ec7c78a070826188450c8e67127a0b5c1458f8d0632218407182a50d1e3b0427584ed142a37a450b4f8f943e17ec7bd84bd019e16fc2f288611cce24f417682d70516038c7c68319054a1a3c25f844f13f210442208ab71d813e363058f7b897a04ac7498357143d1f660ff827e897b04ac1a085bf131e17fc14984bd063221843ec8a07082611ec0968f8d1f2a3e6a25ec60b09791f6626187d88dfb07dc190808704da0bf419c8f52897b1f644c7812b068216fc50e886109260c9437e8bdd082627e425e8a068fb3263c09580cf143e0d7c7a88f7b063221847c78a07082618843ec8a189f1f36a44e286211432160c7c78d8f03e61abc33e8f8504d216a27c7c8cf1f0f09d42d442fb9b1e07cc17d86ae9ef7182c7a8ce93143d3bce68f8d62834711ec7c68f9503453ba616b80e3063a0a92763c1f7052616fc208872b0d5a1c5c17e814d028a369275ac57d1fa539162df8f8e94d715ac2bb8a6a807f00fc01e81829c0b00cc01683ea9be7110475a4d8f864239626c0c1bb0d5a1a6c1634c5f88f63fda5d9c7510c2518ce1a282930c65028602d80a11bf52aee3a2873f0e5635f472244178ae6105a55cc6b306091966249832517b9141e12f81df1bf5068e0968ee9060904ae067896b0346141c32c812b143e0d247f289068257179409581a30a0e2184733893d01c6033c4b5828b05ae0bb42df860b0bae) (ReplayFast.packedGroup 6 0xf6a33ac3ff076a38521d3c3a7071d196e06582888c8311fc2b28087190514162408d1489ef3f2407184131dcd13ce14585cd0e5112a600c801d027110360ed819b049e07021bac65b0cea3a921b8c2291b750d8e1168ea685b320dc1bb86c884630ddc54d40cd84620334683423193ea16fc43680cd147a394c4cd8319066233744a4828b01c639ec34786950dc608c450985fd08f6104c37f8e4509da28142ee8a3084630c644fa8e531336033451e8331129216fc4368cdd051639ec34a86e30d261b1c071833311b608c44e784911c8a281425d89e31a3612a450f4231819a36a451e41b381263d041058314834b17f46e384151c01068e19381a2819b21b40668370826f081471240cd8b76394c4cd86910d06273c2b08495019a28c409b88db065a181c3a38dcb0d8e19f40d281ad145220dc4fa41ad810e14740d641a5810e143c0d28a29035b13ec27e836d033e349a0d2c50f010e069427883db0a8e19047c241a5810e190410b41378afa273c24a856110021ff41978f7503fe352c0918231033e06cc0d68a29026e284c27b89f4819b1a0c3488e5313360ae428180cd11b60cbc7ba81ff0462067c0d98d39145236fc2898f3f12261c043738df4819b1a0c4e784950ac239c42668e5313361a442c685bb10021ff43ff87fb065a021c30387470e8a1d246e586c70cfa1c3c38886671a5a278c2c0870b1226033451485131e7e069427983750956284c1db83d905b2368c05e8d8102c90b6616c85ed021a04240b440cd840a021c2c68d7f07660f6c1ec836d073e140427d819f0362143c10b8d0d078e02fc2a081f503e2033420685050daa0d8c31a4d2d8d06273c24a832d010e39c469689f49b03048c3ae4d2d8b76158430387470d8e0ed41ed836d0e7e35f438783771ae628a450984fb0a1e39dc6964d15882a3582341cec30b76394c4cd86831ce11c2e0f78df50d5228a42878d148d07236c19685631cda15342b385810b0615f44f18913146207bc0dd8d810d0616ac28786a90e1618e439189f48d07020c0f782691d4e086c18b867906821a0c1244d819d423b1c24b86071426360439f4e6d91b60cb42b185a30b5239b413c8d7f07860efc3a68a1313c63b1c303873f1afa35cc4fa4e6d83d2143c46d832d0ac617e4489827f01923b1c30387471b961c3c73686a90a9e28c476a851d06da13cc5144ec788da12041f483c3142539b6287870f0d5228c46a4851d0aa2278c51483b31cd93b0e3488e53133639d67b9817b1ee9398603081948d2339c4730894919ba16ec33b828b13ea0cac2fc8e7b08261a3c34886ff0e8a14dc7044e718c52287a730c4810ced394e095826b13e938b623f8e709b7f160c0fd82751ef608d26d8c3b70e3136062fe8fda9aa3053c7bb4aad8b9239d241bc5c91aa11ce62af8e608e0b0edc761425980b614ca0d1c55f1cc2069c382412b84b2068c095442386da3b4a1b8c627146d0a8e3488711054638b42f6412b825609662618258842b376c6d8821486730a4c6c08dda82570dc42df826b1f223b1c7eb8e53025611242438a3d139e0ce466e894901c63ba434a86970dc61ce421185ed06da0ddc28784fb14510ce61358371139e0a4c41b8aad12260d0c6ed83390d5e143c28e870f0d5228c2556cf39106e09ac1b8812b139e236c04381f3090e112412c85bf0bca0a4c2ff85831ed22ab47ee8dbe9ff33e7c3614aad89da2ab451885dd089d36fe39585b90cf61b8c6df483784d60dc40958487089209642df82930bfe20dc7eec411097e2812729c26b04b2394c51e4fd7863a0c844a48a3d1fa73ce446d4f9184b209ac51e8abb019e394e24c86089a5b12a450242599a5a394c31480cf06e2180412c85bf04d60a4c2ff8a1310be270c19284b30ac2181c4fb8745082238dc2eb8a0a9a5b394c149826b0b7e0dc4696886d139e0c9471a4e539f22394c5084f9186e236b425c8f909ca716fc14985ff08263f4c7eb847b025a3f747294fd79f2221ac1b886090972127a7e9c31908263e442df82930bfe3f4c7eb8c5f1eda0c8437a85d71c6e3fde4a08a2f1e72234a7ebc60b10d53f4e1b885ff1fa6317c19088c506e2273479c89329fa70dc442b4e35882617fc0968f6d1c6a3cda7c8cfd706e209ac1498a13147a273c7e989491e7221b40968f9111b53f5e13583191a0f182c51e4cdd85ae252217dc5bf09d63b041bb855d05f52aee3168a36956f104c23c8abb0c0e14dc29c872b0dea341a1b8ccdd06e20b5c14d85e5052617fc15c82ed1fee3f5c0958449098e113c55b84c310be27dc07184871b493fde2f2837105360ae41768cdd05ae17fc22d8c5f1fae04ac224846f098e113c55b8ff709921bd46b988589faf12e466ec1a319b93e9e1f483ed1d420f0478c85a299bb3e9c1b882d7053609ac2f282b905da3f5c0958449142628f4436849b097e121c2278cdc9faf3e9c13586769fa717fc62f886c9f4f17fc1b88c5f1d8f09ac43643719d8e34b41b88fa71d8e130c49d4fa786e216fc7638fa7025611bc4a38e0b1fad3e9e25c8ec786e209ac4a4437186e218a406784b9034534b631484b9019d068e31480cf04d621b40d18677895e284a0d1c26b0c4e28dc31480cf09260a4c0d18343122612dc2c189e30b5219dc13a863d11b61d24391437186e23f4c09585bf052617fc696886b098e)))) (q (q (ReplayFast.packedGroup 6 0x1f6c3c48e0f1abe32a43e387c30f7e37d43b482930df90e5e2c6804100a20154143412f8c4a014c028802d0062015402b8397025e3e2c69b823306321f6c3e181ed0ed2383c30483470f9e1f1c24c8fa10fad04be7e28625005e00cc09787850f2a383c2a985cb0f1e1d7c3c680e309220ddc5e18ba7093216642ce87050f250e5e7e2802f006209b41cb88250f6e069c5cb84f710210e5e7e2802d0066383c1cb8771034e1ec43b28b0f0f5d1dc6017802d0f721dec409880701c6021c5694397805e00b40188033160e322c5cb8397010e1dc43bd4397872e200a3b8c377010e1dc227fc031006613fa695c04100a200b4018805503fe32661438232970b038c7224b7d8b8a34aa584c3471cb51eee300861b1f62011c3f84797851636d23bcc4790b8a15846f1871e89ef038c3bc43978eda038c3d743558efe038c3dd412f9f8a1e5a020cb0506aa00bc006800b0066368c7e287e1025e1e246eb80411e721fa43b487c30f56182431280e30fb6383c24c87c70fae04e41bb8b7c825f2c146d18fc50fc217241aa805300a200bc0168031006604bc3e383eb1c1e1f5c3ed846f032a1da47e887c90aee3f241dc863d072e1f0c6af87ab034e038c5c284f6825f04bc5848c990f7d04be7e287e1160a0c643b4863b025e1eaa64ccb051f8a1f8464c8ca91efd2c267c887c303e62c147e287e10b9213ac64c835519ba10445844f91960a368c7e287e11abe3dfe3d5863b0ed1368e64c83550fea011c7d84b7d825a2df26c6c5651b1932661aa8f910fea32646d187f087d700b401983ea9b471f1c1aa8e0f1efd0fae1e1849b07d532663fa8b0519321fc47e287e11b461f5a64cc60906aa12647d94bc3805e00c4019903106ee32645e181a701c61d7a818c02f005a1e5c3bd808701c62b827d9cf7f0fe120863dc85190f75207e4108519103d36d62758db49be32e445808143181111f62b0847c86ab37c41aa4edf9dbe117a77dcb931f66302a5eec49317b92c3e1bb8087161d357e198812e86ab0d543fe48ab95ae2e2c09e8b7886ab0d544558b0580a6014402a80570f9d22ae3f887c30bb604ac3df47038712357a1aac7fd1ce61ff42ed8355040a1c0a020c33300811c0e2c4805300a2015402b85d716090c6e39c831b0e0501060fd8efa807b010401e854f0a96099a450c1310eb9223e1128e208403223c100489b928e186c4a2430585260c120dec1bd01e119261ce8648912322ac44884791141225e44d849308f2225a817c04b032940b626d8a1a84e3019c13846078646181a210c411084140ae2728194a053354c2d44a5788ea21aa523ca4714ad3f767428fdc94a7122c2468a52a04f11b43045015822e031c0ca4aa7845e2232551c5550ab62a9a548c1df03892a1e030806305e10bae030806305d522ce80a8a36914f2a1c44a88b3090a229a543ca91150e124c5514a91891a121c54849819302394c5475017946e405c50f502585563b8a066c0cd147537fe4cd8dff1479408e13c85a8a043032c751501f93360d0c4ba501d8192406e7838d3aa033029c7964a7183be070a2b4c5690ada29c280bc62b147914b602e805b0a594056489826d11b53d3e3168f4ea02707840db5007a00e286a457c8af1519321e0f78c8699ff404c27084df19fd404e63f84db18f540462a685a4a01f28f451b862714752a6e30d8a9aa00f033c5434e938c464012748ce911ea2286a748ce911472187c51d4e919d263a42802c0cf13d1400e10581331e8d40061db83b91379145627685730a293ffe0658f788d27313462d821316051a4634886929ff73f0c42d8eeb9dd627a27e1cfc310c211ec5034b8589be2e127f5c90504da23327eeca190c3a28727edc52509f93eee7dd83109f6318743f44f918c361fc27bfc623019e20427bdc48709ed3dde7e287e08e1b367c3868e769ee314a4295806480871604021803d077e0ff23e8c51f13251f3e3e787d100c93d3e3128a3a9c0b153c7024f3f837240026e7c5751b9d3cd62b1832d0c0d397e1a28bdc9c670ee468a8d9b07ed0c1620a8e331cbe0c143a78fee9dd310547b84e1d8a3a13f22b7c4131c390f762758fea87af0f7429c83d6849315bc35481bb0b320922773c3230ac607cc3588749090204b430385b106050e5e27585ff03e60e5a325c4eb0aba0ed43254dcf8686376c0dd8dcf0491077675c81c103ba0ac2763c209062d3b0e6de808e9adb0f046bf4d69856e0acc0f18e2a9a7b15cc6b446cf892a158470446458b6e0d1c3598d3c85df15cc1c484ed0c8a0bbc6b686cf1d3f3a7c73b40cd819a25d2752c055006200bc0298f4e9d4314642898a2a9ce339c44b74e7b931604ac4b34e7182562652736c999025625ca712c57f0b4536062758d809c2b089476d4dff864a21b228ac3b90a2937d61a3834912bd36fe04382d893571294592497d935609ac4be4da38e3e37fc37b85e71b9620da6c0c55f1a5d08462a382109a5b07dc7bf4d2b861211e46f14d078a5e16aa20ec4110839340e209837708ee108220ec43d08391c662fd8577076a1c643a986128ccb1b1c3324cdd8bf60a4c6958d6295371874519470b8246119237fc62b14351b9e1348d028dab160c69f46c9826a3dd234acf350e4d1a4e4f9885b0902279a348cfb1092611e442f468f80c2017c29685f68d0714942d542118422) (q (ReplayFast.packedGroup 6 0x1dc2343c5b706050a9e153868704391e26012802b1f011d9608082bd0eca3c446a24785948e1c1454c400b80163dc21e3c00b078d1e060058d108eff002c451477b801636ba396c00b0e591dde0058d748047002c0114065801601923b9c5790d291dc60dd876884e70404723827287a301fc1e8476d8b86350a3b4cd3d1ae23e3a0efc1c71c5e077c2fb4765820203c23b0c5f9156d15be2fe856e8abb157445242118a760842067c0cf12f91d7e2fe8d2c8e770c947eb4419890e1062028c40100a10c6e0f9831a8c0f158c303470588ea294a322c5790c891ae62df8f988d17172468142d98aba0b6219cc34306710f2e3118aba801f0f2c0074663818e3a8a2d2c119023617da2a9c5c91d8114ce2ff8ca08a4711fc331451383b23d3206ac5fd01a910262b684088a0711ec7ca44ff8bf2386a27bc5fd18bd12ce2ab8fac86e30abc1b8447784563a9a097c12f065a0cac45c441b8a8e15142fe84130ade402a20cc5cd1d010fee38f8ec5106d0fe66e38d9b1b3d0fae13a888c86ab35ec6f381e90b020efc7c480c91af235fc13f432982363be4143c5d308a10a0e1fd83f90aa1070e05d823d0d1608f40e58374825f364c41940a581e21ae41a540818aca04b40f98f0480af0e247464055814e162c1a98e0280a733c45b083f119e901461da856d07e5011e2ac81ef04da0862020c01b003e04e2016c32f0561003e10380a5010100362be85230b45002e09787fd0016173c2ed8ea480170104005850f09fe003c00685cf0059002e3d5800f00161fd4020878906523f1414140418082014402a800f050e002c695833b1f1500ce1368efc806318ac724400f8f5604bc3fe805500a6011c17980310066003c28087e0801f1fc4007805500ae13bc2eb852e801f13fc3f083eb00821e6c00780550a06070c2ed87bf05ae0d52023c00b008d0d560dd8c84805f00bc26d84df171d00be5e384e11721002e005860a805b015402b853300821e6c3f087ab0f121fc43f485190059002e005802f06621f0a005c319001a0104005850f06aa1e6c3df8ddb0d5e1c3c35483eb8bae1f921aac041005e0cd4651800d1f8a015402b8ca90a6608562bf85a8801700bc0208335194600343af87e9005e002c654800d066a175c198831900821e6c3c4826d06a9002e006802f00820cd4651875f0015068e0a7813b15d100be00685db005d002e00587e8805f00342eb81a300aa00bc18c800d1f8a015c29782150afe1694134835580821e6c3f287c30f7e0bee0fb8dce842b068c017831900820bec3f8879b0fca1f0c10a87be85f71f1451987c102562052005c00b0fe218b43ed41a3801a176c199802f1f8a0bec3f887e10fca1da43d587bf0f121704289828b05ae068a17dc5d700190a0e020879b0fc21eac3c48c870fd100be2e7800c805b0104028803100aa083c13681a70506323a006c12f0ff9002e09787fd0b9e3ddc7e2804100a6014402a805700161e943b0800d0a6600b4707879c805b010400687a3025e1e9c25687a10f3e14642a9802f00663d7c16c837702862f12006c041025e1e9c25687a10b7a13dc3ce8fe90f3d002e097800b105212b4411800d09ee202c40b85c91fd10036005812f105212b441187811f8a00bc019805500ae28cc2998553102e172423d800d1e721ef4071802d10160ddc1db8d03178a1b842cb8fc0805b0104028802d0062015424e8e05193100360058781025e20a425688231466205c23d805500ae3f14299804100a200c401982830f3209b4006880b093a0fac66384f1191900360168033161d002e582812f0ffa383c00583770f8d002e17d8f3900aa002c02b8fc50a66383c2568053006612cc22a800d103e1dec40d400d882600343bf876d0ee611dc6f9400d80ae014c22a800d0882207440287910aa614646df400d80aa015c7e28533006633f42eb835480173ce4256804100a60034005803300ae16342598e670c121da43eb87d3194611543e181390e0a11040968c3c85f716f47e2877106ee0bec7f484ad0e761dda17dc4b305f50d5628c8513104d0bee02a80570a660ddc029802f006611543c282fb0a320d543b2881c85f70ddc0178031006633f45e28c9b157a106420d829d05f51e1601988210f661dee2208cfc8ee313dc3e3473b8e76014c017803300ae12b425987b508aa206c071876588822f0239dc12f103212b440745498bfa1522382c49d1f8a015402b873b0bae14bc382875f8afe169239dc12f101a0ddc40c4705902a0ddc40443eb805e00b458b8baf02ba3332097c7bb0fea17ec020805300a200b4019805500ae3f143cd87e10af213ac382878903de157c09787c707d63f4427b87cf0fae1f243ed87138772359c7e4412f9f8a04bc3f087050f12157c020879b03de328c27587e90bf6014c028805500ae379c3e787c90e261c0441b850f0b551c1639d87db1f8a1f8438287c70aba13ac020879b0af217ec3058e6b0c120c643e184990ed207dc2a487d68e7704bc79c87ab0fd201043cd86230fe2182c73583191bd61f0c3f283470e62365c3ab873a8e0b01043cd805300a200b4019805500ae0fac7e887cf0fae1f2420983b90c1639ac18c87c30ed21bf61a381f71fb1198623d8d7289ef1274330412f80821e6c3dd812f0fe90e5e5d28b0d029e3152097c6250c420e5c0978f390fe2) (ReplayFast.packedGroup 6 0x4f457040698e6601a4414815b16e12dd60d18b7496ef2bac0a78b7697c3055c0a08aec978b055457a4b9b960605246054b8798b62e6c5c34233855e08ca5e1caff0292301a112c2250aa12ede5db813b185d2f065e28bc117862b3c0b08b92978b2f140aa815102b22b825e2cf7d02a6055c56b4bc382be35445814bc195f635445c54baf89860be25d3c14315fd2b2e0a7815315952e6e0ae8af6972f2e5c46b42d985b224225cbc8bb1ca622fa5a5c401139515a62b585688b1316246fd447188e228425a1c40713bd2d065f48ccf058a327a59ccb9913c114660f08f4b050106a628c81a914492cc6203840b13792c5e58b8cd317ea0afc6574b17962e2fac15d8be0962f0af41628ca496230af41628ca6961f132477a45198a323bba523c0bf148d2c1e01a8b40960b138426f8cc8957b189c2e78ab68d43034c3504597962e165c58840ad957a2d2c0568af695df315c2cb8c5c95a32ebc2cb8ba8958b07840f382b4957b02d40578ac49533264c4c38e7713151bfe1d784568c4f2a6431386fe9577163455d48f991f21f7a55dd00f1536188451c4ab78b1a2ab67ee9016953328743168a3894a710044eb426f9c8e09ba523c0b1169925f669c82b691f318ac3fc4649816202dc560403b8076192246fc8cf04da241a455c23d04822ce2452c59d16611d960698764914716745e548378f6e244a350c2bd05c11a7e5808149181119ce3398cb903a2324a339c1d303aa323232bc1d31e4903c60ed81c0800f074c15e8e950d3e1a8432b8673000e03c241ac41306e91cce03481550e6520a60a28149159d01a66ef88aa800308fc000406780d2019c5a14827898e2172412c85708e2217a411c8610c5621aa410c8690c5a218240fc0f90305207620a8df91a29206e2e68e6e903311e47da8d5b1bc1205e0cc81b4902b01dc03e82628113009c044411f823e1142409c4010c81106e146841b1011204627581a71ca11a3e741868e901f11a40c1480d9f5203c23f0c58b0fc1202e2e485cd1069202609683031b321c9a380cb7b180a053c57743d7882a1ebc37b86c70cfa0f5a177ca7f05dd19e62878faa87af021c2ac8c831c5a16741b68ebb042d08461bb87010cf21b0c41b83d70422166c7a9480798ea2efc09d8c38900b04b476f4803969a313c11f8c568ffb060c05384ca8feb30fc2708c088fe3102c32047e9965a138458047d388161f4a3f2c143027a2e322c8c3450f4102f605e8c6309b6318205ec4e109be336205cc0b915ba02f456740b9817202d45c74533810e15640f983b71eda04b437b86fb0d8e19f46cb83d91f0a164429947e1814e37ea3edc4111f4a10823d0c12d063a3d0c3d0468f9dc603b42e8868e8faf0d2441847d38802237a3e7c7cf0b3a166462147cf983a165c6114549864215223e4c12d0fc51f1e09683748f8b1f1426f84e119e51f1663984db18e11f0e7838f0902711f06031805f08a115260f985650a911efe3a887aa8d0f1aac379812d095a117c2a386868f7b17347bd47bb8ade1bd2180c1f7068e0c02284c5750a111ee61bb8dc31559148e07180870a451c1e2fe8f5c8d171524318c5b51e6d0a5614a863083fb07ec0fe439b83ce078c11c40f5806e03d41cd8ddc895b11d479d42d98f721a2c25689050d1613bc16c8e0f11f91a2e316890685b3242448085191ebe20dc16c87070dc61a2c0a188308f731884489453d8a7e14f480647b79bea23b41a288f886eb386419941bd8dee1bec001cd970a6500060e583750ca6026c000800303791ed608d8f128f670b1421847b1868e39f23d7c3b708fe11723d2c1e105610cce30f8332886f174451743338f4a174419984368f4b1e94199c3330c111e8609687a086671ebc3d88deb06661d543d589ec8f630ccc31289ee8f431d5435887a08f5f0ccc3d3c62313e11e96266860f1d2110de3aa87ab145d0cce3d28755086e0ccc31289950f56189451587b11cfa2432199c437066618940968866886f0ccc3aa86230f5610dc3d9812d0f4e17444344437886e0ccc09187550c46133422d849f09421d743d780c48f671d5431187ab132637ac4cb4437886e1894209846d0f6d10de19987550c461eac21b87a71bd6195443447a7932604b44324437882611b43aa87ab0f4e1ec421b47a78eaa104c23686230f561ebc21bcab513b50cce266845b09421d543d2845b08da1e9c3d987b9099a127c3128623066610dc3d7cdeb0f5d10de2e88a3286671d5431287ab14561ed44ed80c5866616041df8d7b1bce07a413f80c50f3a10dc1fe47b988b6133424f86250f5608143d88a2b150a1ec423687ab13b61ed62098ab48f631ed43d88205082611b431284cd08b61edc6a4849e8f6f2ad44ee47b58c4a188c5198205082611b4266845b0c1e127c55a8a851d1d1ece3aa86230c4a265c3d589931bd626523d8c5871d9d1ebe73e890e8f5715c430947a78eaa1ac43d083190f4b133422d87a38c1612823d0cfef060107660ec81968f3f15f42a84717810e1b1c33e871707ad1e761df8ed5018a342c1fe479b8aca19f436380871a4d1e662fe8db08f2b024c04a80171cc500ae01280290056009c5ce8ad107c62e6a3c9c4190b9a10447d247918a4a38ea332c66502cd06460c8819300c91e3e2928d7a8f1b17e42098e0106110b0e37584111f720b0c21847718692))) (q (q (ReplayFast.packedGroup 6 0x6d211cc39b04720ab41794b6589be2d92630ce871fa12fb60cc901297ab274421e89d296cf182474843cb9e9e0f2a2d3cff50b4d2d9626d8c0696af119c2608f010aa12d4e2708cc891cf138461f488780e2221a46ec0db00451f4e46e87d311cd2a2657d814b180512f60af84bc821f040c0878bd4815f02bc62c8b4f18c62f640008c5094f7042c07f8bec847b090411e8b5294bb2d9c5b284dd16a1096602e82588a7b29ec63084cf09a631c205dc53d160502be52e80bb015e2d5a52ecc5901622d3a4bfc10117b1246652e897f123129ee6308cf309ae31ca4bfca7b12fe1dc45444c6199ee33d426e8c7498bf055c6334375882a0dd2522c62513fd2096522882488931ccc4f2844914013176312894297d30c7449a4aa193fe1894502448b890e122c4df40638c1a018a399c447087a27c2031c063155912162428cfe863f2874430832d119d018e18f8aa100c518e650e8861065624f20d7c1af1fb50d5610186d480c70d5418f8a1d18ba2fa474889f90982275c31c85d1142e0e246738e1707260e446728dcd0042018c2948a15036e1cca31cca1f131e33b42608639068e241c2c183411a823d6231cc9d713f2338c7c7817f0e9e2fcc31c84270eda339c50a8e171b9931761aa8a1d10c2124c4f44be9943a3ff44c74b2785d22c9a097c12f10d62364193894686470c8c5f488bf065a2662191c84b10560c8c4354b4586be060a550c1351b0d1eae2d385211a710d561aa8cfe8a7b1374597448589aa13642688c7886ab0d54246848713e50d56242886a863f2ab429e8355063e3a444fc8a07143e28744e28d850c7a1d542ea85d112d6285c3d58341069237dc483453d8a7a33fa52bc19f1fb514f61008a570c0a28f4742839f06ab0c7c1aa84ca863f14f418f89988c0718f4199431f863e14f43018aa11422280c6ff8e911aae2cee2ea83048c070c7c29e860294af134426c8c6a8c07295c50843059b660c144b9453d863e14f430f899a8a7b14f43018aa199da137c6364603864a187c436453d88e6187c509431f9d220c7c4fc8a07131e287c10085d5110a390c430431f9d2217541008ab7063e2a844fc8a07131e287c50e8a1912d6221420a860306460a4c29e88cf0c261e443a88e5d1b4d0c7e50e898f063e24f2238c47114652b2e4ca812d14192b0e5658b50915703344c6896904d6283a452cbbf1872050c59544898912229411e8241158522964528ac6891312240a188ab047a09045a248ab968e08fc60a448991562e8411f8b3a88e339c44f743cb879628ca1cfc47108e612221ccc399073e33ea62ac11b07561162018c0311469313e2098d5884f309dc13c8064987b09ec13e8064986b0d144b74c238a9616a260bc36d1b992c9e173806494eb038c49f4a6f932a0d1c4864271848209c2536cd0f0f61221677f8a1e878b0f14054425784ae18ac3128a7484af29bc30e8a6c84a3094412b8550909f30d45938143177520f64448885109e09ac41e4b378ba62cda41bc7b7203e20da5d1cba30276305a5f5c1430f9d12ee25d849e97c7401450d4ba98922363241ac46f10692e9e2fe8fbe8caf041c32b47858b06408a03cc0790f09291e05d8a4687830f047f941ad8aca06b228ac5fd0a2921fe6de887e966f131c59b4b8b90d218844364b838b1a22cc31288de819f286c0679006966f3d3c598ca1b1d26401a522c4750916121c5224ac19582057459b448390c2120c42d4ad3857a0aec5f148a5847e2c2a43fc1a31a7520a62c590091e5911e623c887f0926120452d478584b635320acc785105205645c9813f170505660ac814d16e120a63c28ba902a220a23c2c785171605645dc4785975231b409d8c3282c31e1456981608e6b2cc4452415b82b61cd45d38ae702ba2dc25d3c14b028e2b3a5bbc86d15a318944304a67828e2b42443c0db0271220619e833b045e0ad243fc47914ba11ec533447990fe221c23c88808c93182419d40ad8c9202b256acb77027a04ec56a40d195ba16740684add95ba2dfc59f8c0695bb2e9c59f813d15b92e9e5d38b8e97d30c8419288d897970eac1f64bc990c2271424889e888e311c44e64aed89722bb25d4c15f02b2051c60145898bae176c2c44897912e222a0d1c2270aa103460d180d097370efc7964aed8b9e113a2cdcaef0f9e2ea409d859a8ec317143b047358e6a056c0a081571599192605d864895a305740af8aec94a70afc1628cb6914b294c4e246ff82361bfa0b0caff02c231a2088c111179116665c38b9b18d9165e2cb85991149228e5688599114504465e58111171d2f861168f6697972f2c5e4459b95a2166c451415b82b63bea5e4cc41179204ec63d4bcb82a605045bf4ba98f9e2bbc5d4813b0b322f2a5e2c31706792ea660e8ba90276315a577cc7d15dd05660a9815902822de2242c48510b524a64948937124604ac4a24001820200025c3cb8717c22c9409e8c32975b05340b08ae6970f04fc0ac8bc496eb34e415a4ad382b2055c5904a4d970e29340ab815315a5068e5ba81a3027a2b4a59fc13b029e2bc2105c20b01512b2e5658b3e949b2c540a78bac8f0b31ec6758155165d1c163828785092a12045264ae19cda27ca414c145181504460a38c0681b30364088473399de13c464b4451809e012c2284001857e000222ac05d00b211520adc7351706) (ReplayFast.packedGroup 6 0x19dc180c32509fe1204096861b1a660c0448744ff895e0a9e30d8a0e848708440fc84af0b1a179415387e511f626cc4d889a90af612041dc85050dee18f4369870f0e9237fc3b685d1132613b41c48e771a7a392c1f981cf0486026427f83a28fcb0a9c4c582a7095e261c4c6841509022ad43c8c5d50f6d0a9e25787e5140a0c944f185d5054e12040968ad91a6618f43a48ee70eda244c0968ff111b628a4146879112910a9e19282a713051f9625785d50fca27dc1928d1712051f9647987e5120923ce19284810f6e390a3f2c3251a2e1ec43a786ab1bb625a237ec9f7120627941dc84130df91d7e4ea8d1711fd1b9e1bb881a8cf7186c4cb44f99b9628ec4f18a310d723914276857309f20db407187dd1452252471488da8cb3186c4e54593868e1f922b4c61b13bd13ce14684f28a2f0e246ec44099226186c48741f9842212e40fc440592d219644f341f98ad228142b48a030ad21efa04dc3890ae613b420a83b915b21bdc37a86d30e1e1bac1fb83f3081239dc21584310b26101428b8f310ebe2e9c32981f9013515a63738a3d042219ec3738a370aaa15a42fc84af13c628c4276838914261204282873114fe1bda373c6e7146a084433d86e711e6266248fc6f71c661c3c1238d3c923b104414585cd082d23ce2b484af0e2e28bc59c89e114221bdc1dc86d30e1e3a7a373c6e715351ece3d98d3c8dcf1b9c1088325095e175430e8a0d090230d472148df868a23ca33dc67b140a280c3dfc61d13fd19ee108867b147a37fc51b89e30aaa12bc5098b7d13e919ee108867b0f7e1f4e55d8a348f7f26642578d57167628423bbcd1d15b11c5e4f08ad914211b9e30e89948cf7174454d4639882a04b45c48ad88bcf0c7453644f381c63692153ca83054e2472108c21108fb173c5f1437b89020c7e20a83891ac2207437b870f0bce39da153c34317b908464308a1f04220a9c18f847d1d26286c1bd8deb0eba13cc2ea867a86f708441538717063e182c733837b0632182423686010b1a048c74989f9140e233c49e862f13d2105439386bb01c6173437a86fb0ce21b7c334841f02ce058c2218085031911f618f87171b590dee1088e6b063f0a9c1088e9106f60c7c2ea85d10eba233c50b896b120e19ec0f7834903761b9c6f3431f86f61c5c50e8123063e281c467881913d10dee38b8e91054e08440ff837b1eea3d1c6f58a1d0bf627e4503893d12d6285c3ae84150b8e0a2c4838e3706921efa1bdce911cea04cc09881230c7211f44fc87df140e0804393863d0e92321c0d7c1af1b9a0dec011447d8c722874503893d08fa271239ac55f034e35ec6f3850f04d2374c39c47318772359c68a447d8b8e11f238bc2a704221c5c2608e93143617543048deb0cf6119c6bf4717842213047f28e910baa174433dc90713f2275c4b58771142d0ab62928fdb055a17da2b7c3490c2513ce3058deb01890f3e1b6881a807b22841a98d7f1db200f43bb42a784220a9c7338aac854f286455685fb042215ac3108a1b13f224f41538a07082a18244f4846d0baa25ac14583cf0c260d2448384f30dea345422e89d7076604da279c93d13d2173471b85d1142d0f3e3a8874f1fc615ba153caad0c42286c1088e6b119e24f44fc85fb1b5217544e2896b13d20a2c20885cd01c60a9c483820511420d4c7cb85d101d6275c39a8a17082e2eea153c9e90c76285407185cd082225ac1458087064e15640f782a5054e19ec0cf8e371ec6285a124c3cf079a00f40114211931e287c17f8211049227a44678fc306422bf2124c9f915aa084479c89e9140e24f47e1812d063a0a342e68bca8423287c56a8da913f20bfc1088ad50492182c2e883190baa27a44e288cf142e25ac20881f309da363c66e86af0b9219f450a8a571a1909261088ad51cae31f479c8e931436182c2e88319127a241c12486ad0e6108464fc821105ff3a4c50d421195aa36a410842498bfe27a449e8a1708220a342e68e36842309244f485d5143225ac4e288cf1b1e124419081f3010e1abc68f867d1a1a3e14108859d0e2e2852124c24915aa17544428f3903f63e5c53585ff0c12182c30982ff06321d3c20886ab1f6e25ac279893c84932f8c56a8da9120e17541af8c7d123e07dc124828111be184c3a9874f098219f43558cc10fa60c847c28d8f12f109262ea8c7d15aa3ce40fb860b0632174449386af0d0a1c3c50c896b0492285a620c45d028211925e5c415165e1c9a5c4c28d0b822cbe2ff8fec95b304b47744ab1882a2ac2324c6490c192b5650e898f15b23d4450d85d5143e27a44fc896b0926397a493cddb0e62249a0dcc1b91a791f6656a8b8880eb025469d8eaf07be01d41f246d9840a1f621b9ca1b06e6286222bcbcb0236115a28dcc7b188204f459743a38746146c36c840e990f28743b68a14990b17541af4afd8baa3212536c34714da1cc248fc56b123d09be0ea826e91bf237c50c4ad9943a0c944c747e5990e3e3a380c7010fca2bf409d8ad897132e2457c81431801321e6878300990b27e450f8a07131e22147214aef819208ac80d45978f9e2bbc09e8596800302c40004c7d931e287c1a389068a97152c2d14c71871220725f5cc2d176a050c58f48a391462fac2cb40318c4e00c21cdc4e116c506a60d48a231d4228ca179c9cd1422371c50142ad83c6)) (q (ReplayFast.packedGroup 6 0x2904470847b0a65020625780e1024a101404089e513a615dc79c8e0f13ee04b423d83b91196280423189c0810303842578125080a180404085770af6104479c8e0f0b2611ec7cd8ab50dea0d1437585b50c160c64217829b172e235c2ef8e0707123fda231c5bf0642118c2a445b59396258470385df1b81164e7078f390bfe283c4e188ab119a0ed42ef81f30aca282c1c48fa30dda381a2bdc5771e72383c4f389bf119211fc190842f83e615242da8808810310144e88e0f0c12182c79c846d063217fc46389d513be26f4800812d1c8616fc23186110101101679c8405085e15ec4fb8f9b0df6365c46585d51b1e259a2bdc5771e72383c2bd812d08f63e6c34a86f7068a164c2ea88bb064207cc31887dc8b2717544b0457b9e72383c4e1875f119a17542b284ed03e61c5c38c442f885e27947c7877713cd10be1a2841b8baa2592202c6090c161754236831913a606f472189d4837b0d144b14125895e03840de8f390e52383c31081251f9e272c3458a0e837b383c79c84051f9e06f2202c1bd080a106c190842f13ee14cc4e0442f83e60c842ea842f0a6635bc4b486c31a3e3962217c9c312c20a4c404441b8ad623344658787025a1a5404d834511a6177c45d440593aa231c34589bc837b15ac4e889e513ce4004464812d037908c62488d6e824b188446b40e181c210bc2578231024a038421784af0462101437c89e513ee04b42098f9b025224e2202c0e1085e12bc1188405126e24ec096847b0e4e106c37a86eb1252251470383890bbe2502202c0e1085e12bc11885ff063a0a342bd80e30b9a164c304846d141e22ac6d284ed0809164e096847b179515ee18e89d113ce18e44f8438783e63e1a118ce0f0c9211b42c9823114ca29f454a838712a508c62c9823112a2256c4a789570c1637ac7cd833712b21bdc33c8ee08463164c744873b0bfe0a3437e857b01c6173433f8a9f14aa160c3058deb066e2a7413a84ed1e1e08c43ed46fd8f522a322c9c6fd0b2624e44e9838713ed164e2c989430f53182c72b83368b271bf4208831d083615dc33f859309da1d7e50687519bd6282a37ec9e5126e13ce18e828d13a215dc2ff89ef13ce160c6f58e43101227b41a0853b037110be21784af0df904960928a7d152e2a5427b8952824b25743a88125129217fc18e8a13025a0ee423d846309e628ea3a8c951151e2a0c52f831d0c711bf6707873b0dfa299453e8a9512a63e4c33f46fd93ea252439d8e890af6284c33fc5cd051a04b45978f9a8af729a44a78a41025a0a342e68b2f156110be257857b0dfa10bc2bd856b0e5219fc096847b0d2a0d1431087ef12e2026c39bc5df14591ca631089f08dfb12bc2bd88de8df329644a68a6309ee2982345c3210a6515ee707864908da15ec4f2893913ee27042e6831d051a38d22bdc73708361804107860b063215ec49b893b0f521be404d83451fee177c491457b8c160c642b5828d0af6164c2a284ed101219162e88a0a8b271734208828d0bfe1ca4395874f0dea184c56c85d50e2d15ee4f387cd1c86026c1a289ed0bbe259220dcbe913a224d44ea841b13a5145e4e88935118e26f431d89d8837b06f456c442f8c422802202c5df1415038625780e1122624047078905080a23a470588ff0cc21bec6cb8577025a17fc79c88fd116e07cc04085b50605101647f83878cc2104c0968129863a0a342e68b2e81c312bc0708e0f025104960928a68825327d40fb89e30af61cec4e78a13025a3cdc345828d0aca3f4c4a4412594e613dc4a740e19c1e409c2578e0b024a1d7c37e80e10af20d1c0fb84111f1e390c2f387530e9e1aac6b18fb7025225545288f390fba2392094c3471f1e1d4c2bc81290fba0e1c79c85d511790e1e2ea8924825325dc4a585d105ca145c5274125868e07dc2028125148629dc1da812d0c8a3422092c3471c86279a070c5bf04d60d1c208859308823e3c09481250ea21d3c36f86eb1faa39147d78e07085a10bc14b80e1070e2032202c34714b6101452c467f8c42283a152c2a50cfe35ba345ca1313ea04b434548df8c42277a001c6f70df6000c46d47e58b5a118a3e4c4b704211cbe11e8cca892728f46dc8d57140624443b98a10880b04b43b941f9842212dc0fc4305868a25c2180c493092a26fa121c34711bd07e610884b903f208442578243060228f4182899883730e2427684151ac238cc39886f7012e07b438781b904cd0c165088405140604b418244059422280c2c189e115b21bdc38785df173228bc7f3872e860312bc180898d1316261c282863d0e92395c45f872313110c062028301140a278c282863d1dce395c46d44058cee0c061808481080a274c3e4863d1dce395c4654405825a120419285830c361c9c31e87491dce1db472b88d71b562342180c4af060227dc2028717868a25a2180c4af0baa0a9a121c2430602266233dc41508fe2ad41c4841508fe247c3d74301848608442578a3d0602280c4f08ad90c7a1d543d8891086032a4c48d87b10e9e1bcc38b4243842207e42578243060219ec4d989b1135226ec6ff84811a2a18f43a4876d136e37a41bd89928b7734f427fc2471c950c0618084ff0b762812231c5b30b6a2cbc23145bb89020c9420a89e31a2a1bd431e86df0e923b9c3b68a3b0b7618e44a488db145238a471f89f489ff) (ReplayFast.packedGroup 6 0x26601e82d9013204c41b3837a8747160c6d5437b9eca1d7409183531ee60c6446d881913e90d9e16c875d02463d9418c83531ee60d9c465881913c90d9e16c875d0266048c7b2831906a62284102848108b6186c39386f70c7a1d243b6837b077215dc1d1858307ee0d9c5128de914590d9e2e88a210fce14946e683671afd0e8e16c875d0902048c393863d0e9218741a98f7309290dee3e589df0ada27642c185251b9a15441b3c78106cd04c616c809906a60b0c01e8099026228144f18e570a0a18f43a48481129238242aa8a3682630b6404c8353007a04c4161c33f1bed04c609882c31cae1efa161c4810bfa1054282863d0c3a395c54d89430a6e0a2c2bd41319cae15b204cc03d05b20264098837b140a244c4f185050c7a1d2416188da86f739d416c4131890204c44e9837b1206232c1d182c3877212042fe85631e6a0b0c2d786f71ac10e8e1dc85fd0e8e1cfc6be845d0b661584465437b9ee63dd41a081230fc618f43aa8f8e826312042fe84150c3604c41dc8505156a1bdc37a863d06821bac3a48f7306f6243c2a488d686f71c3c2ea837b11da174427c890a86f70d242a488ba8263120447f85690262231c1bd872313a10dee2bc873f1a0a184c1a481af8baa258a098cf731eea0d040918514813300f409881af140a25244f1809906561204282863d0e921db45148a3b1bd20dec51840998902141431e87491c1214d42e3832b1c7a1db437b870f0da60ee42c685e51bd6026449083891cee34f471983f3039e02cc1d140998bca1204282863d0e92382429a832b0eda1bd436f86f70e1e1b4c2e38e3d082a163404c8a8b154a305c40d409987720e2473b8d3d1c960fcc0e7809907450f3e5148dcd079e27d20d7c03d026228144a484810b8e278c28286f70dea18f438786df0e9238248078555154622bc546842106da13ec287851f1cee2aa2098c03d05b2164c20d89d312720cac30d87d5140214cc4e0813112ce0a2c3b089e482630d448018fbb13ca048c0988b7d1032156c46581af13f514ce195877913c9106e24084150c3614cc2828ab50dee1b4c387841b113623a46f5855d1281106e282863d0e921bd436f86f70e1e1b4c20a84810bfa0cac29b876d051616b46f584ff1b9a0db440d841a8b5b243c5128de90aba28b227fca21071234f427f89088a6724d420a85fd0656171c2b488ff1bd6276c2d6896306a214cc7dd89d103fe048c40c88c68b5b15e41a4828b1c6e2eca299c32b09023d1c4e8812308be1bd431e86df0e92206c3b6836d0a65164e01e87bf090210542b68ab50c3a2a6c4868587869215ee2ea896e8adb18744ee45618ac634ba2aec3890b7514de3a485c71c1214dc2dc45498ac60b0e1618f3489f30e243d942c38b5a34ba01ec211007a12bc508403d842219dc01e82d9042212bc30e89d5054e27dc5068deb14160b0c4f38723119a07fc1978e571aca24143b889688587279c3a387450e1e174450583891a7a1754161896887ef0e24369870f07ee3cfc69e449593de1c8c46a403d842219dc16c82110c3a12bc4ea82a713ee283401e835306a224144b487710ea100f624a8deb141617544b48771120a395c19f803c892b15dc49d84f90bf2270c24a85610d9e1d1c39f8d051f1e270c1da8549067e0c4c4668087135515263698e571bd6241450583891f4609141fb45339b9a27620dcc5fd0ae606e228ac9d30ee623fa27cc32b095e24ea248c441189d118e0498095111a005c8018059103d10be2c38262880b038c62743778ad637ba16cc211096e000a118c9e51cf6280210dc9010bce24da0fcc26d1205049616c890e810318ec5044003842212e400181f90422049404089a9137226c44d78411095e26cc1dc847b1ae61bdc37a86df0dd6086c4dd86b91c0e0db41c489931c1e3b4c4d08e11136d086e3638e0f0c16268418c821b136e37347ed836d033e206c3cd89311e72230a10dc3771752206c461833512610206001898b042207e40018125043602044c48231132a383c33086f50dd61b7c37b86c708f60ee4202842f132d101623d84051e72118c35c898506ee2642231c99f136a2ea4460442f8d72381c1b683891da6264a202c47b0826101472280e3125638444964405933e24bc37389b4846326944d38e0f088216fc209899d1c221ebc6ae89a30dee0db476984fb0e1e143c54c421b8102262c20a89870aee2624330847b0dee1bd455a870f0dd626542e88993071239dc69e8e330862143c16282470b4617542c188ea824b000c0fc8211024a086c4d489bb136226bc20885bf088212bc4d983b908f6313c6b080e30dee24c43638e0f1e72268411888c28437000c10881f9024a18844cb41259c1e261c4c589851312100424884af131a1c7c37b86c70da612cc2ae805106da26441c487d109f503862ac826d03de086a040c4af1319000e10884b903f2084407084af0102000c79c8e0f13c604947ad8a131f361bdc37a86df140a03344e785df09f104962ff8a8314fa26044718a4b15b20ee42ef81f30aca1bdc7d18a8a8007020425780e11c1e3ce439d8003024a27d47ad8a13025a28dc46d89cf1bd607cc2b28515146104965348a5f1482238409685d503e625ec1498f3680071cec79c81250ada1014509812d1f360ee40014405950629f44718a4b082a204a092ca6914be))))) (q (q (q (ReplayFast.packedGroup 6 0xf640b38165080604140c640ed835a1bec33486f70d8e40042fd82a50aca021c1ed816706da373453a834881730c64463851707460b0a040c9d5119a24ec4fb89e70102282c04380e31b9a0e2470b8ada801b03ec108849d08da0b6425780b901d6139400640eb937e24cc4e089c31396173407190010921003624e82ed08da12bc0068ce901da03ac02c801f003a005c4508c891eaa02a428b8183060e1e7c12c42ed812602545f08f690036006402e805b0b5615f47aa852e801b127423684af09c60dbc800836705de1594043800d06a635fc1a78ec70a960bb428787d907ae19841fd86f70dea1b1c36f83db06da3d241bd43d7926e27c416b8964801b0bbc04385650aee17ec1bc86610dee1bd436386df07b62ea41b6837b1e920034763437b944a24fc5c289fa86f327944f88349063e37a44f642ef9172235c46588c905de1734248436793a624d44ef836713a10dbe466893b13ee283c4f3808701c6110456f40b98422139407d82d91bd6084424e846d095e0de405c846317c23da41a083530d06159c28b836f0c250de667480ed01d601642d28017114202a429281830a2e0d047c7836f8e9e1bcc12c89bf0cc2270a12cc081001a0a92040c8cd127602044f340b98bca163424e846d095e180431784e30eb62b7435e8259137e26f449989c113860ee42e680e3189e02e421f840e84b31794300858d0c5e1aec3388add1bd612bc12c875d200217ec18c82a5058615dc0068ec70e020ab41a486610dee1b1c369870f175213fc4fd434993d624dc7768900801b15dc2b28341001a37bc48042c391fe274428b81ef0e3e14947ed86f7033e3b22152c8c7119622dc46985770cf509664ea88cd1276279c201808701c62b3c6e28ade80a3127423684af1cd60a5418c8051054a09640918349035a1bdc363862113be235c6b789ca84b311b415284e504b10a964a189ff141a27bc51f8367146509661528093012a1e545f0801b0032166c7aa8258854b11b415288a101d6188446f8b4b15b90a96152862111be1ca446b8f571395014624e84af1cd60a54161812300a10bbe45c80e3119101462578319093a0bbc028829485df250c50688d51392148c4f7405188da17ec1a49001035a1bdc36386d300a226f446289c10ab20bbc2e889c680a301446b789d307ae145a028c8c7119601442e8838911a50d264ea88cd1276270c4f38d6f010e038c33242a593aa233449d89c3054a2412195c8bb069222da161c4e50eba0cac236828106de118c04980950682006c00c82c31eaa166c2e8852c86df0a0423685fb01a2250c4ff8a0d121a23544ee89c913de15e40f780870aca038c5558730865703ac00f801d1eaa1a3a161ca0d13ba29e455a429593c6252450288db0c1211b424e8499139e284c4fa8e89076e021c2b28d150b9a18ec07188130dee28a46278a370d8e11047ce8c1714750a161368900835b4004230846508fe10544e0419d833a06b40ab814115d106b6610813d162906765ff8c5b02962bda0b1cb1d02c6055c0a08aea82c730040a58af882670a142d141318bfa22e446588c511a20a2c20a84eb0b9638043d740fb842212dc002403d807a25d204cc32b129100f64a487971451001610884b9013228f404c8a03000a0b6401e809901f604c42c1875d0266048c7b2831906a63dcc4508205082a27841dc857708ca1bdc6e583f7086e28bc2ef87f911b228e40b189cd1ada168c0118de90a1e0674513819f0abe16f427a416388fe0ee423286fb0cd21bdc33e86c70c7a1bd42fe87f70fe6236451c8973010e159432081ad02ca0f6c0b38403144e0dbc08284eb0c9616f40c681f103ea1cac14a866a8263280c3ae8123082a27841dc85770262119207dc2d9000a03ec1a98e57058503ee04c8a03013200f407d803d0132058a177c38905dd058e4f083b90aee3454098c6f70fa61b4c3878a350ba228bc5cc8e9e800b026401e82d9000a28f41bd81631406245c20a813106f1058e0b1837b88b61a420b1ca03082a278455a806b0baa1f4a098cf731eea0d040918694800b026451e8099000a280a006c1ef077217f455a85b30e2a3e3a002c099007a0b64108800502c6244420a89e107720dec19f800d026201ac37b870b08a5003619f841513c20ee47c7874f0de6119462081230296053422989730ee228bc3fc857d001a16a42d18f8303d2064480e8afa86f7278423681ff06f601ac0ff847f082a27844e683b908da3e3c3a786f308ca048c4b98771145e15f46f485a9062a08b47d3437b877210547a381231502119421d86f50dd610ac2ef8b9882c700f404c816286f3278468a8ab50dee2444098c70f0da60ee42fe88d9026236046f48a2686cf1704071849082c727844888d150dee1c3c3698415156a01ac2ef8131945e2e642dd4005807a026400280fb88f627ca002c03d0132245c2fe800502620ee468a86f7192a0a0451a833f0cfa244409788d901c2011c55980fa826302644f04005807a105404c891705b207fc4f08ab5128e00147a3806b92220d244b940059a2a1bec33486f50dbe1bdc1dc8415156a17f40918341041e244451a8e23063204c44f980e30b9a206c20f816702c6110c21f80b5031a19b432686bf0116001403583dd06f104c638e86d30d8e1004259855707ea0db412082450b3e0f7428784fb144d) (q (ReplayFast.packedGroup 6 0x5963118a1282633f8409841378c460332098ce6b0c4604c2094c00d006604a423a80e10dea1b7c20c89f513e215dc06f83890ba227b2094c033001a001409489f1141e106409a86e10d8e39ac46b8d1b08d6272a094c00d0066001409489e700aa04be1c48644825304bc7358deb1b5204a420c80550dc20e2436388d31a36271a097cda91cd604c431289c911aa04bc4f7413193ea273c46d812f8832384c68d4129919227b439e89be81d72f3463f814f166500ce0758009126a003426189d508ea17f45ea89d10b9a038c62785430bb600cc4b140eb801200342668e8f001224d400680eb13c617ec4e8879309da17444ed40eb851606ba006c005001a12e4108400d801a182a035c7bb1ae5001600480eb000a280c03581278c522802035c5cf00d503ae0048005024e01ac09484c30bae02045088b9901d628ba094c12700d60024002848d0c52130c2eb85cf141e03b4516412780122784004800500d618a42e789de80d701ac4a38009000a01ac30f894881db0e24075c57301bd038623a8d14818b0e2402a406b801200142668e91001200142e880c50c3e280c59c806a81bf0ee468a881d0dee136c75f40c58ba2002400289e3140a28c41c4805513e901ae4f9805588321b74690404780d628f2004c4c9001100ce1458792801300243e48033140a188c50040338f9200241e584cd1d22160401980470c46251446b83270982283c23a80551396379c6bd844913e209a428784190b9a038c37086db189e372c33e8d7d0a8e14e439c82190e4e140c512819f0246265c70e860b0eba031202ac41508ea0c9c6e380870c821bdc37d84e10cfa19a42d4816904d23e1410b8545053a0a840d240478f9200241e584cd1d22160401988db1476252419384c11426037c4e783bf1bce35ec54289f503d207b440b84f700aa266c70e80470c15037e20a84750b82111c1938dc7010e190437b86f50df6138433e87110cd216a42d1816904d2143c10b829f0bd9027650085c1089210144f2405591b6252439a8a28807b3fac5064033806600243e484cd1d2200f431189450c4613347488e6b132e179c72b890e807b00243e48a3b12922814066891513360c742608a1308ea10540968b891dc900ce00483cb0f9100263e4800900aa00cc2c0803d0c3e379c6bd8dab04d2143c04e83370c16289c4cc89470636236204ecd7b0a5637ac2c08de70f3a0efc09b827e807b015401980090f92027430f8de7128e09d448885e7007a266204ec581077e182c6f68de68103123423a8a10807b16046bc40338066002452287c8806700f43e48009098201541df80330c4a182c506894313de0cdc20c81370dc624342c38332807b1f2400484c100aa0efc01e8eb10c4a39ac5068a6f159620d404040558f9213042668dad0f9200242608055013a037c097861f05e6266446c86fb1aae0a341c340df825e0cfc30f84cd10e2128c50889cd05e62364043863d164a0ccc1a0831280ab1f2400480550982037c19d87c9099a21c42c0861f1892266411b85270925037e7a284c10baa187c50882f300d6180a04ec61f128d015600487c9148a130400487c918ba01544128625132a283456584150e4e04a44f7409983121a3202ac0090f9200f42608c5d1cd6026450688d513920c9c6e38565010e0edc37b86c70cfa38b41b6809d121a1d2c02a82691b76085c0d385011445027619385fb0af207bc7768d0d1d76288a04cc6250f91020610d8988807b1f24019c4cd1559002626080810f92252450288db142600242c080330c1637ac19b803d139e02161df80479afe031201ecdc70dee168c6e5850f0a4a1ce45144033882a11d42fe88db12920cfc51e8e390e8a1cfc36f8d7d079e3b942778123025a00f4229899a80131f242608a130102026430588db140a105451b87f1139e0efc4a483ef066e0bd409b8913116627d40f78475064e1fec3ff843d0b9a038c20c8c4f0dc21b6c37283bd077619f4342870f1afa1a5c019804701c23b940d08a29033e021409380090c6a13f435b86530a1e147c04e8a3104961aa41a640818f9202044cd8949140a17fc14680df1bd628c4276879313e9037e040899b12920a3418e85ff140a1f2451b84c1142611d420a812d1dbe1a1c77283410e421bdc37a86fb0d8e365c1818ff10a7615042a38913014e3acc38d89cf04d2102c1ea859f06da143c27d8a29007a144405cc5df146102662669016810339ac0408099147902063e484c103fe133451e8949140a284c2e38e3d139e2a1480b400d81f600343044051882a104c4f2400d8f9203ec16c8211095e39ac14a831908da1274028800d02463d04778808101d602e480081ad06ce0bbc37b86f50df6159404386c70cfa1b7c33483d907b605943c4816708060db4082818d0cde03b46bf83d1184600841b082691e923e1410b893f03e207d43c580df0c6903b62b2808707b615dc0768ba901c60dec47489391bd219ec4a040ed8aee17ec1bc40b989c60dba040c123095e17ec17a8deb010226fc4de89331382270c4e38661082615dc2e680e30d2a40042768389123a1bdc37a8c4f0e561b4c38786eb08860a442ae80a5086102062f281230b1a12bc18c860105ea020480081ad0dee1bec31e86c70cd21d5405c857701da08ec1d18f8f0c5e1d6435d86b50ce20d2c0988565010e) (ReplayFast.packedGroup 6 0xc40a98b95149a3674120808111fe24144878903063e242a1eec48517c50cd65728bd9027a2f42189c5a10aa1093e05e80af09c20c4a114c4c71e82224c30a8eaf040308a410841db83b61034127819b1e3d015e599805718890206040820080f7001419a807b045a0fcc1ee43eb889e1212114c265090901ee03d83dd000a0cd4075c4c3094101ee00283f5045201ec6a99021022e0ad203dc005066a00c40028335065e0f741fa822901d615fc13a83eb098e13242ed807b01b2185c0c14129941e2804516812913bd0fae06d83ea81d70014018827b0bb6176415a82111e36015602a844901d50fd61ee8005066a0fce10a803087d715fc5d743dd800a0cd474843db98f230fc09d8bc687b315fc76185a887af16047618de687ab31cc61b813d16510e1e1c38c2886f317ac1bc41539586054c560434d96ca1fd2087c10f19220c6c01784db06990dfe2bf8763046d085e51989ff14322b2c22387f483db085c648834916ca136c0f6431d80d211a45e041418282311418e8c7e836b13f427d81b500420dfa035c14300d60f544274143986e2ca40a18bbc87ab17ac81643d194ce2b5c0a58b78879f16a42d5857d0a5d0c6e18d802e821b043453d897f18c50f16590813d185d0e8e59b8aec842f085c34f8155027e2bca1c3cc63027a2c6a1bcc5e9188e2cd409e8c8082af2eac60f8143162505060a08af302ae30220a0c14102962c021a6c145181109c61388ce283870b140e142ff98b2136c62b423d9006136c11e8c58835b2444489861f120d04be3058e9081c71954455406b97622c640a18c24800b00142f0834d000a131c25a84bf0ba601ac0b681ac80d701ac2f0800480d70bfc00284c5096a12fc2638e8f019a3bc40ae8e9314362514507897113e204bc14580e300d6137c55742ff869a001426384bf096a06b626281ad1d1e03343ae82fe835b0de40d6437b8c46265c1a3890e86f311b43244373819a3a3c17fc2ff0aee188c1b789710ade243a1b7c74f0de6188c507866113e10d9e1e58372835b3a3c45580cd035a0ee43118945132e16444b843619da20c3a1a6c005096a0d320a3cbb5185a051c67141f1906e07c21a9c25f106d0d3e8078a9b0fa50d3600285d3069900c6313803114310d36002834b898e3a42179c2f316822fc415f8caa833f067c6f8434989c2137c596813d11cd0cae5fb8b5f19aa32c40008cc2864f2b7426d84e11be10c7609e8b328637138426f813b187d0c4e5a9839b196a00045fd42ed81920bb2179cb41057a0aec5ef42ef87d63bd2176c0e1046d0b0e6c58ce2854b2c445698bee84e3334465e8b5b164a0754138415382ae054c55f42a19c1a37940e4429f96d62e7c1628bb0853b20dc5f541f1999e07c465d40c5964a03146194295998a2d8466b8bf9000232ca148c599170e2eb45444269980a051c5c6421996a2314c5ed8c650002316a0cfc19f15be04f45c0419f829e04ec579410f833e0862086c10d021d085e6358217186109667e883c507cd092e4c389df1ca6258a10dcac904362d3a122cc67185a04ec5da421b829e2cf20d6c93d110a287c4eb8a07035a263a10ccbb718d1085e09e8b2283eb2c84617813d18d107c65ac8bf1000232aa0f6c14915fd06be09f815515e106b61dc87a0834b0cac46d41a184be031c78a8e21003210bc0e2419f833e04fc0a88b7e833f301c0a28b8e82d332b4671824716b505767e18eea82630174730400985260022070c0c9111e3aba062c143177102e608b9028813b160c7ac4097809240ba02bc143179900ce7c18d52801b3f6c1148f0e801310544024005801a00cc00280090b9e2802004c0090066274c49c80050bca130c4fb847507720272002c4cd00ae00cc002800913a6281405c8a010c12182c6f5831913fa031473580971382126c2654097919617ec2bb8939076a0ffc68d8565010e1b0c3658d050d9a3e7c340861307ea07b41228341012e240c6ce858304d2099c10b8dbb034e3f6c4fd40c58c160c6449c898b066e29b472b8902817300cc3118a0480af00cc0028009017227dc4e989ff00ae08440018e0f1cd601444e088131195015e01980571402173c0198aa080af015c10884b9006627fc3108a048173130c0198aa1095e084202bc0330c5a27fa02ac4d109b22c040ae8b90806700340198055018a02e449d80e10dea1bac2e7894500ae175c4a040c580aa173c05c8055001a00cc00287330bae182423680c50f7a20741c489ec818b282c06289e6825f27c43de8a0e82530fe44e540b9898601560068033017201544a48577025224ec23a80df071217444a04129817201544a48033001a001449b843d0c4a250c3048deb0936250449983891a62367a05cc00d00aa2524311894480ab00cc0068129025e04c424384190db6341405c86231f1e01544cb834507121cdc4b840b981c6266c51d80cd0bfe0a346d284ed017104c63d389f4825f04a40068033001204c40b4843d08321ef436d86d7025e34820b4c9f513ce262423a821b0c4a13ca098c0050252003401981311b52106436d8d0502d23e3c02a8389033e182c2e883371326179c72b890a833f18944ca8a2b068a177c4b7416988321b8436989cf1b3e05962e88a30826304a44fa8989001a086c00286250f5227ba094c00d006600140948447026205943de862313e9))) (q (ReplayFast.packedGroup 6 0x37ac20985c508da2194276885906122ad408186f70dea1b4c38786eb096a0ee427682f5082611b442e83890aba34f438184310582110c06a80a48463085c436422b907609ac43c42298a9a168a110c86b026e21b210dc1fb04ea08cc2934217899a12d407d420d899a03ea105c853068a2112103c12b107107e60fc88ca840715ac2bb888284030d1c42541cb810221b2078c0f10541001e07f80068387072c0e141e584422fb20edc5c10545040e2e2878c81eb040c07a41a988ea1f1a0d0c5c90f71065e23487c282af0c944cb415388d2129209bc61b10d104a63e08288824b2ddc43340e3895e1292040c8670c3a21aa03cce67000901c626684b505b100b60388079005a00bc2bf84c70422020417681591c4a1bfc242402d800a00bc070857f0bb616a4753847704f6190c01640e18afe130c44382b708ee16a205ec22b1d95026e77a8b448027004c02580e880e300bc03882910f46130c03c4071805e01c43058f228103085403c407b85620b442ef8fde80f300bc0974071805e01e426184c9098e084401780790c122f04040807080f3183474840558962317c58f402f80aa131c017836680d7160c6fd402f80f600bc0b68055098e131425f806b1e56026c065827f0eba01e204dc06b00aa12fc26284c70e820dca035c5e100ab00bc0ba817302e23cac098807b000a2924108806b0cb602f4715805501360abc2c485d70a62071c018833109fa038a02ac02f1e5602f4715807b00d6196c1088a4902ea05cc0b8813102da001404d80e1018e39fc0d08e2100aa2f1419885d70a6218241f18ed701c7038c23881a908921cbc09240e388920caa070c02f02623cac03d865b02da00142eb8531114600c41988470817b176c04dc06b07960842035c07b000a00bc0b680bd01963cac13f85831aa6045c04d8e2b02ea05cc0b88131012e01ac26485d716ea0e4413382b501ba153c101820700460dac0f285a280d701ec017816d017a032c795827f0eba1d346a98117013638ac524817502a601aa05ec09b1ba2308c3cf82150bc5026e2ed802f01364084331800505560844524817502e605b43a08dd11e8e0b3409b8157028612241bd8912813700bc0ba817105a2026c01781171aa63cac3a08f211d59026e017817502e200142ef82d10bb63cac04b816d00f6037415a81971a5206c42c1874103b615441e382490995015675c82b4805f015425f84c50136131c017807b000a038419885e100f32cc4066824b02a60dbc7c74055889e084403d809b111a05f40c0802f000a03841988055098604a415585db069a1f1405e8449066a0af44af812d12d10156002807b005e026c0708331089e0844446817d03020d9c09b8b6700aa0f54155838702a6177c16880790506132c7478da908ce15442c1837b1476281451889cf0bd21c32070c1811d2213240188bc50afe3c042d440cf867a2f143ae820a8137038421c80e11d1610d4108802f000a038c198809b1b52033c264820d07b20804224862d16860f6a106ce8b0251033e01780cf00a9026e070817f086a3a2c0718211005e01ec04d84c31b59026e1b3813700aa024c5f080951f7a026c00d80190b561d0402e87c506360f6c1c5850b169e31dc11e83f111fd038e108802f1d2200c422483d9033d01c61cf807081c3086c03d802f0306085c07084c7166200146d483311f8e0d342f080e281c3086c03d802f0306085c00286091b520cc4108844f04520f84067835b06ba18647578dbd01c221fc1068f6f0892066c1274229843601ec0178183042e36a430b8367099616047e883bf1af60ff41b283a5070237a478b421b805e060c30b800500f600bc0c1821706620d9c304849f166212fc233844f026e086c0498be1012a3ef43ca80190b56017418d85830a160d7c16580ae843704dc2278b310306085c1b383310536015415582af066a0e1c1a6834901a6312c0e9821b0afa178c15c82cf05c202bc2d08378843716a42d1825103d23e0c1af827f01d2177c02e801f075a14ba09bc4491661015622780551661038e09b80e2842f0cf41ab8e908403113c10b4129889e01545f1409b889e0d9c59885811f7a0156224819e805f001401780db00aa131c26284bf0bc2026c19882f906ce160c1b9409b8696015601780db000a3c2c1088055098604a4198809a82533c8c242409b8c2a0be2040c457090901c62eb81290c5227845088a03063e28ba02ac005005e036c748833116ce11a426582f90b020d9a017c07b000a01542348081098e00bc446807106c6224c02d8f23066212a40bd82290b120832017c08100aa11a40028f23089e0cc40bd817902ee132410885db0bae00bc11884710c5a1fbc5078997145a026c4ef402f866201042eb83930952175c2ed8e250f8a00bc54884490fd2086c0a78c7918a22f6463b82c507e2258a040c05508d201ec002817b02f23a4419884a901020d8c449805b019e13142f085dd038a097c1b940cf89960f5c1b3408186ce0014748833102f602042f080cf08661f140a9c0cd1d260c144cb408180aa11a40028e91066201040bc84cb0b0202047e883bf1af63c641fe851d1a15020602a8469093d015603d800502f62d9c0bc84c3098e132410880810c120cf418580548103080444940558bae00c42ed857f01022b1402a82651e3609fc5ba82668103) (q (ReplayFast.packedGroup 6 0xac47ff85f3095e083454088311eea082c41b8dff10b2014c44b88910ed206ec3028846825f023c116801b1e5e3a6a07cc5d301e200546f585ab0b46160c69a8d7b0a9603841f2838d07d2032477a8e251c1e0ac40f38fff0efe12bc1068a8110623dd4105883702d2337c44b8891071211e200ac5ab0a9603841f483e5009e005474d804b009a013c57740f18b56152c07083e907ca13a4226844b01e2013400a8ef715de3f6a078c5ab01c213a4226844b187a152c1f483e501921dfc0f084fd0702006c76d40e19c1e029204ec20301f5026e0b58f74812b00bc001409382023aa416f407f89b60caa02bc2d106a50156188860b0645011e70583228007001410b800302ea05b40b98171008e026c07080550986182c2bf84c70e0a128c1088a49042a09f46a98237022e112402b40559e5604c404e80f100aa387c049807b023a01fa049c0551c3e3cac098809d062238ac41b81c10126031c11b854d0afa3adc6834093812602540a48c1b179e2d1c0008c1481e301547958131013a0c4470f80f1023a0bc443d85a70472393c2ef8edc81e301ec0e081f081c3000c10b80968137000c10b809b023a011c79582f10bb604ba04dc0031cfe011c0ba816d062205cc10b858d0c160c8c07081171aa6026c251870504e10386023800302da085c1e880c50946026e2618e90812b2c345718ac700022c2a049cb1902923092023c00302e605b40ba8217000a04c47958097008e015404982e900fd024e0018175000a05b410b8173008e3cac02a809702620acc08b807f90f6374411a4047808e01568108d53022e0aca023c3110c160c8c73f85d50b9e011c41b8b1f185a052c2538ce2808f3cac2c18d9d1bf6148480840179d720ac2001c00300aa3d0400b879502b1005e0018055012a016402d809300e6005c00c8f411ece011c7868217005a182c25184c1097e130c2ea80f90ba2026c0e283d280ab085c30584a700063c3410b802d00aa39546aa858304ea3e3474e83590f55015610b802d000601541bf85d50006011c786835f02b23a2c0c14055800a085c0168003008e3c34305817b02ee3a5c070809d0baa09f470f80f100fe07c40aa883700a9055625f85f300c501fe0bd80471bfe1edc02a84bf00c63c2c25e82c280ab1c1444382c2808f001473a81b28007085c016860b000a000c03f8f651cea0154251829102f6173c25885d5008e0cb40d2407f8006085c016860b02c2128c382807f052205540bd8b2b0b9e17541918dff0a4e1eda0b0c003042e00b430584c3064637fc29384a7052205ec3c884b080ff05840018217005a182c251870505222f040bd80db0b9e31d42ea8139064637fc03f8e550f6d058610b802d0c1600141b08f651cea082402a84a30e0a0a44581817b02f205dc63a8b510baa2f6c0ee8c53058a091c45a808711dd015610b860b026a129c1484003842e182c2538161042e00b4305829118da05ec0bc817710e201542e785d50482130425f822b0005058610b802d04620a445e0817b02f205dc2ea824102c2036c3058705095204e4671807d0b9e20dc2c1881504ce09dc78e4241800a17542e7860b061e081476c813503ba1c140b48cad19c62fcc16288f711ea187c4784217800a01c473382168463182c2518161895e182c25384af097e08442708160845712346db420b9cea39541af4203800a3b3416c41db9ba209820dacac504fd06ae2718050831709442d4412b9f06404c7b082b081df0d144b240e381b20aca028c051014a12640da885e80a312e40da80a5093a11b402881ab096a076c071885b096e212c09580ef10f221bc439831f0bbe21da077c4b7099a0edc38f86f70dea18f436f87550f6220c41ac88590aee395c705882b01de21a442e87dd05361104722818b0fc904ae209822b025620f438f8ab50dea082c1a286df1c220c7c35c88410846210a071c1db096e216c2ea841301c5076e25b885510fa22540ed88b1096a16fc444889d1c2211044548d5d103a0db41c48ed31159076e25b88891bd612d4456889d09da15cc68a82310dee1f7441741ab836a06ac0ed8202845708ac42641db835601440da80a5093a17540ed885a81c7212c41c80e310b1076e42b8867109620e41a28376835706d44364051836a029424e80511cd6175442b85e106a2399c077c85b106621a442e871f0b9a110470886f51aba218c375871106da10b428084fb01de36ec28782db05a101460528051036a127442b80a5036a39ac733849d0356216c20985fd107220cc434824105ae0a2c305831903b612d442e41db8e3e11040ed86f48357399c73581ab10b6215c20985fd0483202c41c88331056218c145881080a306d4028823d90da080e433862110d101460da80a50baa127442b8e6710da12d425b82030bfa216c41c805110ba21644198def0b9a0a2c20b82338ba221920dac071000a399c05241ab8a4a3f6c15685f70356175417581b4846337ac45685cd082617f438f86f51cf21754424412b913220fc445812b10a1086e19d821b0679080642c885d0ee22192071c345156902960718217014a125c42f40a58972029209bc38910c9029610b886b042e08c442d80a50826171423681cb096e216442583090c7a2ad43a482010c0e20c4081ce571055029610b8231014a216a06ac7d71071029609b8081096e) (ReplayFast.packedGroup 6 0x13405e83b11fb60e0a044c17d02e2068c08c817d023a002c25c8609096a08340e18deb045205cc0ba8089021217546fe41098baa25f469c81df1baa2f12044c187006e05f408e8229009a0e5408c81d1041e06142ea82eb05363dcc41b8bbf16c233d467c8cb319ee2cac08480b3039e02220e8c04d1ffe3cbc13341c382fa04740d7c00b0b55068e0b6817c806f00dc583411982fa046400a84b51dc617c40748ebd0ba2007c1c185ab009a0ec425b8392831321b41008830830f11b4304818713e6061c00a830110b5061e00a846d0c12123a0c2c5831dc21d8c005417d80a213a209ec61b105901260248a5c8277182c6f58609010a12ea085c61f10c103fe6398bd7084e31ba07ec05d00b6032c1e740e588fa0d9a069c1f913fd03161538a10818306bc1e240a5814a091203ac35700e9003e6a3800e817f150c3f240b583663c8a04ec4b908f902660f4800b0511024e0d182b280eb05b41884071853e01c45d082bf16d901c615e82bb16d101be152813c8057388403a401787a20312003c17d0302001c44680051ee601c400b80d300dd005e0c08007111a01bc002809d1ee601c401785e502e60a6c1168227041e0a0c77a823b012600ac5e98bdb17ce04ec0c4818716de09bc00b402b800e223403782271e1a0a0c77a823b03020014060809d1ee601c40178173045a2a9c05a82ab00223034015809903a2304c626813b173902661ca8037111a083c05f80ff013102fe1ca8037041e2e4c07e8c7b017e1a3205ac007111a01bc11382831dea0604002809d1ee601c401785e502e60a6c1168aa70ce602d461086a1197102d6003888d00de08b455386730476089c10780b502021d941378189181502d601b823b111a083c7868c65192603fc0c4802903861a34653839504ba3aac1ef83690732336a049c29b000e2234037822d0302083c63a8bf901d6331407f8189055609bc66b406f816a024c003888d03020a3c0b9817d181631d46368bdb05ee0394037825d18a60b144af406f911a0a3c07280a702e601c403780c10e86042c2e9843307b9042e0b9809d03a6132a05ac0050126001c4468181051e061405a807101ca029c085847d098e074e2e783ea8217001c44688751e1a3a442e980f79a26132a072cb0f106d02d661c813f19c5024e003888d03020a3c00288750baa05cc038802d0061005e1558bee800f06040498173181608d40028291055630ac08582af1826074c57a80b5053630e407b82dd0d4a1a8c337818d099a05f40178bd30baa005c0728007088a021c622896102960fb207bc2bd02fa2f4a00bc29b05a6040407b865f0d4e351416e821f1842090460c8255002d09060e681d303aa306460983711841024e0c08092827b32cc1528bf9057e335a049c093165604f40b98c74812700140b98291012608e625a80d38ba600ba049c23502e605f414882ab02c60a6c04e84cd005e179428d84e117b6034c15e8092846b05cc0ad422b897e0842029c1e900a505461598004814b029409f815116f508960bd853c8417082c112858d0395089610584b91045082e1058b8b09722082105c609041606cc430420b8b9e13345bb4137845a38843448f790b0601d206ec13710b102161df85811bce02146f683368047037401141338b0204cc6f342098bfa1c4a101c46f0e4901260248b6309ae2d3a0f8c1b30c11065e14288c882571e1400540eb900e364413440a5980a05145c640979e72001203ec29305f900460088b2680f3004413c400b8022002a032c01110f5014e0088d88809f00443bd404d80221cb2011c0110045012e00880648093134c2678b4c8027004c197857f0b52168c0f48049019609fc0b68e72809301242198aed0093399c052847d01d6121201fc5cf005d004e10a84c706ae0c3c188807d1db2175c7b985cf1f96176c264801102563e0c1be8f6107220acc1e088dc8023025c008861700f10046008805300960124026804f007e1f0c261801280231dac00280530022399c101409780a6025a03cc0530025010e2a783fc802707c43f680118022180400980530411004e40085cf09721dac0258049032a00b2008c7f900f21dac02580490022013402780430c12126424d80970122004c25f821108a2065c19340438c121dac1058217005a0894021822b0463173c265422b8ed6085c2e9802c844b1dac10b849e8417012c024902a80f301e43b542098ff2187c3ef420391f21fb20f8c8010c4a1f7a0edc58303b5078632c89ce82af21a40ab8a3883bb257c192883883af007428941c18b6210720d9c4e5035506a641b87c4834b21840c8c16910d9003e6de800e82d3188c4344161874218da0aacf271c4d052e62a85d30f6904be14384588077075c01d40f9800a20ca070c12d03520ccc2db863d095a151c29f8ab8802b12d425c80e10baa0054294852b1bd6383c10685ef01e203e40c880a481f3004402487670efa1dbc3c187751a761dc472b883081e30efc2c08de71b7a089476d40e181c200542928fa71c1e139405240e1802a14942718fa6814b02942744053842e1daa00ac5d501e216ac2a580e107d203241f285a30b06005405e84fd00a603e413d877f0bee04746fe40f99e5e0e0400d8f14817b032405e40539bd616ac2d185830a9603841f485d301e235ec1f2838d1dea3894707812f01f2)))) (q (q (ReplayFast.packedGroup 6 0x2140068acb15ce2b342708b3e81e7029c0f88a19012e235418c80b1055e03cc0a5832909c214041d78a23188630ec2788c0e821302c4006819f15e60abc1098c1081f3029c0f88995131e021c31285cf133503ce5738c0304260abc5fe40e5814e07c4072402b812e00aa03ec0a7012e340406480990c1604dc2fb85d300f9029e00681f102fa173c05340a183e20214265407980b201741a088370b0601e405040a7810a07c405380df8ba6132a053cdeb012e160426280a701be379c3ce813281bf182404281f1093d029e3048097010a07c405380f300b21d3406f40f38de201e4095818e81bf127c5cd8c611af5033600681f102f902c6002800d8162003406f40b183e221840c8800d104d014e3128a12801b07c4042885f10c21824236800d0bae21942e78869088e31c40d1400d83e2003441980531cce2184436804d0baa05a2051c0971b29014e042805310bd01f604b81f101e5014e0f888610162033403e8dc710ae03e443683330dde07c44308dc710ae025c304846d10b61c9468a8d21076621641c2858101e23f446f38d7b07fa40647c180a300a503e600688330b9e004c434884b0bb6054a03ec0f903e2003441988610df618f46cb833310da182c18c83310bb6212c03e8838819b02c406680f9812e20ac006883303e607bc4258831066237da066c09703e220ac433855910c22ddc2eb886510b6132409288588163216c0f88861019a02c4199863d0dde11bc6908d7304060e1442c83b301f2219c0c08e6481f307c456880b0819b021442f40b1810a217c436800d1066399c04b8415109613241ae835b10b220c441c860908da358437d8d97008e376a04bc00d012e3ce44194085819a04ec3128085016212fc4ff40859b5204a407c8085027602c44e489ef021217445154129816213044ee80f9819a189409d4085816203343078084816304ec066860f03e2182c058800d019a03e479c860b063204a42608deb02ca231c2ea89db0ae2258c0de86b31cb10596066813b001a36a407c85d31bd63ce4094816510ae26fc4e088c5138e10f438186e90baa1aac6c7896082cb003409d80cd0c1203e42e98deb1e7211b409485fb07fe0ed40c4816510b623244f68d1903e615947fc4189876a15dc2fd885d13fa232c68c84ed03e61594691416582760ffc066800d0c1203e46f58f390c160c6423681290212219446985d51a3207cc4b68ef30d8504a609d80cd0982188c00681291b52261c4cb8989130a174c6f5898b0212264a094ce6701f103360f880cd08fa04a209dc1f1045504a60f880cd143d03ce6928128819b0334261886c819b36a426189cf098200144fa80cd146e12fc4f18a051fa610f468d86c5010e1bac3818164819b27d426089e3139e03345028675087a28a404b88db1a361b143758de90e0628c2066c5d30bc2033206bc6251e722352058c02f032101162f982b280770d0c14981f70c7e1a741268d6b058e0b2405881d504e500e630f82f50c0237fc11d82f5027620dc30f87ff0ff625d4315862903ee17e46ed86af0d5a1a1438780d7146215d40dd833905f61aa4284824d0d3207541ce80b10202011401d85c30d4a00e417140d78ba2033201cc69b051a15d40fb81bb06720bec71b86a90a121a64126803903aa0b5406b80b108520e74079413b899a18042ed85d51d21049627685730411037627685710f3102160f88366801b062414d81a5053600140f880851b52215c430885b001a216410588671bd6219408480de801b07c40428da90906216c42b818b10da17ec430829b0792037442e84110c4a10f4433860b0b02154400688630aa6068414681a7109639ac415400d9fb63c3c00681991e6503760f8813b024902160f88dad204e037442c829b0c16070c6f58084838707c40c5812481bb217c0c5886d01ba037e2e9885c81bb15dc1f781f110c2189443380df1bd603720d2c00510d1062e0c4829b000a173c43441898312131c14d80050346062c42e41a3899221620c5c1f10bca2f8c223818b0536062400284c30c1211b4638885e8317062414d80050bae21920c4c29b000a17940f881a4830b160c0c5412183d63c6a043c58d010e18b407281f10241054e103885a810f16340c2836702a6048411e80050c123ce4707846d0932235c4e589f1141e156420080870826320a0c2c121097221a40bec02f0c15054e0be858d06ce12dc0a9417d8992277a0a9c8df14e504862c6803109720d3a08cc03d11660dd406940e184860382007c58b001d02f605e8dd106c102f609080bd062a15341148dab03ca17c415840bd817a046474c80590db20d82090c12102320d8421984550db104860be8121090a00b443041219cce048400981530c2e0c42090c17d030902f605e85db02320acc0c486d90b9e3dba05ec2b71cce048418a854d040a079405e8dab00d20882090c2b70566046473381a31ee60c3c6fb8f8304fe15340f2805d1b5637a417881d90bc204840be8e9083470c341b0418986ae0c3a0c2ce671d2104760c488388233079c3d2401185660adc0f180111e35018e08d8062809b21b4026883881ab035443641098822367c1c4843d0da103160628a12812306cc016408983c22732005c4b70366002a026c3451095002e0be819302fa047400a84b50016022411b80910b0615f400d83930b56) (q (ReplayFast.packedGroup 6 0x3d64188217120d025e04b803081db03b40024097812e12e420440ed8026025205dc0bb166503862458bc881bb032409b4095842e0252021c3630085035e2fa812080e70f341b5400d801a12e410b80d6801b01cc263800c80e7003410880730b9e28ca039c62900e502062be85a880ef051c5df8145187101c66f58390806300c40074053826a014a037c06f00e2057c179400988fe002201dcd25007501d62ea8836807300e442e403d860e0d7a01dc7c104fd00e601f842510960214436803d106207dc01d882b0ac60384040803910c217542e880750956047201dc20f007e21b401e88310af2212c04287b10e9e1d5c3558b090c36038430e85d10baa219441c81bb007500f601f80d7007e00f4042884b1cae20ac02681f30ac6038403ac03f10be21b4042801510ae17446c2886501ba1bda026c86d0216021201ec03f10da0214085803f01ae00fc436884b009e005442b85d50ba2013443284ed0ae212ac42c8f8f007a1d4a027c0e1007f173c434809d0c520212005c00b0bea0b9c225804f0b5500f63ee8102806312e42ec82110062173c01e85d7145a01dc26184c9141e277c23980ec8063173c0188629007e01d40168084807f00fc04240778bb201dc25c89f880ef173c2ec81270bb201da04dc09b1ee503ce263800e811317e4720400980120222077c0090435039e0048da081cb00240ab40e18012088206bc0090395033e00480ce8103002404040d3801206b2018c0090061034600480fa819b002448c40c58012095a05ac009016902fe0048880816f00245e240b3801221c2058c00915c102ae0048704814f002455e40a380122ada050c009114d027e004833c813300244b9409780122442042c00910d5020e00484a080fb002451740778012280a039c0091469018e004833e80b7002425340578012128a029cd83062d010e004808f045a01cc5e24041822e018a01ec009147100d66e880731c2900ae00480c480533dcc7ba832f02d602f2013c00913160c94501400f80123a42006caad001302c47338035001207c4098811f001203342e781f1010a132c1f7817102ea17540b9816d0bca029c79580970cb6003c013802b001a07c408b819501563cac0988065014e025c32d80b105362d7c61b8cc316522fdc03681490ca6338435182ab19aa0404726402783e2002479580cd02ea17542e780850996084405380970cb6010c2e887e1007a029c0f880091e56025c32d84db1981003e00481f102e203340ba85d50b9e0214265817302da029c79580970cb604c40208e7f1e2a031c7108029003600640078ea30b0a353c41b832b004e00f600681f10422025c05380d3087a021401e80cd0b9e22cc02980e11359009e60d8be5174a32745aa8cbf198232dc01381cd14a602cc07a4053814e025c0cb843d01a5010600481f1001a05d40b682110082010c26d884e808707c406685d50b9e0844021843d131203bc4fa4043940a259c1a2898a808300240f8800d019a05d42ea85cf010a132c0b9816d014e3cac04b865b028600ae41b825f105214343f04029818e00aa004c0cd0b9e182430580090082036c78180cd01ce17dc2ea8085095217445488e8b027201dc01480a7012e3a64680817b00ae1f12020c029019a021400484a9012e07c401a8041111a3a9c449805b0baa174469281c502f6097c0d44041806a010c0428009008211b406685d500fa014c1d385f301620ad469c80a1203205ec2a78f3c80fb00a40048123014e003404b8085050220dc1af8119072d010e01a8029019a02140048041095202c4053809703e217540bc817b09961f1441b80530b1601f42fb82b516ea141c78b80430a3101f62c580b1014e0b9c3d687e104ce028c2a7838f2031014e2e880cc806b174c06640098c160024014c0e503e2174c108400983e200340178029012e029c0f8800901463404143807d064e0032014c0290b9e07c4017800c8053029c00481f106ce02c415580a70146025c0f88d01050202142e98609065217dc2e880990996162c3ce849e801300d404385cf006a014c3128009001a0214509899b025a00a2029c03503e22cdc10840358012029c006808503e22b2c50c802997fe138460e4009816e025c00680b1014e07c401a8009119e22fc06b812d11b60e8c1a64009812e002405b80350b2a16742c7888d148e09b401480f8806b021c04281f100a500a6006832103e6021c2f280970c1211b44468083025a02fc3e78c07169200a435786b10cfa18cc333821d077a0ee40b3809f020a194c32886a30cd6195c61385f5069a0632014c035001a0c8409680bf03e6020c18185b705320a5c38383bd07720eec04f845f0ca61bdc31a867d0052087205bc097001a029c04281f1132a2b2c46a8a0d03e60c8430589ef005e1b0437d8d970e1215ea004c0f90c16003405b800901a1014e50385cf00a5002604385d506321824236800d012e02140f88e8b0b9e174c5c182110ffa18941a08a13140a00244ba40b7863202c4304846d0536029c0068097010a07c456588d5141a28643f581f313de104c5b2810901e6049415487d903aa04a45738b71016e041c56e802f0866117c2f289ff0dea1bec17186df1b2e1a941818f29038104a600684e115b9049604b80a711aa02140068acb024a084c5fe814f16e5049605381f11432) (ReplayFast.packedGroup 6 0x130425f80d900420aac2f880030be6006c0c2801d00c10086003805b002601c426180070002024400280210072004c25f80d9000e0004012802700e212fc10884670986024401e8167023a0bb45ab8061101e00a4183809e807b01c404881030242014c2618039007a203c02e835f012e200c04e84df00ca0e6a02ec071020604840b5805380e200e40e3814b152100f603884c30072060401b8b17031e05240e340378072026430f8974804b001c03880010bee024200fc039038e075c0e4401d80e2130c01c8149062a3bd41af880e8027020c00340018072045c6a980011f9a01c42f880d28003004c80a817502e605c400380831e5604c403881171aa600140038039098612fc1e1802707ce3ab400f801d070204cc6bb85e300d6000409c8837055e0c42009c05b000f001c00982172029001e10b801300e200e4012803701b2001c0c1803d099603c40388037004a001c01c80d90026060c01e84cb0212000c5f0804980e203e201ecd13000a004c03880390f2a39d40b4835e800f004c78680071a26057201bc0710ba600b2012c0710b9e00b2009c071004a001410b8037002600ee2e7803c806f085c0128f8901ee174c0794025842e014c148802500ba001403d8039005e173c745818306be0cbc2e9821100761212012c077042e014c00282910556058c0ce81d500f60abc01c802f00fe084406c80370092043401240498bde062a012c141015a146c05d80490742058426e802500ce191c32886931816193c03683ff011501fe02982390521014e10b805280bb01c402e405380a601c404a85d30b9e045c6a984cb00e2049a029c117000a01c42578d5302ea000c02982af113e197404f407b800e01de03b84af01c101de10b80b280eb051c03b814d02be2dea038c217014d019611f8cb480c307d40608bc280b3130c0414039842e00e2025c663017d00e601c85d5005d00e6002804b1cd2085c01c404b842e012c2ea80868097012c00280bd00c1012e053811700b2012c0b78d5300c9016608b8d5300b2055c6b2806080cb055c187806080b3001417280868097012c2ed80a28097001415881311e56012c6a980590362175407e4059800a01641a880618baa011202cc14f00f50116007803d807201340438107005a00bc05c8d688073176c0074029800a0cbc0968c84804f005401c8061002a001400d80390986028c010c5d50786008401380bd097e13046928029007a203c0be835e807b3a2c0224029802a0f0c0a9825304b21ed418e40278ba600842ea846907861304013817d06be39d401d402782aa174c00a83c300860f9c1d587b5025e1c0408a880f019e094c3648074804317bc069401b898612fc260821109c200a42618015007211a425f84c10422018400280270ba2175400d8327006a008403282b502fe08bc05b40218be20374069401b802a00141e18e8b204a0abc2fb81390202040c03283e70702006c00f802101d2071402c803d00bb1d74077403d8152203c02e803d02cd01962fb83c3006a05240b381df1dea017626d80ae804f12fc108803908d20d3426180150982018402e80050baa32440f6810f027e3a2c01480bd006a0524013807506be03fa030c0870121017626084bf042211a401c84c3002a019402e8061075217441c9801b003e03a4193810f011e166c0c44065814601c201cc4c3014605c40ba817302da00e425f8131023e08441e184c300ca034c0408157029e003c2ea81df062e130c03a85f100fd0196098811f002a0014810800f007f17dc15a812303ca059a01cc3c31d5a007c08b8f2b026201946a984c3001e028c1f380d302863c62014c40701890056042803f021612bc014801510bd00a60c8885c802b082c0c8803901aa04ec41580291066171c0ff8015082a215c6c28e3d0dea0c646b28839011208ca09dc191007200fc027813c81ab065c06a85d510710356257820b0572065c0c3813b0ac6064401f860f0416217442f8859082a2ad41a080d5023206e4119413b895e065c1058015007e0ae40c880390c1e04ec42e885f10ae218c6c285c30c7a38f43aa83191eca20c406a8e7c832f21a430d803e832300fc25a810a807f00fc436418f84b6066c538418d8242034a04ecb0505fd00065fa8caf16ba33040008cd2809f0634002804e8057133404e4009801200aa0c6c09b065e021c05e418b8b2e034a026c0050072131c25a804c801b0f4c00640ed81da0032038c07100190206040800c8017002c0064095812a0032014c029001901e603c800c806b00d40064187830e003205ec0bd00190246048800c831306bc006406b80d60032078c0f100190616114800c81fb03f400640138026003200ac015001903be077800c82fb0614006416b83b60032001c003001905a672b800c82cf0c4c00641659ed60032016c02d0019055e6e8800c817302e4006415385de00320a7c7410019052e1aa800c82931b540064145842a00320a1c683001904ee3c7800c82733f6c00641379af60032099ceb5001904b672a800c82572a1400641299b9a0032093cde7001904966aa800c8247149400641218a42003208ec5a1001904662c1800c8213160400641078afe0032082c57d0019040e295800c820314a400640fb84ea003207cc5a9001903d62d1800c81a716ac006409781ea133404b85cf01a5))) (q (q (ReplayFast.packedGroup 5 0xd7c0078003004e00041f1884e801f000c689800700e2000c095800b000a002404d80450b9e037a001c05b0006002400580050136003c055803b0012002c002809b001a000401c835f106e2292007c0030012002c002809b001a000401c84c306be20dc07088a4800700240058005013601c4000804b00050036005800700e2046400480fb02e605d4131400b801e0034002800900023dd400584c301060564073815a80170024000807100720594005883700860292006c071005a003c00285d30019003e038816900110036108800d00123dd401c883706be01c406985ef0f8900360388144801300040068217001200440ad40098012001c007400d8012001c006800f82ea02da006c00d000a002400080c901ce1d740da400d801a174c00782170422004c0388039090a035c0694013842e084400280090026001c05b823b001e00044468039056a3ae4000811109aa13840bf82188027002404f875d012d003e0008009001a003c0388217000a2234003809f0b9e1d7404b808300b612fc0138d3f0422041400f8013100603240da401380022e8c01b81bb1462187c03e400f80e2085c0028e7f1e2a198c1f1801902523cac0db82b4801b002404f800d00e203b2006c217001d00260038315042e0114000800900d205644468007000a0c5410b80710072004c17382e9002e034c0c480d70242043c4be847d001a01e41af80a4802f0bb4797901c802700040a84009842e00140008009018e3a8c15940098026173c0038315001201c408c8013042e0014003800100720acc8108ea30ba2030c4be82608027001400080391ad1001e0388035000e00040ad81ab0023020c02d802715b9002e000803906be20dc3804009800200e41af80470539001e00380010a9e15340058d4b009a0024008801b20420aca008c0710446055a005c54f0a9a0014004800b013e01c4102803302ad002e2a7854d00e20024159902102ad002603880f90016139c01f40078a9e153400080710072002400380110026013c096804d106e00ac2618fcd1e56131c04981fd003a038c041801700de03940ee80b0803b00ac0174013802215340388013019603e2009c0010026018c04f8205036a006e2a680488027004400980090002015400b821700b2003a009c0c71c4100460388035000201c4048815a801301c4004801101da0112008c00f0013000401c802b001200141598d69150e3dbc0ac801100a1002601c830706be07ec04f4007800200e40038009014a3f340a84009805e001e00081b300ea03ac015854f0a9a12bc0c9887f114a0fa40044001800e06cc00380710002024400280390026) (ReplayFast.packedGroup 3 0x26001804d05d2002404f82b3000202d40018009013e173c10b85d30081002610b8003001a17bc03880030012000402685d30072002c07d883705d2372408b8211016a0892006c003009a0ba42fb804d0012000c174811b1b910026038800b0006085c0c680088017173c001400980060134174805f000201c401c817b02f205dc0928837038e02d414a8ffb0142130425f8211091a121c066400782da0002001c2170089000610b800f0106001c03880030256002400580051e5604c40068001007212fc69f83c3020a071c1c881bf002238c40398195022605cc0468022802300e4004800b000a026c00684c3106e)) (q (ReplayFast.packedGroup 2 0x4d411885ef026d000e000800301b6002407440038006002c10b800d00e2003c008810901bd004600180710be203d2007c00b042e000c00685f3042e12fc108800102da05ec0bb8179101e1212006c00102da003405f800f000211a4041400f801a027c0008071007205ec0bc8b95024a20da006c2b30099) (ReplayFast.packedGroup 1 0xa80050006085c01885d3000e000c0388217000204d405e830b046204ac02b80d1090a000c03882170002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23932 : (runProg 6 (evenMask 217) (s23932,get4 s23932 0) p23932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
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
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h106 h111 h118 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23932 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4468 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1059 117),(R (R Z5622 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2033,Z7296,Z2033,Z2033⟩,Z3158⟩,⟨⟨Z225,(R Z4851 u78 78),Z225,Z225⟩,⟨(R Z1230 u96 96),(R Z5766 u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2358,Z7481,Z2358,Z2358⟩,Z3534⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1471,Z6788,Z1471,Z1471⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),Z3775⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z5472 u106 106),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R Z1762 u106 106),Z7063,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2835 117),(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4634,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,(R (R Z5638 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2161,Z7339,Z2161,Z2161⟩,(R u64 Z3269 64)⟩,⟨⟨(R u79 Z315 79),(R Z4878 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1308,Z5837,Z1308,Z1308⟩,⟨(R (R Z2397 u78 78) u106 106),Z7579,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3582⟩,⟨⟨(R u68 Z592 68),Z5306,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1508,(R Z6842 u104 104),Z1508,Z1508⟩,Z2697,Z3827⟩,⟨⟨Z869,Z5531,Z869,Z869⟩,⟨(R u4 Z1836 4),Z7098,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2892,Z4222⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4807 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1137,Z5662,Z1137,Z1137⟩,⟨Z2245,(R Z7384 u104 104),Z2245,Z2245⟩,Z3341⟩,⟨⟨(R u68 Z361 68),Z5112,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1352,Z6716,Z1352,Z1352⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z7654 u104 104),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3637⟩,⟨⟨Z656,(R (R Z5347 u32 32) u96 96),Z656,Z656⟩,⟨Z1553,Z6913,Z1553,Z1553⟩,(R u53 Z2729 53),Z3874⟩,⟨⟨Z964,(R (R Z5589 u32 32) u96 96),Z964,Z964⟩,⟨(R u117 Z1903 117),Z7147,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2950 57),Z4354⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,Z5717,Z1178,Z1178⟩,⟨(R Z2319 u47 47),(R Z7438 u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3441⟩,⟨⟨Z453,Z5147,Z453,Z453⟩,⟨Z1418,Z6744,Z1418,Z1418⟩,⟨(R u64 Z2474 64),Z7736,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3712⟩,⟨⟨Z672,(R (R Z5431 u32 32) u96 96),Z672,Z672⟩,⟨Z1659,Z7005,Z1659,Z1659⟩,(R u53 Z2761 53),(R Z3982 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R Z5606 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1959,(R Z7221 u104 104),Z1959,Z1959⟩,(R u123 (R u121 Z3041 121) 123),(R (R Z4446 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1067 117),(R (R Z5626 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2040,Z7302,Z2040,Z2040⟩,(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨Z249,(R Z4858 u78 78),Z249,Z249⟩,⟨(R Z1234 u96 96),(R Z5781 u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2362,Z7492,Z2362,Z2362⟩,Z3545⟩,⟨⟨(R u4 Z561 4),(R (R Z5241 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,Z6796,Z1476,Z1476⟩,(R Z2639 u59 59),Z3784⟩,⟨⟨Z773,(R (R (R Z5511 u32 32) u96 96) u106 106),Z773,Z773⟩,⟨Z1782,Z7071,Z1782,Z1782⟩,(R u117 Z2847 117),(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4726,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1113,(R (R Z5642 u32 32) u96 96),Z1113,Z1113⟩,⟨Z2204,Z7348,Z2204,Z2204⟩,(R u64 Z3276 64)⟩,⟨⟨Z330,(R Z4893 u78 78),Z330,Z330⟩,⟨Z1325,Z5865,Z1325,Z1325⟩,⟨(R u111 Z2428 111),Z7586,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3589⟩,⟨⟨Z607,(R (R Z5327 u32 32) u96 96),Z607,Z607⟩,⟨Z1518,Z6851,Z1518,Z1518⟩,Z2709,Z3835⟩,⟨⟨Z885,Z5541,Z885,Z885⟩,⟨(R u68 Z1854 68),(R Z7112 u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R (R (R Z2909 u104 104) u118 118) u128 128),(R (R Z4261 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4812 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1151,(R Z5670 u106 106),Z1151,Z1151⟩,⟨Z2254,Z7398,Z2254,Z2254⟩,Z3355⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1367 u59 59),Z6726,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z7673 u104 104),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3677⟩,⟨⟨Z660,(R (R Z5351 u32 32) u96 96),Z660,Z660⟩,⟨Z1571,(R Z6926 u104 104),Z1571,Z1571⟩,(R u53 Z2736 53),Z3878⟩,⟨⟨Z969,(R (R Z5594 u32 32) u96 96),Z969,Z969⟩,⟨(R u117 Z1911 117),(R Z7159 u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z2954 57),(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,Z5731,Z1182,Z1182⟩,⟨(R u111 Z2325 111),(R Z7447 u104 104),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3458⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z5195 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1436,Z6767,Z1436,Z1436⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7754 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3718⟩,⟨⟨Z678,(R (R Z5435 u32 32) u96 96),Z678,Z678⟩,⟨(R u65 Z1698 65),Z7040,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u53 Z2807 53),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z1974 u104 104) u118 118),Z7238,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u64 Z3070 64),(R (R Z4454 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4562 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1082,(R (R Z5630 u32 32) u96 96),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z7315,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z276 u78 78),(R (R Z4863 u78 78) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1245 57),(R Z5788 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2366,Z7512,Z2366,Z2366⟩,Z3566⟩,⟨⟨(R u68 Z574 68),(R (R Z5245 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z6823 u104 104),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2667,Z3799⟩,⟨⟨(R u79 Z791 79),(R (R Z5515 u32 32) u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1816,Z7077,Z1816,Z1816⟩,Z2869,Z4154⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1124 u118 118),(R (R Z5646 u32 32) u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2215 u47 47) u59 59),Z7357,(R (R Z2215 u47 47) u59 59),(R (R Z2215 u47 47) u59 59)⟩,Z3317⟩,⟨⟨(R u4 Z340 4),(R Z4902 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1336 u89 89) u122 122),Z6329,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R u111 Z2432 111),Z7600,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3595⟩,⟨⟨(R u79 Z637 79),Z5339,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1533,(R Z6872 u104 104),Z1533,Z1533⟩,Z2717,Z3854⟩,⟨⟨Z899,Z5558,Z899,Z899⟩,⟨(R Z1865 u104 104),Z7119,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u57 Z2918 57),(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4817 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1157,Z5684,Z1157,Z1157⟩,⟨(R Z2290 u106 106),Z7418,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3382⟩,⟨⟨(R u1 Z392 1),(R (R Z5121 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1388 u89 89),Z6734,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨(R u64 Z2466 64),Z7693,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3683⟩,⟨⟨Z664,(R Z5381 u106 106),Z664,Z664⟩,⟨(R u79 Z1591 79),Z6942,(R u79 Z1591 79),(R u79 Z1591 79)⟩,(R (R (R u117 (R Z2752 u113 113) 117) u118 118) u125 125),Z3883⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1919,Z7183,Z1919,Z1919⟩,(R u123 (R u121 Z3027 121) 123),(R (R (R Z4432 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4839 u78 78) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1207 u32 32),Z5746,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2350,(R Z7455 u104 104),Z2350,Z2350⟩,Z3475⟩,⟨⟨(R Z514 u15 15),Z5215,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1445 u96 96),(R Z6773 u104 104),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2576,Z7778,Z2576,Z2576⟩,Z3733⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R (R Z5440 u32 32) u96 96),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1720,Z7053,Z1720,Z1720⟩,(R u53 Z2817 53),(R (R Z4010 u78 78) u106 106)⟩,⟨⟨(R u53 Z1030 53),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1984,Z7248,Z1984,Z1984⟩,(R u123 Z3087 123),(R (R Z4458 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4586 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1098,(R (R Z5634 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2140,Z7328,Z2140,Z2140⟩,(R u111 Z3257 111)⟩,⟨⟨Z291,(R Z4873 u78 78),Z291,Z291⟩,⟨(R u57 Z1254 57),Z5821,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2377,Z7542,Z2377,Z2377⟩,Z3574⟩,⟨⟨(R u68 Z586 68),(R Z5275 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,Z6830,Z1500,Z1500⟩,Z2677,Z3806⟩,⟨⟨(R u65 Z843 65),(R (R Z5519 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1825 4),Z7085,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u64 Z2877 64),Z4178⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1128 u118 118),(R (R Z5650 u32 32) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u123 (R u111 Z2234 111) 123),Z7366,(R u123 (R u111 Z2234 111) 123),(R u123 (R u111 Z2234 111) 123)⟩,Z3331⟩,⟨⟨(R u4 Z347 4),(R (R Z5075 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1341,Z6515,Z1341,Z1341⟩,⟨(R u111 (R u79 Z2437 79) 111),Z7639,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3611⟩,⟨⟨(R Z650 u78 78),(R (R Z5343 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1548 u96 96),Z6888,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u53 Z2724 53),Z3864⟩,⟨⟨Z917,Z5583,Z917,Z917⟩,⟨(R u53 Z1885 53),Z7133,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R u57 Z2929 57) u59 59),Z4290⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1165,(R Z5708 u106 106),Z1165,Z1165⟩,⟨(R Z2294 u106 106),Z7429,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3424⟩,⟨⟨(R u65 Z415 65),(R (R Z5125 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1404,Z6739,Z1404,Z1404⟩,⟨(R u64 Z2470 64),(R Z7718 u104 104),(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3694⟩,⟨⟨Z668,Z5411,Z668,Z668⟩,⟨(R u79 Z1596 79),Z6992,(R u79 Z1596 79),(R u79 Z1596 79)⟩,(R u53 Z2757 53),Z3887⟩,⟨⟨(R u68 Z999 68),(R (R Z5602 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1948,Z7197,Z1948,Z1948⟩,(R u123 (R u121 Z3037 121) 123),(R (R Z4441 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4846 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1218,(R Z5757 u106 106),Z1218,Z1218⟩,⟨Z2354,(R Z7474 u104 104),Z2354,Z2354⟩,Z3527⟩,⟨⟨Z543,(R (R Z5222 u32 32) u96 96),Z543,Z543⟩,⟨Z1458,Z6782,Z1458,Z1458⟩,⟨Z2602,Z7792,Z2602,Z2602⟩,Z3739⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5447,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1735,Z7058,Z1735,Z1735⟩,(R u53 Z2821 53),(R Z4022 u78 78)⟩,⟨⟨(R u53 Z1043 53),(R (R Z5618 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u111 Z2018 111),Z7261,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u57 (R u53 Z3110 53) 57),(R (R Z4464 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4474 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1062 117),(R (R Z5623 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2034,Z7297,Z2034,Z2034⟩,(R u64 Z3171 64)⟩,⟨⟨Z228,(R Z4855 u78 78),Z228,Z228⟩,⟨Z1231,(R Z5767 u106 106),Z1231,Z1231⟩,⟨Z2359,Z7489,Z2359,Z2359⟩,Z3536⟩,⟨⟨(R u4 Z555 4),(R (R Z5238 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1472,Z6789,Z1472,Z1472⟩,Z2613,Z3778⟩,⟨⟨(R u79 Z752 79),Z5487,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1763 u106 106),Z7064,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2836 117),(R Z4048 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4638,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1104,(R (R Z5639 u32 32) u96 96),Z1104,Z1104⟩,⟨Z2162,Z7341,Z2162,Z2162⟩,(R u64 Z3270 64)⟩,⟨⟨(R u79 Z316 79),(R Z4881 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1310,Z5852,Z1310,Z1310⟩,⟨(R Z2398 u78 78),Z7580,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3583⟩,⟨⟨Z599,(R (R Z5314 u32 32) u96 96),Z599,Z599⟩,⟨Z1509,Z6843,Z1509,Z1509⟩,Z2698,Z3829⟩,⟨⟨Z875,Z5536,Z875,Z875⟩,⟨(R u4 Z1837 4),(R Z7101 u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R (R (R Z2906 u104 104) u118 118) u128 128),Z4238⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4808 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1141,(R Z5663 u106 106),Z1141,Z1141⟩,⟨Z2246,(R Z7386 u104 104),Z2246,Z2246⟩,Z3351⟩,⟨⟨(R u68 Z365 68),Z5114,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1355,Z6718,Z1355,Z1355⟩,⟨(R u111 (R u79 Z2443 79) 111),Z7655,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3671⟩,⟨⟨Z657,(R (R Z5348 u32 32) u96 96),Z657,Z657⟩,⟨Z1564,Z6917,Z1564,Z1564⟩,(R u53 Z2731 53),Z3875⟩,⟨⟨Z966,(R (R Z5590 u32 32) u96 96),Z966,Z966⟩,⟨(R u117 Z1905 117),Z7148,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z2951 57),(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,Z5722,Z1179,Z1179⟩,⟨Z2320,Z7439,Z2320,Z2320⟩,Z3451⟩,⟨⟨Z459,(R Z5156 u106 106),Z459,Z459⟩,⟨(R Z1420 u32 32),Z6755,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 Z2481 111),Z7737,(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3713⟩,⟨⟨Z675,(R (R Z5432 u32 32) u96 96),Z675,Z675⟩,⟨(R u1 Z1663 1),(R Z7022 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2762 53),(R Z3984 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R (R Z5607 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,Z7223,Z1968,Z1968⟩,(R u123 Z3050 123),(R (R Z4447 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4502,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1069 117),(R (R Z5627 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2044,Z7303,Z2044,Z2044⟩,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨Z251,(R (R Z4859 u78 78) u106 106),Z251,Z251⟩,⟨(R u57 Z1239 57),(R Z5782 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2363,Z7504,Z2363,Z2363⟩,Z3547⟩,⟨⟨(R u4 Z563 4),(R (R Z5242 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1481,Z6809,Z1481,Z1481⟩,Z2646,Z3786⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z5512 u32 32) u96 96),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1813,Z7072,Z1813,Z1813⟩,(R u117 Z2848 117),(R (R Z4139 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1114,(R (R Z5643 u32 32) u96 96),Z1114,Z1114⟩,⟨(R (R Z2210 u47 47) u59 59),Z7349,(R (R Z2210 u47 47) u59 59),(R (R Z2210 u47 47) u59 59)⟩,(R u64 Z3278 64)⟩,⟨⟨Z334,(R Z4896 u78 78),Z334,Z334⟩,⟨Z1326,Z5957,Z1326,Z1326⟩,⟨(R u111 Z2429 111),Z7588,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3591⟩,⟨⟨Z608,Z5328,Z608,Z608⟩,⟨Z1519,Z6852,Z1519,Z1519⟩,Z2710,Z3837⟩,⟨⟨Z894,(R Z5544 u106 106),Z894,Z894⟩,⟨(R u68 Z1859 68),Z7113,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R (R (R Z2911 u104 104) u118 118) u128 128),(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1153,(R Z5671 u106 106),Z1153,Z1153⟩,⟨Z2285,Z7406,Z2285,Z2285⟩,Z3357⟩,⟨⟨(R u68 Z377 68),(R (R Z5118 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u123 Z1374 123),Z6727,(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨(R u111 Z2448 111),Z7680,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3679⟩,⟨⟨Z661,Z5355,Z661,Z661⟩,⟨(R (R Z1574 u15 15) u32 32),Z6934,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,(R u117 Z2744 117),Z3880⟩,⟨⟨(R u4 Z976 4),(R (R Z5595 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1913 117),(R Z7161 u104 104),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u57 Z2955 57),(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1185,Z5734,Z1185,Z1185⟩,⟨(R (R Z2346 u105 105) u125 125),Z7448,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3469⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5208,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1441 u96 96),Z6768,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7755 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3719⟩,⟨⟨(R u79 Z734 79),(R (R Z5436 u32 32) u96 96),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R Z1706 u105 105) u113 113),Z7042,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u53 Z2808 53),(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1975 u118 118),(R Z7242 u104 104),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u64 Z3071 64),(R (R Z4455 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4566 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R (R Z5631 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z7316,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3237 u47 47) u59 59)⟩,⟨⟨(R Z279 u78 78),(R (R Z4866 u78 78) u106 106),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1248 57),Z5794,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2367,Z7518,Z2367,Z2367⟩,Z3568⟩,⟨⟨(R u68 Z577 68),(R (R Z5246 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1497 u125 125),Z6824,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2668,Z3801⟩,⟨⟨(R u79 Z793 79),(R (R Z5516 u32 32) u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1817,Z7078,Z1817,Z1817⟩,Z2871,Z4158⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1125 u118 118),(R (R Z5647 u32 32) u96 96),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u123 (R u111 Z2221 111) 123),Z7358,(R u123 (R u111 Z2221 111) 123),(R u123 (R u111 Z2221 111) 123)⟩,Z3319⟩,⟨⟨(R u4 Z341 4),(R Z4903 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1337 u89 89) u122 122),Z6453,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u111 Z2433 111),Z7601,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3596⟩,⟨⟨(R u79 Z639 79),(R (R Z5340 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1535,Z6874,Z1535,Z1535⟩,Z2718,Z3860⟩,⟨⟨Z908,Z5565,Z908,Z908⟩,⟨Z1871,Z7123,Z1871,Z1871⟩,(R u57 Z2926 57),Z4278⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4823 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1158,Z5685,Z1158,Z1158⟩,⟨(R Z2291 u106 106),Z7419,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3385⟩,⟨⟨(R u1 Z398 1),(R (R Z5122 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,Z6736,Z1394,Z1394⟩,⟨Z2467,(R Z7699 u104 104),Z2467,Z2467⟩,Z3684⟩,⟨⟨Z665,Z5389,Z665,Z665⟩,⟨(R u79 Z1593 79),Z6966,(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u53 Z2754 53),Z3884⟩,⟨⟨(R u4 Z984 4),(R (R Z5599 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1940,Z7184,Z1940,Z1940⟩,(R u123 (R u121 Z3028 121) 123),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4840 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1208 u32 32),Z5751,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2351,Z7456,Z2351,Z2351⟩,Z3489⟩,⟨⟨(R Z515 u15 15),Z5218,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1446 u96 96),Z6774,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2581,(R Z7782 u104 104),Z2581,Z2581⟩,Z3735⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z5441 u32 32) u96 96),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1723,Z7054,Z1723,Z1723⟩,(R u53 Z2818 53),(R Z4014 u78 78)⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1998 u47 47),Z7253,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u123 Z3088 123),(R (R Z4461 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4590,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1100,(R (R Z5635 u32 32) u96 96),Z1100,Z1100⟩,⟨Z2149,Z7334,Z2149,Z2149⟩,(R u64 Z3265 64)⟩,⟨⟨(R Z302 u15 15),(R Z4874 u78 78),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1288,Z5827,Z1288,Z1288⟩,⟨Z2382,Z7544,Z2382,Z2382⟩,Z3575⟩,⟨⟨(R u68 Z587 68),Z5290,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1505,Z6834,Z1505,Z1505⟩,Z2692,Z3808⟩,⟨⟨(R u65 Z849 65),(R (R Z5520 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1827 4),Z7087,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2878,(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4801 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1129,(R (R Z5651 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2242,(R Z7371 u104 104),Z2242,Z2242⟩,Z3333⟩,⟨⟨(R u4 Z351 4),(R (R Z5089 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1346,Z6581,Z1346,Z1346⟩,⟨(R u111 Z2438 111),Z7643,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3613⟩,⟨⟨Z653,(R (R Z5344 u32 32) u96 96),Z653,Z653⟩,⟨(R (R Z1549 u78 78) u96 96),Z6892,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u53 Z2725 53),Z3866⟩,⟨⟨Z935,Z5585,Z935,Z935⟩,⟨(R u53 Z1888 53),(R Z7139 u104 104),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2947 57),Z4298⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1167,(R Z5709 u106 106),Z1167,Z1167⟩,⟨Z2295,Z7430,Z2295,Z2295⟩,Z3425⟩,⟨⟨(R u65 Z418 65),(R (R Z5126 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1410,Z6741,Z1410,Z1410⟩,⟨(R u64 Z2471 64),(R Z7719 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3707⟩,⟨⟨Z669,Z5414,Z669,Z669⟩,⟨(R u79 Z1598 79),Z6997,(R u79 Z1598 79),(R u79 Z1598 79)⟩,(R u53 Z2758 53),Z3890⟩,⟨⟨(R u68 Z1002 68),(R (R Z5603 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1949,Z7198,Z1949,Z1949⟩,(R u123 (R u121 Z3038 121) 123),(R (R Z4442 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4847 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1221,(R Z5759 u106 106),Z1221,Z1221⟩,⟨Z2355,(R Z7475 u104 104),Z2355,Z2355⟩,Z3530⟩,⟨⟨Z546,Z5234,Z546,Z546⟩,⟨Z1459,Z6783,Z1459,Z1459⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),Z7799,(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩,Z3741⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z5463,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1744,Z7059,Z1744,Z1744⟩,(R u53 Z2822 53),(R Z4026 u78 78)⟩,⟨⟨(R u117 Z1053 117),(R (R Z5619 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u111 Z2023 111),(R Z7278 u104 104),(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4465 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4478,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1064 117),(R (R Z5624 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2036,Z7298,Z2036,Z2036⟩,(R u64 Z3174 64)⟩,⟨⟨Z242,(R Z4856 u78 78),Z242,Z242⟩,⟨(R Z1232 u96 96),(R Z5772 u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2360,Z7490,Z2360,Z2360⟩,Z3540⟩,⟨⟨(R u4 Z557 4),(R (R Z5239 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1473,Z6793,Z1473,Z1473⟩,(R Z2634 u59 59),Z3780⟩,⟨⟨Z758,(R (R Z5509 u32 32) u96 96),Z758,Z758⟩,⟨Z1765,Z7068,Z1765,Z1765⟩,(R u117 Z2844 117),Z4126⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4650,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1105,(R (R Z5640 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2189,Z7344,Z2189,Z2189⟩,(R u64 Z3272 64)⟩,⟨⟨Z323,(R Z4887 u78 78),Z323,Z323⟩,⟨Z1311,Z5856,Z1311,Z1311⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7582 u104 104),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3585⟩,⟨⟨Z605,Z5319,Z605,Z605⟩,⟨Z1510,Z6844,Z1510,Z1510⟩,Z2703,Z3830⟩,⟨⟨Z877,Z5538,Z877,Z877⟩,⟨(R u68 Z1848 68),Z7109,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z2907 u118 118) u128 128),Z4242⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4810 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1143,(R Z5664 u106 106),Z1143,Z1143⟩,⟨Z2247,Z7388,Z2247,Z2247⟩,Z3352⟩,⟨⟨(R u68 Z366 68),(R (R Z5115 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1358,Z6719,Z1358,Z1358⟩,⟨(R u111 (R u79 Z2445 79) 111),Z7656,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3674⟩,⟨⟨Z658,(R (R Z5349 u32 32) u96 96),Z658,Z658⟩,⟨Z1566,Z6919,Z1566,Z1566⟩,(R u53 Z2732 53),Z3876⟩,⟨⟨Z967,(R (R Z5591 u32 32) u96 96),Z967,Z967⟩,⟨(R u117 Z1907 117),Z7150,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2952 57),Z4406⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,Z5724,Z1180,Z1180⟩,⟨(R Z2321 u47 47),Z7440,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3455⟩,⟨⟨Z461,Z5169,Z461,Z461⟩,⟨Z1424,Z6759,Z1424,Z1424⟩,⟨(R u111 Z2484 111),Z7744,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3715⟩,⟨⟨Z676,(R (R (R Z5433 u32 32) u96 96) u106 106),Z676,Z676⟩,⟨(R u65 Z1689 65),(R Z7023 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2763 53),(R Z3986 u78 78)⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R (R Z1971 u104 104) u118 118),Z7229,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3052,(R (R Z4450 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1070,(R (R Z5628 u32 32) u96 96),Z1070,Z1070⟩,⟨Z2055,Z7307,Z2055,Z2055⟩,(R (R (R Z3208 u118 118) u125 125) u128 128)⟩,⟨⟨Z264,(R (R Z4860 u78 78) u106 106),Z264,Z264⟩,⟨(R u57 Z1242 57),(R Z5785 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2364,Z7508,Z2364,Z2364⟩,Z3550⟩,⟨⟨(R u4 Z564 4),(R (R Z5243 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1487,Z6820,Z1487,Z1487⟩,(R u123 Z2659 123),Z3787⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5513 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1814,Z7073,Z1814,Z1814⟩,Z2859,Z4142⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4765 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,(R (R Z5644 u32 32) u96 96),Z1116,Z1116⟩,⟨(R (R Z2212 u47 47) u59 59),Z7353,(R (R Z2212 u47 47) u59 59),(R (R Z2212 u47 47) u59 59)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u4 Z335 4),(R Z4897 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,Z6009,Z1328,Z1328⟩,⟨(R u111 Z2430 111),Z7593,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3593⟩,⟨⟨Z609,Z5334,Z609,Z609⟩,⟨Z1520,(R Z6869 u104 104),Z1520,Z1520⟩,Z2715,Z3839⟩,⟨⟨Z895,(R Z5547 u106 106),Z895,Z895⟩,⟨(R u68 Z1860 68),Z7114,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u57 Z2916 57),(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4814 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1155,Z5680,Z1155,Z1155⟩,⟨Z2287,Z7407,Z2287,Z2287⟩,Z3373⟩,⟨⟨Z387,(R (R Z5119 u32 32) u96 96),Z387,Z387⟩,⟨(R u123 Z1376 123),Z6732,(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨Z2454,Z7683,Z2454,Z2454⟩,Z3680⟩,⟨⟨Z662,Z5364,Z662,Z662⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z6940 u104 104),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,(R u117 Z2745 117),Z3881⟩,⟨⟨(R u4 Z978 4),(R (R Z5596 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),Z7163,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u57 Z2956 57),(R (R (R Z4429 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1186,Z5736,Z1186,Z1186⟩,⟨Z2348,Z7449,Z2348,Z2348⟩,Z3470⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5209 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1442 u96 96),Z6769,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7759,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3721⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z5438 u32 32) u96 96),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1712,Z7044,Z1712,Z1712⟩,(R u53 Z2809 53),(R Z4002 u78 78)⟩,⟨⟨Z1023,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1023,Z1023⟩,⟨(R (R Z1976 u104 104) u118 118),Z7243,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R Z3076 u59 59),(R (R Z4456 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4574 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1095,(R (R Z5632 u32 32) u96 96),Z1095,Z1095⟩,⟨(R u57 Z2095 57),Z7323,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u123 (R u111 Z3254 111) 123)⟩,⟨⟨(R Z280 u78 78),(R (R Z4867 u78 78) u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1251 57),Z5795,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2368,Z7522,Z2368,Z2368⟩,Z3569⟩,⟨⟨(R u68 Z581 68),Z5261,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1498 u89 89) u125 125),Z6825,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2671,Z3803⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5517 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1818,Z7082,Z1818,Z1818⟩,(R u64 Z2874 64),Z4162⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4793 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1126 u118 118),(R (R Z5648 u32 32) u96 96),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u123 Z2225 123),(R Z7364 u104 104),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3321⟩,⟨⟨(R u4 Z345 4),Z5058,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1338 u89 89) u122 122),Z6497,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R u111 (R u79 Z2434 79) 111),(R Z7618 u104 104),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3606⟩,⟨⟨(R u79 Z641 79),(R (R Z5341 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1544,Z6876,Z1544,Z1544⟩,(R u53 Z2721 53),Z3861⟩,⟨⟨Z911,Z5574,Z911,Z911⟩,⟨(R u53 Z1874 53),Z7128,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2927 57),Z4282⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4825 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,Z5686,Z1161,Z1161⟩,⟨(R Z2292 u106 106),Z7425,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3413⟩,⟨⟨(R u1 Z401 1),(R (R Z5123 u32 32) u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1397,Z6737,Z1397,Z1397⟩,⟨(R u64 Z2468 64),Z7700,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3691⟩,⟨⟨Z666,Z5394,Z666,Z666⟩,⟨Z1594,Z6973,Z1594,Z1594⟩,(R u53 Z2755 53),Z3885⟩,⟨⟨(R u4 Z987 4),(R (R Z5600 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1945,Z7191,Z1945,Z1945⟩,(R u123 (R u121 Z3029 121) 123),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4841 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1212,Z5752,Z1212,Z1212⟩,⟨Z2352,Z7457,Z2352,Z2352⟩,Z3501⟩,⟨⟨Z517,Z5220,Z517,Z517⟩,⟨Z1447,Z6775,Z1447,Z1447⟩,⟨Z2582,(R Z7783 u104 104),Z2582,Z2582⟩,Z3737⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z5442 u32 32) u96 96),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1724,Z7056,Z1724,Z1724⟩,(R u53 Z2819 53),(R Z4016 u78 78)⟩,⟨⟨(R u53 Z1033 53),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2001 u47 47),(R Z7259 u104 104),(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3098,(R (R Z4462 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4606,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,(R (R Z5636 u32 32) u96 96),Z1101,Z1101⟩,⟨Z2157,(R Z7337 u104 104),Z2157,Z2157⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z303 u15 15),(R Z4875 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1296,Z5831,Z1296,Z1296⟩,⟨Z2388,Z7569,Z2388,Z2388⟩,Z3579⟩,⟨⟨(R u68 Z589 68),Z5291,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1506,Z6835,Z1506,Z1506⟩,Z2693,Z3809⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z5521,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u4 Z1828 4),Z7091,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u64 Z2879 64),Z4206⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4802 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1134,(R (R Z5652 u32 32) u96 96),Z1134,Z1134⟩,⟨Z2243,Z7372,Z2243,Z2243⟩,Z3337⟩,⟨⟨(R u4 Z352 4),Z5094,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1347,Z6623,Z1347,Z1347⟩,⟨(R u111 Z2439 111),Z7648,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3620⟩,⟨⟨Z654,(R (R Z5345 u32 32) u96 96),Z654,Z654⟩,⟨(R (R Z1550 u78 78) u96 96),Z6896,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u53 Z2726 53),Z3868⟩,⟨⟨Z938,(R (R Z5587 u32 32) u96 96),Z938,Z938⟩,⟨(R u53 Z1891 53),Z7140,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u57 Z2948 57),Z4302⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1174,(R Z5715 u106 106),Z1174,Z1174⟩,⟨(R Z2316 u47 47),Z7432,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3427⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z5131,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R Z1415 u32 32),(R Z6742 u104 104),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2472,Z7723,Z2472,Z2472⟩,Z3708⟩,⟨⟨Z670,Z5416,Z670,Z670⟩,⟨(R u79 Z1599 79),(R Z7003 u104 104),(R u79 Z1599 79),(R u79 Z1599 79)⟩,(R u53 Z2759 53),Z3892⟩,⟨⟨(R u68 Z1004 68),(R (R Z5604 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1950,Z7205,Z1950,Z1950⟩,(R u123 (R u121 Z3039 121) 123),(R (R Z4443 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4848 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1224,(R Z5760 u106 106),Z1224,Z1224⟩,⟨Z2356,(R Z7477 u104 104),Z2356,Z2356⟩,Z3531⟩,⟨⟨(R u4 Z548 4),(R (R Z5235 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1469,Z6784,Z1469,Z1469⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),Z7810,(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,Z3756⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z5466 u106 106),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1750,Z7060,Z1750,Z1750⟩,(R u117 Z2833 117),(R Z4032 u78 78)⟩,⟨⟨(R u117 Z1056 117),(R (R Z5620 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2026 u104 104),Z7293,(R Z2026 u104 104),(R Z2026 u104 104)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z4466 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4490,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1065 117),(R (R Z5625 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2038,(R Z7301 u104 104),Z2038,Z2038⟩,Z3183⟩,⟨⟨Z248,(R Z4857 u78 78),Z248,Z248⟩,⟨(R Z1233 u96 96),(R Z5773 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2361,Z7491,Z2361,Z2361⟩,Z3543⟩,⟨⟨(R u4 Z560 4),(R (R Z5240 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1475,Z6794,Z1475,Z1475⟩,(R Z2635 u59 59),Z3782⟩,⟨⟨Z771,(R (R Z5510 u32 32) u96 96),Z771,Z771⟩,⟨Z1776,Z7070,Z1776,Z1776⟩,(R u117 Z2845 117),(R (R Z4137 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4694,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1110,(R (R Z5641 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2198,(R Z7347 u104 104),Z2198,Z2198⟩,(R u64 Z3275 64)⟩,⟨⟨(R u79 Z327 79),(R Z4888 u78 78),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1313,Z5859,Z1313,Z1313⟩,⟨(R (R Z2400 u78 78) u106 106),Z7584,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3586⟩,⟨⟨Z606,Z5320,Z606,Z606⟩,⟨Z1517,(R Z6850 u104 104),Z1517,Z1517⟩,Z2704,Z3833⟩,⟨⟨Z882,Z5539,Z882,Z882⟩,⟨(R u68 Z1853 68),Z7110,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R (R Z2908 u104 104) u118 118),Z4250⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4811 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1146,(R Z5665 u106 106),Z1146,Z1146⟩,⟨Z2248,Z7390,Z2248,Z2248⟩,Z3353⟩,⟨⟨(R u68 Z371 68),(R (R Z5116 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R Z1363 u59 59),Z6722,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z7663,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3675⟩,⟨⟨Z659,(R (R Z5350 u32 32) u96 96),Z659,Z659⟩,⟨Z1568,Z6923,Z1568,Z1568⟩,(R u53 Z2735 53),Z3877⟩,⟨⟨Z968,(R (R Z5593 u32 32) u96 96),Z968,Z968⟩,⟨(R u117 Z1909 117),(R Z7158 u104 104),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2953 57),(R (R Z4422 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1181,Z5730,Z1181,Z1181⟩,⟨(R u111 Z2323 111),Z7444,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3456⟩,⟨⟨(R Z487 u78 78),Z5174,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1435,Z6764,Z1435,Z1435⟩,⟨(R u111 Z2487 111),Z7750,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3716⟩,⟨⟨Z677,(R (R Z5434 u32 32) u96 96),Z677,Z677⟩,⟨(R u65 Z1692 65),Z7027,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2806,(R Z3992 u78 78)⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R (R Z1973 u104 104) u118 118),Z7234,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u64 Z3069 64),(R (R Z4452 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4558 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R (R Z5629 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2056,(R Z7314 u104 104),Z2056,Z2056⟩,Z3211⟩,⟨⟨(R Z275 u78 78),(R (R Z4861 u78 78) u106 106),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1244 57),(R Z5787 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2365,Z7510,Z2365,Z2365⟩,Z3563⟩,⟨⟨(R u4 Z566 4),(R (R Z5244 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1495 u89 89) u125 125),Z6821,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2666,Z3789⟩,⟨⟨(R Z784 u32 32),(R (R Z5514 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1815,(R Z7076 u104 104),Z1815,Z1815⟩,(R u64 Z2868 64),(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4767 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1119,(R (R Z5645 u32 32) u96 96),Z1119,Z1119⟩,⟨(R Z2213 u59 59),(R Z7356 u104 104),(R Z2213 u59 59),(R Z2213 u59 59)⟩,(R u64 (R Z3290 u32 32) 64)⟩,⟨⟨(R u4 Z339 4),(R Z4900 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1331,Z6109,Z1331,Z1331⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z7599 u104 104),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3594⟩,⟨⟨(R Z620 u15 15),Z5337,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1531,(R Z6870 u104 104),Z1531,Z1531⟩,Z2716,Z3840⟩,⟨⟨Z897,(R Z5550 u106 106),Z897,Z897⟩,⟨(R u68 Z1864 68),Z7116,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u57 Z2917 57),Z4266⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4815 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1156,Z5682,Z1156,Z1156⟩,⟨(R Z2289 u106 106),(R Z7417 u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3375⟩,⟨⟨(R u1 Z389 1),(R (R Z5120 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u123 Z1385 123),Z6733,(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2465,Z7688,Z2465,Z2465⟩,Z3682⟩,⟨⟨Z663,Z5372,Z663,Z663⟩,⟨Z1590,Z6941,Z1590,Z1590⟩,(R u117 Z2751 117),Z3882⟩,⟨⟨(R u4 Z980 4),(R (R Z5597 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),Z7179,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u123 (R u121 Z3026 121) 123),(R (R (R Z4430 u32 32) u96 96) u106 106)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4838 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1203 u32 32),Z5737,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2349,Z7454,Z2349,Z2349⟩,Z3471⟩,⟨⟨Z493,Z5210,Z493,Z493⟩,⟨(R Z1443 u96 96),Z6770,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2560,Z7764,Z2560,Z2560⟩,Z3722⟩,⟨⟨(R u79 Z737 79),(R (R Z5439 u32 32) u96 96),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1718,Z7049,Z1718,Z1718⟩,(R u53 Z2810 53),(R Z4008 u78 78)⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1977,Z7244,Z1977,Z1977⟩,(R u123 Z3086 123),(R (R Z4457 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4578 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1097,(R (R Z5633 u32 32) u96 96),Z1097,Z1097⟩,⟨(R u57 Z2102 57),(R Z7326 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u123 (R u111 Z3256 111) 123)⟩,⟨⟨Z281,(R Z4868 u78 78),Z281,Z281⟩,⟨(R u57 Z1253 57),Z5815,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2376,Z7527,Z2376,Z2376⟩,Z3570⟩,⟨⟨(R u68 Z583 68),Z5266,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1499 u89 89) u125 125),Z6827,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2673,Z3805⟩,⟨⟨(R u65 Z840 65),(R (R Z5518 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1822 4),Z7083,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u64 Z2876 64),Z4166⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4798 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1127 u118 118),(R (R Z5649 u32 32) u96 96),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u123 (R u111 Z2232 111) 123),Z7365,(R u123 (R u111 Z2232 111) 123),(R u123 (R u111 Z2232 111) 123)⟩,Z3323⟩,⟨⟨(R u4 Z346 4),(R (R Z5060 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1339 u89 89) u122 122),Z6513,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z7634,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3610⟩,⟨⟨Z644,(R (R (R Z5342 u32 32) u96 96) u106 106),Z644,Z644⟩,⟨(R (R Z1547 u78 78) u96 96),Z6886,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u53 Z2722 53),Z3863⟩,⟨⟨Z913,Z5576,Z913,Z913⟩,⟨(R u53 Z1879 53),(R Z7131 u104 104),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u57 Z2928 57),Z4286⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1164,Z5691,Z1164,Z1164⟩,⟨Z2293,(R Z7428 u104 104),Z2293,Z2293⟩,Z3422⟩,⟨⟨(R u1 Z402 1),(R (R Z5124 u32 32) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1398,Z6738,Z1398,Z1398⟩,⟨Z2469,Z7701,Z2469,Z2469⟩,Z3692⟩,⟨⟨Z667,Z5396,Z667,Z667⟩,⟨(R u79 Z1595 79),Z6977,(R u79 Z1595 79),(R u79 Z1595 79)⟩,(R u53 Z2756 53),Z3886⟩,⟨⟨(R u4 Z990 4),(R (R Z5601 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1946,Z7193,Z1946,Z1946⟩,(R u123 (R u121 Z3036 121) 123),(R (R Z4438 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4844 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1215,(R Z5753 u106 106),Z1215,Z1215⟩,⟨Z2353,Z7469,Z2353,Z2353⟩,Z3503⟩,⟨⟨(R Z518 u15 15),Z5221,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1450,Z6781,Z1450,Z1450⟩,⟨Z2585,Z7787,Z2585,Z2585⟩,Z3738⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5446,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1729,Z7057,Z1729,Z1729⟩,(R u53 Z2820 53),(R Z4018 u78 78)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5617 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2003 u47 47),Z7260,(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R (R Z3104 u122 122) u128 128),(R (R Z4463 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4626,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1102,(R (R Z5637 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2159,Z7338,Z2159,Z2159⟩,(R u64 Z3267 64)⟩,⟨⟨Z304,(R Z4876 u78 78),Z304,Z304⟩,⟨Z1302,Z5834,Z1302,Z1302⟩,⟨(R (R Z2396 u78 78) u106 106),Z7578,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3581⟩,⟨⟨(R u68 Z590 68),Z5294,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1507,Z6839,Z1507,Z1507⟩,Z2694,Z3823⟩,⟨⟨Z864,Z5529,Z864,Z864⟩,⟨(R u4 Z1831 4),Z7096,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2882,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4804 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1135,Z5659,Z1135,Z1135⟩,⟨Z2244,(R Z7383 u104 104),Z2244,Z2244⟩,Z3339⟩,⟨⟨(R u4 Z353 4),(R (R Z5102 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1349,Z6713,Z1349,Z1349⟩,⟨(R u111 (R u79 Z2440 79) 111),Z7653,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3633⟩,⟨⟨Z655,(R (R Z5346 u32 32) u96 96),Z655,Z655⟩,⟨(R (R Z1552 u78 78) u96 96),Z6897,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u53 Z2728 53),Z3873⟩,⟨⟨Z956,(R (R (R Z5588 u32 32) u96 96) u106 106),Z956,Z956⟩,⟨(R u117 Z1900 117),Z7141,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2949 57),(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4830 u32 32) u78 78) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1176,(R Z5716 u106 106),Z1176,Z1176⟩,⟨(R Z2318 u47 47),Z7435,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3428⟩,⟨⟨Z446,Z5141,Z446,Z446⟩,⟨(R Z1417 u32 32),Z6743,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u64 Z2473 64),Z7734,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3710⟩,⟨⟨Z671,(R (R Z5418 u32 32) u96 96),Z671,Z671⟩,⟨(R Z1601 u96 96),Z7004,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u53 Z2760 53),(R Z3978 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R (R Z5605 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1957,Z7217,Z1957,Z1957⟩,(R u123 (R u121 Z3040 121) 123),(R (R Z4444 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z4849 u78 78) u106 106),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1229 u96 96),(R Z5761 u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2357,Z7479,Z2357,Z2357⟩,Z3533⟩,⟨⟨(R u4 Z551 4),(R (R Z5236 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1470,(R Z6787 u104 104),Z1470,Z1470⟩,⟨(R (R Z2609 u113 113) u118 118),(R Z7833 u104 104),(R (R Z2609 u113 113) u118 118),(R (R Z2609 u113 113) u118 118)⟩,Z3763⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z5471 u106 106),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R Z1760 u106 106),(R Z7062 u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2834 117),(R Z4034 u78 78)⟩,⟨⟨(R u117 Z1058 117),(R (R Z5621 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2032,Z7295,Z2032,Z2032⟩,(R u57 (R u53 Z3123 53) 57),(R (R Z4467 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23932 ok23932)
