import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s29073 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490077) (lf 155653) (lf 155653)) (node (lf 88521357615255) (lf 139646433230876) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570745373) (lf 1135026961187078234) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690051161) (lf 8117459182130410602508) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 7379454317793767374980) (lf 3473749) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 127005875298467) (lf 9150548925446248644652) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217785703672605851654) (lf 137998642167828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 892971) (lf 8117396136133673811988) (lf 892971) (lf 892971))) (node (node (lf 1812111379) (lf 10604306462) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 12482936890) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920488879339946054) (lf 1022421580158320678) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 958547) (lf 7010501426313609642016) (lf 958547) (lf 958547))) (node (node (lf 50031738724379) (lf 1035945571099918422) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416491669) (lf 17046683744) (lf 12416491669) (lf 12416491669)) (node (lf 1794139) (lf 1044959922616074328) (lf 1794139) (lf 1794139)) (lf 8389369917))) (node (node (node (lf 1204359) (lf 3260711) (lf 1204359) (lf 1204359)) (node (lf 1318945) (lf 10603986974) (lf 1318945) (lf 1318945)) (node (lf 11732412989545260630046) (lf 1022407284762116108) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859779) (lf 5903651735997144842254) (lf 1859779) (lf 1859779))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 7046832169) (lf 126455514972206) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 1044959918186889238) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 7010456384819777716246) (lf 1958059) (lf 1958059))) (node (node (lf 10182728842672787832836) (lf 1135007170716205110) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 97318524477583) (lf 9150548933142830039098) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 1130524464560963632) (lf 1728595) (lf 1728595)) (node (lf 1859763) (lf 8117414157129253093408) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952621714) (lf 783713199668314140) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 93696104730989123407855654) (lf 1117004865827668044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 6936642381429482881036) (lf 1810525) (lf 1810525)) (lf 17114808558))) (node (node (node (lf 1613957) (lf 3178809) (lf 1613957) (lf 1613957)) (node (lf 1335331) (lf 963857188119035934) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1130488178395004942) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 8117423154432903200782) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723237347941498886) (lf 3285391) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11745468587) (lf 112162400469046) (lf 11745468587) (lf 11745468587)) (node (lf 5302231115) (lf 124804905287706) (lf 5302231115) (lf 5302231115)) (node (lf 1941709) (lf 7969849206241004863510) (lf 1941709) (lf 1941709))) (node (node (lf 118209782145171) (lf 1089632) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 13825114190) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1022424880169648188) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 792724800190939174) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129505521685) (lf 102261024309276) (lf 51129505521685) (lf 51129505521685)) (node (lf 11511308765289750265880) (lf 981897974907617358) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725987057693) (lf 7305604284502109274124) (lf 68725987057693) (lf 68725987057693)) (lf 3383707))) (node (node (node (lf 598057) (lf 3342661) (lf 598057) (lf 598057)) (node (lf 15369281699) (lf 102266124582956) (lf 15369281699) (lf 15369281699)) (node (lf 97926090784102505085681668) (lf 137998239514638) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136904835916005) (lf 6125039689778361270292) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288473615) (lf 3506557) (lf 3288473615) (lf 3288473615)) (node (lf 97318390292645) (lf 1116992771199762486) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124504285601153036) (lf 124805307940896) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1958095) (lf 8117360110635189665818) (lf 1958095) (lf 1958095))) (node (node (lf 5972959257) (lf 1135019265209892940) (lf 5972959257) (lf 5972959257)) (node (lf 3959840787) (lf 17046683732) (lf 3959840787) (lf 3959840787)) (node (lf 118211594469526) (lf 1022435875822960708) (lf 118211594469526) (lf 118211594469526)) (node (lf 136905574121656) (lf 891816086621175868) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 34636831121431) (lf 113256140750876) (lf 34636831121431) (lf 34636831121431)) (node (lf 94905178124558541550600218) (lf 139646433230932) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 69825498701911) (lf 7010510422517748121612) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)))) (node (node (node (node (lf 155659) (lf 3178785) (lf 155659) (lf 155659)) (node (lf 105014166282391) (lf 94568603549726) (lf 105014166282391) (lf 105014166282391)) (node (lf 138551150198956) (lf 1035953265466703968) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332690018337) (lf 990868890144440332) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1812062219) (lf 3424599) (lf 1812062219) (lf 1812062219)) (node (lf 8486322021408760414342) (lf 1144008871808598060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127007486189767) (lf 1022407285433204758) (lf 127007486189767) (lf 127007486189767)) (node (lf 811083) (lf 8117414150532183326740) (lf 811083) (lf 811083))) (node (node (lf 10134659219) (lf 94566926155820) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488437388) (lf 125356808634426) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893197967) (lf 1022435873809694758) (lf 13893197967) (lf 13893197967)) (node (lf 811091) (lf 8117315077937450762272) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 1135026961925505114) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098981675520901284) (lf 139653278580836) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 104576584825608357357961242) (lf 1044959922884509788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1139548161054703836))) (node (node (node (lf 1597579) (lf 3457325) (lf 1597579) (lf 1597579)) (node (lf 10625473221738958618640) (lf 138549069316126) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911243935) (lf 1022421578413490188) (lf 105015911243935) (lf 105015911243935)) (node (lf 107598678076773038304280644) (lf 6493974567954688507918) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81000833945388945089052676) (lf 3424613) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416524455) (lf 927837187193028654) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 1022408385213284378) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 6789122477532624715798) (lf 2056363) (lf 2056363))) (node (node (lf 83572884127876) (lf 12483354682) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015105904807) (lf 1026922976333529146) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698602707) (lf 1022420481854636088) (lf 14698602707) (lf 14698602707)) (node (lf 8121131093) (lf 7969849211738563002400) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143888236565) (lf 1144001175226662940) (lf 18143888236565) (lf 18143888236565)) (node (lf 101717107859607) (lf 9298140910026889052236) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 7969660049559096819724) (lf 53332555816989) (lf 53332555816989)) (lf 140204511707326))) (node (node (node (lf 581639) (lf 3309881) (lf 581639) (lf 581639)) (node (lf 12013838499) (lf 8412697169198452523038) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 1022408384407977998) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 6789077440436839301140) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 96217938911371) (lf 3424627) (lf 96217938911371) (lf 96217938911371)) (node (lf 11745452195) (lf 119858981978166) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 1022408385615937568) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 6125039693076896153626) (lf 15906676909) (lf 15906676909))) (node (node (lf 7896026202252887867526) (lf 15301927012) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1369121227842846736) (lf 125358150811726) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 52232641372183) (lf 1130524465366270012) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798679) (lf 855775194974240806) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537050976269) (lf 688156) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416639129) (lf 8486529207877977800782) (lf 12416639129) (lf 12416639129)) (node (lf 68725718491165) (lf 6125039685380314759180) (lf 68725718491165) (lf 68725718491165)) (lf 3260681))) (node (node (node (lf 1384583) (lf 3293511) (lf 1384583) (lf 1384583)) (node (lf 8412490009117514285188) (lf 117659287601196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 1022405086275698708) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835915977) (lf 7010483405318030360596) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731956877) (lf 3408255) (lf 9731956877) (lf 9731956877)) (node (lf 95119232770189) (lf 9371909859828724056118) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832738507) (lf 1022420480512458788) (lf 14832738507) (lf 14832738507)) (node (lf 16040911023) (lf 846761398649716762) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393367) (lf 113258758144078) (lf 12416393367) (lf 12416393367)) (node (lf 1466515) (lf 136353804124246) (lf 1466515) (lf 1466515)) (node (lf 66526963769431) (lf 138001863393348) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 891817186132803646) (lf 2056315) (lf 2056315))) (node (node (lf 52231030448159) (lf 136347495596060) (lf 52231030448159) (lf 52231030448159)) (node (lf 105016045559963) (lf 1144050653250650196) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701855) (lf 792710506539778060) (lf 69825498701855) (lf 69825498701855)) (lf 3277077)))) (node (node (node (node (lf 548883) (lf 3178789) (lf 548883) (lf 548883)) (node (lf 105014032031887) (lf 9371765731446508404766) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705591) (lf 9150621013826612281444) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321697) (lf 7010429358823966933006) (lf 6510321697) (lf 6510321697))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 2751782949) (lf 9150422825756193669166) (lf 2751782949) (lf 2751782949)) (node (lf 127008023109831) (lf 1130507970141470742) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958125) (lf 8117423157731438084116) (lf 1958125) (lf 1958125))) (node (node (lf 10403111059) (lf 95666572099630) (lf 10403111059) (lf 10403111059)) (node (lf 34637904994319) (lf 139650460008506) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893214409) (lf 1044959919260631078) (lf 13893214409) (lf 13893214409)) (node (lf 2056437) (lf 792721501656055840) (lf 2056437) (lf 2056437))) (node (node (lf 120407194820755) (lf 1035953267547095140) (lf 120407194820755) (lf 120407194820755)) (node (lf 1098981675520786580) (lf 138555109113976) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 121510733439179) (lf 6493893502061884063756) (lf 121510733439179) (lf 121510733439179)) (lf 9335178535360133824700))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10625756950164884619280) (lf 8043708244528061857822) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551833775) (lf 1022438071088152588) (lf 140200551833775) (lf 140200551833775)) (node (lf 134705812644037) (lf 8117288046444081840142) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 7527046280383705464964) (lf 3424615) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 15637749925) (lf 9371927869829187059758) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 1130506870898262042) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 720658410059857942) (lf 8389501029) (lf 8389501029))) (node (node (lf 84023517438318590189256710) (lf 13691297868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 131403384938639) (lf 13690896460) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569875) (lf 1022425979412856888) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 8117459193125526880288) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944730714125) (lf 11677319196) (lf 15944730714125) (lf 15944730714125)) (node (lf 855785096552530070) (lf 1144026463994642508) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 68725718605901) (lf 7010438364923710062604) (lf 68725718605901) (lf 68725718605901)) (lf 8389599329))) (node (node (node (lf 1630343) (lf 3473723) (lf 1630343) (lf 1630343)) (node (lf 8338730055520019054755) (lf 1134993975838244894) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1022421578547707918) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071984270166999206) (lf 6493947549655459119124) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 6420178585566483398790) (lf 3449251) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550758539) (lf 136351656640566) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 1130506871300915232) (lf 13893198019) (lf 13893198019)) (node (lf 8523735143) (lf 7010483408616565243930) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910037) (lf 16912523388) (lf 1677910037) (lf 1677910037)) (node (lf 11879702697) (lf 139651802185806) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748167) (lf 972881979761164350) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121032793) (lf 855780692532379696) (lf 8121032793) (lf 8121032793))) (node (node (lf 85837127663781805736280076) (lf 15301640220) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16711622825) (lf 117654187327572) (lf 16711622825) (lf 16711622825)) (node (lf 16913244378) (lf 7010483400919983849484) (lf 16913244378) (lf 16913244378)) (lf 3195149))) (node (node (node (lf 1384581) (lf 3457357) (lf 1384581) (lf 1384581)) (node (lf 88859811084653856798556166) (lf 126455380754476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 1022420479438716948) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241449) (lf 720657310548230164) (lf 15638241449) (lf 15638241449))) (node (node (lf 10805715085) (lf 3539327) (lf 10805715085) (lf 10805715085)) (node (lf 103915728511117) (lf 8486529194683838267446) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758931085) (lf 1022435873675477028) (lf 13758931085) (lf 13758931085)) (node (lf 1958121) (lf 8117450182627737239578) (lf 1958121) (lf 1958121))) (node (node (lf 14563877013) (lf 126452763508820) (lf 14563877013) (lf 14563877013)) (node (lf 12550824099) (lf 126458467762266) (lf 12550824099) (lf 12550824099)) (node (lf 103972048137830297584074776) (lf 1130524466037358662) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1007675) (lf 8560280146579838173246) (lf 1007675) (lf 1007675))) (node (node (lf 34636696870927) (lf 1117010363385823260) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150620029082) (lf 9371927891819419615318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451407) (lf 7231970430594467725324) (lf 69825364451407) (lf 69825364451407)) (lf 3227927)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 855771900802187414) (lf 113260301500446) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 34638307647519) (lf 1022398488668962828) (lf 34638307647519) (lf 34638307647519)) (node (lf 827491) (lf 6936651389728249266190) (lf 827491) (lf 827491))) (node (node (lf 11476885643) (lf 3490139) (lf 11476885643) (lf 11476885643)) (node (lf 3288670245) (lf 11677630510) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 1022438071759241238) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941675) (lf 891794096388620308) (lf 1941675) (lf 1941675))) (node (node (lf 14161240211) (lf 12214919222) (lf 14161240211) (lf 14161240211)) (node (lf 97318524510375) (lf 102261024522298) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695889) (lf 1022424879364341808) (lf 1695889) (lf 1695889)) (node (lf 2056419) (lf 828750298675085344) (lf 2056419) (lf 2056419))) (node (node (lf 120409073868947) (lf 1135033558861054054) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772698647) (lf 9298086866831360507980) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820241050) (lf 5903624713299868942348) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 8523735135))) (node (node (node (lf 565253) (lf 3309873) (lf 565253) (lf 565253)) (node (lf 10805821592) (lf 86867861733406) (lf 10805821592) (lf 10805821592)) (node (lf 1144019321196298414) (lf 1044959917515800588) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 9003074085041039229124) (lf 8117360104038119899150) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 25840603766799) (lf 3391851) (lf 25840603766799) (lf 25840603766799)) (node (lf 1400875) (lf 7600896327959819272246) (lf 1400875) (lf 1400875)) (node (lf 1777865) (lf 1022425977399590938) (lf 1777865) (lf 1777865)) (node (lf 8389500973) (lf 8117396137233185439766) (lf 8389500973) (lf 8389500973))) (node (node (lf 118208171548823) (lf 14362386518) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781442908838841073806) (lf 126457528238156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400632900) (lf 124806918553656) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2072821) (lf 990879885260718112) (lf 2072821) (lf 2072821))) (node (node (lf 51129237069837) (lf 100062001020956) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515577) (lf 963883576398102606) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 6493947545257412608012) (lf 68725987057749) (lf 68725987057749)) (lf 3326211))) (node (node (node (lf 204817) (lf 3350935) (lf 204817) (lf 204817)) (node (lf 88255274378863047984037892) (lf 9298194927933650157598) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 1022435872199081998) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498697) (lf 7305604288900155785236) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 7600842271574514024582) (lf 3375485) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 33538393350157) (lf 9371864823832450269238) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504331) (lf 1022425977802244128) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 8117288053041151606810) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214797333) (lf 17046683655) (lf 2214797333) (lf 2214797333)) (node (lf 797232803100295312) (lf 15301640276) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118761685926086) (lf 104460249186366) (lf 118761685926086) (lf 118761685926086)) (node (lf 113643491687329514818043960) (lf 855785090578890808) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 18144022454287) (lf 17046683676) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638710399003) (lf 1135026961187029076) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690034767) (lf 8117288045344570212364) (lf 53332690034767) (lf 53332690034767)) (lf 3162383))) (node (node (node (lf 1646737) (lf 3457359) (lf 1646737) (lf 1646737)) (node (lf 127004935774371) (lf 963864884029325356) (lf 127004935774371) (lf 127004935774371)) (node (lf 56630151028807) (lf 1022435872601735188) (lf 56630151028807) (lf 56630151028807)) (node (lf 9150634525732254580904) (lf 7010555462912068419604) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1319057) (lf 1105948) (lf 1319057) (lf 1319057)) (node (lf 130304812884133) (lf 9298194941127789690934) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 1022413883576811558) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941681) (lf 990876586725834778) (lf 1941681) (lf 1941681))) (node (node (lf 7969822190145161576596) (lf 981902375571374166) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685041829) (lf 15301640288) (lf 12685041829) (lf 12685041829)) (node (lf 119311374549144) (lf 1022438076188426328) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056379) (lf 990910671586295896) (lf 2056379) (lf 2056379))) (node (node (lf 52228882882575) (lf 1135026961187029020) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548349) (lf 8486529212276024311894) (lf 1548349) (lf 1548349)) (node (lf 52232641437727) (lf 7969849200743446724620) (lf 52232641437727) (lf 52232641437727)) (lf 3162395))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 286725) (lf 286725)) (node (lf 88521357615247) (lf 1135033558256893980) (lf 88521357615247) (lf 88521357615247)) (node (lf 12685107373) (lf 1144034160576036954) (lf 12685107373) (lf 12685107373)) (node (lf 6510338141) (lf 891789698342109196) (lf 6510338141) (lf 6510338141))) (node (node (lf 1138699) (lf 3490133) (lf 1138699) (lf 1138699)) (node (lf 127005875364007) (lf 9371909854331165917228) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821732469624815622) (lf 1044959918052671508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909411) (lf 828743701605318676) (lf 909411) (lf 909411))) (node (node (lf 3422724115) (lf 86870479077406) (lf 3422724115) (lf 3422724115)) (node (lf 8707655931444491223180) (lf 117660227125306) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12322920488879339945998) (lf 1130507971215212582) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 974947) (lf 8117306070738196004896) (lf 974947) (lf 974947))) (node (node (lf 50031738740763) (lf 1117010364392734806) (lf 50031738740763) (lf 50031738740763)) (node (lf 16443187349) (lf 126459138850916) (lf 16443187349) (lf 16443187349)) (node (lf 52233044189211) (lf 120952923603036) (lf 52233044189211) (lf 52233044189211)) (lf 114852565098911132447113276))) (node (node (node (lf 1597575) (lf 3309863) (lf 1597575) (lf 1597575)) (node (lf 18144022470681) (lf 125354929586206) (lf 18144022470681) (lf 18144022470681)) (node (lf 105015911309487) (lf 1022408384273760268) (lf 105015911309487) (lf 105015911309487)) (node (lf 1859747) (lf 7010456380421731205134) (lf 1859747) (lf 1859747))) (node (node (lf 42333143965709) (lf 3408225) (lf 42333143965709) (lf 42333143965709)) (node (lf 7046897705) (lf 136351119769646) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 1022405086678351898) (lf 7047028807) (lf 7047028807)) (node (lf 1859787) (lf 8117261029244364079126) (lf 1859787) (lf 1859787))) (node (node (lf 83418980732527781374738436) (lf 1144014369836744758) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131403519221927) (lf 9298122885732774887482) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 124806381682736) (lf 5839167571) (lf 5839167571)) (node (lf 1728691) (lf 846764697184600096) (lf 1728691) (lf 1728691))) (node (node (lf 981886983952621706) (lf 819741997224149020) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 93696104730988573316399126) (lf 1135019264605585484) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332555817045) (lf 7010429357724455305228) (lf 53332555817045) (lf 53332555817045)) (lf 140204511707326))) (node (node (node (lf 122887) (lf 3211577) (lf 122887) (lf 122887)) (node (lf 2617548835) (lf 8412679154799943008286) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1022405085873045518) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 855762000834707470) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723245044590043142) (lf 3482023) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11611234467) (lf 113261912113206) (lf 11611234467) (lf 11611234467)) (node (lf 6107537483) (lf 137999044821018) (lf 6107537483) (lf 6107537483)) (node (lf 1941677) (lf 8117423158830949711894) (lf 1941677) (lf 1941677))) (node (node (lf 118209782210711) (lf 786439) (lf 118209782210711) (lf 118209782210711)) (node (lf 11215841098488869093392) (lf 117661569302606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721031) (lf 1130512370738184252) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 8117396146029278461990) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537319477261) (lf 1144016568389681180) (lf 33537319477261) (lf 33537319477261)) (node (lf 11511308765289750265880) (lf 9371927887421373104206) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725718556749) (lf 7969687071156861091852) (lf 68725718556749) (lf 68725718556749)) (lf 3178761))) (node (node (node (lf 79791760605869320014184452) (lf 3162439) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11611218085) (lf 112161729380396) (lf 11611218085) (lf 11611218085)) (node (lf 97926681079912863791333380) (lf 1044959917650018318) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016103) (lf 6493974571253223391252) (lf 16712016103) (lf 16712016103))) (node (node (lf 2214731789) (lf 3539325) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511147) (lf 1144014369366638646) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939107644646129676) (lf 137999447474208) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958063) (lf 8117396139432208695322) (lf 1958063) (lf 1958063))) (node (node (lf 5973155865) (lf 1144026464464650316) (lf 5973155865) (lf 5973155865)) (node (lf 1499315) (lf 119861129461846) (lf 1499315) (lf 1499315)) (node (lf 1777753) (lf 1022438074846249028) (lf 1777753) (lf 1777753)) (node (lf 136905573990584) (lf 8117540273311982485564) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 52229017165847) (lf 1144027563506122780) (lf 52229017165847) (lf 52229017165847)) (node (lf 94905178115550791936065562) (lf 1117018059967332436) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690001951) (lf 8117315066942334484492) (lf 53332690001951) (lf 53332690001951)) (lf 3178773)))) (node (node (node (node (lf 286731) (lf 3211553) (lf 286731) (lf 286731)) (node (lf 105014166282383) (lf 95668115193886) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 1144039658134208608) (lf 1564735) (lf 1564735)) (node (lf 6510338081) (lf 5903624714399380570126) (lf 6510338081) (lf 6510338081))) (node (node (lf 9597722763) (lf 3473751) (lf 9597722763) (lf 9597722763)) (node (lf 8486322024707362447494) (lf 100067235512366) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 118211393151171) (lf 1022408384944848918) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 846758100114833428) (lf 811051) (lf 811051))) (node (node (lf 10403094675) (lf 1135001673023848492) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 126456320278586) (lf 1433647) (lf 1433647)) (node (lf 13893165199) (lf 1022438072832983078) (lf 13893165199) (lf 13893165199)) (node (lf 811059) (lf 6789194540624220913696) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897477251090) (lf 126452897726560) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 1098981675520901268) (lf 136354877866086) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 104576584825608357357895706) (lf 127558583386206) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1139548161054703804))) (node (node (node (lf 1335443) (lf 3408175) (lf 1335443) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 139648580960286) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140200551866543) (lf 1022424876948422668) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076773038304280612) (lf 6789122473134578204686) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637749927) (lf 9298086850338686091310) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 1022413882771505178) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 6936696430122569564182) (lf 1663147) (lf 1663147))) (node (node (lf 1237015) (lf 102263507550266) (lf 1237015) (lf 1237015)) (node (lf 96218744414351) (lf 8486529196882861523002) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 1022421581366280248) (lf 14430134467) (lf 14430134467)) (node (lf 8389566565) (lf 8117423164328507850784) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888236557) (lf 11543085084) (lf 18143888236557) (lf 18143888236557)) (node (lf 100617327796375) (lf 9371927886321861476428) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294605) (lf 8117234002149041668108) (lf 51133398294605) (lf 51133398294605)) (lf 8523849849))) (node (node (node (lf 1171591) (lf 3359035) (lf 1171591) (lf 1171591)) (node (lf 11476983971) (lf 9298140884738121613342) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 1022413881966198798) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 8117243013746342936596) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 113810124955787) (lf 3473779) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550791339) (lf 12214599734) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 1022413883174158368) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 6493974574551758274586) (lf 16980484301) (lf 16980484301))) (node (node (lf 7896026205551489900678) (lf 15436144742) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1369121227708629008) (lf 126457662455886) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 103367511432038939215151174) (lf 1130531062436134972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 990883183795601446) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129237020685) (lf 14362001436) (lf 51129237020685) (lf 51129237020685)) (node (lf 16711622839) (lf 9150611994532729618510) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766861) (lf 6493974566855176880140) (lf 139103053766861) (lf 139103053766861)) (lf 3293449))) (node (node (node (lf 1646727) (lf 3342663) (lf 1646727) (lf 1646727)) (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 1022407285298987028) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835915945) (lf 7305631310497920057364) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10805715087) (lf 3441023) (lf 10805715087) (lf 10805715087)) (node (lf 103915460059277) (lf 9150566945342316298294) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980237) (lf 1022421580024102948) (lf 13758980237) (lf 13758980237)) (node (lf 17114718415) (lf 7969849208440028119066) (lf 17114718415) (lf 17114718415))) (node (node (lf 14563877015) (lf 1135020364721520718) (lf 14563877015) (lf 14563877015)) (node (lf 12550856883) (lf 138552827412566) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 1044959921273897028) (lf 66526426882121) (lf 66526426882121)) (node (lf 1024123) (lf 8117540274411494113342) (lf 1024123) (lf 1024123))) (node (node (lf 17044242358287) (lf 138546787287068) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399648923) (lf 1144052852273938516) (lf 103916399648923) (lf 103916399648923)) (node (lf 52232909938767) (lf 8117396131735627300876) (lf 52232909938767) (lf 52232909938767)) (lf 3293461)))) (node (node (node (node (lf 548899) (lf 3195173) (lf 548899) (lf 548899)) (node (lf 105014031999119) (lf 102265185058846) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638576082975) (lf 9372063007504822370404) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510288929) (lf 8117234003248553295886) (lf 6510288929) (lf 6510288929))) (node (node (lf 10403045515) (lf 3391835) (lf 10403045515) (lf 10403045515)) (node (lf 3288670247) (lf 9297996778346138517550) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 1022424877619511318) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941731) (lf 855765299369590804) (lf 1941731) (lf 1941731))) (node (node (lf 12013723795) (lf 1135002772535476270) (lf 12013723795) (lf 12013723795)) (node (lf 34637770711055) (lf 918836585008037946) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695949) (lf 1022418282294476848) (lf 1695949) (lf 1695949)) (node (lf 2007267) (lf 7010591498306157215776) (lf 2007267) (lf 2007267))) (node (node (lf 102815008776331) (lf 1035953267681312868) (lf 102815008776331) (lf 102815008776331)) (node (lf 1499191) (lf 139654620758136) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 7010402336126691033100) (lf 121510733439131) (lf 121510733439131)) (lf 2089087))) (node (node (node (lf 106501) (lf 3211569) (lf 106501) (lf 106501)) (node (lf 10625756950164750401552) (lf 927828391100006430) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 140200551833759) (lf 1130524462145044492) (lf 140200551833759) (lf 140200551833759)) (node (lf 134705812644005) (lf 720654012013346830) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 918828891447050372) (lf 3457383) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416589993) (lf 1116988373153349678) (lf 12416589993) (lf 12416589993)) (node (lf 1646789) (lf 1022421579353014298) (lf 1646789) (lf 1646789)) (node (lf 7315693645) (lf 7010501420816051503126) (lf 7315693645) (lf 7315693645))) (node (node (lf 84023517546404981246148614) (lf 13825515598) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 131404458745999) (lf 117661435084876) (lf 131404458745999) (lf 131404458745999)) (node (lf 981902380672499858) (lf 1022435875017654328) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114405) (lf 891800693458386976) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025429) (lf 837769590141796380) (lf 33537051025429) (lf 33537051025429)) (node (lf 828762948696850582) (lf 113256140800078) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398229021) (lf 8117243009348296425484) (lf 51133398229021) (lf 51133398229021)) (lf 3162371))) (node (node (node (lf 139271) (lf 3506491) (lf 139271) (lf 139271)) (node (lf 1351717) (lf 1144001175227203614) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1130507969604599822) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 6789095454835348815892) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7600770206283894702214) (lf 3473785) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 6862972516324592599178) (lf 138550679928886) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698537163) (lf 1022421579755667488) (lf 14698537163) (lf 14698537163)) (node (lf 7449927759) (lf 7231844337501482516506) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214797335) (lf 16912539772) (lf 2214797335) (lf 2214797335)) (node (lf 11879702673) (lf 14362001492) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 1022435875420307518) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121032761) (lf 990888681353740336) (lf 8121032761) (lf 8121032761))) (node (node (lf 85837127663780156267462668) (lf 15435874332) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16711622809) (lf 1144031961552699476) (lf 16711622809) (lf 16711622809)) (node (lf 138553297944780) (lf 7231844329804901122060) (lf 138553297944780) (lf 138553297944780)) (lf 3244301))) (node (node (node (lf 1646725) (lf 3490125) (lf 1646725) (lf 1646725)) (node (lf 88859811120682653817520134) (lf 136350985551916) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026932878448541828) (lf 1022421578950361108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 136904835899593) (lf 6494001592850987663380) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11879456909) (lf 86870478536732) (lf 11879456909) (lf 11879456909)) (node (lf 130304812916909) (lf 9150611981338590085174) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906611405) (lf 1022438072698765348) (lf 15906611405) (lf 15906611405)) (node (lf 16040927409) (lf 8117459189826991996954) (lf 16040927409) (lf 16040927409))) (node (node (lf 12416458905) (lf 138547391594580) (lf 12416458905) (lf 12416458905)) (node (lf 12550824083) (lf 136354072559706) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043081) (lf 124807858077766) (lf 136903762043081) (lf 136903762043081)) (node (lf 2072827) (lf 972885277960503364) (lf 2072827) (lf 2072827))) (node (node (lf 52228882915343) (lf 1135024762163740700) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227824150619963546) (lf 1026938369496318038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909873183) (lf 8117414146134136815628) (lf 52232909873183) (lf 52232909873183)) (lf 3277079)))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 855771900802187406) (lf 10603888670) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 69823216672815) (lf 1022399588180606988) (lf 69823216672815) (lf 69823216672815)) (node (lf 843875) (lf 7010438366023221690382) (lf 843875) (lf 843875))) (node (node (lf 13624369291) (lf 3539291) (lf 13624369291) (lf 13624369291)) (node (lf 3825541157) (lf 117659421818926) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 1130524462816133142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958115) (lf 8117540251321749930004) (lf 1958115) (lf 1958115))) (node (node (lf 7748434236364146507923) (lf 100064618512438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015240155307) (lf 1144016568389894202) (lf 105015240155307) (lf 105015240155307)) (node (lf 1679561) (lf 1022425978875985968) (lf 1679561) (lf 1679561)) (node (lf 2056403) (lf 7010609512704666730528) (lf 2056403) (lf 2056403))) (node (node (lf 120409073868939) (lf 1135033558995271782) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638307680279) (lf 963882476215369804) (lf 34638307680279) (lf 34638307680279)) (node (lf 1126020867820175514) (lf 6124985642184786214924) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 8523735103))) (node (node (node (lf 1155205) (lf 3408183) (lf 1155205) (lf 1155205)) (node (lf 10805821584) (lf 1134993975838146590) (lf 10805821584) (lf 10805821584)) (node (lf 1144019321196298398) (lf 1022398488803180558) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9003074085041039229092) (lf 792711606051405838) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 43433863667727) (lf 3457387) (lf 43433863667727) (lf 43433863667727)) (node (lf 3154485291) (lf 7896044233139708969014) (lf 3154485291) (lf 3154485291)) (node (lf 1908937) (lf 1022435873004388378) (lf 1908937) (lf 1908937)) (node (lf 7315497005) (lf 7010609507207108591638) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782161559) (lf 14630821978) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959783715651726) (lf 136353133035596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400632852) (lf 138001058086968) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007269) (lf 8117423166527531106340) (lf 2007269) (lf 2007269))) (node (node (lf 51131384569883) (lf 1135007169977434140) (lf 51131384569883) (lf 51131384569883)) (node (lf 1405154423445192728) (lf 8412679181188222074958) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 53332555767837) (lf 6789095450437302304780) (lf 53332555767837) (lf 53332555767837)) (lf 3416479))) (node (node (node (lf 335889) (lf 3547567) (lf 335889) (lf 335889)) (node (lf 10773348921001831055364) (lf 9371981904228622581790) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 55530505183301) (lf 1022438071222370318) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 7969687075554907602964) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 33538124849165) (lf 8043708257722201391158) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 1022435873407041568) (lf 1679437) (lf 1679437)) (node (lf 7449731119) (lf 720660609083113498) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825410069) (lf 17046757502) (lf 3825410069) (lf 3825410069)) (node (lf 1466419) (lf 15435874388) (lf 1466419) (lf 1466419)) (node (lf 118761685926038) (lf 124807321206846) (lf 118761685926038) (lf 118761685926038)) (node (lf 136905641238745) (lf 990893079400251448) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 34636831121435) (lf 981896874993221660) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576115755) (lf 125351037239380) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701915) (lf 720652912501719052) (lf 69825498701915) (lf 69825498701915)) (lf 3211535))) (node (node (node (lf 1384601) (lf 3490127) (lf 1384601) (lf 1384601)) (node (lf 127005338443943) (lf 1116987273641623596) (lf 127005338443943) (lf 127005338443943)) (node (lf 56630687899719) (lf 1022438071625023508) (lf 56630687899719) (lf 56630687899719)) (node (lf 909421) (lf 8117360107336654782484) (lf 909421) (lf 909421))) (node (node (lf 1450129) (lf 117656804573212) (lf 1450129) (lf 1450129)) (node (lf 130303739076749) (lf 9298276005921082507318) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1022418281623388198) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908913) (lf 8560280126788628873242) (lf 1908913) (lf 1908913))) (node (node (lf 1269787) (lf 117654187327493) (lf 1269787) (lf 1269787)) (node (lf 12685090981) (lf 15435874400) (lf 12685090981) (lf 12685090981)) (node (lf 136354006220952) (lf 1130524467245318232) (lf 136354006220952) (lf 136354006220952)) (node (lf 2072701) (lf 1044956066809102428) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431767) (lf 1144034160575987740) (lf 52231030431767) (lf 52231030431767)) (node (lf 33539064438813) (lf 9150611998930776129622) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364418591) (lf 8117423153333391573004) (lf 69825364418591) (lf 69825364418591)) (lf 3195163))))) (node (node (node (node (node (lf 548869) (lf 3408159) (lf 548869) (lf 548869)) (node (lf 105014166282395) (lf 1135043453861691420) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980091067) (lf 8486529214475047567450) (lf 16980091067) (lf 16980091067)) (node (lf 53332690051105) (lf 8117540246923703418892) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1006739467) (lf 3539285) (lf 1006739467) (lf 1006739467)) (node (lf 6715398561535624495238) (lf 9371927868729675431980) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821735768226848774) (lf 1022401787874983958) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909387) (lf 7010609506107596963860) (lf 909387) (lf 909387))) (node (node (lf 5570207763) (lf 11543814188) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486540) (lf 119859250413626) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100949364644899552838074382) (lf 1022424878693253158) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974931) (lf 6494001599448057430048) (lf 974931) (lf 974931))) (node (node (lf 50031738707979) (lf 119855827910746) (lf 50031738707979) (lf 50031738707979)) (node (lf 12684927125) (lf 136354743648356) (lf 12684927125) (lf 12684927125)) (node (lf 52232909905995) (lf 124809334472796) (lf 52232909905995) (lf 52232909905995)) (lf 139104664395965))) (node (node (node (lf 1204363) (lf 3375405) (lf 1204363) (lf 1204363)) (node (lf 18144022470673) (lf 126454441230366) (lf 18144022470673) (lf 18144022470673)) (node (lf 105015911309471) (lf 1022413881831981068) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 8117261024846317568014) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 11342766245) (lf 138550143057966) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 1130491477735243802) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 693636812295585814) (lf 1859755) (lf 1859755))) (node (node (lf 10182981044251920580612) (lf 1144014369970962486) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015240155279) (lf 981886979791339578) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107603027) (lf 138000521216048) (lf 6107603027) (lf 6107603027)) (node (lf 1126034062429536434) (lf 7231979448788838760480) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 981886983751221386) (lf 837756396002066460) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015777091751) (lf 9150548943038434689100) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332555817037) (lf 7231790286609372577804) (lf 53332555817037) (lf 53332555817037)) (lf 17114808510))) (node (node (node (lf 188423) (lf 3227961) (lf 188423) (lf 188423)) (node (lf 11208532131) (lf 9371909846634584522782) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 1130491476929937422) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 990869989656068110) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 96216999387275) (lf 3359091) (lf 96216999387275) (lf 96216999387275)) (node (lf 12550774955) (lf 12214501430) (lf 12550774955) (lf 12550774955)) (node (lf 6107553867) (lf 1044959918455324698) (lf 6107553867) (lf 6107553867)) (node (lf 16980484325) (lf 855766398881218582) (lf 16980484325) (lf 16980484325))) (node (node (lf 6715326495144419672198) (lf 1106016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1369121227842879528) (lf 119860592590926) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 52232775720983) (lf 1022435875286089788) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 7969849215037097885734) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129505521677) (lf 13690830876) (lf 51129505521677) (lf 51129505521677)) (node (lf 1405189058262794264) (lf 1135020364117311566) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 51132995575837) (lf 8117261023746805940236) (lf 51132995575837) (lf 51132995575837)) (lf 3211529))) (node (node (node (lf 1187975) (lf 3211591) (lf 1187975) (lf 1187975)) (node (lf 15369314469) (lf 113261241024556) (lf 15369314469) (lf 15369314469)) (node (lf 97926681115941660810297348) (lf 1022399588717477908) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257865) (lf 6789122476433113088020) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473613) (lf 3359103) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 8486466144289054965814) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285601103884) (lf 1044959918857977888) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17114718439) (lf 7010609509406131847194) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893333) (lf 1144026464598868044) (lf 10268893333) (lf 10268893333)) (node (lf 1532083) (lf 14362083414) (lf 1532083) (lf 1532083)) (node (lf 53332287348821) (lf 1130524465903140932) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121530463204868280) (lf 990895278423507004) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 34636831121423) (lf 119852807913500) (lf 34636831121423) (lf 34636831121423)) (node (lf 94905178124557991190806554) (lf 1135032458745249876) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825498701903) (lf 7010555458514021908492) (lf 69825498701903) (lf 69825498701903)) (lf 3195157)))) (node (node (node (node (lf 548875) (lf 3244321) (lf 548875) (lf 548875)) (node (lf 87421577519247) (lf 783713203023888414) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576148527) (lf 1144050653250650208) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321753) (lf 6124985643284297842702) (lf 6510321753) (lf 6510321753))) (node (node (lf 10403029131) (lf 3490135) (lf 10403029131) (lf 10403029131)) (node (lf 8486322024707295297670) (lf 8486322024702932336686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007486173379) (lf 1022413882503069718) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 7231979442191768993812) (lf 614443) (lf 614443))) (node (node (lf 12013707411) (lf 11678031918) (lf 12013707411) (lf 12013707411)) (node (lf 34637904994343) (lf 136351925076026) (lf 34637904994343) (lf 34637904994343)) (node (lf 16040714383) (lf 1130524463889874982) (lf 16040714383) (lf 16040714383)) (node (lf 679987) (lf 7010555469509138186272) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897477251082) (lf 138547391594592) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098979476094877844) (lf 138553901154406) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 104576584816600607743361050) (lf 5903597691702104670220) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 1139548161054572732))) (node (node (node (lf 1597587) (lf 3457327) (lf 1597587) (lf 1597587)) (node (lf 10625756950164884652056) (lf 918821191845249054) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 140200551866527) (lf 1022425976460066828) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076771388835266596) (lf 6936696425724523053070) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 774698310208405636) (lf 3506533) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879653541) (lf 963865984212058158) (lf 11879653541) (lf 11879653541)) (node (lf 1646791) (lf 1022418280818081818) (lf 1646791) (lf 1646791)) (node (lf 9224444023323630321834) (lf 7010483406417541988374) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 47832447049751) (lf 1135009369605242938) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015105904783) (lf 9298276008120105762874) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134419) (lf 1130507972423172152) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 855771896439357472) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537319477275) (lf 94563637493788) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015642742935) (lf 1035940071327137868) (lf 105015642742935) (lf 105015642742935)) (node (lf 68725718605909) (lf 666609716973174796) (lf 68725718605909) (lf 68725718605909)) (lf 8523849825))) (node (node (node (lf 1237127) (lf 3391803) (lf 1237127) (lf 1237127)) (node (lf 12013854883) (lf 9371927861033094037534) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 1022418280012775438) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 5903651739295679725588) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113811198697611) (lf 3506547) (lf 113811198697611) (lf 113811198697611)) (node (lf 11745452171) (lf 125356540198966) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 1022418281220735008) (lf 14698520779) (lf 14698520779)) (node (lf 16980484269) (lf 6789122479731647971354) (lf 16980484269) (lf 16980484269))) (node (node (lf 7896026205551422750854) (lf 16644087928) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97318524526737) (lf 136353267253326) (lf 97318524526737) (lf 97318524526737)) (node (lf 103367511432038939215151126) (lf 1022424880303865918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 7969849220534656024624) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569877) (lf 14630469660) (lf 51131384569877) (lf 51131384569877)) (node (lf 136901614297257) (lf 9298185947122674466894) (lf 136901614297257) (lf 136901614297257)) (node (lf 138553297944780) (lf 6789122472035066576908) (lf 138553297944780) (lf 138553297944780)) (lf 3326217))) (node (node (node (lf 1187973) (lf 3375437) (lf 1187973) (lf 1187973)) (node (lf 56628540203047) (lf 11543511084) (lf 56628540203047) (lf 56628540203047)) (node (lf 918844288368394372) (lf 1022408384810631188) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16712016101) (lf 7969714097152671875092) (lf 16712016101) (lf 16712016101))) (node (node (lf 11879456911) (lf 3473791) (lf 11879456911) (lf 11879456911)) (node (lf 103915728511141) (lf 9371927874227233570870) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832738501) (lf 1022424878559035428) (lf 14832738501) (lf 14832738501)) (node (lf 17114718383) (lf 8117423161029972967450) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805780629) (lf 119855693643860) (lf 10805780629) (lf 10805780629)) (node (lf 12282388643) (lf 139652339056726) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 1022435875957178438) (lf 66526963769429) (lf 66526963769429)) (node (lf 1040507) (lf 972881979425620030) (lf 1040507) (lf 1040507))) (node (node (lf 34636696870935) (lf 981902372551442460) (lf 34636696870935) (lf 34636696870935)) (node (lf 103916399583387) (lf 981902372954128470) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825364451415) (lf 828739303558807564) (lf 69825364451415) (lf 69825364451415)) (lf 3162391)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7010483411371519295630) (lf 9371783745845017919518) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216705583) (lf 124807724097604) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738600517664) (lf 5682272792713718054926) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 11476787339) (lf 3440987) (lf 11476787339) (lf 11476787339)) (node (lf 3825541159) (lf 9371783754641110941742) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 1022425977131155478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056429) (lf 8117450179329202356244) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 1135002772669693998) (lf 14161207443) (lf 14161207443)) (node (lf 91277957943850287122169894) (lf 9150512904345811009594) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893214353) (lf 1022420481317765168) (lf 13893214353) (lf 13893214353)) (node (lf 2007251) (lf 7969822190140798730272) (lf 2007251) (lf 2007251))) (node (node (lf 120407194820747) (lf 1144039658604183652) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638441930791) (lf 139654889193596) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510733373595) (lf 8117206980551277395980) (lf 121510733373595) (lf 121510733373595)) (lf 8523800687))) (node (node (node (lf 172037) (lf 3244337) (lf 172037) (lf 172037)) (node (lf 88521290481808) (lf 9371873817837565493278) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551768223) (lf 124803965763596) (lf 140200551768223) (lf 140200551768223)) (node (lf 128108474179749) (lf 8117315068041846112270) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 918828891648401540) (lf 3309929) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15637815465) (lf 1144009971320225838) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 1130507970409906202) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 8117315072439892623382) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517546408279848181766) (lf 1089620) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 7010555477762724118670) (lf 13690994764) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 1022438074040942648) (lf 48933972254741) (lf 48933972254741)) (node (lf 2040053) (lf 8117540257918819696672) (lf 2040053) (lf 2040053))) (node (node (lf 51129237069845) (lf 12214255644) (lf 51129237069845) (lf 51129237069845)) (node (lf 855785096552431766) (lf 1135020364117213262) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 68725718605853) (lf 5903651734897633214476) (lf 68725718605853) (lf 68725718605853)) (lf 3195139))) (node (node (node (lf 598023) (lf 3522875) (lf 598023) (lf 598023)) (node (lf 55528357437477) (lf 8486529181489698734110) (lf 55528357437477) (lf 55528357437477)) (node (lf 55530236715075) (lf 1022424877082640398) (lf 55530236715075) (lf 55530236715075)) (node (lf 1908841) (lf 6936669407425293664276) (lf 1908841) (lf 1908841))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1417261) (lf 139650191573046) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 1130507970812559392) (lf 13893197963) (lf 13893197963)) (node (lf 7449927727) (lf 7305631313796454940698) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825410071) (lf 17046683653) (lf 3825410071) (lf 3825410071)) (node (lf 11879686313) (lf 14630469716) (lf 11879686313) (lf 11879686313)) (node (lf 119311441649815) (lf 1022438074443595838) (lf 119311441649815) (lf 119311441649815)) (node (lf 8120901689) (lf 7969849224932702535736) (lf 8120901689) (lf 8120901689))) (node (node (lf 1302559) (lf 16643981340) (lf 1302559) (lf 1302559)) (node (lf 1116994424628641944) (lf 119853210615892) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 16913244364) (lf 7305631306099873546252) (lf 16913244364) (lf 16913244364)) (lf 3260685))) (node (node (node (lf 1253521) (lf 3408207) (lf 1253521) (lf 1253521)) (node (lf 88859811120685952419553286) (lf 138550008840236) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1026932878649892996) (lf 1022424877485293588) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16712016073) (lf 7010510426915794632724) (lf 16712016073) (lf 16712016073))) (node (node (lf 1187981) (lf 102263507337244) (lf 1187981) (lf 1187981)) (node (lf 130304007577741) (lf 9371972910223507357750) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738445) (lf 1130524463755657252) (lf 14832738445) (lf 14832738445)) (node (lf 1958065) (lf 8117540254620284813338) (lf 1958065) (lf 1958065))) (node (node (lf 14563942553) (lf 138547525812308) (lf 14563942553) (lf 14563942553)) (node (lf 12685090995) (lf 138553095848026) (lf 12685090995) (lf 12685090995)) (node (lf 136903762043033) (lf 138001997611078) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089211) (lf 990899676470018116) (lf 2089211) (lf 2089211))) (node (node (lf 52231030431771) (lf 1144031961552699420) (lf 52231030431771) (lf 52231030431771)) (node (lf 9224218816401005428890) (lf 1135024762163822678) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451359) (lf 846753702068322316) (lf 69825364451359) (lf 69825364451359)) (lf 3293463)))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 855771900802154638) (lf 117658348077086) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 69823216672799) (lf 1022401787203895308) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876195) (lf 8117243010447808053262) (lf 1876195) (lf 1876195))) (node (node (lf 7453250302387237781643) (lf 3162463) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7046766629) (lf 11677728814) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 124804636852246) (lf 1646665) (lf 1646665)) (node (lf 2056431) (lf 990873288190951444) (lf 2056431) (lf 2056431))) (node (node (lf 1220629) (lf 100064618610742) (lf 1220629) (lf 1220629)) (node (lf 97318524510351) (lf 8043744288718243676218) (lf 97318524510351) (lf 97318524510351)) (node (lf 1679505) (lf 1022435874480783408) (lf 1679505) (lf 1679505)) (node (lf 2056371) (lf 7231970441589584003104) (lf 2056371) (lf 2056371))) (node (node (lf 837756402512576650) (lf 1144052852743716988) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638307581975) (lf 981896874993287244) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 6493920523659648335884) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 8523604031))) (node (node (node (lf 1220741) (lf 3424567) (lf 1220741) (lf 1220741)) (node (lf 88521290481808) (lf 1144001175227105310) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019321196232862) (lf 1022399588314824718) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003074083391570215076) (lf 846754801579950094) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81604190059559036492267526) (lf 3506539) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3959791659) (lf 9150422830154240180278) (lf 3959791659) (lf 3959791659)) (node (lf 15638143177) (lf 1022438072027676698) (lf 15638143177) (lf 15638143177)) (node (lf 1941733) (lf 8117414151631694954518) (lf 1941733) (lf 1941733))) (node (node (lf 100615985488019) (lf 14630838362) (lf 100615985488019) (lf 100615985488019)) (node (lf 8781505959783715618958) (lf 138552156323916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762974726246480931749908) (lf 1044959920468590648) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523817079) (lf 990882084283973668) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888187405) (lf 1144014369366392860) (lf 18143888187405) (lf 18143888187405)) (node (lf 1405189058262908968) (lf 9298122896727891165262) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 68725987057741) (lf 6936669403027247153164) (lf 68725987057741) (lf 68725987057741)) (lf 3449251))) (node (node (node (lf 598033) (lf 3195205) (lf 598033) (lf 598033)) (node (lf 10773348923201055662084) (lf 100067101294636) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 55531042054213) (lf 1130524462279262222) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282196222757233557544) (lf 8117261028144852451348) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1140973581) (lf 3441021) (lf 1140973581) (lf 1140973581)) (node (lf 90673421238059478307651596) (lf 9371873831031705026614) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153092) (lf 1022438072430329888) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1958119) (lf 8117306067439661121562) (lf 1958119) (lf 1958119))) (node (node (lf 5972893717) (lf 112159112200268) (lf 5972893717) (lf 5972893717)) (node (lf 3959873587) (lf 16643981396) (lf 3959873587) (lf 3959873587)) (node (lf 972895731106496662) (lf 1044959920871243838) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 136904835801273) (lf 8117423179721670639676) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 52229017165851) (lf 112156629106716) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124558541550665770) (lf 126450683084884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332690034719) (lf 8117306059743079727116) (lf 53332690034719) (lf 53332690034719)) (lf 3244303))) (node (node (node (lf 1646745) (lf 3375445) (lf 1646745) (lf 1646745)) (node (lf 100617059360931) (lf 8043744281021662281772) (lf 100617059360931) (lf 100617059360931)) (node (lf 56630687948871) (lf 1130524462681915412) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 792714904586289172) (lf 893027) (lf 893027))) (node (node (lf 1204243) (lf 139646903238684) (lf 1204243) (lf 1204243)) (node (lf 130304812884109) (lf 112162668904506) (lf 130304812884109) (lf 130304812884109)) (node (lf 1695823) (lf 1022420480646676518) (lf 1695823) (lf 1695823)) (node (lf 130857723297968) (lf 6493992592248802672672) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 32437673631771) (lf 117656804655190) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685090965) (lf 16643981408) (lf 12685090965) (lf 12685090965)) (node (lf 1117012018962432152) (lf 118753900347480) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 8389566525)) (node (node (lf 52231030431759) (lf 125351037239324) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860077) (lf 9372062999808240975958) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364353055) (lf 855760901323079692) (lf 69825364353055) (lf 69825364353055)) (lf 3277083))))) (node (node (node (node (node (lf 155655) (lf 3490079) (lf 155655) (lf 155655)) (node (lf 88521357582479) (lf 1144050653250650140) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980091053) (lf 9372081016405773746266) (lf 16980091053) (lf 16980091053)) (node (lf 6510338137) (lf 972854491634925580) (lf 6510338137) (lf 6510338137))) (node (node (lf 1812045835) (lf 3408215) (lf 1812045835) (lf 1812045835)) (node (lf 8486285992611741450374) (lf 1035922479141093420) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821735768159698950) (lf 1022405086409916438) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 909355) (lf 7231970434992514236436) (lf 909355) (lf 909355))) (node (node (lf 1812127763) (lf 11543830572) (lf 1812127763) (lf 1812127763)) (node (lf 8707709974640019669132) (lf 12483035194) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 1022425978204897318) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 7010510433512864399392) (lf 974899) (lf 974899))) (node (node (lf 85231410240267290920763402) (lf 1135026961791287386) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 846777896962130068) (lf 138553766936676) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 104576584825608357357961290) (lf 138003474006108) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 139104127525053))) (node (node (node (lf 1335435) (lf 3440941) (lf 1335435) (lf 1335435)) (node (lf 53328528793629) (lf 136350046027806) (lf 53328528793629) (lf 53328528793629)) (node (lf 140200551866551) (lf 1022420478901846028) (lf 140200551866551) (lf 140200551866551)) (node (lf 57731139018789) (lf 693632414249074702) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 80999653353768227677749252) (lf 3375461) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879653543) (lf 139649654702126) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 1022407285701640218) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 6493974572352735019030) (lf 2056395) (lf 2056395))) (node (node (lf 10182981046451145187332) (lf 12483338298) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 131404458762415) (lf 9371927876426256826426) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107619411) (lf 1044959919931719728) (lf 6107619411) (lf 6107619411)) (node (lf 8121131109) (lf 7305766425083811184672) (lf 8121131109) (lf 8121131109))) (node (node (lf 8043618172539877081226) (lf 10603446300) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015777091735) (lf 981896875395989580) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725987057755) (lf 7305577262904345001996) (lf 68725987057755) (lf 68725987057755)) (lf 140204511707326))) (node (node (node (lf 319495) (lf 3277113) (lf 319495) (lf 319495)) (node (lf 11476967587) (lf 981871586628550686) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 1022407284896333838) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 5903633724897170210836) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 96217938927759) (lf 3391859) (lf 96217938927759) (lf 96217938927759)) (node (lf 11611234443) (lf 117659958689846) (lf 11611234443) (lf 11611234443)) (node (lf 6107521035) (lf 1022407286104293408) (lf 6107521035) (lf 6107521035)) (node (lf 15906676941) (lf 990874387702579222) (lf 15906676941) (lf 15906676941))) (node (node (lf 7895918115861830975622) (lf 15301910628) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11215841098488869093392) (lf 13825212494) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106488855) (lf 1022438074309378108) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 8117423167627042734118) (lf 8523800631) (lf 8523800631))) (node (node (lf 51131384602653) (lf 13825064988) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416639145) (lf 1144027563506270286) (lf 12416639145) (lf 12416639145)) (node (lf 68725718556701) (lf 693631314737446924) (lf 68725718556701) (lf 68725718556701)) (lf 3227913))) (node (node (node (lf 1253511) (lf 3260743) (lf 1253511) (lf 1253511)) (node (lf 15369347237) (lf 11543412780) (lf 15369347237) (lf 15369347237)) (node (lf 97926681115943860034904068) (lf 1022401787740766228) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15638257833) (lf 6936696429023057936404) (lf 15638257833) (lf 15638257833))) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 103915460059301) (lf 9298122883533751631926) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980293) (lf 1022408385884373028) (lf 13758980293) (lf 13758980293)) (node (lf 16040911055) (lf 8117414153830718210074) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805780631) (lf 963883579015348302) (lf 10805780631) (lf 10805780631)) (node (lf 1466531) (lf 126458199326806) (lf 1466531) (lf 1466531)) (node (lf 66526426882133) (lf 124807723860036) (lf 66526426882133) (lf 66526426882133)) (node (lf 136904768684216) (lf 8117450202418946539582) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 52229017165839) (lf 6443139100) (lf 52229017165839) (lf 52229017165839)) (node (lf 105016045559979) (lf 1135043453861691476) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332689936415) (lf 8117360102938608271372) (lf 53332689936415) (lf 53332689936415)) (lf 3227925)))) (node (node (node (node (lf 286739) (lf 3277089) (lf 286739) (lf 286739)) (node (lf 105014032031895) (lf 100066161770526) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576148511) (lf 1144052852273938528) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332555800609) (lf 6493920524759159963662) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 11476770955) (lf 3277145) (lf 11476770955) (lf 11476770955)) (node (lf 1384489) (lf 102266258800686) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 1022420479572934678) (lf 127008023044291) (lf 127008023044291)) (node (lf 109412288176133264657432618) (lf 7969849205141493235732) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14161191059) (lf 11678048302) (lf 14161191059) (lf 14161191059)) (node (lf 26941189316623) (lf 138550948364346) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071970524325265550) (lf 124805710594086) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 111830139851395718072385586) (lf 8117360113933724549152) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776339) (lf 138547525812320) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098981675118133396) (lf 139653412798566) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 104576584825607806998102042) (lf 6124958620587021942796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1139548160517701820))) (node (node (node (lf 1597603) (lf 3506479) (lf 1597603) (lf 1597603)) (node (lf 10625756950164884652048) (lf 7896134291938117009438) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 105015642808479) (lf 1022435872064864268) (lf 105015642808479) (lf 105015642808479)) (node (lf 130307766132901) (lf 7010483402019495477262) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 918813498284261508) (lf 3408231) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416524453) (lf 981880382721572910) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 1022420479841370138) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 8117288050842128351254) (lf 1941613) (lf 1941613))) (node (node (lf 84022336846697872777953286) (lf 1135009369739460666) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015105872015) (lf 113263388508236) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698569923) (lf 1022424879901212728) (lf 14698569923) (lf 14698569923)) (node (lf 7852564565) (lf 8560145022098342395936) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129505521691) (lf 819750793317302300) (lf 51129505521691) (lf 51129505521691)) (node (lf 855785096552530086) (lf 1135019264605683788) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 51133398294557) (lf 5903633720499123699724) (lf 51133398294557) (lf 51133398294557)) (lf 8523817057))) (node (node (node (lf 1368199) (lf 3440955) (lf 1368199) (lf 1368199)) (node (lf 12013887651) (lf 1026907583170740254) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 1022420479036063758) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999238) (lf 6125012668180596998164) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 113811198828687) (lf 3252619) (lf 113811198828687) (lf 113811198828687)) (node (lf 12550758563) (lf 126456051843126) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 1022420480244023328) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 6936696432321592819738) (lf 15906480301) (lf 15906480301))) (node (node (lf 1253401) (lf 16644104312) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 138552290541646) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038389123694614) (lf 1022425979815510078) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2039929) (lf 8117423173124600873008) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569869) (lf 786460) (lf 51131384569869) (lf 51131384569869)) (node (lf 136901614297241) (lf 9298194954321929224270) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832845004) (lf 6936696424625011425292) (lf 14832845004) (lf 14832845004)) (lf 3178765))) (node (node (node (lf 1253509) (lf 3440973) (lf 1253509) (lf 1253509)) (node (lf 88858040197222780681601030) (lf 125355869110316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412634141899923931268) (lf 1022413882368851988) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241481) (lf 8117288049742616723476) (lf 15638241481) (lf 15638241481))) (node (node (lf 1187983) (lf 3506559) (lf 1187983) (lf 1187983)) (node (lf 97318390243469) (lf 1026920777310273590) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906480325) (lf 1022425978070679588) (lf 15906480325) (lf 15906480325)) (node (lf 16040714415) (lf 855768597904474138) (lf 16040714415) (lf 16040714415))) (node (node (lf 12416393365) (lf 8926265428) (lf 12416393365) (lf 12416393365)) (node (lf 12282388627) (lf 14630518874) (lf 12282388627) (lf 12282388627)) (node (lf 103971162662587912732344344) (lf 1022438074980466758) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1007707) (lf 990896377935134782) (lf 1007707) (lf 1007707))) (node (node (lf 52228882915351) (lf 117654187327516) (lf 52228882915351) (lf 52228882915351)) (node (lf 9224227824150620029098) (lf 9298140915524447191126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909938719) (lf 7010609501709550452748) (lf 52232909938719) (lf 52232909938719)) (lf 3211543)))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 720663361889681550) (lf 112160789856286) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 69823216705567) (lf 1022395190134030348) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 5903633721598635327502) (lf 1859683) (lf 1859683))) (node (node (lf 13624270987) (lf 3473755) (lf 13624270987) (lf 13624270987)) (node (lf 7046766631) (lf 113261375242286) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 1022435872735952918) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1941707) (lf 8117459186528457113620) (lf 1941707) (lf 1941707))) (node (node (lf 12013756563) (lf 12214902838) (lf 12013756563) (lf 12013756563)) (node (lf 91277957943849737030778894) (lf 9298086856935755857978) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1695945) (lf 1130507971886301232) (lf 1695945) (lf 1695945)) (node (lf 2007219) (lf 8117396142730743578656) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 1144039658738401380) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638441930775) (lf 927853679867445324) (lf 34638441930775) (lf 34638441930775)) (node (lf 1126020867820241098) (lf 5682263784414951669772) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 8523800639))) (node (node (node (lf 303109) (lf 3260721) (lf 303109) (lf 303109)) (node (lf 88521290481808) (lf 981871586225848350) (lf 88521290481808) (lf 88521290481808)) (node (lf 860289795624386718) (lf 137998105296908) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 134705543946405) (lf 747675609777618958) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1171471) (lf 3359083) (lf 1171471) (lf 1171471)) (node (lf 15637881001) (lf 102266795671606) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 1022424877887946778) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 7010555464011580047382) (lf 8389501005) (lf 8389501005))) (node (node (lf 100615985504407) (lf 1106004) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 125358016593996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 51132995510293) (lf 1130524465097834552) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 972865486751203360) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 963870381587218460) (lf 33537051025421) (lf 33537051025421)) (node (lf 855784546461073558) (lf 8043744299713359953998) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555767885) (lf 6125012663782550487052) (lf 53332555767885) (lf 53332555767885)) (lf 3260675))) (node (node (node (lf 598021) (lf 3309887) (lf 598021) (lf 598021)) (node (lf 10773096719422698307588) (lf 9150611968144450551838) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 55531042021443) (lf 1022425976594284558) (lf 55531042021443) (lf 55531042021443)) (node (lf 66527500755045) (lf 7010456383720266088468) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600842271574581174406) (lf 3219847) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941055082509) (lf 918834385984782390) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 1022424878290599968) (lf 14698504387) (lf 14698504387)) (node (lf 8523735119) (lf 7969714100451206758426) (lf 8523735119) (lf 8523735119))) (node (node (lf 5972893719) (lf 17046741118) (lf 5972893719) (lf 5972893719)) (node (lf 11879686289) (lf 786516) (lf 11879686289) (lf 11879686289)) (node (lf 118211661586583) (lf 1130524465500487742) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 8117423177522647384120) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18144022454295) (lf 16912449564) (lf 18144022454295) (lf 18144022454295)) (node (lf 1531963) (lf 1026940568519524436) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 7969714092754625363980) (lf 53332690034775) (lf 53332690034775)) (lf 3293453))) (node (node (node (lf 1384593) (lf 3440975) (lf 1384593) (lf 1384593)) (node (lf 96218610196643) (lf 139649520484396) (lf 96218610196643) (lf 96218610196643)) (node (lf 1630279) (lf 1022425976996937748) (lf 1630279) (lf 1630279)) (node (lf 16712016041) (lf 8117315071340380995604) (lf 16712016041) (lf 16712016041))) (node (node (lf 11879587985) (lf 1089564) (lf 11879587985) (lf 11879587985)) (node (lf 103915460010125) (lf 9150620988537844842550) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480269) (lf 124805576376356) (lf 15906480269) (lf 15906480269)) (node (lf 1941737) (lf 972862188216320026) (lf 1941737) (lf 1941737))) (node (node (lf 14564139161) (lf 139646903238740) (lf 14564139161) (lf 14564139161)) (node (lf 12416606357) (lf 139652607492186) (lf 12416606357) (lf 12416606357)) (node (lf 136354006221000) (lf 1044959921408114758) (lf 136354006221000) (lf 136354006221000)) (node (lf 2056411) (lf 990900775981645894) (lf 2056411) (lf 2056411))) (node (node (lf 34636696838159) (lf 119853210615836) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224227823600260169882) (lf 1144031961552781398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 7231979437793722482700) (lf 69825364418639) (lf 69825364418639)) (lf 3326231)))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1138823) (lf 1138823)) (node (lf 855771350710796430) (lf 119857371365406) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216607263) (lf 1022405085738827788) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892579) (lf 675618015739559950) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3277151) (lf 1155085) (lf 1155085)) (node (lf 3825606697) (lf 125356003328046) (lf 3825606697) (lf 3825606697)) (node (lf 4899528773) (lf 137998776385558) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 5903651740395191353366) (lf 1958091) (lf 1958091))) (node (node (lf 46731190542357) (lf 1035927978913873974) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015240155303) (lf 963872581281824826) (lf 105015240155303) (lf 105015240155303)) (node (lf 113263389507728) (lf 1022438073504071728) (lf 113263389507728) (lf 113263389507728)) (node (lf 1859795) (lf 7969840204539308245024) (lf 1859795) (lf 1859795))) (node (node (lf 981871590588432522) (lf 1144052852877934716) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 65425170161687) (lf 112156629172300) (lf 65425170161687) (lf 65425170161687)) (node (lf 1126020317460381850) (lf 6789068428839538032652) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 115457101795695841518534718))) (node (node (node (lf 1351813) (lf 3506487) (lf 1351813) (lf 1351813)) (node (lf 10805772432) (lf 8043744273325080887326) (lf 10805772432) (lf 10805772432)) (node (lf 1144019320927797406) (lf 1022401787338113038) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1892455) (lf 7969849201842958352398) (lf 1892455) (lf 1892455))) (node (node (lf 81605370651179753903570950) (lf 3539307) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3959808043) (lf 9297996782744185028662) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 1130524463084568602) (lf 1663051) (lf 1663051)) (node (lf 2072813) (lf 846759199626461206) (lf 2072813) (lf 2072813))) (node (node (lf 118208171532435) (lf 786437) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959233624260750) (lf 139651667968076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400518164) (lf 1022421581634715708) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147479) (lf 8117360117232259432486) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537319477269) (lf 12482723868) (lf 33537319477269) (lf 33537319477269)) (node (lf 1405189058262908952) (lf 9371909873022863589454) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 53332555702301) (lf 7010456379322219577356) (lf 53332555702301) (lf 53332555702301)) (lf 3514795))) (node (node (node (lf 598041) (lf 3260741) (lf 598041) (lf 598041)) (node (lf 11611185315) (lf 819749696624312364) (lf 11611185315) (lf 11611185315)) (node (lf 55531042086981) (lf 124804099981326) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257893) (lf 693635712783958036) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731791) (lf 3473789) (lf 2214731791) (lf 2214731791)) (node (lf 90673421238057828838834188) (lf 100062001266742) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249052438445024641036) (lf 1130524463487221792) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 2089199) (lf 8117315074638915878938) (lf 2089199) (lf 2089199))) (node (node (lf 3825475609) (lf 112159112298572) (lf 3825475609) (lf 3825475609)) (node (lf 3959840803) (lf 16912449620) (lf 3959840803) (lf 3959840803)) (node (lf 118761685827734) (lf 1022425980218163268) (lf 118761685827734) (lf 118761685827734)) (node (lf 136905574121688) (lf 855787289602146364) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 18144022421519) (lf 981897974504865820) (lf 18144022421519) (lf 18144022421519)) (node (lf 94905178124558541550665754) (lf 138546787385428) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690001999) (lf 6494001588452941152268) (lf 53332690001999) (lf 53332690001999)) (lf 3260687))) (node (node (node (lf 1646761) (lf 3424597) (lf 1646761) (lf 1646761)) (node (lf 127005338427555) (lf 963864884700430380) (lf 127005338427555) (lf 127005338427555)) (node (lf 98530627489893313900199942) (lf 124804502634516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893003) (lf 7969822183543728963604) (lf 893003) (lf 893003))) (node (node (lf 1543675923) (lf 139647037456412) (lf 1543675923) (lf 1543675923)) (node (lf 6936768500368374268044) (lf 113262180548666) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232104501263) (lf 1130506871703568422) (lf 52232104501263) (lf 52232104501263)) (node (lf 958563) (lf 6789140497428692369440) (lf 958563) (lf 958563))) (node (node (lf 50029859676187) (lf 1026938371845161046) (lf 50029859676187) (lf 50029859676187)) (node (lf 16443220153) (lf 16912449632) (lf 16443220153) (lf 16443220153)) (node (lf 136354006106264) (lf 124809066037336) (lf 136354006106264) (lf 136354006106264)) (lf 8389500989)) (node (node (lf 86441664369572614550798350) (lf 138546787385372) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 68723570860061) (lf 9372081014206750490710) (lf 68723570860061) (lf 68723570860061)) (node (lf 105784551419033653416149022) (lf 8117450174931155845132) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p29073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20407a830506f60c0a848d09116e91f6646a87d8a14f233c40650878eee1dd45ca8b75169e2dac2f89086a14b1bec2c2509d961e1044569509b91621e7a84bc8b310a140463a4854b2022190a3e8c8d70fa142465af8b3d08be16ac6b2508788fa35d26a5c17501ee02022c2ccff21461a7438886fd0ec2426c15980fb0b0a25446a1c953010116163ba8585127b255c483c7ad1281161639586b101f61c443b0909b0c321a7438c8fe30ca20acc04087770eea1da43bc895b125224f44a586d10e86243c1a79091120e102c15e83fd079624641ae85852019243e1e5890e8b0b214442788551186234442d88bb119223c4347870f0b0a1e7a487c77512b61de4494890f082a10e448c826d1a0533fe85187190d3a1de43889087213a425c33686fd0c721d8431d82b301f601040408fe300a219444a98929129633fc1fe8267120d33fe6a58cff0c82350a851c711214319d425c875ea13f03e4040509da13619b484b509b8e221d7c0bb8760a1331f4446b87ee977717b42f88bbaa10f421c84bcb870eea423a84ac7750ef210e41458d02a11f423c5c4483b9f2a20ea849c35701014246354869d1fc602044cbc04b067d20564678814932b26544cb8080a11f1eb45bc508d81de020244cc1770101068e3a285ed0a4e162444c88a510a623bc1f086870f3d06860d180250341422e6c3879d1aad42265c386b914dd421e38c87350cda1d841bd863aa10b0af41fe83e0a1070d3c840c6e3067541fe1f090790b1d41f614c8256a0f70dcc1b89022a0f3215442d889a8f471dd437287a2a0ef03dc11e488991a222223ddc7bb117141d6452887aa0e705dc159907181f602027e4c771030216cc7e4506f90b62152459c8c3116540363b88411201941b63b8835d081e0f72835c4910c9d41a67d788d8a0cf149c2eb8586a027186c809506581da034a831c6a30e3e1672830c47d0c85417e35f878aa0bb16fc80dc6bb203540be0d781c11cad3e1625b80809173224c45c902e9f031de47c083f51f0a0dc41b990288ff323543fc47c98f92018a7c0c7790d560b3c1688f80a0b7233c422484991422122412c5270a991f063e08824a0b322ec34750578dbe1e82812c7790e460dc41b990250b3d41560528e08a0a70dac802505185961ab2827d0230d5940e681c88889123239c448504d8ef20b440cd83f4a097124411d47a78dbe1e9a824c0bb1c65411e3708fe4a08b04b4762457b822205322bbc57700fa15ea821c779085a1e9a820c779085a1e9281fc779032e3e4281ec143076d09de13b833e831b06a40c6503b8dc21ab281cc8d111d5134626a84d10061191e30d8646a06f187c37384910ca540d621887a2a0670aac152863aa063187c3118286a05f161c384868e916f1f0445b868ea05b1e0c34788d911ce22da3dfc7bf113140ae46d8892a0531364812502781360664812c4d70061408e26784cb006140863dd8892a03f026c2278119006122c645888eaa03b1884311803090e3230c438501b8982029427050198a4a16ac2c35017819e0b2c214833aa00b050c1d848e5a00a2392458c8d11161405615f8314a02711f432350119166230c445500f8d1e225c46188ba9f533ea43cf500d86ba0f72805c5230a9540262c384e11122239c43650079122401647388d8905b230c416500381b2035c0128075028d40061e18063108e1f2646087c89fff0dbc392811507610e462228494870f0e1c38b83909ffb03dc11f4ffb809e0a9c18f8284815b00ec17880ac831b05640808121045a1f9446b880a831714a42cc410f831a00240c5410d821e04343924ff986ca0fba7fbc6e3016a02b43608091059a1ab27fac36307613fce01f82c1048e19b41344ff1807a05bc0404fd98c9612c47ec464d8c3e19343564fef848a09a27f6c2b10cf13fae028844b0992124a7f4cf2709463cba7f3c24b05a53f963bc82c50d593f660278fd89fc7013c15480809fc30a7c1dd4fdf8eee3f440578fdd85821b3c7edc4cd0d593f66144802f092d3f5e02884b101013f5617b8fd09fa70fa40ce4fd1807602b27e7c8331027235c4094863854a218a7e6c1730479218e02782450511213646a8862900b213446d88048e031dac42588530f821efc46c88990b12162c380867f0f053f2e20980bb03fd3f1e3b884c303023f1c3e0884b11223f261f1870d0b193f1e43684e09f8b1dcc36287370f153f0e3b68747083a1e7a7e0c4bb01013efe7df878311b21f0442588c507ba1a2c3874fbf8cfa1a0438783dd1f7b2324468884e9f771db420b8f9f1f2e1e7a3dec5c508be1cbc05286190c5a22a43de882710de0b7c34684e29f7301d42bc4fb790e61a3c3df88bc9f6b148c2b2854a9f671bbc2874fb1832206540184faf91ce212a3ddc7bb11d13eb60a1821e9eff3dfc2cf4fab891600c216fc6bb05bd3ea67cb83e09f4f0d941c74fa584320c9410b4fa38c3a18e27d0c7f1119e1f727cfc76d082e05f41fd82bd07c13e7625a875e9f37060c1f24f998eee14a426985969f271ddc7c94f9791d23e5646d884c85bf029416f4f9389a63e46294859e9f1f0d741f14f8d8ede14942d685869f171dbc0c183e09f13239c4724f878f7e23ba7c2c59d0e460fd27c1c0a503a13e062ce8f7f8a5e14c4018423b8c3e1ba41418652847308e403a823a9efb177c260847d0a01) (ReplayFast.packedGroup 6 0x21ea859c0ef0a1242ca85dc2c101de03d419c90b990c60c0a85bc5070897112c24a50b58e261d7a859c09701a542c61658423067542be025804f06711a9e30f82830d4d42a6399866d0ebd41ae1b5842520793e763b7876d180d3dee370861f0cc641aa5fad0a900a2157a5e2c4c10a050f361e783cc977b2f142f285e117792f165e285f717e93cf67bd8f3d0c4e3dd231cc7331f3a18e2856c55b21571c543b14989805213544c450a98abe156c2268494a14f37ec74881bd1e5542960ba823ea14712bc25a8450a13706a40de8dc4a05b05ac0b487629f7b15d42af43cd879a0202778cef1038207146d64ef19d3a06f47044ec98cee0f343b04e959ba239a40e58f2a9d1b013402783b69cc73b6475781eb1c61398600f8021033d37fe74a8ef1036237fa6fbca2916fe089c4eb4dc9879e04dc1d84cff8c361b543a5826d0c89212e0ad90008f831f044254c738c3e1a9a49ec9510b0a415c49e4829918620a24cec4c51f1926660d88ca2931b11f46b94987807a00fc39a8fa692ef3b2c73181b11b9525ce7648dc903623982353c6630d4d25c617186ac92db25ac1358341062925ae33189638dba1bf23d3c4270f4d258629385ed0b1121e6461887892bf00f401d80411d1a3c940de8df692bb24b46e781b11d9d24b60d481bd1b7924ae6398c29037a334a45dc735117524563b882bf081a0f72489c03b007e0d3c1608302921720b442849099f7a1c3a45dc03d007e0d8c1e5838c9173245403147bb863a0c941fb47698dc60b2c211833e8e2301b403883588d4f1b74328469d8c3a1ccc33686388b0b1eec01d803f00821614331865519fe1ddc3ba87690d521a9c34e87790df60c0c388851309f6168449e8619130e26744968999121626344b582bd0e861b4435a85db098a22e446d8875115e23a428186450f3e02dc189826b0672244a388c6630c321ddc3ba87690ef224ac3598711130e267449689991216130c15e86d10d1e22ec4618897098626342ed901912e51c4635986550c321ddc3ba87690ef21cac38889089157230c455492b92c625843d6895e921324ac484895d12ee25c44b683fd057a1b4426185b120591c4639586b1007a00fc30c87690e3a1c4422f85c30c5222a446888dd0f060fe41c75095883a2ada321c6d10c851f1e46787c700c535d65058415142535a645488d111b935960b4808098bb0c7c14347ed91aa1fb256bc8b3112d231e4068230908b236c463870e8f7733fc3dd858521462b5c4224ba78456429c3f8490f861a2a2a422c711108a1d8c37d86630cee243c5d347e591ae1f92487c6a90d3a012c0278339121e252a5d3c3d301012b5e8518cff0b0a1eec42286250eee03e428c851d08ea17345d38d7b1aca337c3098ad708be2cd256bc7770eea2f545d98be10be235a248ac7d10f89211637d86630cee1ddc3a7875d122a019406d80f501f203bc28e85cd1ad22e9c6908d3718ba337c619829f0086079c0af860b010a2eac118830b15ae203414588cf072621141e14d699b0e2e9e5d38d3b8b4e35d25d5c349017a20e445087e0922b1d7437d86630cee245256fc54909fe259a56bcd2118ba0c3c68649158eee245428f85cd0c4a11d43a78d3b0102053c2ba817502d642545d38d651936348469b8cdf15ae01140738ade974f1ddc5d58bd50b862e9a5d5c7770eea16f43d68baa95af1c741d987770eea35946b48ad70f5a2bb284ac7750e3a42542d387ad1aca326c6908d3719be00e4022829f01ce2b7c1d98d6915c6117480050959aea359464d8d211a6e337c0738ad7008a2b7e14f8adf061642461a49087906a35c6467884507892b7e01c828b050e0e4c0179001092e127c6b84ad78e3a0ecc6b48ad708be2b7a6bac5b10b5a2e7a6b4cd0d19360e6469b4d3b8d4e1a7402580510a1d245638d8513122a013402880670ac215e2640c0ff026124563a78081029e15d40ba816b02e2126448a87751902349669285d70bb2176c5df4d259a4a2f1c2f58bf69a4b17b42f88bb899031ddc3ba8c811806327e5e085f717d932063bb877517522ede5f885df17852ea62f085e5176d24be5c08b6f0bda2d9248ac7771a7634946718c9f190235d414f80e7008a00d448a8d8709da35a424f900100c60e4c1cc87c7119e20d41cb909506160d2248ac61116de16b45ab47bb8b0a198c33b865519fe428c3bb87750ed21c74354869d0e2242943dd8763125e245484880810aea2ea42899086a12314745d450878932421c5c64ba98c4a1ddc23a909097472ea45d18baf0b562f7a5d1c5a30b4a2e8a5d4cc01175216dc5ec4d4382d605124cdd05b1069263e0d282169313125c28749158c320134025804f1312267c4cd833907661b443a189151242263c13685db21361912497c7750e3a1de4205892f215202040b583b11a8542a620586a90d3a42aa3ddc69d214a161433b90a30d521eec205892f21520f3c04090ab81de0cec3ba8779161e2e5420a8aa4a1531dd43bc8d43a13a2e52497c40b0eea1c743bc804d009e267c49783b70822248241ec8d110791eee2c2867721461eec1e98d42a123173484847bba15216143318cff0eee1dd43b487790a3214745ca8b75161e29d45c68b7f169e2cf43688743057a1ad42ed84c50b4a1eec3cf50a98b0a429433b90a30d520f4c85448c991a2232438750a992a6)) (q (ReplayFast.packedGroup 6 0x1b6c5e250fb8d1643ea89cc4c501761b6c281513786ba0f7a89ac2a9051508de03b807b046d44ce32a863aa263266c1a5512f86ca0e2a896c3e903410be617c86aca257059c0a2512984ce1b2431e512780ea15fa892c4050f21448e15e83e0a2431bbc356511f86ca1c9288ec3f5059610fa88dc09501b144661628ff8a22f023c7e8511584be0c02889c173010144462d9858aa21f20040e8510d8e4a442e224846ca2131b943d05039a0721532883c8ab0c513e0e2d2817f1f0544163df8588a20703bc19d5101888a124a87fc6b30aca1cbc29185b708be14e426e887111012236446870e8e4f1c9c293856721c5031616680c5067543f6155828490b3118442c80628ce71b1439b87888c7319cc31c446b8d8e11ac7d150fb8f7e1c3a871c45f21c543e604980d0a1ef1cc484284bd0ec543d60888169028943ce3e2882304dd43c619d833d05920a22877c54b11122252876c2cb07dd43ae20b885511251d6632b8758a1d3024c06c50e78f8a20e41a450e58cae40463599010a1c716ac83388b4a1c3099c1c450dfa00e1e0a86ec6b90f05436e39a838aa1b304cc3f687b8a1af024c83250d58126034a869c1110339434637687a0a19f169426188c2a19b1bb43d44f83844e3e0a865c6290a72220c45650c98b9e1e22863c6cb0b961e22862c0ef01ad42ee365878aa137149c2d884c30b0d42163988760a0ff149483ec4c50b0d419e29c887f112941860888144a0b31f1481ac839069540662948596a023117c31450098d621e0a801c2bf07c93fde37587a090ef21dc444854a9fe703b406b4fdf82be400245ac4c311693f1e2d98fc6975703845d54fd38ee241fa7e4c76f20113efe3b58fbe9f53012c862434d869a42ea4c4c01f13113e6e30d90109f1f130c7e441a38ee2068a7bfc03b1fed3df63bb8f7e99030ab47f94c5d80763f7a31cc61d0c7125863a490608f7b1aec3de492d8ee23e6a473c6d31ef9191630d86448f4f1dd43d348d78eea40d246ac1c121351eee3bc87ba91a306fc49648cf808a3202321c61b0c8523360278c5c91971db44b048c58ee24212461c76f20cd230601b907c917f01348014277859209da45ac76f203122960468fd287c31dc41f046298c3218a2090c0350241096601b825884b700dc12d4257806e095a231c03908c5118601c846088cb00e423240ab806602aa053c033014d02a601980a8826701140994131808a04c209ac045026904be022812e824b00d409240bd808602f2060c043018102fe02180be8187010c0614271808e09c2139c04704e509be023826e824f00d409344678072119a12ec03704b909d60238274824700d409148678ee23e3a240c0490901120e024848288ff012423f44878092121a242c04909091f3647387cc8f6f23043db485f9182217a410c8c11041205e46088168fab23043ea4837918220da3efc8c10fbd216e4608866903f233c40f47f1919e1fc23f3c8cf0fcd200e42d8802911b22944464883914a220a439c8a510e5201e45288069003229440048a99186416243fc8d110fd218646888a890b32164430486b90b221aa450c8a11169215e45088569073228441c48239142208a40cc8a110311ed646b87b490bb235c42e47fb91ae1fea3d9c8d50f65227646a889c9037235440d470f919a1c3a45ec8cb0e1d1f36462870e8d1f22fc34747cb917a1a3a031c7cd00c51f163e580628f871f1403147b98f86018a00ac7b900291ede3db80148f6b1ed400a48db882a1b643b68181057e3ea242ac85510b623c43cf48938bea105c0c183df0e1a1db41f0868d0e0e1a1c3cf88e911b6224c2c743dd8ee20f721f2c77107c90f7e3b883de87c71dc41f147838ed61e0a3cfc76d0f3d162e3b7858a8b1f1dbc2c745878ede161a2c4c76f0b1116363b7858c8c571864315462d8c3218b2225c051089542de02890b6a14718848514d43809a350a832c04b20c916163b98584a1070b04841505f8ee6417a82bc77520ad02b607980aca0671874819439180a20e4280bc6ef202d15ee026857a9f231ddc7c8418b8eee062a7fcc7791ff13fbe1528fee9fb30aac7ec4fd5811a3f52142c04f05090a1e02782868513013c144428d809e0a3224bc051092d126e028849a892b014424a449380a2124a24cc05109311e963ba87a48f431dd43d047a98eea1ea2145c04f051509a601f82688b371ddc2cd45998eee16621fbc77907ed167e3bb859e8b2f1ddc2cb459d8eee16723c6c7730f1902ce01d80b2815f00ec05742518c460942228c62108a104a601e812881ab012c06a40d980960362329c61f0ca5051e0268146829301340a4414d809a05320a5c04d0295035e02580d681a3012c06840d38096034a058c03b016102d601d80b4828b01340a2463b8c3a18ea328c61f0ca1193e30f864e88df0104237446d808211b2239c04108e511c6020847088eb010423a43ef8ef20fba1f8c77907e10fce3bc83f287eb1de41fa463d8c3a18f23c8c7730f211e3e3b9878e8f171dcc3c547898ee61e22859c04b21653e763b58f9c8d3b1af434e49138d86244a831c77720c540c602790308e03060c3808f8a8f671ecc00a50c581a20254861c0970d59430624b8621089a1c9285fc6a505a20b3c39290bd8a5614b40184f878d4a1a8c04e901c8c8b1b44322487b8eda1b5c281879f1f0e) (ReplayFast.packedGroup 6 0x1442548f2f0162017c030849d19a6335403182ab05620adc15a8f071e023c4c78682430732471c26d84f109ce13bc6e882d70cd638bc2858493092a150431f864904e61ab441180950fea034c0ea81348cd70174030830f010a19ac137448789523cbc2528f2509423c9c222849d090e11ba28ac5151e561294792849d09423c9c222856b89da11b228ac4a11e4e01442528f2509523cbc058805d093a15ac1c884fd0a1638bc55484db09e214546e88063010a0aac15882b51e0e3c04786830f05ae03048e780aa9553128479384a51e4a283624e91c6913f1f7c44f466b81561f4440e456b89423c9c2548f2f094a3c94796860100a202c4506856b00c60adc33591d48ad71284793850b1c5e12442548f2f0c963c1c32484a51e4a111424e80fb0a2a3c3419e846f061e1984556856b156528362508f2709523cbc324849d094a3c9422287a90c963c1c31f8f2d00820144058805d00c2124c8eb80ef01ea03ec717833d1ba23c34042830f15522ad42fe85f1141a02f4557821b027e1f740ca8031103e090413851d78cce018a8eacf130eaa2df2058c0b11e52129479284a11e4e111424e846d01623ca47e7c4a51e4a1284793844509523cbc24e84710a26121a59bc08d015d121e32f849481632cdc243817102d602c4734849d0c4a3f3c23a8f2508ba116c5984fcf9d5a13c427a8f251e56127c29b8f270a163cb4717821d0c0607e451c4b3782e205ac75680b123a23f3c24e91d50a2611d47928b3708b22d628ddc399048609ca243c17102d63ab405891d109fa3f3c73480ff02ee3c4c03d849d1ba246ec793849f1e4a144c2368475235200bc3128f010882475c24385491e5947563368576890f21348ea91d30c7e121a8ebcdd100c2204412e82d70df63c328e9c05f00ae01543f687b30266090c1c991d2a3ab017c030800b001a096c408884d0fda121c099863f07260e648e9c2891e0d46ee27e850b1e5a38bc04291baa3a313f402e849d1e5e3fa4253850b1e4a3cb4717844503f211b426d84f109da374474a8085017e02a48e7c7d10fb547365c091cb967e16f45ca51018f561ebc5bf40b19f9e12740588f25094e127c7978f270932198c2bb47d580ea147a058cfcf00ea12748808fe90faa1bec8d48f0d01623c023eac16b1d5a05c473480ff00be13b42788e950faa47263e987e702411f560b88fcf09da13c474a8dd10faa136c014849d22023c9c0b58ead1cd203fc03a805f00ba02a40428e2f01a607547968549236f04848ca81308fab12747e791011fd205ac75681711cd203fc02f805d00c211b426d84ed09e2374474a84710c4a18d478081210fd21f5440b80a90016096a7e7c1711cd205ac03a849d236e3f3c28f51c7888a11b28dbc513236d426684c80a8a36f4724792857502d601d424e84e7238e3fa42a88445072211c48db86dd0ca2472c125807b239a0d8c14251cd80ce01bc16683690061472e6698cd522d1471e37891c70f5247028e3c49d0f4a3cb48e38715236a11142b051c98aea05dc789816b1d5a01ec24e84a7093e3cbc7938f2d0a26415c8e091c70e2e0ec48e4864b1e0e0e6456585e515a9472639d8678a38f471c5c08b7d0be21eac5b790c716fd471e2ec85e516ee2e4c86391c58f622e528e0cb4d168e1ebc5a84fcf8a823ab427e849d2386470478091a91f9d470e24e8f2f1fd2129c245846d1e4947062a08ead09fa1bec78680b11f9f3c9424f8f270a1638bc10e8f2d03f246fc51086031e5502c624e847508da18940148fcf05aa0b5c0588dd09f9f0174030825d1f9e0d2a060c085018146fe02f805d03f2233c3f987df017e020c0428dd1237b13d405751bb80be01740fc80ff017e1f743f8812f07260e647ec8f06a37303bc27e8097012a46de24e8cd319aa147c36086ad0de21b7424a8fe8a36b18c423851b3811603a406951b18e420eca8d7c08f01ea02ba8d6c4d30b3d3eae85e919f0ab204fc7d551ab855e09a27c2c1df02a6468c08387dd0fe204c2031c0411f0900463e480630fe621ac099801108fd46a631a8474a34f10e4067843aa34b0d747df51a3811202fa8d0c3a70295467e85e855aa33b046c018519b8486095a7e5c2ef04d10c7e1d2831f2269201620982bf1f9620141f0517d8ef245f21f9c2c507e546161b59184a33303c405a5197824246563f287eea327094c16f519181d202d28c7c1eb1c5d463639c840506ca1e2c34c83f4a3170dac1d85189853a1f228c3c40121bb1cb486e51618d6645828c2c42323070b2c1fb44e38986138a3ffc8910ffd460614183b6a2ff04440a350db8796436a7c5c2bf1f1545f61b58724a2e31cd48b8517b84a6114c31e51798dce124432751778d1a0f928bac6191191436e1b190daa2e71ce43c548d78dda235a8b8c3cb0ec545be1b183cb071145b61608304a2d70b0419d51698e761c928b3c2c10d5945962c085d0a2c714942c4516188be18b28afc267071d1b6e1b290bf1ff1141626286db0a09457639a8762a2b70fac392515989a21ab2870c73b21c1455e85f83f4a2ab1b1c8a9c73b1f4545463448586a29f06040d1514d8dae3f0a8a5c12d0ace15328a4c1650289451e1b283f4a28b099c31d51438c361d2c464514186ca0fc2836c2bd07fa41b2170c2e1070d44fe3e387dca27b01fc03d857ea2770d6c1f74bc58176))) (q (q (ReplayFast.packedGroup 6 0xdac1f74aad915222f2554c8ab112d2a7e31484dd150321cc4564a798cc21d92506c8790a01257e3ba892186c61c9248ec2450509246e1b28fa7071205bc09448c181f208f2408c3cb1fe91fde0b885788d931b248a246db8ef21b6a3ebc677127a02023adc75b0e491f3e08686368f8b05243d9c11502261c9237bc08b01d23f4405791b301a2132437782488ce30b2413f86e9066d049607f81248ca30dc416783f48c9304841dd88490fd518de0b681288c6b19041384633820206a409146318e7618f228ac86b0fed0d1e3e28839068d121e25d84b900fe01f41ea87350ebd1156097800f04dd0e460b9823e85b31bb421a87a884f709ec2b6856914f109ee53d8565150109263679166848303c485240c186c60eba058c6e905061942055c6cd0f1d018e27584f70d59015e0ae80ff0a8e04ca00ec01d1e1a03ec00e8f0d00ae3c9425386fb1e5d015e020801d1e1a02c424e805701560ad4040804f1e0e12740318f29004646d40268ead1e5602c423684ef0afe1e243ae83b51e260e6448d804f009a0ee41cc83b5123a16e449040ab80ae3cac020801d1e1a018c79480b1093a3cbc7f48051088a020415382ad05663c1c7898a0d09ce13bc23885790c7615542a887330e6e165c75683b507321d4c5708afb0b5a2baa02fc50b01a9015e0318f290162127427684750af215fc28f866d2385007602f8f27003a374424f8f2509e203d402b803b0162127423a846d0ce2008c040405f803a374407a805e80c3045c04683eb0349017e05880631e5212742bf801d1ba2015c058803b0cee3f5a02bc49d1e5e3fa42538f2509e2471a02ac7e70fb900760318f29016212746698cd5013e0074780803f00ae39a402a8f2f1fd2129c0288f25088a11c4236863709b613b42738f2b1d2a15e42aa85511e5a165c756872523a2092402f8e2f048200c404991b91da2160c4ef405f80ba021484c80631e52017c2a085551e5a3ab407f81f90261015602b801d1e0200fc04f80631e5202c402f805d00c2127415880551e4a18d48d4866b004600bc040826905aa03bc2768e2f1d2a15fc04280a70e9e1d743e98d711e25015600e8f01056200fc1a080b1093e3c9c7eb80ef1c5e02ac02a86490c963c1c19e830f1532117454f405580c63ca400e8f01056202c401f849f1e4e3f5c0778e2f010a0154030849d19a6335485b86f10dee15e435685551e5a091c756827b03f22eaa055c0631e52007478082b1016200fc24f8f271fae03bc71782d90eba3c4c3a7849d00be01846698cd50c6602ac392824904f619840608d710fb9030604280631e52017424e80bd018213f424c85551e5a07e475642d980c63ca4058849d0afd09ee185830f1e0e192c143425d822e1c92120c025004203bc28580d501020e44374827b0ca102ae02887230aa24304330857c80af00747808057070a3c6a02bc0571da2021c02e81b705b2029c3eb883900c20d2a02bc0b108810076058801d1cd2145416b824100ae0074734825d05563c1c121848708aa3c9402e80870156116c40845158252042c768448784820b5c02b801d1cd209741558f0704861f4c40a88c088ab090416b8057003a39a412e82ab1e0e090c058805d00c21274094802d021611b4768825709b6021c40a851484bb00f4058849d01020084094401d8482015c04f80b1093a047412e8e95003a3c944af84550102008c2b5445580c63ca4058849d090d0076120805700c63ca4058849d093e3c9c22a8e2f0a1600747eb84878cee15fa00ec01d092a198c2bf445580ae090412e809f023a3a542438f0704860b5c1878455118114563e980aa890f018c79480b1093a013c1558081003a257c24f8f271e5a192c24b84950a82155427e850b1d5a46fc717425d85ae017c02e825d0016003c8e480a684bb0b5c02f805d00c2095c40c87eb0fae09660908009014d09067f48f2f094e3c942228253093a11c423686c70e7618ea02bc25300c63ca4058849d00ae3cbc7f484a71e4a1114238846d0d8e18ec399857e80af096479280ef1c5e021403b82d700ba090422d80ab0fa61f5c3e788151072015c00788c08483204412c8f25093e3c9c03b82d700c209041218f070c960a1c185825d08ab0174030881310660d1a02bc49f1e4e017402b805500c211543d9824104863c1c325828706160d1a12cc259010a2ab2220c10b0251096612c82d700c63ca4058805f00ba018424e847509b602ac3e9905b0a29096603b82d700ba018431286310882136c05587d3102a0964120800f0026090c78380631e5202c424e8cd319aa121c2bc8ead0aa62aa2556c0ef1c5d110624e862508da1124017863100ee018c79480b119a633542208ead1022090c7838aa98afe198439283ab0511204616b80631e5202c402f8061093a096440988430a2b15fc3a7875d078a3c4a220c62505ae018428a8259102202c402b8055093a11b4016844102521ecc07f8e688a2b01dc120800f0026090c783848780c63ca4058805f00c212742bc857f0a821d3c3ae866123a63c4c144884107260f0a031c05f00ba018424e84a9094212947978f271e4a111428a8ead00c603bc07a80fb1c5e374478680851f9e11bc24386250c6a13f47808f2d05ae15140fc80bf0fba1fc440a8131001e0962335c63508e1018e28a8ead094a3c942508f27088a) (ReplayFast.packedGroup 6 0x2f124b0c6d312c149c60b29270a3370a448cd40c1879603028c3c5c7230d3f2e1568fcaa34305a48d0514d8bfa4532322c7430c89233e0a888ce8c871d0c32148cd854e233295fc0e9257d497e045925e923b0a9448e52d382da110290ec0e9243944a621986ea8d2b1cec89445858d2a16127f7c03f1fdd4abe15e841107b92abe2138aaea2db0da49575139869e45b2337c5f3227111ae337846aa5a306042c552cf880e45ca941d2830c9d4b3632f84ed1f454b2e83c83e2a59340843cf52c7897a15fa44cc2b311314b0e0b792c2a52b11b494a8470a58b03d405a52c3870649a2960c547020e04ca95fc08b23661bbc0684011841a4352002c0490a8e0006008800500021fcc0995153a2a609a2925c7330c75430e07680d52496430a95ec2a302c61f1a95dc0f318014ae607690f8a56f1a84355850e8d2303e411f430981ea0c22180c6910d420c0295ac2d713554ace223846c901f20dc40749e593d627dc4f285b913f14ac607c90a49f8303bc06a409b856a3f0204cc09b01321ab2957c36700614ab6077851ea5571b8426492a98d821ab284fcf7d033200c241dc167213d0e8e1ae83a310760f728e1d1c308c1447e3bc911ea54f130426e52a58c42187c38f8559254712b424a433d82da08d219ac33d0d420cd2403c36b21d907fe40381fea54303ac86a4807900e23ba94fc0f1180302347e849eba53e168c2d485a713d52e7e4fb8bd50b8e30022e4c5c913ce170c4ee45c98b92171c5cf529fa53e27fc2d689e6a53f16d42d78bdea53b05a41d38144a5371f244478570a53349fc097425d8232097294bc07b00ee08fa94ac6c70c754a4e17486aca523090c137528f80c602ba00cc021003205c425c8080a51b12bc040528b895a142c24951bd81ea46f2944c0f501010c2627a8b3685ff0bfc34c8308a50f145424144658a6a110c02b920108c9470e8e1856ea37f46fc115528582ee0f52054c1b1015145a61b19168a5071114255846c8153021c0544ba782a6075c5d38130a5030adc040527f90921fd293ec08524f7037405f52798cda1af437e52778f66051a93ac08b01d202ba939c4430a9211fa938c1090426051a7ebc2b11fad49be0859252a4db00640108080a4d7005c00f808090b321640945269821a04a212cc7d104b1499e25c80f90a3d4996223846e90b31cd408646338092110c42c409182b218ca047c08f01221ab2335c4b70cd5498e0f5830f0179120622186410901498610890f8a2ff05ac8bf525f81d23f4292ec03b01e20202284c5090a1a1ab269dc49f088611fc230885d10c902ae20380aa9747112423949db974634ec92e85c70b86276a92ecd3b13ca17245ce525b8a8e04c291ac2952469462642483ba806f00dc0ab80450952462292cc1111a85495e14d83970775495601480d4a4a705c40944fb980f23ee2928c02701a1493e148824304b5001642d87c9000a11fa463c0e7118d493636084faa497025418e80d49f8303ec7e0456b896615aa924c089017923464688d97035a3682923c6cd0e264916203878aa45f48bc0e181ad1839490e180830701e602ba920cd810c12362a91fc09320393e1606f8f84a47b013402791b0a4772c1c91cc411159548de0a880ff025d48d61ca83baa467003c12b523181d2022c068522f995e06ac613522d908e0f12915c087014d48a60b8857ea44f05940848128a44b0604586522382da08fa910c039006e33b2638cc71037e06b46334c7198e206a465742598fca096227cc4f908e5487e01a803918e9486e90d8c27037a31c290dc1bf243545ae1d2916aa43b022c06a521b8386306290cccd7035232da90bc8a910a20f8a90ac1672427082411a52118b063262907c0dd0f9148364e289c908be2742905cb7b0cae2de2904c4b323d9477e58391df1701481e2858494a40b189c66b520382a604c2900c85f0fe547fe0739058a3fb16a45aa51fb8e3e156a8fcd1f90ea21d4c69951f99a7a1d546c051f78d1a16328fac513138d432e359845f219547ce33b8080a3e3335c29a8cdaa3df149c2c451ed8c3a188423851eb86aa0adc37e51e982fa089c65151d5807a47528f3c7210c3e188c1d883b3085e0a1a8f2c8e91f2a0f7a8f1d1e3186206f463d51e38382071460c51d79b1206bc8eb48c78f8e231a8f0c1bd1905477e30f8b7b153a2b2c20a826d1a01428638990a0a3bb17dc519498d832a064480e498b8bfa2ee24b4c69b0d461c7c30f804d009601444c585610a1e25f44c68968993f1e4c6928c9ea3b735cc6bf8547193947661a786fca3af33146c481c1038a320c61c91d58216023480e51d38e261e228e8c69b0f41473e44d906f07bd4726262858a931b17dc4c646eb8dd61ea2364c73b0d912c7e2f685db163d2c7658e85e11649471e0b585550291470e42f888e8aaf155c39251bf90161f9409051b985520a221f7c371059e0fba87ec65321fa193a8dac0eb21f11be637c86f50d5946a6026804b043d42de0cb8cd3216d451684c83f4a16f065c84c83f699a71c8c66950998d560b3c1688f7ca04b03dc8524fe98a4e163a559cc7312d60a9c5594fcf8d7e3cbe20291729e4f1cc482f4f2582ce051a6b8c12d1d6133560b4814a99a7167c26c90249757097c48d4afb89221562575c4c10a012b8681f81970d560fda55ac4cd1f212ace07d8358955f)) (q (ReplayFast.packedGroup 6 0x2640ce53c7a78e2de2810d0210b114f2646488950b0d4f1e7e293baa6f31b643688a9d26f22dea9e2c6bf0f1d4f0e7d788a68cdf3fdc5a39309112e21e433753bba7762dfa9e0d00f26354efe32f86fca77b109c58353bb8f56415c5c053b987fe273a9dbc0cf04394ed62ea8f98a7671af47d153b18d860c0a9d7c27d25dd4ce632b8644a66f1b0c18252458c364ce2520c5ed1481099639d826507193e2e2098f8a97470db499b4447888e2e8c2cf46cd8e721b3492253ad8e6e18ea9d5d2c518554ea635f8788a23b4dfc88e53a786f21c929d2c5c513fd4e8e3bb8529273d4e8601f803d071d4e7e39c892094f7059453d50fd89221b9c87e52838dba4a0a132c26504c20a1a7d6c42f1f591c9e2f68726a507197c9418fa2a73b17ec5f650c98e7243229cdc7bf116941e683c8588945b28b422f8a4ea733065c7c7464784da191a9cbc5f120fd4e562e58790908b1dc47ca8844a68f418c9a3859ca3bb06042d781a29317262c2fd91dc9317262c5204bc18eee1b8c7ee446ba04241f2062c6e304fa0f241b18e8d08d645a47f190bd06a60312519ca33272a17f42fa8bc0a72b300c2f98bc6a727087410c809301a9413e02787790d821b8c8c282cb04fa063c991904e9467294c52385f114654e46371905086ff0dfc85352cd8dc64b329c7c4b10abd4e361538358a7171b2c79753898e72431a402c17d10094e1e21987a4a6df0fb43564845a6de21129a3c52f0a624d1c3564475896611d28cbc0ff02a2465a9c2d15f25864382994c09926514e0e0e48db4955f0b14557537d8b464df28b3c6cd248e459a9c0c4b508e94a9e7db92a6a6ff010401f863ca23b4474236537d8bb241fa871c52521c546fe0d491bea04f4bbc13e9026a6f7186c36984c511514de632f80b0a657099c318932b22bd4dde371843ea6eb097c181532386d6109497281931d1a063c80e44e391b22244980852511ba21fc46f88712646138a9b9c6a30e494d661ae872d26b140a61b39028a6e345b4392536f8d161c2c1ee53598a464d629b6c18302fa27ea9b5d22710214da639a83cb0ec94d9e1b283f6a6cb16b48b153638e2a1d929b0c1b11bb14d7e22f92a6a6bb065c972535b8e2e1d929acc74d1f7d4d5e0c0931aa6ab013c0288652a6a709bc41087f2a34b1d048d2535180fe0a1a9a7c5f320fd4c6e292931aa69b09141d9534b848a0a1a8cbd197025d46fe0808159237d4c260c19308a643186c990534989a6166a9a3c2cd059200c28b7c73522dd4d16217918088d71cec23553438d6a18a29a0c53911061c3a99fc1811e3a4cf683c83e0a67714a439253398da622da271c5ab09c54cde1b78030a66b40ac7ca858d0d1a0f82999c6ef09a61ab2998c08d03493c760c093009d0f3c740de8e86a65f0094094532d840a08d2995c453023a14f2994c25d03494b2e9659300a64f213c2c6868911914c960c08a4ca64706c429e53218e92232296bc36725ad4c7e3b8889511362324837868b07c94c062d59300a63b14942d7931b898a163298bc5ab09864c5a96bc2c325ad27e60be818313f111b6318846d0c7512de014802d033911b625b846ca2bf1cec8af4fdb8d823f6a16ec0a50d760b7298cc07b00ea0d6298bd00f26014c567448df3037a3c82989c6bb11514c4615983589d5738b475581f91e454c3e088929c9d7f07240e58f209c7b38c475781f91e71386671e8ebf03ce386271ec1e303be38f26d7cddb1b1a07e46d7530d82de1102985c2c506ca100c1fa511988064462984c5250be613142c7530780ee01d41ea5305a132334c1fa4e7b9cf63b840d88de68c5b1cbc22f862d2603149498053039dc63c5c0d58deaa603130c2c652ff811e02ba921d243011a0c1a554c7cd114d18b6554862ca5fb03cc05a4447888e11ca97dc2b307a911c625a8470a23b098401848078846201a1f8d11d07e1429e21492de9d2b429c74a81c1038a368a97cce811dc606c46f552f785520a1a97ac0f518014bce0b58146a5e3113c2994fc9814a3f22977c33720ca0cfa976c37124c60fda819d033050d4bae03d82a902520e32974d09919a60fda973c8b30c8d4b961b5842507ed0dfe1b28f8f0326063c80e842920d6401413e837f217a447a7c7c2cb08520fda347c4c30d1e22a483788971f1d4b8e04680b29f4f0d94971810b1f4e46ac1c552e386ca246c134807b055e04a41c551158586445295ec283257a0edc1d7802d25c305a40a352df85963fe28a2c197228929ee084814693d327a45d080a514f518ae358872b0c554b76266859aa0531c8c1b490290b3d4b6e2cc859b0a62136401852d98a5e135c2cb52d784be094290bc771242d25b64b68c72a59b0b0436186aca57b08ec05884938962124a823c6c309a6411a0ffc6d90bfa02ec0ff879ea4c7009c015819ea3bf10e48ef47d78cea1f5a000c0450001455e3bc9156800b128400251c3894a470a8c4c29b231118ce24f86328c93056c324514b8e9a452a85fc779217d430602890c09f93130c7e446c78d8e4b3292bc4a925792e9e0838ba6963f054c92b446589421192044c08924c52c7658f8b1ca1d717d487550e38e5e438a0c6c03503194abe1ae92ae8dcb1b9487e52c182ae4b0296ac15b024d20ee026883a8903129c24051698c3a45a292dc15724b547ae36191ea8c6b0a5c31a4bc58bce) (ReplayFast.packedGroup 6 0x115c0ea8b07018a2b2c3d28b8108221dcc4a289410a821a244e7863d0e7a2cd433284fd09a63e4c37085ff02f6263444e91370d5a20244288853057220a4400863b0b8a029416e81d303a2039c08f82308ccb14ac22b846d16de1cf459a8b070f4a2e0406286bf098e1c2434a8b470cca214431d86c78ee20af439346658e7a1afc31e8acb201a4abc36382bf14da1b7454e9083069e031c37e86650a3d1cf626685cb20311c9e26093128d8f1afc31e8acb08220d741ef900d255e05ec15c82bf14da3e4454e938921060d3c34f927521720cda263c6bf018a2b2c1ae87710e821ca42638b7b0a76213c464861916f21cdc33986c7250514ee31e853a898f18f40628acb06ba1dc43949143109e131a344c7a51702115c2368b6f0d2a2c1c0628acb082214ac3a0879f0c7a1a2234ac6d90da21b5c54e8b7b168e033c24884d31f651a264748f950a77031456584c7a55e18ea236c7a5170211b42f68b650be22d1c2958b070a4a0314565835d0ee21d0439486bf098e2dec2899179166a195432f8b790c322aa480844c786ba1dc48a1884f0e724b3c3c58a6d07f24aba236c52b160e1e940628acb170210441ae87410e5214943b886bf08da2d1c6ac88c9112a131a236c5250dae1e7c474902b108a4e5c1fc85a10f1d115e58380c515961e945c084110a561dcc3a08729144214ec5b784570bf617f45b28b470a523e642698f930b9605ec25b866f166a273c5bd86bf0dc21a2442888ab10521a545bc861d1f8a1ab415c83f90e6e2cd4967846d232629b234ac72921c91a2689b863d87f245ca22bca21160e1dc40628acb0e9e18f42bb845716c918f65108729018a2b2c3a08b070f4a2e0429d8b6f08220d7429587730a521afc4e7817d0c7a2d1c2698f930cde1b846ad8b7b0d5a1b4415c8fc31f2e0f92337c49115f649642b0463d8dae3eec31dd2cf14d914ee2fa840f06ba1dc42928183031a163c3468689121224b2295cb7f0f4a1eac5c0445786ba159c29187410e52103c8a58d5111190636207835d03064c7a062c18d139e16bc0628525160e115c2058423084a4ef454e8a2117021b642fa817f0e7a40843cf44c7916a118e2898b3488af03145838431a7760f6e2028ff90d323cba1b0c739080a1b6a1afc6b50f95098646487bf0d1216320d1c099034903163a780c50aee4eec39c818d0a4a1ca44e78b65030216bc2b3826108160d7c5bc836117021c9c0d18b3507f242ea1b0c40b139e06041eb8581086210cc54e8a2103420afc2f78ef50b12173c44d86cb0f1641bc1fc83e086bf102c4e785af03020d8c29286c506be2e0446581a3112a0fe41fd887f265629b21afc40b139e06041b184310866258454e8a2114da0afc2f783fb20f20f82130c0c516ca1cfc2b3818d139e16bc0c08943127e0d8c292876f27760e4c39482610c321e945c085ed11961c9c44b889511362cd443f8889119241bc365853b0a7220941b0835f08ae04ac8b983f9080e477446d889314da0f6c54e92370d6a46043f78b7b0f6a1b4426388a884c3273c2d7818116ca1ce4292839316f21b143d28b810bda232c44b8895113620a443f888920de14ec29c88250a96114c24f84430c7a1a541298a6d07f60af47cf82df246e480423140c5a7761ce40c68581139e0604062840b0d7e1e2c96783f9219229b415e83e110a61efc98e8260818b06344e785af018a14949dd87a517021cf44e78181128a250439c83630ee61afc3c592cf07f229b415e852b1442050c81e826b0c7620ac457933916f6187c36e918105024e7c54e90bd082a1b6418b8099016e087a31dd02b266a1e742c4452b882e17d487586851fa503169dd818d0cde0d8c29289cf16f206042d7896114da0fec15e80c508164cfc1f08b3510a61efc9ab82618a262d1a062c73d139e0d8c4b08a6d07f61dcc8b4852b0d8a06044a087390b024de48758a21200a40f4135826106f618ec23686550cbe03145bd8a9d0c8a105499a88ae84c31dcc30e92c3139e0d8c4b08a6d07f645a4362894512821ce43c6838f0b9e098406290bd20662a7436e841501323b92337cb810f4a10c42198a9d0cde28824b0c61d0ee6101c9c244739fde0eca0c6c18d08e62dba463c6cb2729200e36b817d082e17f48f2879e89c3029422f86b509c111ce9dd86bf259e11ca312c7150b2d11ce9dd86bf139e18943948a6d0d6a1ce49c48789166a168422f80a508e64e8c5b285230ace14e444084e190e21392239c62108e64eaa0c6d3c727762dbc5bc818d080a2c1a22cc2df04a618f422984e4831b18749dd873720ae2e049bc93cf0b962cd42d0873d0d7e273c1fc87290e9e4e8c2038b650aee29b42918567057a13844638803023e063422c48c791da23ac414887f110b0b7c8bd853888b3288459a89cf14da029415e85a1128624fc4428a9d082a0f84428884f10a620a443f880105be0b7429c81d105321164463418d94422cd44e78a6d014a0d8c4a2817b031a258454e84150f3e17dc5a391ad258a14c42978dd71bf24a0c88e846d0412009c1bd90330765258659a8a6d139e0294442c42f258a37e43ce8e0690072cd405285230a76220444288291166200c16f81d304a605ec31d846d0caa197c2978b7b235a186c4b08b4689c31aec0528f9f0bf621447dd88710d0a13829e7c67327754f36294917ca797)))) (q (q (q (ReplayFast.packedGroup 6 0x21c4261845f0d6613727e4c09321a53f1625784969f67024c0ce4f2f8d7a19b493c90a90c7241cc3b04abb89764a02469c5b311a52ae6269910e91a71aec7e448c785921f02245c0cf09a63ec42458fb290fb21f455c4319854e092c18c828490fb45e455d44558fe2207c22a4801810a02f23acc7b3028918b635f86258e621e222d5c2f1257514fe6e681cb1cc914f629e912112b6255c6e98b11260a2d8429e8ebf172a374c5889121170215b44ec8739118e2cfc2e283650e82200412990110e52117c2d588ad1156220c46985390a7e148c08e8b6d071618941dc8759171d14f65bb89d916c216bc8908ebf172a374c58883650e7221f429e811d071e094c8c68fc51e5e05ec5c486af0c5914f6292853d1122458243ecebf172a374c8ac8b108a7b1ca443e853d2716452a8b0d30102f646328acd38b167d452e59f845f2021448675f8b951ba6101458850fb880a4f12872c26d171d40467e28b889fbb0b2c8904fdb8a4e17ac83e4f8da5562d4278ec07d047d3afe3d88b809ba7047c49f8b60955b06042d485d923911c9e1aa8726917b1de49c848af8ee64e7a442c7771fb922060de8ebe904f0b3c97647c18eee4cca3dec7771fb5022607080888d2b1d1445746258eee18922d5c72f22c1131e3529322891f1cbc80844478d821bf208fd14b023d0b769c980ed04390986359935e83a73bc479c8e710396376a08fd057023d06361ae86951229047e49f915903a62e5449f8261023e2cfc1eb83930d9a29dc052818d087628ac11c840f044e05f46e892e31da1063639c86cd0d7e24fc1308b3f06ba111c0c68aa7081a24543e088510caa197c4598cff171d063635f86cd0e72111c49f8261023e2cfc53b82bd0f12256c4ab85bb0ada063439487410e9e0d743b886e30b56131c290852316da123c5c787bd02f616540c8819510ce0b74428887120ba2d44245910e8f7b1aec8d68f91238212fc82e870fa48a21b22d5c61b0c7a2e3a263c8c90e1e209c4418884888f24fc130811f167e29dc05282bd12b6255c2dd856d031a1ca43a7835d07262e2422f87bd09c2094c428888107c614fc0bd811d035240a4223838d258a4c1c1c88dd283a70fec5ca86cd14ed06360c6893f20ae2dda0c6c7410e52131c0c6826106ba074c4d385ab142d074e1ae8741127e1ca41308f1d0a4a1dc488482d90f4a102c55681d30efe27144e989b1098622f278ec9d9167e16ae1ff85aa898f415c26345ab8a4a1dc40c08f1d21f64b2a263c4c704c224fc1ae8b77172a2cfc36689d90302439453b44c784c224fc3a0835d0ee20fe45bb8b95167e14942d58fc5098e2e22556c7290a4a16b48d248bd8c361b5415f8aac898f1ca4263467d8972147a263c619098e117c35988bc845f14942d6822f0f0619f433f88c9112a3e320c6c5250b5a06328acc93f13b1454620587a484c3452c130468b912a226c464906f0d160f8a8a5c7b10189098682b893f04c22e549c48b7684c3047c2d185250e5224fc3a0835d0ee22e544ec87390d9a1b2c3c5818114ee0fe415e8867109e098442948258d7220928a1c5a30b76273289bcb750b5e275a893c5b916791b16362937e8f831b249d68a7704a60af41fd82df0f820f7288ec079224d443e0678fb2a20f130495350e5857a4b2a0c6c40f031924561ae8914a17703fc8db50b99f2a41e615f83dca0db2d5c2ed8b54a0d32d142ed8b46a07b0b0c1424445888a11ba2c7cf952056163a810c6c30dc6476280cc5d52691401637091588b1f45dc2c74fd38ee21b6415f88a89f7745ec16f41d38302074a703ce07039e071c6e84e079e56070c6fd483d8ee620f20e9c7710e5214940e94d598872086a235c92d0be211aa4b0c6ef12c1354616086e3069e0cda57dd06f11e2214c3df85270bda1e7c342858e95532dd40c089d692c3033c19c493f8f5e24fc5ab48bd917a1d4488349438922158249fc7af023d24b636b85f10f3d22be36b85f70f3d18ee36c863a913b0b0419c473b8d2e1a7c37e4673a21e214a31dc6d71555131e30c845f268111660b28148818b0314565811fa7763f3c08f4431858a0d6216ec6bd03a31cec88e411fa0ae2c1c08f80c5170210e4445889d07f2273c0e88b6f0a4a131a0e8c773018a07445bc861d0e6e1b1433990c70b422cd4371845914da0b041a7933308620b7437e44598f1a0af405286bb10a221c4414845883a31afc0e88b350c7617143c684e110a12276445888d8d7e45ca445d101170121167d7900c83a716bc98f932703a5123e3bb848f0c4920f637791668c4b187c99d41d1899a172c3128788831b0d743b78183031a4c9c0e8482b8d861bf2412c3fd20da41a43c1480186ca0e3c085891a8f1f1aec98b453b89161142247c53b06ce40a42478fb08f1b0fec9574727855e0c048f5469584da213c41e83a08d1300ac0ce466f80ee199606390f08c7b1afc39b9282869b14a43378f92845f237446c88c911224542116c22d00b208ba16ec34d05b9159e3d9814c88db4b9c445418b8a52167c236818a8a7714a42b085590c9e04e4963452b90aa0f92236c4cd0ba9115e19a82ab21e110c635e93be85bb12ec28f41d3830207468fb83e4823f10c458380c515961e945c0841106ba1dc429587410e521d3c35f811f0aee2d9429185671aa22324427853a823f14ac35f846d16de) (ReplayFast.packedGroup 6 0x46141008234a1270d14609c7210e260e22315c58b2676059c39083af041241da2dac07900ee47aa2c5d23d0e4203e42da858b242a0eca2c5c6930d361bf425d861d0c3e1c4c2c582ab02ea1d8c33c45b5a47a1c841d883af02ce162e34d861d0d26187c37e84bb01f20aac3eb8678877b347c67982d718610d16129803f247a266c390861d0c461c4c1de838b068a4cec1568165021209a4849901d069e40c41d79379028610f48ab904d0a2e2e545c4817b0c56229c4488a2b13b22ddc5a885b5098a162a1a2c34526be0ac483543bd8d3618743498623262e0ef48f286fc877b4c5c1a2869b0d261bf4131906a868b21841de834490c31c4c3b1434593360d1491e87130ec2094c30e86230df647945c48b9517021ac4395862b10c2237460983f90c221e0a609c4b90e421c4c1c5817125110d2e14f80e706950d163a7803f247a0e4c30e862319ca333437d867723ca332c16a829f068a4e1418590312361266e389865526ae1d8460943bd807e12e491e872101f205d404082a5247d0d166668ccb077a266c1a25385897205ac41d8081199a332c06d913107794a2601f86a50d260c141319288a1271874311803f055a424c134537f8c3e18842aa8496a6f3187c31188cd267648f4390861d0e264c5c7e5838b021229ec93892c71f0d4dce67386271a09304e30e8c130c3e4d629b8c16704694d7e34d86930df94d5e32a869b0d261bf49ab861f26b24d5c30e8c138c3e414c6095359971e195c5c953578d26256c49e9340a69f089c4ec5341a14203ec1e6533b8e42187c31183b1119a46c2902d205198d4cae35287210d260c0c99d834f06aa0ecc21e932b027a084c7c3533b8d4a1a4c181834f06aa40c299cc2ab20614cd62eb8b76a6571c8430f8623050e0ebc963843ca64704247c353178c3a188c17692ed855a09a2972c69b0d4a10bc8f38207067547868f08c38a47f08d41d782090765471667986271ac544ce27e80d6a17f044491f50b18e261d82844d1c5170141ae25d91eaa0a72e3c32b8b889f1b1a6435086fc9d7f1cd436dd3a10db53a3637190b095c303145f047a38f5e4cca3c7d1c511162df21bfd2ed0f4610943d2932b098e41ac135836b1d1a2b8482987790e6a0dfc36d836122320dec85f917d1f3a4b9485e817b050241cc3c78b9114e62e2c5b98b9316ba2a8c15d86b90c361b4475f931726451e3e7ce878f0f562ddc5c78a7716c22a9c30d82bb0d721b5475f93171f191e3e7ce8b5f16ea29d45c68b95154a0aec30d86d10f1e2cf495586c1169e4c6c75f88970d6a22cc8999088a38b47145c887ad1725471688091c4a66703145ab532b85a2064c9725327898613145974f8d9f1a2cfa75fc61b0da63afa991cb4d25562cea988c0f726214c7e25c857ea11b12e484651a5895a02025ecd1a513cb27ac4f285bb17b14c760628b7ca6271eb44eb53058f5a2dd2869cb5f0f5a2d5a839d07321a54c068a189c923fb47f45ab5143a286273c2d78b6e8f4710940a1881126021e8c16c89570f562532980c7a3100e10144a8496f8f5e03144b747a3884a006c835905305520a1c3d1836b25da1cd49d08405129a255c3d58950a5db1094973c143102144ce8998644a3e719d48f952dba506443a967d2d91f624b6a965c6630c9d4a3684180b70a053f5e01f8fd6a29301340288560975740743bb87350e4a14bc5d5803083ff107c0ff4935926a24dc04040af815e02d4361808ea24704248a44e8780a24a32339c3fb014a19cc56b434d8a52134c743834c95af0fec89148c3898a230c56b9012a223130c88843158daa0c52964c41126b14b1e1d7820f07654a9e0de8dee95f70764721458f8bda149c57d858f07ca23a4950c6870f3d4a0e2568496a5031d142fd879ea0271d2480952458e6a1ddc35184d926e148063bb93730b3d47de3a1879e83a314bc298869703a106363a5818c9f7f1354065850e8b1717cc2c544e58e121bfc381870b1f7d137e272867f09bd47ae30f861d0cf10d7e30c8771057a0d7a485c0f907210c56206891504da242c18a51e5856209a28eec371059e0fda82fc71720bd3ace16b8eb2a0271b4c809515f89ae1142870c40326160d948af930d21c147660468030981b1ddc99d4bfda2b230342b28bfca3930864049821ca36f1cd401f803d07192ede6928bb68a7b14f456a51618e6a0e24961838e83a3136426681d08cb718648b04629844e273222ec45d0cb618a28d2c5c113c93fde7fb8b408e6b415c39a450581764d3c2f9850495031acc24785b7150144e63619138a327091c1695181962245de1ff89d8a2971bf407d851e9d7f13149e04735a2ee452c75f8734a2f703b4190938ca2ef1ce48a58b94a2e7080c9504bc38bce2f0a743c6e70922250c106850e9be33a1c6f85169882a106c55b4adb927e2b6a8acc56d0189452e39a914b018a1ce45af87ab0e69452e3d78735a2b21cd43d6905722952a06540935ea2cf170c8c384e111bd1cd639a8b7c933b26742d690dea2c3117c35985b7220d40362db85230aca14e2236c12b04d611b42a749098eda0d74484900ca2b31cd439c8b90a2971cd45c94d698b86123c6b48782a26f1b8c3de5121899a167a282c89710f2141287fc6c11179232e2f692c91195434e5af89c90b6a2d52839d1370b8e16b44e65011898243fa26ec8b5112e)) (q (ReplayFast.packedGroup 6 0x1a9457a8cef06712bd62c58ab119ce1c8424391b7190e2c441a28d11189e10ec352869b215e1c7c389821104262bd49008b7703022762673c58b13b22ac4352869b215e1c8424391b711fe28ac1a28d11189e0fa45c08239044e339c6514d118caa4d7a47fc72111fd321e24383450e421c4c064838c867b03ac19e4c43990e07ac6214cef8c564d7a064c6a50d3642bc38f87210c3e188c3108863070a0ce419b843b0192084c108919c99cf05ec38f87210e2628ac4ec817f24022dda57accc919660cbc57a4cc9807a188c3108093021600c2647d36d264a26a2627c69b0d4a0cdc3158d5c956313e45534a95a48e13e424383450e4218743118713152a1d8487b87630cee4794315838d02e2494c9368923154d2a561a28cca92c306f4610462b8c3e188c15582888b1713e42c58d3f152a0d1424387210d4a0fd4694862b0c3e1c4c8db8389071634f44318960952b121c694862b068a1a6c38f86a50e42187c3898cc9191e46dc1c4838b10c6448c08481d5041e0824109901d195e48046678c4f19ce020c0af80df067202f454a8ab10fb20604404822899cf1c8430e86230e2646dc1c4838b1f964c8a664c4871a520d14390861f0e260e6467e8863071118ae026804f0c55162e27c84870e421874311871307120e2c5538cc923ca491c5ca858b227133261a28ccb090e42c2656cc8b1942190464a4af5995232141cc8cac92c3448c31544f9868a187c311830b051a13e421c8af51a0113e61a2830b0d4a1c846778ce707ea187c311828d090e18743898b8912b6255c66589611952276427c8cc901ee4c2c98c91f30ec113e698b861d0c4206bc0d58d0b184613e407982f126e64c648f98d1099df187c311834506160a344ad895712c234f421f8d0099cf0c2c1a2861f15ea255c4ad861f0c460d14185828d1a0233e421f8cef07d2121c34d87210c3a1a4c31087131996349c018930b14ee1bf43b184bd23ca19dc67382d718460e3407a817124d5349e30f83450c460c2c1468d01087e33bc1f483451996187c30e862306160a3467c84870e421c4c3b08763261629dc8f2867719ce0b5c1c68c2301ea0062677c6a50e42188c31083f50326063c4ad8957006118ae647839919f9121e24391ed090e0d14315871300fa01fc25a875f07a9336666c8cc90c823392571c4a70952358247ec61f0c4646e2243cae311fa18ac1a2869b0c3a1a4c30f86230dfa121c15980fb262e0a246778177132a4dcc5c786411636255c7434cef868a18ac389875f19952c6e6af862719dd2b8e57188fd0c56187430f87130ebe414c5c94ae3897205dc31583450d361a4c31186210e261bf43c582b301f64bec936926b127a256c01848ff9a7a3e3a47ec62b1ad60d1434d86930e261bf407d84872112491c3c58fcf06fa0e446418ce511fa1d7c6c0853516362b8c6e98be891fb0acc31581771a4e30e40de88ff11fa2262844d08912b64392844c62b0e261d7c84450e58c561a4c34d86fd068a121c07d8899127a4222849d1f118d135fe9028ce49a7b063c0c9901c999714f45c94af592c22a9a56ecb1122ee2e52263c72f098d25868728ad492471a6c352835301de0ce2315cb811246187c1a28623056e0a2434d86a50c561bec19b462b924618ac3ae861f068a188c15b82890d361c7c35287210e2619d437d833901de2b746658961042608445fa8af4999718ac33a875d056e1a9434d861f068a188c14489230df60ce40778d1d23f610ec85786930e26332c1f4878b07a61f5a68ec16924da4a72665c62b0cea0adc352869b12461bec857861f068a188c144833901de3fc43ae8add0e3e1c848d0811b199603344ab901c99971c7c390871315eb48045db8ce10c2635fa56ec20b1f992b6607b83909337332c3098d1c924b2c442068ad492472e0431583d30eba187c1a28623056e0a2432a861d154e242c4cd84bb1a7a2bd4492892315c6020428c851d15ba2a0456c4d69868a2b5269ec61f21c9266e6848613199118ae30f861d056e0d1433c807d07a90d161a2869b0d26266c4ad89570c561bf49a090848c57266c1e583451336491c30e86230e263b24134862b068a1c4c4cd87631702491c30e86231d9209a439091e7076246c4515933908462c441c689d9047249bc8f44d2781e649ac7e849999332319e0de81ab18cd0ad615a91ea998f187431192ec998b0e4411f8167047201ec8f3499b868a491c30e862313364d7c8f2872120d60adc155862b0765304e1138a2a933703ec1a2895712b61c84349871313361e2c98b84b9113248a41c6499b9336187c30e8b8926b236045c9915916c1266e15a906a92b30adc8354345868a0f2c844458b92b61a9439091d507ea4602263c6b11ad1116e60f8ccb05ae331a1a2c3450e4225544ac89570c3a2e242c59289182648f44cd862113b2424c1d891b1198a28ac26391e708124cac14782ab05aa34f46728d2723ae057c2b584f523fe35ac22d8b3e998b424c8d88721076227641a28713071a255c2c58c13247a266c0ea8cc508122c4421e932b02fa0cbc8ea9385990a30fc0ef8ca2a6f30aac1434cc58e42187c31183b123620fa421182870556339465081d7198926664cc8c68a6af12f48f55289a676424e1a2862b8e421c4c913838c8b17187c311858b267603dc0b3862b054e0a1c1a790930812) (ReplayFast.packedGroup 6 0x1fbc43284b9095a12ec6b08d5f1ad6496c2a3864103aa02e4242913318a9004e682814b1926054414b8035008e1fbc62187c301b61fbc0a58c431926341440e886500ae12e425684bb1ac2357c6b585470c6a1904009848280af34140a58c9302a20a5c01a80470fde310c3e180ff0e421c6430f8713123235848fd90c11abe015c92d839d03aa35341398d1901ce0ad248ccd050296324c0a88297006a011c3f78c430f8624640bb80ff02a2233c09981d5073a35341398d111a31310e649861f0c42127448f8c431ad6128c6af8495092e142c2a08d6718aa07e44674c43856e1d74835491f893a1c8438c861f0e26358425091fb190d20ce0fc8d668cb348dc0fd8d668297247c0b48c431a9a20cc68c80fb0cb230ac0a58c5504260c940688025028919663ed8c431a9a19644198d1919de01cc07d8169123e4bec0268d05103a18743118fcb19da090c148827123e635ac32084ad1abd052e3ed8c431a9a19644198d1919de12740b4891f25f63414023803501ba20040ea814b0ae635840ae8c4e99df03ec1598169009a347404081d50412084c01d8cd718aa30ac69f8800906705a46218d4d0d4a1a6c1a08cef0672084c41980db1a23039c11ec23d19ad33be6218d4d1066036c07280e701c230ac66b8c550116082406848339a0a0a4c32c8833069119666218d4d02d2247c682830b0cb234641878c550426051401280ef01a119666218d4d123e1f6c8e8830b068a10fc0ea86590426083c66b8c551ace32dc69f91a30bca46fa621c40b1885313e14b87c2923f1a6c48f83a715eb2bd46a6429785260a5c579cd691a31247e1c987ef1926054407f81331233359c18fc5410c3e18842a285491ac23f146af427383aa09cc62a80ed064a498465b81d7056b3f3466b427383aa077c66b817320ed09be159861f0c460a2418f903107520c841c98d4d192631540fb923681ef011c0228d050752324a02acc5503aa09cc40080550241000e00180f704de0e4c1cc8c9302ce196411a426f856a09ba32cc209040e353454a8c5484df03dc1dc826b0e421c4c13786fb0cb21d8491f8ad08cb30ee4390871302da0e32137c0f7052a0ee413580470c3a188c01f82ad1f96349c615816d006609bc32c891f2002127469480812362246248fc0dd18aa012c04d465987721c4c6b587610c82247c8d28d5e84df03dc1dc861f0e2609bc3b0894b23e509be30f8b8a80070a54023861d0c46313c01e865915e60ad46778e8719ae03dc0b68d110782324c42088470fda206c137800304861f2467682ad1f9630ac06e8c55009633248468081196e358425692c11abd3a1e5798cef056a196414a80470c3a188c1e18841108e206c137800304861f2467680e31f9630aa688cc4f02ca01345798cef056a00f414a80f70782026c4208d6b103609bc13a82430c8233b46af82ad234933be0a7815f02aa335c64980f70d36359c3d083450f3a344257bc04719da488412190f295e71964627803d052a011c35186a50c3a188c1c98399072a324c6a6804d0212448c80e8cef03aa084c107809d19ae315465b8fcb02be34fc9249221227d196662783b904d6187430f8713056a34a464991b107321bec6b5876115e6196457b4d29807a01340b28ae3013635aa627c3b91a4e313c1cc8c931a522b8c6b4c6fb1ad534a61dc8d27189e0e6464983951a9a34a466b8d3f18ea056c90f8295008e1f2442382b5078934fe06f80e318aa30ac10983250116036c0684ae3893a2b8c251937f1abd34a61dc8d27189e0e546a68399192603dc90a4d278e421c4c98b838a989f31d40ad829519da090c137881b10820eea15acc4f0e9e0ad425e87551ac1247e30f806b00a248f448f82b51abe19046b54d11a4263532677c39307320e546498d4d02ce08240a24ce785ee497a627c7531ad5207e15a83491a311f861c08c75037a11ee0ac812084e7315406e809f0086075430f8623001e312c627820f040a324c6b38cd701fe054c63a82db0fba207c1398d05051a0c2c3f042db810a187c310927b09fa13fc9518d5e84e700cc40a827305b634ba139c7f10e421c6430f8713052a0e6413987c7026a12742a0847b190f43046af4c4f81fa32dc080810718ea324c01e804d1f0d0b6e1be8d41070233b416d919a90730a541cc826e8fc3075462a80dd10021f8441c861f0c460a244318997051e33b468c82d70685312e6a68c438d362bd66b387a915631e741a24a958c3e188c1858313051a3412491c0df01ce312a315cb850f5e2de22c5c2ab20d513e662181d703b230f2243cc8d021231ba1a2cd6909f2102c24386a50e4246dc1a2840d083228ac588895b1a7a0fda1a2caa709f2102c1a2869b0d4a187c2c58863066e0d3c663458b89f2102c1a2869b0d4a162c1a78cef066d162e1a2858b0c56265c9af458b890e1c84389838d0712248c27c840b0d361a9419b833f009633242c549239ad213e42058487068a1a6c35287210c3a188c3899247152a2c4420691b712b6332c55387610c56479419b833f071a03b44914a9589f2102c1ed49238e261d843b1817123e5162e3dd840889f30d1456a8345199613e45538ab1152a162c4ad8693068a265c4918713090e1d843b193170e421f5c0b8838c932f187c31182a7051123fe47f804f0d361a94214899711fd2ac61a28ab10d36))) (q (q (ReplayFast.packedGroup 6 0x1f6c3ec87d110120964115815f1a5d02fe0018c7501ee05c425c86a30d26004c04f84fb024e315406e80851ac6359c34d851f09fa143c9bf8c9303f202fc3ec8809020608fc66b41038c0a07140a9822a81ef004c6b18d67000631d438f8d6102061804969922719ae156c0e289ee8113491c2e940138026359c0018c75011203dc3058cd681ef05c434840898026359c3038d608027359c0098d610206000c63a871f0e421c4c044858124020c24615812718aa03dc03d8440824f012c66441038a82150c05c8d5e81ef359c30f862101ee4a945dc849b09fe357a07bc0b71ace000c63a803d0d361a8c27e850f095a02e48fd883b19ae079c16d889f0bfd02e630f8621250502260098d611ace000c63a871f0c3a188c91385d10172324c48f855b248e30ac022831f02ae001c4bd89ef17e629fc44780a10f920a3c12a826919d9004e0018c750e3e1c84389817124de4804009869119ad004e0018c75017230ac0b884b90af215049378cb70112038c5d38012817313d42e740898356173c27a8c2a80ab05b4078823e8027489c64940078ade45642b84003800e0154615800319ae48640e080b88007000c68c80131a9a015461580f10d361a9430f8623047e331403d81670512324c6828337073a243a009c055185603c40018d19002634bc0ad861f0c4608e40ea82050412082c65b8c9318aa359c080831f02621fcc11f8cc50fbe01ec14480891a09015600381b1037a32dc66b80550153081411c40558026001c00181b1196e06f466b80551a0a3464697869b0d4a1c846a68337075e0c341ca8a8a80ab1a6c35287210c3e188c02a8237040a080c100833b07620a3202ac61f0c460a2481892e50471000e00380131a5e056c30f8623000630ac0de805519ad000e0098d2f02b61a6c30f86230152000c68288cd15e902a60038cd7243206fc2d58d40814f188c310803b23b1003e15383212061001e0098d2f02b6047401a87210c3e1c4c0078007196e04041c681211a4e1f8c3f487eb1a321f6441b8849014e315402180e10f92127432483c507261d3c4318d0501120c3c649881f15c635aa053c0ef000e32dc08080131a5e056c09087eb109204743908713071a003c30f86490726218c6829235073235346498213014e4dc466b40a7800e32dc08080131a5e04743908713071a056c09087e51016349c68c80e7045207746b34087810e03940534007802604743908713000e0e3202ac0031a0a23346254007800e335c07b8c2b0152004c697815b0e42049c62a8103040a08041d88d4d152a0152081c12718aa004c390811d0e260e2c693800719ae34bc0998c931066465c1cb81031a9904ce07c9370824f004c390811d0e260e2c693803f000e335c697815b0096024c10190bf203a359c64980fd063e048485d87e303f61fb46a68103026503de0038cd701f2004c08e87210e260e347ea838a8153004c697815b01ca037468c8c550006080c68283212369001e0098d2f02b6001c07180df1856315401d804b217e359c649831f03c642ea003c0131a5e001c007c2a3053e2bca003c0131a5e056c0078229015235340ea823301ee1f4c0038013023a041639087130719001e009811d1a4e34bc0ad80350e42187431187130716040c1dd8649108e03f4003800901fe1f244528c9315c630ac6b580a705aa4792081c3e9007e1a6c352861f0726218c68283991926013485f8339086d03de0098d2f02b6416c3f383bb078a048409383930ada03fc6b092591925003e0098d2f02b6047401a8c150c2e187430f880b101a1f9482d800f19da349c68c829f02420f14003874f0ea61f1c6b5849d1fd9003e406905b1016204c3f2815b006a0a6c96a8121078a0eec003800f020a040c3a087290f8e095c12d87cd0d6a229c22e40a983d2359a009c6a30e3e1a4c38980131ac61e2402bc59720e5004e02b8d19028a335c07380f70152004c3f287d10d4a1a4c1848c2b0296029c00487e1060626aa12cc0f501de30ac62a814b010a029a0a2c0a901f205cc34d814480af02a434d80fb00ae03dc66b8173028b4cb457a40f7815206f40e08c2b01730c246b1405781520474390861d0c461c4c02b8c2b1f9616ac1c7405781f6015c1c88cd680af121400987d100ae315404280a705aa03ec1598cc719da0d6418586fb1ad60a7407b87e5006a1a6c3528159024203fc6498ae30f8e1f243ee87f3100209bc05c833e80af121437d8d6b0152004c3f2804b00ae024c676829d08f6335c0ac825902420b5407e80ff203a324c0378711041a2b8c0a2917b06160e4c57b8d04890b02a407180dd19ae315423dc173040641da15ac32524c102a623d8cd700261f4465b82b5185606c42428d1902e604043f2869b0d46048402c815d02a202a49158d611926136c16a84b924ce4dfc2879311019e41da242c0e5029648aa23dccb7056a30ac0d8810100261f9423d42b5996e040400987e5052e335c90c847a81ef011c07b88fd1a090a5e07a839084e705cc996414b8c3a188c16a82d7235633b205cc1d504e60764649930f196d015e02582b300261f4430e8623007e09a47e5837b05aa30ac6a081c904b248ac0a88cb7217e324a009c7ef002623f41d483a50726324c32c8d4c8027004c682814b1926054414b8035008e1fbc62187c301b603fc02b830b01b6) (ReplayFast.packedGroup 6 0x114c58d848126e502466508d8b1906475c6bb81e30a9242ea02dc0890116036c06a834f257500663a3835d0b1d0036025803b01164074044800f0df6188c30e8fcb00a6036c390800d0032419406a830b064a1eec08780ad0122016c16c8cf7156233aa048c0fd00061a8c38f861f190a32246458c95195a46f412184430c6a2c2c2ce8091103902b630f86212545016e001810f0c4e022c06d801901aa0224832804b00764074007871f0e42187430f8713046604fc90082d901720d14056805b18fe31b40908c7680b7022c83280db01aa0b641a280030c4e0754025803b203a03f4007805a82432eec3208c04815b02b4638405b80b2016c30e81210fc61fa43fc8817249e096c6548d0f00162eec0c4410f8112022c06d801901aa0c9483286fb1aba0b645588d8a80330034025803b0116407407e80890df6188c30e8fcb01b61a6c27e850b0032043c65081870f522ac46ae410f8c46022430e8fcb0df6022c025803b203a03f400684fd0a16006406d818503ba043a0c2c00f00061a6c35287210c3e32a46538c851972120412181870c8221a43d483f719662c2c4118345082a18d2087c623011218747e586fb0116012c01d901d01fa003427e850b00321c84389871f2402003c02d80db0006114c34d86a50c3e06140c387a907ee043c1a280d1061608b49b9862716361204675864110d22c2c411841104e908b630e8a490bb6293a0c3c213064a03420c2c0030c3a187c6448cad237a189c9088c04821f033c31180890c3a3f2c37d808b009600ec80e80fd001a13f428580190e421c4c38f920104421a6c35287a904320fdc1a2813d021e1e746a7410f809600ec045901d01fa022400786230c3a3f2c029810f0f3a3402087c0030886187c3208481161621940488ceb082a10445464091800600e430e861f0486189c3da81851809006639087130e3e4804044800f00a6036c00180390d4a187430f8d0f19ee330464e8d731b16090c00c84430c4e19042408a55180a219410987b507ee0614595401983aa076c06883251ab5003600681d703c63302006c0890116012c01d901d0c4618747e580fd237a150c007805900ba036c001800d01aa13f428580191a1e341c2218549012204c200cc71f0e4204ac08d80fd0112016406d810f240604bc137839900320acc69c85491a61043e044805d0fe61fb442d8809021e06bc0c38d730c0a08b20c3c003088611fc24085490df6362a087c003198249cc65c400d8c46022430e8fcb0116012c01d901d01fa1c7c390812b023646f42a1800f00b60c2c192810f0fea00344118ca9194e09c4948410f81fa0224007804b00b2036c901812f0a8202e4087839d0732353c695925b056605bc8468d52821f03f46808d07072e496c67d8d0905660062006c1af01120c94185808b015a012c01d901d01fa003c311861d1f96017402d80030fea1fbc3f688230ff62174404842104e2340467e83d9045a043c0c385a50b46003423042718c4618747e5803b00b6036c1ce839919d634ac12182b30df605bc13880811aba12b43208d4e8843215c4118659084233ac9488d008cb333f49488ce888430f6421045438112003c02c805b01b633cc6858cbd0486075c16d80d506160c946aa839d090f4d4c09742db8256016402e800309fa142c16d8d6f0262110c048c7f310b611fa044c0e71246150c0458089237a347a044c0e70a86248c02586590112121c01d808b203a03f40488d228cb307040d78c6f23aa32aa243c1e31a450246302822d10121fb490185410a9202e468d4089809600ec045901d090e32340538cab1a4606a40ee8659011202443f2880b0459022664680a70e421c4c38f9201009600ec045901d090e000c29b8d1f09ea02248c846598c16348a324c4a30f910e9690d931712c231aa15ac0ed05690aa618789b0850f1a6c352861f0c460aa414382891fc60e9407d91028bff32f40d48c7a8b0735e40e08c788ae315c40d781ad1a8d08ce02682328ae332f40e38cae8adf203c1a1454381ce038c61244ff82be34ca24ec7210c3e188c1438289065e0ec2242c93f136d11ee033823e88bb10441a2443789fa179451943a9875223f218fc5a902050b6e6c28d6f0a923262001d20900050a765d48c9e84df476c13785430a8a3252137cd6d0a92325a053c04d0222029a12ccc6919ba072c60f42578e3e0134028855c84ab12e4914423d89ea1752119c109203908ae3d787ab13fd08a60b6869082974cbc7e8414582da3ff207bc155073220e41e18821108d02fe27a92c480271a4c8e940038d461c7c6b380131ac6165c05f8cb70b06000c61581b90c0627da001cd670026358c05f8cb70b061a8c38f8597000631d401e861f0c46188407b804b0116497c01892470212324c18f81030ac212b4903410397da27b42e08bee81ef02fc65b800318ea1a6c351871f18aa040c27e850f01ea02e42a09227192603dc2ad8f8502e208f2081c00318ea489c05f8cb71ace31540f980131ac6160c351871f0b2e187c3108c93063e03dc51f855b0ac212e424a40f7817e000c63a8055042d02fe351871f0026165c6b3800318ea1a6c0858127017e30ac8ea808d009a01447309149034a324c2879043063e34944bc40bf800631d40938c5501ba004c6b18d67017e03e407d8cd71a32079c30281c505b6)) (q (ReplayFast.packedGroup 6 0xc441878f468a8f38e471a830d1c81150e00b871d20f6414229dc029005a069202fc0ef00bd14de07080e51b29145600b8723229214ec01844bf874e1cd43ac4481841e4c3a066c2cd019a027218ac4230dc60b2c19b422d802e08b215dc01701f608b604d88990ec1061e35e866d249501ce00b804d1ac901c67078e73062639e2037c1bd035236e2036c2bf0629005e82b801712ad00ee3b7868e802f241c4a8876d007601bc036807100e6061c48689470db21864366890505761ad400b89310902144c49a893b1266250400dc4c5201e4df200bc06f00da01c403989350d7e25043d7894d0c4a16847938187128e1b3448286b50076243415d87110db21dcc3b68017003608b422f865b000624cc37086fd0caa4d0c54f88ad097e130c44186ad1276403416983ed1f2624e2283c5af272d138e398878a88cf1b74331896b18e64b2c171864d0a0e1086274914a85b71b7496542718b5a1cb435b90df116908b6397872d128e061c4a840418e6a1afc33182db210900f6358872d08be170c271403b8076244c482403b845a14540c3894708ce108401d8931090224ec4a0851312661b5c9be84c50f7e0d7c13889268077010401d803d122d010623383f911ee0fec4c38926807b22ec233403b8a6e249c15e822d0a2a061c4a3845f00061cbc30c84670e621084037806d007a00ec0208747255e242442885230a4a22ac49c893b091e19546069085047e23dc1ba8df08a6f145413884668a2b08b4233804112a2244c34e893d120a251c360893122ce23da255c6630ebd120e3a3890889031b2c01d8041099a172c27d446788ce108223fc7352751119e4b7894c88cb011486c44619cda375c0d88ed683d707cc0f58eb088bb38cc0f78e16888b3b448c78eac884343444ab43a98bc635c21b9d1cf0b110c9673793611db10b6e1ba878a84eb1b3c1814271880a261a12dcda11cce06ac72a423382be39fa116c06f00da01c40398934845711f480542158e5e432a0c4c73506c630320c3c7370d890616027804b0d561a7c19f41238ade08c2090c4ab0889025e06a8029004e025404b864d26a21252087c18f06e63e3a07ec0ef095a142c92a8494819700cc021920e81232a9c044c417151d020e39a926880bb016c11587ad1409016e98e89e680b3175489085d080a71a4c38987890d461c7c02b403f93d62e7a00ac71f0d46165a007c95926bd003602e800301c6037c044800d182e1bec0078c391846016461684430c82005460d803f183a041c0eb805309061454901405380b230b42a48c34807f000c02c8c2d0886049c60c8c3503c6152494388ce802b038c00680890df630e406f8c17001e308c02c8c2d0c8200fc02590bf002900fe001861d0c3e00fc02d8990802b0034071808901be305c0078c230df630e402c8c2d0c82012c001871f0d4a1c8430e861f183a005401e816500a6309c1fa8b0b07b230a410992710ab230d484681dd055a295402dc6271841014e00680e30112037c60b800f18461bec61c8059185a1904001861d0c3e4c5c610862717050056071800d183a022406f8c17001e308c37d8c3900b230b4320804b01b6000c34d86a50e42187430f805b262e308431380151322061c80e8c2907ee076c5858a55027a1ea422e8af0802b0034071808901be305c0078c231842090c00186fb1872306408081a900b230b4320844300a6017401c80250106024461481db002a1edc43587fd0902120c0c485eb18690246390871304264a741c6405b983a30640d4800f18461bec61c86a50e421c4c61383f500b600940488c2904264a7469383888123187c1ec81db1616269432080cb015a30b202dc00f18461bec61c804b0c3e061c61483d903b623d458589a5203a190409f80b91859003631180890c3a3f2c06f80030c3e1c4c37d800d18c6311c313805b18ae03f40488c590242013c4cb88cd0726314409180a7075230fc3b28c4d021e076c3ab8bcb14ae11f40a18bfa8247314462c8c570442000c38f861d187a15742a3846503c230ec52191d50429048606f800d0122316402d8c570006022437d8c630c4618747e58c470c4e187c3898c490c8204843af8c1082431bec3a88c62821f3164631861d0c3e1c4c3b28c4d0eae3042048c0df001a016c62b800301121bec63186230c3a3f2c62386270076036c30f84b9021e30f40488c490c82264c44c933b189a0e64578410f897203f400180df001a016c62b844301121bec63186230c3a3f2c62386270076017406d861f009a05ac04082a7189219045e4810f20ae21a462f83450bee120a087c819249d03f6006805b0d361a8c2874091809e265c44c933a80b7000c04486fb01be003463186230c3a3f2c623862701b6014405c84ad18be0244305805a8123037c044800d00061bec63186230c3a3f2c6238627095a317c9bf8c590c12316400180910a6a489c61d40918c3a2f6a02dc03b0e3e187461e855b11324cec626899718920e64577400d801a016628580ac801b1a4c044800d0b561c4c18487910006012c8ea871f0d46165c053803b0116407407e800f0df6188c30e8fcb00b2187c2b0805b09fa0244090810f18ca31fc6358c6d18ee189c320854917f1048664c8d8503c60b6a087c05900ba000c30e85370382048c3f187e9109a217c0878bd717ca16c4233410f8006) (q (ReplayFast.packedGroup 6 0x24005848688df149c461847d073a153a1d0c219234e085a09ec6e70ca61234067842f067e0b3416488b1006204f49a24341824241d423e86c482431eb409042818e661d82135c4ad0a164ab2090c5810dba248c9aa8c730cc60b6c13589190502176c55286a704fe1d040908ffb068104862239279167a2e1c090863a8683160436e892326aa31cc33182db12320a044778ad30e8e24b45a785130e8212342448b3d030e11bc2d28b871ece3cec3138f7084d709ac49189190bb623bc48f86d90f3e1d1c3a28b8d0c9a0b6c23b8ad3161e2dac5af837f0b461414514426b8682246447785db04d61e7c3a38ad284d713743ca892318e609ac3318341123220fc569835d07420ee4343c7350ec118ee2d28f3c89bb0d0448c85db11de247c4298af90e8e1e7c34383e514050d0649189190bb623bc48f834112362e321a0c8ef068224b438186d7098a248c417876d057e24c44b686af0f950d0649a89231232176c477891f105e2f3c36e866318e61a9c1358aab0c7640541a09279088e2f345cc84dd176924d648c88ef0bb624d449d86d90f3e1d145b5493b9246246448d85819232160249ac9231232176c477891f1ef62e32498c9190bb623bc48f88530db21e7c38390030302280a491c91912450f961ae818107c9246623f8281923224c449a878705021b7449c42818502176c477891f16b524e6398866312d64d54842875f097205dc15d493592323c9c498493383022b5a498c281124f1ebc5ae49238f261e3a48cc28110f9152e16d86630a9521f63d68b5e8a9711dc3af85630a9519365b58f7b169d16062ed88ef123e2e32140c5810ba20a0444644218a26173a1b9c4fd10fa248a140c3730bb623bc3d7891f124e16042e785d108421934140891888431dcc360864d0842246691289d48c9b2c2c0c089d286e716042e889190b02176c1b984050c99249e202916492472af48258b2090fb198c353887c8c9b1eb458788ef123e2c2c3d7864d0b9e2c3448f8b0b0503146c140464d8b9e2c343c3877308431ba416d866318e6146c353896b0a26108418c864c92330dcc3d7882f0b0224643d689231262249c59685cd1526161428d86dd0d820b6c3318c730db225b4289842105721932493c93106e61ebc499492386e61ebc48c87ad0a4a1684491846b0e8e24d4403892715a524d63d68933165a1a9c55f492386e6176c3d789190f5a16848b18895111216044918393126224cc59685cd162e3dec35e49339e4e2c32498cfcf22c9248e3d689230ba2249e4038f2715a1248e49187451f6a11dc11d8ab692470c2c4918b2d16463dec58b492392463c9c54849239e4e2c8458a904b1579246647785db123e1eb448c491f8da247da48cc9191719246e3538aa486e7168429285db11de214c1b983f90b0222342e849199e4e2e2a1b9c37307c21c1c9504625a67a4c6a152c2a52695119e7d0927c85031dcc35f86251e4e119c5594141a2f240dc155828109221b9c9aa8559128605040b584d1120e143a26fc0a510e220a47dd84de915b132c2284873915a21cc26f46c98cda1b2248bc08d0339244e3719278921f1b4423e85f71f3524362fd812d207224323fdc41b0ff524362fd8fc292131c341f148b983da05541cb876b24fe3f8225fc169041212fa043c0e5052622e4043450185160a3403f802f09290a1e3a4847d0da617ac262852710ee140200bc017050d032600b80c8920f005c84648ff802e23fa482c0171a7923f600b91f291ef005c5d548f5802e4912466c01725d1232e00b92ce8917005c24548bb802e3cba45ac017200922c600b8ba29157005c7d84361802e0d82453c017268d229600b904e913f005c85b4899802e40a2441c017228921ae00b916c90d3005c84f4865802e226242fc0172131026e00b809a90bb005c8eb485b802e263242bc01719a5213600b8faa908f005c8ab483b802e467a41bc017217920ce00b8f869043005c80f43cd802e0f3240fc0171a95207600b8f8089a3005c2684819802e408a40bc0171ef900c600b80308103005c040480b8ef21ddc0d047eb8db21faa3fdc26d0ff5200636f93768ffb1cac80447fba02622c434a45678e3e1c6c38a85668ff3005c25c90708ed70554097422f8ed608ba3a0c741123903de14a80f68fdf0d9475f47eb8e8a232a26ec5a309b91fa6396899c8f871cd43e147e78e36020a30cc7791fb9022620f8088886f1e4c21b418d881a063226ac0ef0c31033626a80cc8fcb0a4494847e381ba20023f0c735225d1f6e39a911e8fa71cd44af43898e6a0e221c7c735071d0e2e39a838a8fa305bc0b887668f9b1cd47d347c3854a4baa002c157000918ce01c86328f771cd448d47b98f7228ac2f38b508f7317a42f28a18875f0edc1d7811525c11ede00b819b0d3e134c81347b58e621e423cec1d91c391d5e028804d0a5215823a9c1e503c2387a3a0c0170dc6218c33190211fde1cd4797472982e22164914471188120fac1c6c73507191b1636b85e5098a140235ec6c105b631cc30f858512d6146c18c8feb0df1199e333896281a742cc06b80d30a3e025437192a88d1f13f421b8a330bb2293232cc0171575190607f925a8c6b00cc06e87b88c33142c06945b1802e1d7c85582b7222516760af860b0461020e0b880828b1f0f2c39a836b21b60e342018fee8adf) (ReplayFast.packedGroup 6 0x319c60c81a918392a5e0e281af1b792a560e18dc4952737640db8ed8952336cc0de8e4a855b0ab44bc4a8f9d5e3cac0f68ed8951b337466781bb194515be2b78546950b06f40e08e0095070e1418143078d261a941834a3184ba0fa40d142f585ca0bd43564881950628c44408d99039e39ba541ca83038606fc0e38daa95074c540e081c51b4122060e688811bb128c66e788811ccd27b64f68a3094ff12bc24c42f985ce0be253ec2bd242d295e52b8a7294bf105c84a4a5794ba374c5304a55884e462a17dc2fb2525293e01a803900663692518ca311c8e05547324a499e1a3c440fd8ea6891f0e5c1ce8f42888b123c22249a391ae268c8949230934703a404589a3236511760f38e14888b111422e8e2103ee3a7a522c1d703c2078c77749ed82b227b2521c299053e3bfa520c09309a928fe0218e1c846728341194a3182b605640a88ea892f3012c4bc4839809e0202121c2431071123e22e848f03ca078470a4a0787320f0206fc0df1c5203746e549ed82be054c72449b384d20e324d7ca13082228aa330c2ad05660e3206fc0e301be3642132c3b31fde19841324987930e1e7a374c6e926a90d0e843834293530934431838e934b03840728d8c93470b6406a4649809219220a4c1110291268618683111c1922e608388b892db153c553495d8bc2175c4fd490d8e36059c0ba855a91c317745e148438bb217945bb44bf841212fc3bc87750875204e19082a7050904be14d8397163e210442187ed102648cc09748d1a4fe0eea3d5c7451219121e29284868f2f096c0e188d08d5f06cc0db8d9884b7257412d448f9d423b440ef8e2288bb11740f881db03da385a22ec44503b2075c70d4009861e00220f5c40d03d6075c0ee8e1e830726fc4d381831399103620681eb08b910367108e9f03f23b6a1eecfb921490106366879700824e2438b8f2706ea1d8432a905706c626d479383f90f56061c35789ab13a227144e489d9091e4f0c95740418f2e1eac3578771081a0d6c35f8f270082061c1fc89ab139a274c4e882bd0d6a0f74428937b138e144c864479786c61abc47090570f2d238635783630f2626d46e989d49177176c4f647ab86f2417a3cbc9bd1ba6281a206c40d0d5f0d944df440d8d5e0d8c3cb89b5081a0b644d847978f2e10444ec479786c626d2357c3630d5e1e5c3d58417081e26f23d5c9a90822268a3cbc3630d5e1e5c20590cc8f2f1e5c209840f135d1e5e4d0840d13451abe205836306ca26944d98419083a26c486689c28d0306948af80308cff149c8778fda8cf71ccc45d45878e6a187c490454382e603e432c43738e42150a117c5f50b5a1cb411787ad06e6225c3df882d11c223bc3c190dd123e1a04357867b16f61eb43bd87930f1e198c4b68a3114d90dce2fa822f0a4a16b43d5872d20fe458c2c3817b030605fc346867f0d0a1e0c46f88d9105a3e2448f92811f861e5c9938b4d16961b044b683728f2f1dec4e589d30f263dec3c743738f2e0dcc5688ac3158e3dec567479795462a5c54d8f7b15410dce8c28b0b06e62bfa117c77b0f261e3c51f872d0bea1e5c117835b082e107420585ad0f26290446c889122c605ec0bf8a451486460c55b4a45883e26c2521d185137d29063fe908e947f1ccc3d685ad0e5a149434e866d08a628fc53690dd11ba21fc29c85630ebd28fe20f8a31a0422a72517c5ad26ca401c86e4a158e6a4e9a483c04b120d28360ae816102c63992502c3212185280e0ba857893ff1cd489241eb83b207aa4f5c02b004a0b4a10ac523042927062e28214936f395c76881bd1b7d26767958e9103523bb2126c24d0511265e52f812d14fd264e0958e6303ae077c7124991991e28524c6c1af03523a722f6c9ef0bda27da4c5c98b0bb6178453e498b950a175c54149878e8e1d0c3a28ae492f706c40d58e6892f303b4040496fa392069248cc919138205fc592491982fa060c4fb45ef928e24645298bf70bde300a4b1c9631c1236b40da8dc692c7258c77c81cb1cbd258e0d881b91d3919ce2df817d044e19ca4b0c74321d5257e02782ab0101255e113880491a7149c46949518392070c738491992324e7452349198bea29023e4c7c91ba23c6c0e48e688f9324640df87c8929b37d474581bd1e4500ee1fd803a928f251c2f485e30bba2fc24a3c947149a175c52249478bc2176c51f4943a71e1d7a4a0d251050924f630586071e5124ee2f385e3177d24d64c585e90bca1784517429d9a4a0a72498c181090d10de21b85db0bd228c2496d26b24da0692491cea503be389a03fc07f00f615e214ec29d176e300a01dc2bd0d7600ea439c48f08be029443940f7848603da484c32d21661ab22c4cf95205606041a685890d1a242248dc595033d24669538e8491eb03047f787ca91870d9c13448538e6a0f2c3b043e1857e10541f0483f89ae23d2417ca0d112d1f2e1b183cb0719191e36a86468f9339a40e18da28d8b3fbc36288628f6f0ac415b838c8f2b1a745c446d98bc2176c5f746c58cbe4eca09ec28302791a0e160903c8c9b03d4174863b811e4a3a2d2c03301ca1f221a6c5a925a105062948f9302820d322c0c6850d064f222a7d1691516104454745058596461421181850f6d137630e87330e49121e09085db2209115609085db2735002e1b1838880130a4c22a87dd017a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118c31687730106219c2e785130502271c57f840d08222b0c2038264850318b42d0877301061afc42184070dae25ac2ba83f904ca19bc4b6835f030e1a74224828092db2dc45358ac90e864abc208885486bf1b5c9be84c50f7e04842088a5d06be2b32337c96b12522c1455b85250e8e11ac205854f0dc619bc5e7446390ce434c39a85750ae6118c2948c0d22920dd41b388cb0baa2eec4b6446388121b241fc907317862dfc4e78b6f16f21ac43fe803d08c62be25e1cbc310cf15d42b98b6113b22e044ad8b110b7622443b986bf010625ac5c788670a521cf45e68b89155a2f6e5a88bd78dc214645e7c8fd0df92ab65b08b3f08be1acc30d87710da62a048838aad0caa0afc8108aa6979b28540c34aad967e1dc45b08a77132a0af432d8b8890cf18b45c089d907f22ddc2e781810a262d442038aad14ee099444d82bd15aa41bc433489197022d844ec85bb1622256c1fc8409172a1b245c487fd11b23ebc44887770a52062441f8ad5259a2454553489191b222445b08b95170227645bb803d155a2cfc5e5c51316a117c65b78b35168e2de42f890e29793013410b473b8eb61cea5e1c7ad16ea2f0c22a8121167a1efc289937d169d2f0e20592e7213911263ae844922a909960a183cb10a609944084bbf888e2eee28e88fc94df171c8c387fd14dd200e3a18802932b16145dd4689804e1a224b2c66d0cee195447e8995098e25925ddc1870e661a741bc910c97731ae43f44a47a4762e02357c04b0d5d0c9e0ba907686370c6c19386ac834b1dcc2ba873104ba08b400f81a4946b15d45724a339c7a291c76381df1c8925b6343857e924b07cc7174833809a04fc10988329247425c321424d9fea093222ec54f124a25b2206cb4115fe2d145a38b510302121a0f5c1eb081a248c0f1845c940328046718ca503e63112500ca011986079c6204a0183b2077463049fb831617421f5c80b04ba067c0ce83eb181927de0ea8238927703ac852468fa6662df225fc4bf140217d44fb44bf8bba17a44fd44378d1e28cc21b8a34875f1c8c1d7448b89163e4a119ce191d5505660ac8232890f168c24341eb82f607aa1d3c3a7097d24e62f4893a8e831afc49c4635809e1d022e2c0430c690a4614891ba86570254195412582a20492270c5c509c12b9625c82ba914f1ddc453495d98fa257466f4a519d6636c2523c1e303ce387251bca3714a2291c2d68a38946f2b9451b85a71475297e0d781ab186123860ee81e71c491d6652f8ad4882728cc21b88e0812345f43ac4089812202242098b10915f1dcc2ba87590aa622ba5dbd11d07212ed61f483cb08712eae92f82eb0a112be657c8ba997022d1c2f88b6e9747489c10b4b9d81d608fa521cb9d14852e7e74b8ef303623802233ce311cde3abc6ec8467119d2e765ce8b1684cb10bc1b182650f9514063258500973b16a42df85bb17392cb63bc915a93c7168c60349e190862cb24efc9e1173e278c2ed89de973f17642f289fa965b41a45a849e1940227842f889f6872b0e5c1ca8eb495e30c3c6f04a859bca0c4c6ef4a43a28627224fac6d9180d1346355825109a107367918f39039a39c24bbca431dfa0a6c785432b86563f9a46aca8511a9203e407823092bb07040d48cbe91772cb445d81af038a371a45dcedb0372376a2f6c5ed140225744fa45ed8bda257445d41ad92ee06b476d81c71df106b60d681bb1e7125de7918ee9035e3d9222ccb9f08b225dc73781ad1cb925de57881bb1c9911665cf8977037e11625cfcb9f1cce2bc47444b9f92ee3c840d48ee6931b2e7c4c68edb036a39c24c6c98d0382397a5cfcef91d3a06a479c4b9999c6361c0d78cc2965b382477c81ab1e712cae59581ad038e32fa595cd49035e32c2592cd47035a32f2591d2bb1101217642e8ce491ab369c0e28e96864b0c9446a8b231b6a072c7264b23837206d46cc4b21837a0704619484b806a212a58fce131b2a06c47124af3963e2bcc0ee81e31d452c7e76c8eaf03de3ce24d2c0ef21f113ee27d86ab04a22062335c4bd0af112d620482f7071911c64848fa888931cd43ae837b096a1e72140ca15089211c4335828081bf269406f4b1b87f60ffc53a4b17939e2cd42e28b568a6711242994977839a2bc40da8ece80df01bc4bb4b15897a1d8257ccb7f168e2dbc3f48b5689f313e49c248d591aa0c940d781c51b2d269607389a495ef1b3c1824a93952a2a4c79040f381e608b2563c06b00ce15f2550ca1b145209c450f499385e24bf23cec72506ea1d82357c0ed04590c9635783248adf2a844c9879d1cc5151e2b78547158e3d3a57ad36708112bce77c81d71d8d2bc60e081c7035e3952577c5b913912b962dc85a314952a5e2dc85a316e900260aa8008952b2a5454b8df303563b9a54fc1bb039e36d254ac1ad038e2a52431c863049a0e32037ca9f00de06ac6ce4ae38d261a8c27d48c38716230c1c34ad787d21022563c3131e7d2afe16188ca88b306cc76c4109821211622dbc5b7166a449c59845b78b6e2dfc55ec5c316ad16de2db85bd16bd2aee03580670af12ac61c583870e420bea004c39900112aae1b3838c9543264c75149718b26174225ac4b508924a523cbc16b02910bce17989708d5f235472e81ab1b55096e3cb825b0d5e4e0c7264a9f80de394254dca13044e2c1a4ccc999183e) (ReplayFast.packedGroup 6 0x1ee44ab8a98845f02ec5ab80bb10fa2d8205dc1ff0a521f6c05d803d03fe08bc35f8731073a30341ad896b07f2098451089cf16f62c1c4018b4684c32e0405dc1ff0a521f6c2ba822f0d7e07fc3988c0d007a0a841268261073a1ee41cf8089017509364b586e30dfa1d7433b8907066a115c1d5824c817700f40ff822f04c20a8435f8731073a1ee41cf8239218e0fe41f080bb138d0f861138f2c817726fc4e280bb13610e7e3988c0d06b61afc4b590c70aea0fe42dc8a17142628941cf84110312283a1cfc7430c36130436b891f10f623b447480b70d8e3e5450490792106282a130c1ff0a521f6c130439d8eee1b847c9809907d5098601e81ff045e15cc2ba86bf0e62431c31685a104c10a860c4843a84c325ac1fc839d13b22e3c5158b110bce089c55688051712244c553422f845e07fc2948777007a0fe45c08b7f14421cb415085b7166a4ed435b8b470f0617f426088df11b221c47c4914d15960e7c583836b09ba09845bc439f882e13947e9891f153a1a9c5bd42a1807a08bc5108b7f170207fc29483f90a262d1c2fe82a10fb62c1a150c6c1082e0a841cf906f11e225ac48f8b7a873f23141f08a6d17822a72150c17d139d08be11781ff0a5200f41fc83df05424ed43ed87ad0eda2c3c5a78b3d073e1b5c05d8aa50dc649e45c38a810cb6195415e902114e902ee26085e901762f1443d88750e0e42e2150c22f007a07fc1ef8513054207fc1afc5290fb50a862f487ad07f22c3c5a78df713ae10244028bc1154908be0ff85290fb622420ffc03d0aea0d7c150822f21a618b42e7851316aa2d5c35f896b143624dc4e48b5b16822efc113817f0e861b8c0ff8a98845f0d7c202803d06be0a84117930516dd11263d68a4a845f00f41af82a107f211541ef85db0ac608bc22484790dc2144c59e90e324f22e1a224c4fd26fa1efc4778121229a107c5698aa51d1a461407790d487bf1eb451442a196c20fe42028b770ac614941508c0f14a61cb42d6839b178e144c224439b8b5a1cb429285f320fa1fa444a86b110fe302c29c84530d390a862318a2b0bba158c5ca82a10e5a1fa41ef86b108a61e521afc03d07f20e6c1af90d30d7e25ac2288b1917aa28e43228bdc88a318a435f896b07f2286c580864516b50d7e1cd803d07f2114435f835f16de25ac5108b0716f61916368896086bf00f41cd835f0c53068450f8b050bd2287c11c89cd0c5205f476d435f807a0e6c22885750ae6149431683f906be16e42e7862d0b42144c57f89c7082e24c22dcc6bf143224045eb435f8bb61afc27e84c526fa225c44d87bf20de04842dc8893011224a43718bbf229649e432a835e8b73102c43c86d70d7e25ac5098901144a105430d8a0b0dc64a345df8a090d8e285a228c45116de15461fc845596fe08bc5104451a60a0fe422885db08f2144c2a8822f073e115459e45519542285a23ccb4f045e2862228d37d0f7e04843d6839f9452105c587439b96c200f42ba857311221afc1cd839d92b62f6a1cdc62d0b421afc4b583f914562c445c0895b16ee2e3c984889b20de3e2c55386e3177e49e45568b88854328ac5c08b9516ee2d442ee82710503144c59f403d85021de401e8529032e40fc3ab88570e7500f6140803d0542101486942a18502101401e83f90ac60a841ce89db07362d1c59a8b7f16de1b8435b872d0a4a1e0c46e887f24f214e422f8b7887370a0401e82a1073a0dfc1cd90170f5a2b4c5ba8b3d154a106c22a439d8a262d1c1cdc7ad169d0a8601e828107f2158c1cd82a109fa17c4870839c854300f4140837f03aa0a8416d85510fb50e6e1408403050213f401e83f907360e7657c8a6d0d722dfa1cdc66f06fe0754150c5e50eda1de43a78541152e4c142929397112e22543df87db116604842e880831d3a3d4c2a985510f5a360c7638f7715a62e341cf88cf07360e7423c87f511921914450872f0542197201ecb610b7200f43168bcb0b9d00f62dc82810aea15cc1fc803d0d862d4428986e10a32114437e403d8ae60fe43ed8bcb22161a744ec8b9516ee2cfc5c4803d14dd16e6140840517020a0420183f90b711ace10e83e9042d19be360896a8b732e545bb8843177229da28ac51911f9118e2dc89e288a325944cf88fc88932ec435b878311ba21fc29c845308be1a74605440d87a202021efc52520ce4df2140c57507f2219c23187730d7e18b4398896b050224dc5808b5b0c361b441ef85290e7a30345988449179a2d045ac84c10d66101c1ad8b01126e0fe42068a6687bf25ac5ad8743139224dc2e78b5520da236c54c86e3177d0a0623186bf12d61dcc041873110ce15d4140894516f6186c36883df0a521cf46068b3508922f345a38b7909821acc203835b160e25141fc8a6d081b22640bd8a7c87bf1afc4b58b7b0e862c1c31685a10b9e2dbc2898525080e2d1c132923908d50a06231862d0b421dcc39882810a521cf46068bcd27020f7c203840c88931afc5eb440d8a52452439e836700820dd41b48899107e42140ca86550a2a2cbc5a4887314c90f7e23182810e7a1dcc2948731181a2f349c086bf12d6020c433840706b614a48a4873d07f209941b38375113220fc455908502f6114432a847706be103442883df07c6104415e8a5c881b179436b887911662bac3218b3886bf2bf45408b088503)) (q (ReplayFast.packedGroup 6 0x1c4c39086930f221a948398d4706ba0fd448285ef1b09137600c87130d261e4400a8bd919ba131e3098d78802b005400c44799eba071478d44738bc24cd20ccc19916a615b45b4446b8f5e2c32233cf2d1eda183c7b7446386c60f2c239916e880316ec2df8b3080334f1400c43e197fa2f4c2b4856517d106662b4856516b9006600c803f07c206641b8881d032e118a1b8cb7f139e1004536419980320f8440e819903364b641b8803088c72d945c08b7f139e28842fd84631ec90dc61b888f6873f1ddc2698abf073d0f8601f80190eee2d945c0846707c23d8c7b285f70a8a2d1c75e86e10a32144c4e79227015e2202233c03f16fe273c231c5c716ad0f865bf93b9160d00fe01f83e0881b0f4c20643fd87fa2c6c5308401161d0ff64df89ab07fa275a22bc3d307a2111222ac8fd0ebd114633b83d10ecd111628e851b01010fae03e87d487c30fac303860b1e690eae2f285e11685094e12985c10b762d7a129caef13ad00fe30183aa803300fc12980190f1e24bc5b28b6f17022dfc59a909b0a4e1d1444a87bf111223bc39a91710a962b2c5bd891f0816106c96f8a9c807f00fc2228253007e00641f083eb9ef2184c79c43e188a20a744a387790bda10044c5930b058a1b0c0c7924304be22d2129c03f00323e74289829d1ef23ce46c18f650c262d1c5b28b6f17022dfc7ed84c50dae1d14293877f0efa225c44a846b1152232420582b92275061e1298186807f00fc1f5878108a20eae30686111e6d00661f08b0f07560f8422a80190889114636c845117fd00665ba8b6b15ba1e3c5549171003111561d583e113c911462eb89f487d718343088f1e8033427400c8ad287c30eac1f087ad16210f861f083eb088b3d8c3098f2087d70ffc3d689d887c3169c3d68b7687571e3c1ae8b6516de2c1c5c0803f22e2291c8a789ce86bb1e3c8b8803f1f3a2d945b78b0717022dfc4978acb148e149c3a2877d07fa0d742c08a6d0f3e1b244759175211d07de71981f71d610e7e361903a873b3bbc74981b11bf90e6e0e98c0113190de607784e921fe03521afccdf035630ca1abce7d037a37a21aaca911d5d0d2e6658ac9127e2dca193cde31cee06f478442bb8696039c40742a19d223bb40d88dfa845b08b47388ddb03623b6a132c265061a0c446c7426595e2364a117c9a11cea0c3c708422d845a397c0d58dac845b06f40d48dc683ff07fc3d787b117d507fe5f487ad17cd034e07780d281e72a3c07981e103ae3bb2079cea303b63b0a048c6e10a1d00f601e871f2292024401e8013007a024407981a50472491c001869b0e42187434986230e2615d42e5822d0eba19dc8f281ff120e0e34220922709f228b451c422d946a1bf20ffc1a50e42187431185750caa1d7433b91e5120e0e3430e8441244e3e4c27c839e834b1a8c42d8f9081e7024401e80130ae600f434d87130aea173c15d8bbe812302444a280910ae600f42ba83f903fe03cc7cc869b0c3a1a4c0d2914b0caa2d5c5bf8b79098e2cd2079c0f3012200f41fc822d20ae0d12116cb6f08aa2d5a079d07303fe02442b9803d0d361a9439087130aea15043d081a5068a0994812822f045a03cc66e890507ee036c4198cbd1932297c5d342658d36187434985630dfa14542f890d283ff175401e85730aea069638982bb0d361a4c37e851d0fad024601e80030d36187434987130aea1e841a287ad12a62d7c5c3845f167a147451a8bce807b024439881a5007a30341ba81a78df61d82048c1a506be15cc2ba803d012210244a281fe834b0694202809116ae02444a2803d0ae615d40ff905701222dbc2b18091034e15441fc8a531806303c1cd8a890a4a16b43968bc721ba237443f853908a61a74605845f0a262ec20d3c2a1034b024401e85750ae6069c0d08327034a07fc2048731115e1abc0f58a20834f415c01e85750ae640940d382650811069e1aa835703fe25e4936926b009a263a0d2c04d0096007c0108903034e07aa048c1a5080a06941af9057007a06941bc839d20e617442ba8573064e0eac289899309fa1de404185750ae6150439a86af0122119c51a860b1de223ca1ced0730ba206941bc803d0aea15cc193839d07571cd4357809114650e7683985d1086e3ce46fb87ad145502463bc85750aa602420ecce4503b23be21bcc1a505431de401e8083204a15d42b987db06ca19842a989790d65069682b81a4849b060431241a5834a00f412690250aea15cc39886af0d7e1dcc04182a1181a431c1ce8379132a1f2c457837506d210ec84286550de64f2c222839f9436285c50c8a8114450a860d2803d049a40940d08731115e15d42b986af03d6240451a41a5807a15d42b982a103fe1d5c2b98575007a0a840ff804d049a1cc41ab90250d5e069410b42a1807a093481287310aea15cc15085290e7a30343ab899527020d9c1b4822d031222641a98519032a1a0421c855505b90a8601e824d204a15d42b982658e621abc35f87730106099415086e306a20d4c9948bc901010a8601e90250aea15cc39886af0d7e1dcc21c821b0dea4ca2130c35106a60202126c5730aea00f4448840903fe1eb44a9422f881207fe1aa8357010100f682b803c81772efc2e7403d81762d5c0ff85290fb600f40ff822f0d7e1cc41ce8c0d017615d41fc82a1049a286c58089c91682) (ReplayFast.packedGroup 6 0x1c24381870b0862163217ac47d02f5061e397848282f71d24060846d1021052e82b89cf1702061c7e7841b030e052c3c7892f0b5605ec39a836522e212ac7c786770a260bd20bdc5ab083624bc5bf817b06e22dbc5368a2f16ad16ae20d81870f1e052c39a911922e212ac21485ab0a2619da2d5c14b13b6174c321441b830e3f3c0c3814b0d161b048808b7d0b5617fc559864522e22dfc54e8a6d15962dec5ab841b123e23948c345ff8b5644045be82c50bfe4d7435e86768d17061c0cb814b20321cd41b293990f1e45c42558677953a2d945a38acb0ff62dea322c197099a167c38f8779128a1c1c42f92aa8c8744649858403081610a40bd8205002a25f44c287eb122117fe0cb90470e3e46b22d5c8ff059644da2ccc19723190b7e97b83b6830b136426b8185006106460cb91a9113d061e5838b810b32061c0a585ab16ae29b48a183fb22e21ac20c3cb810322061c2e5862d0b31061e5b28599029606442d587311e4e12ac1fc917116ae2cd45368b7b1596148c15e861b0f1a120c428872f10522de40c382de8b571b340c845998f462df2218c7710d1506465bf8b070322222c5be843117022d5c5b28acb0b8e4b22218c14b22e10ffe45591ac87c701642cc43598e6629e21a1c8d51e61052e0a5857686370b2c21842f596de1adc5b242bb8bfe3372127cc71199d085614f834283232dfc1ff8b068297415c4e7819107ba052c55d8fb900fe093c366821506b1093e0a5824f0c5a173c2898fb90322052c03f83dd049e0aec1ac86e30e823c9c2d5926f14fe0f8a15dc62d0b9e3c9c35f87310ee60d3c92382e3255612e403f8fb9157615e4432816b0c860b7434f8a30835b338463f81bd1869052e127819107ba0aec7dc85d1125e22ec0d6898d05e205c40a542bb849e06441ee85d120e649bc49781d31e723a742d581bf1ec9093e4e7807f1f722aec3bb819107ba0c6c12782f50e623c9c15c82bb0dc246b4269874105e614bc96d835885770f740c88abb1f720c6c12782f5057619f21cfc9b712f637440d48da2849f166483187e7049d0bd62ea80590e3e1f9c37a84cd0eee1ef442f82f50812445c12d42f585c60bd412d431b8eee06441ee86af073e3c9c31686bf2712165439686e10a2e0bcc2bc931902d60c6c9db464386b20bcc37987608c5310e49c943e396ca1c1c5a38b7b08fa3ccc74c81bd1c050e7e93786af1f722aec3bb819107ba0f8c1cf888116460b9428a86f8873f232c0cb840907360dec3e5834f073e2ed43cb939287c7065c3bb86af0b42164c5b28b8116fe2d5c58383ff25921394565439b88120d9c12f838c842b3e940b587f883230f740c88215097215e40b58217139e12e42bc81710736173c289829d0ced0e6e4c683250d2e0a7210ac19107ba158c25c857902d605dc10b839b0c5a0aec84285a10caa19b41f189ef13ce277410a89fc87c70f740c884b90af205ac10b839b057649d435f81710ac61b64116439b939e12e42bc81711f720e6c127d063049d0e6e25c857902e201642ea871f0a261c1c116925f178248721adc4b90af10aee2e592dc85731c7c314424f864a14542cd419187ba158c0ea8191049e18b435f85cf12d6144c5b28b6f16f60a1c5a3424f939e41cc2e8926f1f7212e42bc8177049e144c14e839b05aa0aea127c92f0d8d06464e786af032a06440cb877702f62aec2b186b91e4e18b435f938912d60fe42c985950e5a1b8493c86fd0d5a11d432a875b0572093c1ad868108ee1cec36683e30a462d921f1c7570ee20f8c428884f11661df432186450e5e302a3beca87181213845d6475796522704589473b97c22c645ee892307c51cb67dc867c8db32d9459a8b570e0e148c37092790dfa2de432a89c08d731abc0cb926f1f722aec1ee86d90a261b04396896b14fe2d945bf8b57160e2d1c5bd85c707fe11f47bb8f610b261ae2396c3dd15763ee493786d90a261c1e5b28b810bee2d1a35cc195032e1ddc2048bc109ca035435c46d9832e175459b88cb1102102436182c326e91b1e2e78b3703a5197632e894c8d731e5c21c821c8d6f2cd44698a6c85770aec79c815f1eb51ac65b28b8116de2c1c523914e8d5f0d144b4885a8d2f144c93a467789ea08b2337c4cd24990aee7a98f5b05763ce232ec9511bb606fc6d6465b853a22ea2aac09301da08342aa80d48c8b186c46493210e862fda314c72110b64802189ce431eb23d447628f4900130384004431186220c4c7a040b98d3602e42874625853a3d92301c7150ec117ce7728e85036237ba28ac7770d2e1a7c26692fe83af14540eb8f2c8b5b07bc76881fb1d3d15b62d68b9b0ada2e922f8c4b3256516de30985b68bbf4ea43c7451583ae14522e4c66326f116e63b18717076513561b1838a83cb1354014928a83b707940ed8afa83cb3bbc0f28e2683af075c5228ea503d23a820f7c1ef03ea3ab22dbc6071db516b62b485651741075e0ed81d71d890eae1d58b6d0bbe2d422c0c3970ed5077e7218ec503be3cb22aac321076915466e781b91d9d152e2e48baf274a2f7a17dc2fb0a7303d4962911700c5145676d81ed1d61137638e83b0839b07340df8e9c88cf13742334485890a27c227cc0f5166d139639a892089bb137430486011e5513767b586051e510d7637188a680333f44278802722a5005600a84dd0032))) (q (q (ReplayFast.packedGroup 6 0x1c4c3b091e50711041600b875d26bd029e00b803d014e005c1be81710e262c542bc40a78d361e841a28713014e1d8402b861d0c4604148f289cf248e4c4a082c0a70209058602b81b2814f029c00b40c991f22b92053c03d09721ada00bc01710c1021e14a82931a25005e053816f0882029c0b790a1002e0e04389875f0df6015c0cd837d010e1a4c3c583070d4a1c840b04087800600e46a28caf0192309c6748d1519fa129416b8047010d06b66c4860f1b01029e05381bf0359029e02b8693049e138c05389ce849f1c4c3af90a1056e015c34d85d50a3a144c3d08073015a4a941a2826f13de1eb44f941bf837e336c3068cdc837f184426340a7a48e229c02b871306f61d7c37d899b014e184c67892b5185d029e053845b135906ce001861d241906b602b89ce833742d407a816f111619620b0c3f507f9032666781611a8902ee44f84ff19b5029e00184532125015e05392b1014e015c06480bb0192015c05388a724de15c454640c9814e015c0b884b9017300f42bc40578d461c7c34980b9101e06cc18487b500ae351c66e81bf18f502e605c8013014e12e401e80b90d6e096407a87210faa3f541c640b9914e06b44cc861f0c42029c01e8fc50d361a8c39086230f420d1405c829d0bde143c887804b041a084416f89050a9e24aa05cc69b0f420d14053803d0d461c4c064814b057217842f2804b0172259a064c69b0f420d1430f8621014e00f47e284b90d461c84389917f126a143c02589a501de066c2068761071a1bec3db80c9093a46c205dd26f0dd1029e389876312161c4c3b180a7261a1c4c3b1824f014e1c7c05d8058849f029c349906306fa2a343da9073164902ee349871306fa1e2a053c7130ec6242c00186a30e3e0aec05d859704b2093c05392f50ab6491c8398c7b1b0a337464c85350c1215145e840bb914e06b434d87130f421d7c3b190a1056e02ec8fd92a50a3201ca05dc6fb068a1a8c454814b07a6179405d85e10122259a05dc69b0e260ae405d48a9868a1a8c49a85190122103215dc999114e418c36382ba914f08f4450d247017d227e0b181611999225e6708cc1035630d20cdc6a30c4618840cd88688b071c843db424f8b06336a0d9c24f18e2328c0d98c688dd348bc3748c1f036e328a449c111122d22469058b7c91170084033812891071e2c3c741bb9656337c65281bb19a121fe4a4894f0cae252a43ece0b0392363243cc06b00d247aa1d2d317068a18743c7862b248e004c00184530df635fc05f83a50c4e4782438c613133633c416b8c2e90cf1b8c878485b923a2aac1424857805604a20bec17f02fa2c1208fcb4d023e2bfa092d195024913a636084e8909f1cd41b187c4908706ac6f1483ba3262aac16946678d32092c333483389da175232fce050cbe3bd208bc71d022e068a3ead0630fa920a636f8062903b1ebc513480fa436307c66781c918d10b7e16f83b084b3478c12c4809804e007c01282c7116920160c08a1e868f12941a3463b8c763cd2401ceeb1bf206c474747fb89a60faa1a1c34311aa39ac0e58dd48fd714d469d47e98216245a3ebccdb197606ac61747d5a0e60aea384cd1718a634b46818009192116c62af87090ab601444a185b08efb2d445538b7716c21df4588479f9d2606f47964795954a2a9c3d68a9c89d313a435647918e62138c3c1c03d0ec51e06214877f8596420219ac33508b91df615f824c8e6f1cdc11644619b8239640de8ed4835306a42304771817e00fa3adcec11c7e3d547a280091e991576855855c8eaf00f485647418bca176c56d473b9e763d3c16b8dfa8ccf199c14247378c16181c23046678cce0a3231dc1ab1c09123e4b8855a872b123c1ca8eb8858b0b1499b448b81ea18ea091c0e7024506960d288c7091502be94b807901e247ac05746d98db23a0a2f9c45d0be51cbe3bc936e8e5b0dfc99445158d4614520adc15b12e50bf617582fd0d591c2e2af805110751c2638a855a8d7337cc35c8ee683734be438481b9036a367a384cdbb0396394a2a8ca93152a2a7c2a847079da206d473441a9835236a40d58e5a835306f40d48dc282b7056c6cd81ab1c9d056e0de81a91b6d05660ac8a0d1e2a056c0af8e6c8ae715d42b980808e0727845d446ff8872087a379d21d1ab11ba69178cce85870b0c41b41cd839a3d9236ccf19037a37b2363d14323f901e603c8f1c8963157c5fa855b09624d8a35cc1b11d111ade0bb85788d230fac348435d8d8213344ba835c88f7019423d465f83623a6a2b6d3191ff909ee2b680a504f508ae3a4822a89671b7435f865f0e6e452c2598fa28d631b743a046af924e2d822c4c5a90b111a5e5a8847d171d1a2e1fd82bd014a1aec7e3467796da1ebc5b440918096014404846698b8216a460341af8cd219dc0e281af1b7119de77081ab1bcd19a67658f0f0372372a29fd3030a7e07140d78dba8a7f19a476641c183823a0478b81bd1bd5070629f81c1038a367a334c1b91b99193e19283e91d29191628992c48987065c42b888286e3130c01d83fb06e116be2088ac2849b16bc12646438b4211fa1b8c6ff06e117fe91384588b3b20242ce45ab86c60e32244c6e7091219a4327421b843a052410d458d822a4bc2236c73508d9120e455881688db10343b1443182d21f1209ec6e90279106e2088ac886e3) (ReplayFast.packedGroup 6 0x139c0ed4105842e086421a80d48183323c4e18105164d02be06082a522dd013e0eb80af009d156e23e80128a97156c2a54617854a0eca138cb7704e22cfa308d12319aa0e2a0f0c6c303c1183602d838a8837106c58245fd856e42cc84145f9906e0aca0a2c14513a917c688489d28b6b024c7e045ad825e10222c5c73507a61d8a2c1c4b702f915c60c48cca8ac30c6c14743c3853e44c41e1455b8bf617f45a14557a18a0ccc22945558e6a1d8c1ba83808a9f42cc0f5454b96da17e45a8400380062022245c0030915045e001811689d3000c2744539800620a229ac003109d143e001872c8a13000c39742fd80060bf2218c003086113fe001879c89eb000c46344e5800644da263c0030a71129e00184e485f7000c17d437980060de2252c003279512760018baa892b000c93b448580064bfa238c00308e10bce00182f288df000c3e242f980060be2232c0032651116e0018a14874f000c1d3445380062422223c0031409068e00181a28887000c3264419800618621dec00321fd034e00180d2875b000c3f343a580061ca20c4c0030311020e00180828703000c6064371800645821a2c00311690c6600188bc8613000c9e6430780062f0204cc00301310b7e00188848577000c3e042b980061ef215bc00325990ad600192aa8567000c3ed408f8006023a158c0030a110976001825c8527000c42c428f80061be2144c0030aad09be00187b284b3000c37b425780061f3a124c0030491095600187d2849f000c8be40638006018a0ffc0031f510436001810c83e3000c7bf41ef80063ffa0f0c0031fc907760018c5c83b7000c35641bf80061c920d9c41915a906b623e89d2834f11f4799419b83020dc20bec029005e135c40b40bb81761f220b7c17d100a284a059d2e3016505164df8dd3136902ce93a80b3016a07ac0128075028d04be36182c1069e2a0c89c4127872604b42bd8eb0820b05fc4c840bb8176197207fc3ad113a10f2027c1d7009e16b45228ea08193000c96140c58556218a05dc1e903fa21f471640af83d216b2056c0ad015e07d40f481fd1c4102be05681db1db607c471940ad815a02bc4928ed0815f07740f38e22815b076c79640a7934e105c4df40878f3e37f202ec0030b262cb202dc7170ec5015e20e8a8a80a70ad42aa401782a6005a028c3190ccd013e0ee81ee801f0554007404789ce17c201dc5bf10e500e63a6846e802f078409740138bd619fa007c295140d00362d489308007013c00780530026000c006869b0d261bf425c9297103d004e001800d034e4292001c00d002600e4114800f1af2000c63d85351b12114c57180170d36187431184471f961d448e28be2807301740064013801a004c114800f007630c46bc800318f614d46c4801700721d444f4403b801e35e40018c7b0a6a00348cc8039a48e005c30f861d001e3624448869b0f4207fa009c00f001a069c009922318f5004e00780391862005c0018d79094a057437d906b0b16347c14782b101ca004a01cc0170e32003434d80ae801b00ec00780530019004e0078d0b008e347c001803920b2439c16a83bd2322029a006c00f19ba003400980170aee447489e854100a212e404040518006003c0288d89094e00e430f8623029e05c40bb816b18f634d464c80ff054611941c983990512342a028c01726ad004e00780170c3e187400981bf1121004e009800f002e217467281ad00b5004e00780170006187c310801309b6146c28986fb12b2162c24a81bf0176021c5be80c517ba2ecc02884430c6611f400691c319b501466b687551a61004e007801712b2004c0df8b7d0a96003c6bc87551a69013e00b804f0c3a187c43f404f8d360144351804b0a1e1c7c8a4801710f201346508c631aee2b7c6c5400f809e11ec007404f801e00ee00b887900a2013c026871f0c3a187c8a48ac704de260c4be897f1302195c9208cd8801f003c00b869b0d261c4c3d08882801f003c02b8145002e003c02b837d262e032401d91f916fa1a6c3d08345002e000c229861d015a066c31540c98df6003e02b8229001e4d7a01dc057002e1c7c2bb9229095e489c2b0400f82de1a4c389878b02de005c34d861d20d601ec064858b00ae095400788a120ae0d14923862323ca1a943908105080a00ec09381a1258e0ce42a7834b0872477c2ed8d5a80770d1430b88970fae1e6438186070a262cd45368b6f00762c1a064c0570d461c7c0644057836605bc9238cc70e42015c56c838c83671a6c34986fd00ae017600b929720d5015e349871300ae1e2c4538057101e1a6c3d08345002e01720cdc60b1afd015e0cd93170e42015c1c640ad8d361e841a28017000618746c58cf70c4e18aa02bc19b0566005c34d87a1068a0e9407d81610366144c28d8445015a4a9403983c900ad069e00b85b483371a4c34d86fd002e160c835416f802e1a6c3d0878e82c303ec25c8864820b26ac4e7887108b5021e0438cf9053e33ea064c4410b3d015e1378484802f005c95880c904ae0144026805704de23ea064c0172562005c389875f0a861d8a053cd1f1a160c3c62d4017814e1c4c0d380a7002e015c38981770191029e053801700ae1c84389816102de04141c5838902e21d84001845315c603d425c82b111f202020b7c0a7020a1a94349816109ea0c14390861d0c46)) (q (ReplayFast.packedGroup 6 0x24958865e801306c408e809f064a002411283a71d4600d40d8811d013e0c940048225074e3a8c0e486b906f63b7458f80dd0266233c3f980370a863bea01ac1b10401002608e809f064a089458f81b10372088c90a8ea300121f7401a90a50cbd002608e809f044a0c940d881b90446485475183991dbe2c7c04280dd02660e4c05e830b10b600241538ee0806b06c41cc8edf01ba010c0998393013e047401a87f124ae233c32081508447027c08e822282a3054477d42bb8c963bea112c11d013e0c940d882a1044a06e41cb8ea302ce03e411bc11d013e08fc1924225813e04741928391013e088e07c8324826704cc0ea811d013e06c40e1c32501d60e4c11b82351f9a059c0dc8ea307320e5c76f82a1065e2502099c11d013e06c458f81d50266070c7514133823a027c099832482a32e7c2a08fd88013047404f832503624ac432f81c30362002476f808501ba027c0a8811d04461fcc3f687df017a49f418584fd123a3b7414c80370b8a3bec2508501173d088e0d888cf0403151477c4009823a027c0e486b903620c3c00481b904021f8c3ee881506f63b7416b919a840306c40e140098012070e0fc8ef8833f067c307860119c5067e66f86091b0d067612382e723c9055e79385d4825b03d402540ed84020eda06dc3df14550286226880b1442448c11c80a10147028c06d81e303ce36c412c8e1a81b7077c12c8dfc81473cb47568dd103f2096471740a18472448c226810b0e9e202c51089cf006603b402280a124de04b4796801d1e5207e40ab85451c5e001c049888f033e06742c981c32536169406d80a3149243e486a831d0576142c279855f1665070e0e18f1307060ddc0df41c388f20a7c14a83ef1492204c783412d8066089411181c303c63d7c0ef8f6d06fa3d64179812d053e0a547a88f4906424ae2179c4a114823da2096c045025a3f7a050c44d224608e40768a21139e02840e281e31edd028622689cf047210641be912301da0114019810b0e9e202c5108f2d003a3c4c93781f902aa11e47948e2f0a8a024c94d819f01b6039405090f921aa292437784d31f320bcc4cb447985360e147804419813e381c23c40ed9d5a273c0e28ec324de070c75d8a21013e042c76281e71c36024c0cf819d0b2a03b487c90d508321bbc3c387a9091e124e5b285fb170103b60768eb7070a100c5288a6c889b08e4510844d139e140c9138493073d140e0278a20825b04b494d449384b202b2226c7790eee246465a436f8dae1794281413d86de06fa058c587016208ec335813d089a124a34cc531006106b60d689c68d270d3c16093b080371dbc00d45f58bb617d4510417f82fe4442346c51908191156236807d08a91a1617580628d03289c20b8b0c8cff267481787068cf7097448b45b382e63f3483b80eb22d62272044c0891aea28aa131c3c704c6002a2b9cac51602374c5ae44378ae610da238c0ef08e1155635f8f27007a155486441d1a09a14bc0e885b28cd7050c9a246678a863e3232ec6a10d3203bc0ff42c7a6d6436a124c0670491007e00f82c68587007c161455d803e15722fcc01f0bf1160e00f858282fb007c0be4161803e0582236c01f08d9150e00f8542834b007c0d24573803e15ca241c01f0905130e00f84c287ff007c1ff4457803e115a22ac01f08a9103600f840c802b007c00a4445803e1112130c01f04c1134600f84d089f7007c27d4659803e1a0232bc01f0cf50dce00f83728c9b007c3fc4649803e23f2323c01f107d074600f81d08c73007c4664633803e232a1a2c01f068918ae00f88b08c4f007c4554361803e0d82311c01f1131187600f886a8b67007c434451f803e4972248c01f10bd026e00f809a88f7007c3f74437803e21321e6c01f108d024600f86da8103007c41b406b803e2082034c01f0799019e00f881880cb007c40b404d803e3fc2018c01f0061012e00f8080805b020c1c5401f803e1dec016905712b500be0f18e2e8043052c510401f92a600847e7801f00960674017404b80ce11fc23d806b0b960194025804d042e1654048406780ca019c0348fcf00d624b4025804d08f6085a048c0910a3d00be0328067046a012c026861c805b254c3d6894480531d2c3234023804600a4016802f05a610da244c96f04310b1e39a886b037d09e687e90370922122413c883902723ef2161c6cf03b60b1c16145a98bae16a21f8c365080a0fc22bfc57913b1023e04780cc8af31ebc4ea452b807a1552284c509094910de3b986bf0689066e2d9819a879f3c9c35f866d215218e4842803d079e15e21dbc11122550a2614483b684d7447401e8fb8812f03bc135850b0d82025a05cc0b90afd0cce04584eb056e017a151c2a30c910cb610c8217243a0cb4199806280071b0c0014413882610da224c4491499121e5a88b41090e2d121a6c6bf063100360c0800d02421c1438687bf069a1a34342852a87cb10443a381210f7e0d34346868510aa0f922d4c1810b5247ba310c43f10020ce22aec3cd0276157230fc22d225a197230ec1eb1201103e4d7841d081e2c42137c26f1a8518668168494824b0494467461184de0532277c85321b645c433a87f682270534089861089cf0814985443586c645c44298dc90cd50efe0aa9299077d0cd60b684d4839f0ed419a41c7839e071c6d741d789de) (ReplayFast.packedGroup 6 0xb0a006c5db001902062ed83e480a70eb4159404d80a6435a021c20d1f91006607a80188073176401c403785fa2ac201ac773010500ce461866d0d0d00864de89b90f5a26ea00bc09b0c9a1d9a007ca590f5a296a005c395023900260108cbe8003002c00082590ef232fc3bb877501820024845400b8002497c00582f119ce002416a927503aa4464007803725ba005c019877512ba337c5cc8cf51a420df407382991a6e057c01a814308ba0c2c067821502461d0429e40358c16052a019c001001e497c005800922321cd467392270066052c01a843113461f2c2ef4035a4be00dc05584b50a6a05ac01f40338002497c005800f0012489c88c80ab05d6339c0459275028604e401a872301020e3496b803307a2010c1988062808703a490e8279051500d6000800f028604fc93a803524be0ccc2ac4035a4ea022c2a991c7003e13c44564017801e00dc00492270cfd003e000925f0016002493a92dd0432005c067800f1aae3dbc01a829d0dda1a1201acd5724be49d412083330abd00ce01592d702521f0c1ea84b4801f005c06780090432000493a92dd24be002c88c80ab05e2022c0748241047e0e440b6839b05b21c2c14e800f1df1005e00482190002497c88c80e9243a005c1c88ff50dd6117200bc0090002497c00592750d9e355c24e400f801e3b1a005c00124be00241f9800b04b21ddc0b78cbe8017002c000925f00120fcc0198017008600d43ba845d1aad010e0008033002e1b8490e4035a4ea4874264925f01d208fc1c8816d1561005e371800124ea4b7492f80ab00120fcc07480170eea32fc6ab8d491b0e08fc1ec8add121a2c7200bd25f24ea1b3c00b873501d20924086836907220e2a019c009017a116200bd11506424b5a005c00b006e17fa005c0090002497c005825924624afc0dd85b309b9002e000800901d2086411f839106690026000925f24ea1b3c04580e9001200cc10582132616005c01a8043243a10e4042826308b214442868443009a002a042d27524be1b3c24e4043806a000493a80090066082c10980cf065900d6000927501d2022c00480330416497c109801725ba4c2c0ea81bb12ba337c5cc8c9b05e20df46908d37000a0e4c1cc8439065e3432019c25900431de43bb816e8013000404580e924ea32fc12c820b0426002400bc513020900260048001197e0964105821324be4c2c93a83a1065900260008cbf04b2084c751927525ba3be41058ed903aa497c07489a3085e48740048ee307920f1c288804a80130e4c1dc80051dc20bbc178800a800b054c073829f0776210482d87ed101a04d42398230800300140008017029600840048cbf244e3a8c02280851db215441be8ee302be0e1476e829b1b8a038c0ea80330462203482d87c707760e6476f832f01063bd42af84a9057603f200bc0211df202143058ed8800b00840428ed9001200042a8837d1dc6057c1c28edd0536371407181d51dda00141dd905b101a08c477c8ed9197e18240418ef4800b0e5c9138ea28003002419e80210012489c7518dc51db215441c2837d1dba3b8c01a8001000a06bc16b80171dda0cbc862400586423fca000c035004200242a8837d1dc60e1476e829b244e3a8c077850b1df24d240008393072e3bb419780d1004e0a3487e86e50bdd00067518ef90a163bcc2a480ef09fa371476c80e302a600140008ef5094605c40218efa806b0084004855106fa3b8c1c28edd1b8a3b649138ea302a63b7c1cc80350a163be45798ef30a92057409a40359db2038c75183991db2431418587e51df22bcc40d859c800b371476c80e31d4613f4002850b1de5008600481250aa20df4092853f0362002401a92270aa22bcc01092270abe12b428585410c76058c1af80d303aa084c1c280f30abe2fd40808107026218fc3fa882302a20a4404b80dc804300fc01041b1824a0d7c041800882bb46243fa415186160cbc12180dc82671434229865d0561049601a800901d605b41058234823b3d1c1ca8ec307323d5a01ac035001237ec0d58f2b244e3b0c083816d01d606dc7ae838506fa3d5c08e839307323d1c11a8009244e3b0c0aa816d03aa3dbc0998131024a215c40941259e760a6c6fd8f4f0e760492099cd570a8a020c7b5412581ca40d43fa411d806a00246fd92271d8606dc7ae837d1eae05541c28f3b0536041c08e81d511a21daa08ec0091bf606ac19e8f2a81bb210c7844035810a1544004838506fa14fc06e8101053600d491380f282033c0c0d58ddc81e736cc0d58eae81bb489c07940bda44e0862042c00901d6488a021c4bd12bd00d6083839702aa23442c0400f9ea622e47ad400980120c940758037001e00d4021820b010a0a82021c239064900d672581b11b65003e192800f0542082c11c400f80120c94075800f047e0c940b3817302ea392c0dc865f020e00d2007c009064a04040d8800f02ce05cc0ba8db30372197c01ac1ed0eaa0efa004c009001f2e7419240099cba3714192816702ea3a8c32f823902ba047404f832501d600240e486b90362075491b89630fea15144248125046e05cc0dc91591fc20f040078ee105363b7c76e82ed22f5002608e809f064a06c400480eb006a0a840218ea3010b0e5c1c881b88087047404f8009064a00de075820726e100d6192820b0385002608e809f064a)))) (q (q (q (ReplayFast.packedGroup 6 0x11fc44687870b321a3c82b84d30ee6009c0d2808b25b614bc03640278b321a3c82b81450b3211fc44684070046134c3c387730dc2076c28c802704421a3c82b8517035e012c2c9857f035e06242bb8363080e1a3c09f8091244e0cac1d9404b831246b42c383ff032a092c02f883a804f1a3c82b857f08fe1b3437084d30a321afc3b981db004e012c2c9868f20ae01b6253814480bf489c220930d076a01f41088497256d012e347905709a61dcc7c891ad02fa188c2bb853125b6017c8c982d300960dc4125813f244e0df41d983a080bf02547df84ad1311009e26986bf0ee61b840ed86cd08fe191428c85cb0282022c2bb89eb00da188c31e805f004e025404892970c6e0e444d940918aee1a3c10b9227027d017e4f5868f05a6012c1258653027e017c5d1406d89a61dcc0ed89eb08fe05042bb868f20ae172c2c980990b0e012c22e84391ba209ec794404b8c6e0e4441d402da3ba02441fb4029a0ae1eb41eb877b15ba0c2c1eb802d08ba1eb44aa8ad50f620afc48a885120de20b445988e300962e3c36a826d0e9606340368cff00520c5c1d1829f01c20554151922c8097332c3bd86dd18e6014432b8b890ffa169c8e682b916ed00b682b804b0f5a0afc18583d70ef600b43c7800f087a02245bb82010b4e1c041fc88530cc602ba016c04b005a00543d6877b0f1e0c2c1eb8b610ef62b744ec82710a2610d4205877c805b1dec3c7858502860d8c1e591710eae00b2025c30b0ef6415c3c787770e6a06241b183cb10a645c476486750cc6020c7dc804b071a40b430b4203a0ae276200dc61b0da6006a100c5dd0bd22dda0ffc4930bc617a45b6402b86c6023c2c3823b05060a241d740258056009412e806483db1d242ad41d1897603e402541cd8a56173a07ac4c508fa17ac4178fe881c703d407141c986f644d412841c786ca489c1c641c380ea41820d9c1eb036506de2a984a68367085c4d34177875a01620b0c73506ea06fa0abc41f0365015e02b8aa682a708e48c6820507b504fe3b8873681171b9c26984f51572022c2468482819b13d4066806482730fec2c440ef89b200c2009cfcf20ae004a06bc779216603bc18c80d68027004c3c7411d84ca2a146c840f5862238dc1868e3a81230b4401840138122162c0488451002500562398b630bb62db2009cf2701220d9439a8445002a0f341c0847b0152173408e838b09023c9c2af84ad009603d44408012823b1de41494015888a3c9c04883650ef2415c08e80fb063615847fc83f5015200542ca85d2823b415c2228091023a23040ab8014823b130c09f9057088a3c9c048836502a619247c6811d0271054e07c85d3002904fe82b84451e4e02441b287e1071204fc07c80f501de005416281530986174a0a9cf2714f6054c419869c82a7118c7f78269048e18841f7413f812219243b3409186ca0244029838b071e05dc0b082af120e04fc86d875d1f1a18d47fc880106721e8421f413f86ca014c1c58177263d024609f914124de04fc7fc86a107de446425c83650e6a0e2c1c7817702c20abc1349279012215f209fd0a709720d9421684252562070c0cb8211038e0e2c1c781b702c204fc98380f50a32147479385d313b622044ef8152838f49bc0e1c42509720d943bc930b07ea194435083a509720e2c1c781b702c20abc1349279260d06de1c5838f055e103494241b182e200520d7c3c70792012a0bfc0f10909048e4ec81231369058e2ee817f0ffe3e0a0a2c78f028a332c0b1834b08d602043d78ad082c7332c23586cd14ae1cd42b985bb19961afc15e83fb0f46431c5688b3b0f1a214427084df1709036e16681da801f415c51080db1442003c0c18a1b035e28742b289a702c6415c51585e1103a1b8450d8a1d0a46003c50b86570a2e288c23a845f13823dcc32a86b7210906be0d781630a5246b435f87730dc202641598583003d06be00781838b9e11fa007c183001e06bc36585cb13fd06be82b8a2b07be2882007ca1b0306003c82b8a1f144228ac2898a1926fa1efc090840b0f5a0d84514400f9436288450e8565143e06bc2898a19001e1ac41438a24835f286c51381af0a2628620d7ca1d0e7e288450f85650b46156c51287af221228aa0c1d057030628ac3608a210f5a1ebc5148a2709c618b401e85cb0472026c0d08a1f0b6e17d477b41839456288450d8a1d0aca1eb43d78a29144e18b435885cb144a144c50f82871431058e50c8a1b20ae28ac0b1862d0d62172c5128a21142e1d0c2f2816f0aaa28720b7c52311ce11f42b2887682c7415c5158a270f5e28820afc6070295057639a876482a707347a98f4b055239120a8c29f052a3d0209fd0a7084a247209cc5d5002904d651981c70465006627b80188263104c11641258132246c2844123882226fa022c045147d04767fc827307e904363d689ce8027273c01f84450ba5003e82b8a37021a0474007866305b611dc224856500261d143a68853142104763a4847d146e04342b280130891043651d87ad1479041e316868e820b08e401f410181e6000207ec08322e103ce101823881d345c404188f481af035c37081fe81cf020c26a40e39e923d441878e42802f1f4400b40dd8e6a1152068c72303a102f632788808163144c1bc40ab9016129204dc16f0305023e1b180b08117026404740858e36) (ReplayFast.packedGroup 6 0x3e543c68ac922e2029c2b1822b16c5006e040808e801b023c31680230036108479384050c5a1ac4011800d007a037428e85ce801b00ec0a5800d16162bfc1a08b028037023c79384050f2602ac205805f148e006c01c80818c5a008c21040399e4e101457f803b0816017c55b86b116161e4c523862d0b421afc01185cf1602141c44a888900722c0c22b879080371ac4316803b057a020456786d103362b042898ac51586006c35a8acd0d3a11a42b5408f8e6a02ac35f803b00461dcc5be8b730bb63f3c586818102720034040868b10ea1a0420a879b15a22cec551808f0a261b8c5c58b4d00462dcc2628b7d0ee603d41b78b69016e143c7d640ab9f9e1b3453686cd004629ac05586cd20ae29da055c03b0d9a02ac530800d0102102c02f8a5c81571b34539403b80761b344d5403b80762722053cf27012300f48b8403b812a1cc404886cb00761e2c1fc89cb007a10144df82bd22e226d401189cd0a4a1ac482b90a913a627644e8861b030d02564e790570afd0246011818280db0d64819403b8076454401d840b07b6273c4ec812300be15e2032c32304fa01ac0ed405f8d9a1dcc429866d01d100ee4e489cf0076080c09087bf219e27142d1939723e9017609985568077008c4e6402b804604c2012c0230342104c04d8eee804701741eb802500561e4c3b680230f5e1ce486386cd007615fc59d91c1028a29cc26085e50dae062415e905d0d7615dc0cc886d1afa22da01dc6bf004a00ac39c86cd0f160fe4863805d0f26008c35885550756017c59789c714ca2d0403283cf10a62d2432a803a80cb2d2c3688ac30b5e4abc7cb898680bf008c0158793004a1ce4863855507561ac4366805d00be27145988b3314c62ce42918565121e08ac32a888710a63e543c68ac080bf00ac39c90c70d7e1e242aa86b10d9a168402e876d098201943a2805f1392299c5ad901b057a1aec387406589821b5c3b689cb16ce29a480d861b057a1aec7db405f804a008c01587930e72431c35f87890aaa0eac35886cd0f160fe42d0805d202205bc5c189d314e20f3c80d82bd159e2114436405d804a00ac01187af0e723f3c8638aff161a2c0457e85550bca1ac45818b0b0e8a05ba012c68f004a052c39e85548057415c5c0802b0405012e1ba805a80574e2482b8b6100462d4459f802b07562db4808856517121b3453b905d10de2224259822b171d00ae2aa8570804b0174793840700be415c9c4800f005600944ec8b3f14ee3f3c3398b10804b017411c86b120ae008c02f87b92712003c0158fcf0aaa160c24d802500963da411381ad1395009682b805d1f9e18b435f87310ee6009202fc05f0d9a29b202fc0230056003c9c4805d20ae2e0408389cf0b422d1c59a8731203621b47c48faf229a1a547cf8acb16ca0c24583405d80ba1a3c9c4802300be01940cc85770472003c79b8227138e27544e489cb138a1cfc0b785f080cb06642bb8239001e3cdc9a782270af1017e347805d20ae08e4007802b0312332c2bc82271e5a10fc21d90fb07e216541a6405d8d1e003c01187b90bc6179c5a1852903122b0c159811f1fed009621e86e3004a16443234025804a076c05582cd05920192025c9351e5900ae02580130055015e0ab8056805708e40258f270d1e415c20580230ee6010404485830e6a00ac0c4849b0aee003c49c806d07c24d3c79b404b8096102c20287a50081012e02f840b00461dcc048871500ba025434f804b0f52022204ac2390816017c048805d0a520ebc29785310ee602542cd87870f4a022413e86e301b600c204ac5290d1e15dc2c9803e80bb14a434785770e2a18e402e81048123102c04887a5080a0222048c8d7012a024400740958a0a0d32048c05f00461dcc2c381890472160c347849b127201b49a78f330d2e2db2036c239082e029c5858aff16062a6c0d3405f8816008c3b987310f4a1014044804100960094007805f0b2e167c3c386e30249017e02080890816008c29087230a524af402f8b510816152c5b68b8f08fa1b4c0bd405f8816105c49a8aff16062c2c36b82f480971aac34f84d909ae4ebc31581850a6206fa020c40f0eb2003a011c88d004611fc02087850f0e134c3b980250095010602f847f111a1e1401182390ee63e4c30c804100da017c01190571f9e45c421d406d80461dcc23f888d0f0e415c269826b012a01b421e8491012101b623f888d0f0e172c269883d016a01b204ac47f111a017c01187731f261e1430c82390081022e0b5849480bf11fc02f8f930aee1a3c4468787004608e482b85cb09a61dcc04580918dc2076a045c491235e01b421e8089006901b626980cc80bf1b8423f888d0f0a1dcc26980230f0e0094092404b8dc21422020c04f001d009e22e84390069008e01380231e4d00d649e8f2d0c263db2011c47f004e172c3b981cd0096166439a905700461d8c3af83d107a60584218859303a20e82011c47f004e172c3b981cd0296101c025874f0b321cd40ea905709fa09ac8528035016a017c1d08593032a007c0df84ff08b60584011830b1572033c37d8fd90082037c4f6806d0c161b641ab8151212101b64bb806d06923c2c7538efd01ee3c12036c8351062416c3ec83c5018638aa02fc16b08dd012e01384d303121dcc35f86e109de195c0ed885322e2067404187ca804f)) (q (ReplayFast.packedGroup 6 0x3caa042c0eb0b6102062f1904480cf14b4033808480a7014c76c8e3103e63ce2029c8e103b100b60ea823926160254077802d16ae1a3c04585c70c720204266905700a5022e062802d805a025407781d504724c2c2e086390102133482b81d500a600aa040c1d5011e02cc0a0402d81020254113873506ca03bc0ea82390ef2025c04c81bf0a6214bc016842701a618441d4405380a604e2040c0ef0f5a02043c981d501321594291802b00a6034c3d586d70da2029c05784d30d7a055a029c3650ef21cd48b888530796014c045866d0b1e0eca04ac203021a030a014c029012901ce03e80750aea11b2014c9bf00e626c44e78029018502de2c28735000a45c41e5878301cd01ce2c286e302321b0c1a782b705820544245913906f61cd422d825f0f0601cc0028635113a354405b82b10816415c14e813e8233030c3718657139e26fc3d689d913a226ac46b82d90e5626d44d381191049055e047859a80db1ccc036415587d2004a0a9c5e3044e049a0a1c14321d20fda0a8c6e30d860b042458692828b067c6bd414180020504192410789ce446206dcb3501b61eb459f40ad820e2ec455e80ac801b49bc006412d86020bfc393882b097604b2017c1f9005d050e165911a810f021c91381de8283489c2b7413f936a271c4e689d90e8e131443d413d8ec6150c3af413ba0ae00aa09cc43b077a10fa09bc5170d19007e3bb8699003d003600681768267003411e4131801a0d72095c00d0f29049600689fa824700343344121801a0e6a08fc00d07c504660068252821f00341fe4107801a472a082c00d0969040e0068af481ef003456b40f5801a1c42077c00d0315039600689f881c300345de40df801a102206ec00d14e9036e0068b3c81a7003456940cd801a2b9a062c00d16fd030e00689d6816b00342e840af801a2e32056c00d181d02ae0068b0e814f00345a74099801a2daa04bc00d1729023e00685d4810300345af406b801a174a032c4590cf6220202fd1a114f61352002c2d50796019412f805f09aa100c17b82ed0102053c04784a7012e001404c905700d5026639a902d102101ae006843d056e01ac039858d0ba241cc2f7861f15e6269a002c06501020d8c09b8dc9085e10cc002409781020f2c39a81750ec5023e00683cb0e9e0e4c3bb85d120e634dc6908c3301ca0f0a040c35b22e101ce227853101dd017e02f917080d305b40d84065a2e20f2c1b1838d00bf1614041400586c60f2c1d986c90d861cd41c9804d054a172436e82db0eca017c26a858f05ce0bb421e81d52562001422d81db012e01ac10b4005801a1ddc83985d11a42337c6c38d37000a326a02fc4af0fed01660068b90809b0db49a640499d863b144fb8ead0c0a32440ea89cf13ee028c0e28eac807722fc874804e804302b448b80ba8013202c00440118806004a005c6c10dc60b2c15c87790076144c031800b085210ac238841308521de40098239225a22ec0d989cf007e1cd4137400b801a0b2c371851d0d820c6415c83730a260fdc8768049021e019c866800b072245cc1149083067e0914388400b8d820c6401d86e305960ae428d837307ee43b4024810f00ce147400586fd066e19c415582450c6219e4012840d02960314937803e8017144c28e86e30d820dcc16583f70076146c87682b906321de40318049021e019c026801104c2111c27d838506f605e401081d300150086006829d0aea1e3a005c00d004241cc005404d85961b8c10e8781067e09dc039826104fe059443140498632209c03582b28077144c37186c100761de41658423230a026428d848b0092034c977833b00ca1cd412740498a264614403836b0d82229408783150ed213ec1bd804c8077003446b878f0a3a146c28986e30d8216143538069007601242ba813b0aba16e402d83b108960ca40ed40498dc6192413086fc807700342c288d70a261b8c01d84c707fa102433790730c4900ee00686a70a36144c24c851d00d216143a788d707261b8c360834f060e0b0414e907309162bdc7ba8f771eb63d4c70485ad0092127c14f80e510963a7201cc00d063e040c2d389f2805700343c74023801a016200dcae90bae2bb2006d057003600ac01d8023170200346098fcf0342030476d80230402003a006c03b00722e04015800d0d9a008c3b98a770a7a2ddc1bf84a702862c445b0852d057a0fec0c0848908160934243933f050100e67e7802b170200e4006803b0d9a008c3b9873514ee14f45bb8b11002a2db42d481390a4e1cfc2b4889b110e41bc2a689330256102c2448219023204f201cc03b004617bc60981a101823b6a015c00d00362b84321802b003600ec110800d0d9a008c53b8b770d162cfc289870316c204e48ac88a30c2900ae00d81531621006e3d1800d8036003482b8b928037415c793801b004a18b42d086b1001a008c040802b0ac62ddc5c78b5103da2db2015c01b01b9009601e80dc803701d403b862d004611142e7400d8f26023c7938405001a0094015801b087609ac8b8402b8a32009631680230842008c01d8f27080a068411c86cd0ee6006c21d843d22e207c4041802a80373c9c202805f00820092006c08f1e4e10143588793004600345b8801b0e062d1401c891f0816017c20d4039804602ac0478f27080a1ac45b88b55160a00ec47588e91112) (ReplayFast.packedGroup 6 0x14e03c8a031216014a032c29d12c5014e02780090296014406f904100320034855811f016a00544b140198e6a013c02880190f06014c0274019809e0064029c4572589006602880df06ca1de4006838d009e4b1427582fb0de2006403f8766809f013c028c00d00a2003494b813b00a603c412083910716230c336935a80a7415c01b914701061b8c09d92970e6a00dc00680050066026456c8391095603ac4d4833880a3116405f825a806f003435486a100a600dc02884c704b5014601b86a10d52131c029813b000a00341fc80370d561aa406f82cb07ce0d94028839f00ae056c069830d00de198402c403780a61aac35086a903c20adc01b82eb20ae01560068005087211741cf40378d561a84029813b0d52003412d82e505d200dc1e9812c80a704ec006805300aa01a4032405580a604ec006805480a704ec0068053001a04ec0368064810700340028439021e17ca036cad90ada40941c5838719024d6a034cad905c1019633392b10c19015635586a10d520be417186672562012c1c6405381be1a8416782cb06ca4a5c2b692790cce26ca027c0df014e002201cc7a50055003600683770e6a00e402e81be80731c6c064400d809e188c01c800d0e6a4804855813a809f02d401cc04f00aa00e2027c005009e042402982170011014e004803924ea0004027814b0b8216ec363934902624872027c13b0b0a01cc1494039a0ae08a42a8837d0072144c02792dd0cb5013e39a8783027500e60048229174603140004031a52e01e428f816d00bd0016002803121b604ea002c053000a037c08c80df0ef201940044031800a00c406f877901fa0014018837d01be0e140e38a55005500c609d8053047200c404187771016013a018c363244e02140298239000a202c03480c9058e129c23181890072034401840698216202c0d09263100e03243e687bb26d20ecc317806c80cb03dc055400580a6021440584a70022014c11c808d010a00140d080650312164c0348440811b014c0428005001e2abc25b86890342095400f8593011a024c11c8135244e0192002c005027502160298008800b0244002405f852e0412029c085084a06441bf87790e6a014c02f83cb049e1a740f7853280a74e1c029808500561094201877901d1021602980df016e04ea029c05321b6017e9c3802a80a7014c02ec5850275014e07e813a8063003c004803110161fa40858fb3244e129c2c98134809f02d40dd403b801e00bc1de85130075008604a80410876008412c87c8809b1b8c1a78097210500e602f804d071100c60d08008805f00bc089402d85721fec0ed4029801200c4016804f00721ddc0c8802902961cd412b8133027a1abc33b8565100500e605a802c80630494016c02d001e013c10f80311dde3dbc075823f02da3a4c0da80290c724c02018c7a50056013c016800f043e00c4042804f005a003c49d821e80631e94016800f007200c496e9349015a03840298b330b7a2af2029c5e10bee2d5c2e18b96806300c40a54039809e00b4007821f020217b40078191005100c62f680390bc2048a016c1d5001308e4016800f001202d402940098062017411c8009244e00b407389cf016a00fa02ec735006200240b581110929014e9808052801308e40078a01001e1dd43bc802d001246cc20980af1986273c4df80c10f5a0392004c779005a002404d8cc280131dd4016800f097e144c0358a43001100c6016800f047202d49808af2805b003c016805d01b2167c2988529028e05a42b38777244e08e4391817d005213542d580e701be048408282e7013a00c202ec239001e07ac02e80d90472003c0f5859b016600a206cc23901b2153c00740d9822a489c26680ef01b206240a380291e4a01d428a80fa81b3136407784d3230a036409340ef81de0532093c4cd001e0fac46081eb01de051c08ac115023d03ee047832480bb18e43bb90b302ae01742cd402f81f600bc70d81e71d59044e08981de82331e9c01540dd8f5a0372089c75303ed044639a81b704dd02ee03585930eee06fa027c04f0432003a010c80b001e008405d8111013e028a086c08f110101960d0880b0e2a164c03240ff83ce38440de8d9281f700bc0f481fd1c2d039e007825901660c92069d041025503162008b1680e308bc03840c38eea14e2017c1fb005d017e02f8112812f03fc21d40898816073a02cc0fb0ac1006600c92c480af016402b87a5012d015e06187a502560164007805701120dac3d28b81001e276411c934f0b82031404785130f722d440a19048818b3ce401f8f21007a07fa061c00f00b21e942c28b810bfa030c0208ad505964b7c11c934f26ce03141de84e5099e498c10085f9024e2db2062cb81001e08e44ec8ad514ee036c0b18b770a56054c5b640c38b0a02ae39a80c480b31e4c0078417083e107402c80ab160e04ac0618aca81571e4c01540598f5a1ebc02c800f082e1eb420e841f0f2602ac09580d301871b8c06140c5902245c40db8618818744643bc865701d102ce011871b03aa096404784db016a14c409280c3009e29ec979822d073e06a40fa81e91c9a02cc2f385e309da079476987eb08c102ce38d87150165030e011871b03aa017404740b38c321a3a02ec4f300b902be6718cc3035630da053d0410055026607c84b9081a2eda045c1fb03c6))) (q (q (ReplayFast.packedGroup 5 0x6405a81a32602051200cc00f000e000400281950032117421c821d01aa119c289808e80330774097400f800e001437186e10c510036039813a800704ec1e9807500f6000400280ed015205d40b680f304721e9443181d501121c2496b800d0962000c21b400d82760f4c0ea87a501121d6c0af8312800f0014006843b001a0004003810b1f660014891802f001d001e00680050876001c0068001096e1a240d0800f005e024c00f400780020034344800f000a4964021906121ea15ec449815900f6150400c802101be01040268087050a03fc7838f291e2600746e88e2f052a032c4478035000d0086002800d08750066000800d000a202c010400d80020554015800d00260fe488c800f0002202c002805700321b0401180bd013e30040e180a28047003c002912301ae00ba00cc00f0002001497180db1d2a448c0508049044e16fc0458f38801b004c1fc91190056015c006852b016900360078001101600142bd802f01460034859803a801b0004002857b001e036c0528a5d14da020453440098716337c63e81051641000600680b5004600640048239020e01e4000800520ae2ad421c845d140603e4014823e801b008c96e80310046006401b8045001a09d41bd804e801b01140118019001208e40838001006e003400280c300be10e401c82410095013e022803700ba008c15a800904721cd400c810700020034002813b20ae1e0c21c845d053a0e72022c031003200243618037001a0c14078824102760e4430640318012003456c902500620e2c02d813a806300248128ad900320034176838d009604ea014c1670051008e04780230032002411c81070002003400290570872117406282a0804700640048239020e4a5c03c800100ba1b0c002851f02fe49d40b386df0dfd000602e8019056e0024006823900f24a5c0838001099e132c30e80230a3e00c40b9838a8047002411c805d00320adc00084cf0996187437182df006e0ad41a786c3001a0c0c011825f047e09240b3811b00ce02d416c80648003002411c80370dc600641a7807900ba0adc361800d02fe4cdc181837b04be099c9328023214a08fc0a78167011e06e43199301001a293c00c834f06160b54000865f1bfe39ec29b8045053e0d1a011c0f9001304ec2c2800d001203ec00c80090d8600dc245905700324c2c371808f0045002682b801900124c2c01b8005056a013c37186f300a9013e01b800d009e018c192404f806e13a2011c00d000a117421c867e803300dc006804f0032014419280b5011e0ae422b86f10c06008a028c00900a200dc0818735009e01e41048053007a0094255851917e9) (ReplayFast.packedGroup 4 0x1ac289829c801b004c0014009a5a60002001c0010012042c00181288013003482b80090276000409b845709f21a4408680df06f61a4a006d057001204ec39a8001000a117421c813708ae13e43488e950f920dd405d40098012457409d4009801a04ec004803d07ba003409d8009007a000400180050292037c3618121001e041403082eb0e3a1c8c1b483450c8e0adc21c921d0439003e00680090002000c090800f0032189c2ca8593214602e200cc0b5001f003409d8009007a052c09081d30c660052006c239000d0026004800d25622202006c38b06ce0da40008633266100261c5836900020d9c3918387000602d4047819509da1964004851d1fad0026343813a800704ec03d83d30006037c019813b07a605c48ae400380061bec09d83d30d0d000e361905702760f4c03d8735000200140018c730cc61b74341876502ea05c400680b5022e4c040048464801b1ddc0164003800601d40028007001a05ac00780b5011e144c1838628801f01d4001800d02d6003c03d813b07a600140b8886325ae001c2ba814b0d8601f400086330a76045c9808497071604141aa83270382074c1a183990a92006c3d680cc801b000c003807b00020014006814b003208341078867004d006600386c3001a052c09d83d300ea00040bc810b001e)) (q (ReplayFast.packedGroup 3 0xd943bc80052632052410d82dd22f6145c15684d1051d002e00380032082052c000801307da065c97a800b001e136c2df806b002a4154006400b8012000c00081970f02405c063800b00d619f401f400b8dc6000c3bc84e903ae002a007c0070006004c0008197016a000c820814b00120004002803f0f2e1acc2da851301b5003606e8a76800f002400380030002004c1f487a48013000405480f9072203e400480030ef20004002800f0dea004407992970ada003402c831b0e6a03d402386c5067d003e0048003000200140798239252e1e943bf8107032e003442d80d30e6a4a7c0718071023a072c01585470f06) (q (ReplayFast.packedGroup 2 0x64c1b28735000a004c1f683e9001217e40128783007a01dc25581c90dc60d4c33240098002000c004801307d2001c820800500164aec00686fb001e086c10e83d302d60572007c351000600040cb8193019e0a7400480030df6003c0e980b100d5003e1be8016801b001c00180010012004c1f483ed031e) (ReplayFast.packedGroup 0 0x12a000c0088003000e029c0018001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29073 : (runProg 6 (evenMask 217) (s29073,get4 s29073 0) p29073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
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
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h90 h96 h104 h106 h111 h112 h120 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29073 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z732,(R (R Z4888 u78 78) u112 112),Z732,Z732⟩,⟨Z1520,(R Z5821 u112 112),Z1520,Z1520⟩,⟨Z2455,Z6865,Z2455,Z2455⟩⟩,⟨⟨(R u68 Z174 68),Z3712,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z958,Z5162,Z958,Z958⟩,⟨Z1788,(R Z6160 u111 111),Z1788,Z1788⟩,⟨(R u53 Z2725 53),Z7124,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4072 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1124,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1124,Z1124⟩,⟨(R Z1998 u40 40),Z6414,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u57 Z2917 57),Z7402,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z609,Z4604,Z609,Z609⟩,⟨(R u90 Z1328 90),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2295,Z6682,Z2295,Z2295⟩,(R u64 Z3174 64)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3503,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z758,(R (R (R Z4984 u32 32) u96 96) u112 112),Z758,Z758⟩,⟨(R Z1574 u32 32),Z5974,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6917,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z242,Z3756,Z242,Z242⟩,⟨(R u4 Z989 4),(R (R Z5242 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),Z6226,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),Z7179,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z461 u26 26),Z4364,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1161,Z5556,Z1161,Z1161⟩,⟨Z2083,Z6480,Z2083,Z2083⟩,⟨(R u121 Z2943 121),Z7449,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z648 u78 78),(R Z4734 u78 78),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1363,(R Z5669 u106 106),Z1363,Z1363⟩,⟨Z2348,Z6738,Z2348,Z2348⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3581,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z811,(R Z5022 u112 112),Z811,Z811⟩,⟨Z1659,Z6040,Z1659,Z1659⟩,⟨Z2623,Z7005,Z2623,Z2623⟩⟩,⟨⟨Z304,Z3823,Z304,Z304⟩,⟨(R u117 Z1053 117),(R (R Z5431 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1874 53),(R Z6282 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7260,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z535,(R (R (R Z4442 u32 32) u96 96) u112 112),Z535,Z535⟩,⟨Z1182,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1182,Z1182⟩,⟨Z2189,Z6538,Z2189,Z2189⟩,⟨(R u57 Z3003 57),(R Z7575 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z665,(R (R Z4819 u78 78) u112 112),Z665,Z665⟩,⟨(R Z1418 u26 26),(R Z5725 u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2364,Z6772,Z2364,Z2364⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3641,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u90 Z899 90),(R (R Z5102 u32 32) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1734,(R Z6092 u111 111),Z1734,Z1734⟩,⟨Z2694,Z7069,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z340 4),Z3878,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1103,(R Z5470 u106 106),Z1103,Z1103⟩,⟨(R Z1948 u40 40),(R Z6338 u111 111),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7339,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z564 4),Z4506,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u57 Z1254 57),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2241 u111 111) u123 123),Z6610,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨(R (R Z3100 u123 123) u128 128),(R Z7751 u111 111),(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨Z711,(R (R Z4852 u78 78) u112 112),Z711,Z711⟩,⟨Z1471,(R (R Z5773 u106 106) u112 112),Z1471,Z1471⟩,⟨Z2407,Z6809,Z2407,Z2407⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3469,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z737,(R (R Z4908 u32 32) u96 96),Z737,Z737⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5838 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2461,(R Z6878 u111 111),Z2461,Z2461⟩⟩,⟨⟨(R u1 Z186 1),Z3719,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z967,(R Z5177 u112 112),Z967,Z967⟩,⟨Z1797,Z6178,Z1797,Z1797⟩,⟨(R u53 Z2731 53),Z7133,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4150 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1128,(R (R Z5515 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u104 Z2007 104),Z6430,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u57 Z2926 57),Z7419,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z621,Z4644,Z621,Z621⟩,⟨(R u90 Z1336 90),(R (R Z5642 u32 32) u96 96),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2318,Z6694,Z2318,Z2318⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3531,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z779 u32 32),(R (R Z4989 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1593,Z5994,Z1593,Z1593⟩,⟨Z2581,Z6934,Z2581,Z2581⟩⟩,⟨⟨Z250,Z3778,Z250,Z250⟩,⟨(R u68 Z1004 68),(R Z5261 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),Z6242,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),Z7191,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4372 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1166,(R Z5566 u112 112),Z1166,Z1166⟩,⟨(R u121 Z2121 121),Z6494,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2949 57),Z7456,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z653,(R Z4750 u78 78),Z653,Z653⟩,⟨Z1375,Z5685,Z1375,Z1375⟩,⟨Z2352,Z6743,Z2352,Z2352⟩,(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3586,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u65 Z845 65),Z5030,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),Z6050,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z7042,Z2645,Z2645⟩⟩,⟨⟨Z321,Z3837,Z321,Z321⟩,⟨(R u117 Z1062 117),(R (R Z5435 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z6298,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2786 117),Z7294,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z543,(R (R Z4448 u32 32) u96 96),Z543,Z543⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5602 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2207,Z6556,Z2207,Z2207⟩,⟨(R u57 Z3013 57),(R Z7602 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z669,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z669,Z669⟩,⟨(R u90 Z1423 90),Z5738,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2368,Z6780,Z2368,Z2368⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3649,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z913,(R (R Z5118 u32 32) u96 96),Z913,Z913⟩,⟨Z1744,Z6110,Z1744,Z1744⟩,⟨Z2700,Z7073,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z361 68),Z3882,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1108,Z5480,Z1108,Z1108⟩,⟨(R u104 Z1952 104),Z6362,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2845 117),(R Z7359 u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4528 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5622 u32 32) u96 96),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2248,(R Z6620 u111 111),Z2248,Z2248⟩,⟨Z3105,(R Z7779 u111 111),Z3105,Z3105⟩⟩,⟨⟨Z715,(R (R Z4865 u78 78) u106 106),Z715,Z715⟩,⟨Z1476,(R Z5787 u106 106),Z1476,Z1476⟩,⟨Z2411,(R Z6826 u111 111),Z2411,Z2411⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z745,Z4965,Z745,Z745⟩,⟨Z1566,Z5854,Z1566,Z1566⟩,⟨(R u64 Z2470 64),Z6892,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3733,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u4 Z973 4),Z5232,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1808,Z6200,Z1808,Z1808⟩,⟨(R u117 Z2737 117),Z7141,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4228 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1137,(R (R Z5520 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u104 Z2057 104),Z6442,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2931 121),(R Z7431 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z638,Z4674,Z638,Z638⟩,⟨(R u90 Z1340 90),(R (R Z5650 u32 32) u96 96),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2326,Z6719,Z2326,Z2326⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z783 u32 32),Z5004,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1597,Z6014,Z1597,Z1597⟩,⟨Z2600,Z6942,Z2600,Z2600⟩⟩,⟨⟨Z277,Z3787,Z277,Z277⟩,⟨(R u68 Z1012 68),Z5291,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),Z6256,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R Z7199 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z515,(R (R Z4422 u32 32) u96 96),Z515,Z515⟩,⟨Z1174,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1174,Z1174⟩,⟨(R u121 Z2128 121),Z6506,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2973 121),Z7470,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z657,(R (R (R Z4771 u32 32) u78 78) u96 96),Z657,Z657⟩,⟨(R Z1390 u123 123),(R Z5692 u112 112),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2356,Z6755,Z2356,Z2356⟩,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3594,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z859,(R Z5040 u112 112),Z859,Z859⟩,⟨Z1706,Z6066,Z1706,Z1706⟩,⟨(R Z2661 u123 123),Z7056,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z328,Z3861,Z328,Z328⟩,⟨(R u117 Z1069 117),(R (R Z5440 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z6312,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2817 53),Z7298,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4462 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u120 Z1215 120),(R (R Z5607 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2217,Z6581,Z2217,Z2217⟩,⟨(R u64 Z3069 64),(R Z7657 u111 111),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z676,(R (R (R Z4832 u32 32) u78 78) u96 96),Z676,Z676⟩,⟨(R u90 Z1435 90),(R (R Z5754 u106 106) u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6784,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,Z3373⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3675,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z940,(R (R Z5122 u32 32) u96 96),Z940,Z940⟩,⟨(R Z1762 u106 106),Z6130,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 Z2705 120),(R Z7079 u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z371 68),Z3886,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1116,Z5494,Z1116,Z1116⟩,⟨(R u104 Z1963 104),Z6382,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7373,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4570 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u121 Z1279 121),(R (R Z5627 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2267,Z6640,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7792,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z719,(R Z4873 u78 78),Z719,Z719⟩,⟨Z1496,Z5795,Z1496,Z1496⟩,⟨Z2415,Z6840,Z2415,Z2415⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z754 u111 111),(R (R Z4980 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1570,Z5958,Z1570,Z1570⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6907,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3739,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,Z6218,Z1816,Z1816⟩,⟨(R u117 Z2741 117),(R Z7155 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4320 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1156,(R (R Z5544 u106 106) u112 112),Z1156,Z1156⟩,⟨(R u120 (R u104 Z2066 104) 120),Z6462,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u121 Z2939 121),(R Z7441 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z644,Z4702,Z644,Z644⟩,⟨Z1349,Z5661,Z1349,Z1349⟩,⟨(R Z2344 u111 111),Z6733,(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3550,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z5014 u106 106) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R Z1601 u96 96),Z6022,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2607,Z6978,Z2607,Z2607⟩⟩,⟨⟨Z289,Z3803,Z289,Z289⟩,⟨Z1023,Z5420,Z1023,Z1023⟩,⟨(R u104 (R u68 Z1862 68) 104),Z6266,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2762 53),Z7244,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z526,(R (R Z4434 u32 32) u96 96),Z526,Z526⟩,⟨Z1178,(R (R Z5593 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2157,(R Z6522 u111 111),Z2157,Z2157⟩,⟨(R u121 (R u90 Z2979 90) 121),(R Z7483 u111 111),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨Z661,(R (R Z4806 u78 78) u112 112),Z661,Z661⟩,⟨Z1394,(R Z5718 u112 112),Z1394,Z1394⟩,⟨Z2360,Z6767,Z2360,Z2360⟩,Z3327⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3613,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z887,Z5049,Z887,Z887⟩,⟨Z1723,Z6082,Z1723,Z1723⟩,⟨Z2669,Z7061,Z2669,Z2669⟩⟩,⟨⟨Z333,Z3873,Z333,Z333⟩,⟨Z1090,Z5453,Z1090,Z1090⟩,⟨(R u117 Z1917 117),Z6322,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),Z7303,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4467 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1229 u96 96),(R (R (R Z5611 u32 32) u96 96) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z6589 u111 111),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3076,(R Z7702 u111 111),Z3076,Z3076⟩⟩,⟨⟨Z707,(R (R (R Z4837 u32 32) u78 78) u96 96),Z707,Z707⟩,⟨Z1450,(R Z5766 u106 106),Z1450,Z1450⟩,⟨Z2403,Z6789,Z2403,Z2403⟩,Z3382⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3684,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z947,(R Z5148 u106 106),Z947,Z947⟩,⟨Z1771,Z6150,Z1771,Z1771⟩,⟨Z2716,Z7109,Z2716,Z2716⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1120,Z5501,Z1120,Z1120⟩,⟨Z1968,Z6402,Z1968,Z1968⟩,⟨(R u120 (R u104 Z2901 104) 120),(R Z7392 u111 111),(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨Z595,Z4592,Z595,Z595⟩,⟨(R u90 Z1319 90),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R (R Z2290 u106 106) u112 112),Z6674,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7843 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z723,(R Z4881 u78 78),Z723,Z723⟩,⟨Z1500,Z5802,Z1500,Z1500⟩,⟨Z2419,Z6851,Z2419,Z2419⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z733,(R Z4896 u78 78),Z733,Z733⟩,⟨(R u90 Z1531 90),(R Z5822 u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u64 Z2457 64),(R Z6866 u111 111),(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z175,Z3713,Z175,Z175⟩,⟨Z961,Z5164,Z961,Z961⟩,⟨Z1789,Z6162,Z1789,Z1789⟩,⟨(R u53 Z2726 53),(R Z7125 u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4096 u112 112),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1125,(R (R Z5512 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z2001 u40 40),Z6416,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u57 Z2920 57),Z7407,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z615,Z4612,Z615,Z615⟩,⟨(R u90 Z1330 90),(R (R Z5638 u32 32) u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2299,(R Z6689 u111 111),Z2299,Z2299⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z759,(R (R Z4985 u32 32) u96 96),Z759,Z759⟩,⟨Z1590,Z5978,Z1590,Z1590⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6923,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z243,Z3759,Z243,Z243⟩,⟨(R u4 Z990 4),(R (R Z5244 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z6234,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2747 117),Z7184,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z462,Z4366,Z462,Z462⟩,⟨Z1162,Z5557,Z1162,Z1162⟩,⟨(R u57 Z2086 57),(R Z6482 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2944 121),(R Z7450 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4736 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1367,(R Z5670 u106 106),Z1367,Z1367⟩,⟨Z2349,Z6739,Z2349,Z2349⟩,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3582,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u1 Z814 1),Z5023,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z6042,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R Z7006 u111 111),Z2634,Z2634⟩⟩,⟨⟨Z306,Z3830,Z306,Z306⟩,⟨(R u117 Z1056 117),(R (R Z5432 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1879 53),(R Z6284 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7261,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z538,(R (R (R Z4443 u32 32) u96 96) u112 112),Z538,Z538⟩,⟨(R Z1203 u32 32),(R (R Z5599 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2194,Z6544,Z2194,Z2194⟩,⟨(R u57 Z3010 57),Z7584,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z666,(R Z4825 u78 78),Z666,Z666⟩,⟨(R Z1419 u32 32),Z5731,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2365,Z6774,Z2365,Z2365⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3642,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u90 Z901 90),(R (R Z5115 u32 32) u96 96),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1735,Z6094,Z1735,Z1735⟩,⟨(R u120 Z2697 120),Z7070,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u4 Z345 4),Z3879,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1104,(R Z5472 u106 106),Z1104,Z1104⟩,⟨Z1949,(R Z6340 u111 111),Z1949,Z1949⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7349,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z566 4),Z4510,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5617 u32 32) u96 96),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2242,Z6614,Z2242,Z2242⟩,⟨(R (R Z3101 u123 123) u128 128),Z7759,(R (R Z3101 u123 123) u128 128),(R (R Z3101 u123 123) u128 128)⟩⟩,⟨⟨Z712,(R Z4858 u78 78),Z712,Z712⟩,⟨Z1472,(R Z5776 u106 106),Z1472,Z1472⟩,⟨Z2408,Z6814,Z2408,Z2408⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3470,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z739,(R (R Z4924 u32 32) u96 96),Z739,Z739⟩,⟨Z1553,(R Z5842 u112 112),Z1553,Z1553⟩,⟨(R u64 Z2464 64),Z6886,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3721,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z968,(R (R Z5209 u32 32) u96 96),Z968,Z968⟩,⟨Z1802,Z6182,Z1802,Z1802⟩,⟨(R u53 Z2732 53),(R Z7134 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4182,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,(R (R Z5516 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u104 Z2010 104),Z6434,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u57 Z2927 57),Z7423,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z622,(R Z4656 u112 112),Z622,Z622⟩,⟨(R u90 Z1337 90),(R (R Z5644 u32 32) u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2319,(R Z6702 u111 111),Z2319,Z2319⟩,(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z780,(R (R Z4990 u32 32) u96 96),Z780,Z780⟩,⟨Z1594,Z5998,Z1594,Z1594⟩,⟨Z2582,Z6935,Z2582,Z2582⟩⟩,⟨⟨Z251,Z3780,Z251,Z251⟩,⟨(R u68 Z1006 68),Z5266,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),Z6246,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),Z7192,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z493,(R Z4382 u106 106),Z493,Z493⟩,⟨Z1167,Z5572,Z1167,Z1167⟩,⟨(R u121 Z2123 121),Z6498,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2951 57),Z7457,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z654,(R (R (R Z4755 u32 32) u78 78) u96 96),Z654,Z654⟩,⟨Z1381,Z5686,Z1381,Z1381⟩,⟨Z2353,Z6744,Z2353,Z2353⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3589,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u65 Z849 65),Z5034,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z6054,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7049,Z2649,Z2649⟩⟩,⟨⟨Z322,Z3839,Z322,Z322⟩,⟨(R u117 Z1064 117),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),Z6302,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),Z7295,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z544,(R (R Z4452 u32 32) u96 96),Z544,Z544⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5603 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2210,Z6564,Z2210,Z2210⟩,⟨(R u57 Z3014 57),(R Z7627 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z670,(R (R (R Z4829 u32 32) u78 78) u96 96),Z670,Z670⟩,⟨(R u90 Z1424 90),Z5740,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2382,Z6781,Z2382,Z2382⟩,Z3357⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3651,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z917,(R (R Z5119 u32 32) u96 96),Z917,Z917⟩,⟨Z1750,Z6114,Z1750,Z1750⟩,⟨Z2701,Z7075,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z365 68),Z3883,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1110,Z5485,Z1110,Z1110⟩,⟨(R u104 Z1954 104),Z6366,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u117 Z2846 117),Z7365,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4546,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 Z1274 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,Z6622,Z2250,Z2250⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7787,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z716,(R (R Z4866 u78 78) u106 106),Z716,Z716⟩,⟨Z1479,(R Z5788 u106 106),Z1479,Z1479⟩,⟨Z2412,Z6835,Z2412,Z2412⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z748,(R (R Z4966 u32 32) u96 96),Z748,Z748⟩,⟨Z1567,Z5861,Z1567,Z1567⟩,⟨(R u64 Z2473 64),Z6897,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3735,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u4 Z976 4),Z5233,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,Z6202,Z1813,Z1813⟩,⟨(R u117 Z2738 117),(R Z7142 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1146,(R Z5525 u112 112),Z1146,Z1146⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6450,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z2932 121),Z7435,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z639,Z4676,Z639,Z639⟩,⟨Z1341,(R (R Z5651 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2328,Z6722,Z2328,Z2328⟩,Z3211⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3546,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z784 u32 32),(R Z5005 u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1598,Z6016,Z1598,Z1598⟩,⟨Z2601,(R Z6943 u111 111),Z2601,Z2601⟩⟩,⟨⟨(R Z279 u78 78),Z3789,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u68 Z1013 68),(R Z5295 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z6258,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2759 53),Z7206,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z517,(R (R Z4426 u32 32) u96 96),Z517,Z517⟩,⟨Z1175,(R (R Z5589 u32 32) u96 96),Z1175,Z1175⟩,⟨(R Z2131 u106 106),Z6514,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2974 121),(R Z7471 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z658,(R Z4799 u78 78),Z658,Z658⟩,⟨(R Z1391 u123 123),(R (R Z5710 u106 106) u112 112),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2357,Z6760,Z2357,Z2357⟩,Z3317⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3595,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z864,(R Z5041 u112 112),Z864,Z864⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,⟨(R Z2665 u123 123),Z7057,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z329,Z3862,Z329,Z329⟩,⟨Z1070,(R (R Z5441 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u117 Z1911 117),Z6314,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2818 53),Z7299,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4464 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u120 Z1218 120),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2219,Z6582,Z2219,Z2219⟩,⟨(R u64 Z3070 64),(R Z7682 u111 111),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z677,(R (R (R Z4833 u32 32) u78 78) u96 96),Z677,Z677⟩,⟨(R u90 Z1436 90),(R Z5760 u106 106),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2398 u78 78) u112 112),Z6785,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3375⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3677,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z941,(R (R Z5124 u32 32) u96 96),Z941,Z941⟩,⟨(R Z1763 u106 106),Z6134,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2706,Z7095,Z2706,Z2706⟩⟩,⟨⟨(R u68 Z372 68),(R Z3976 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1117,Z5496,Z1117,Z1117⟩,⟨(R u104 Z1964 104),Z6386,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u120 Z2892 120),Z7379,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4582 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u121 Z1280 121),(R (R Z5629 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2276,(R Z6642 u111 111),Z2276,Z2276⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7809 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z720,(R Z4874 u78 78),Z720,Z720⟩,⟨Z1497,(R Z5796 u112 112),Z1497,Z1497⟩,⟨Z2416,Z6844,Z2416,Z2416⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z755 u111 111),(R (R (R Z4981 u32 32) u96 96) u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1571,Z5962,Z1571,Z1571⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6908,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3741,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u4 Z984 4),(R (R Z5238 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,Z6220,Z1817,Z1817⟩,⟨(R u117 Z2742 117),Z7163,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z436,(R Z4332 u106 106),Z436,Z436⟩,⟨Z1157,(R Z5550 u106 106),Z1157,Z1157⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6466,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z2940 121),Z7444,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z645,Z4704,Z645,Z645⟩,⟨Z1353,(R Z5663 u106 106),Z1353,Z1353⟩,⟨(R Z2345 u111 111),Z6735,(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3574,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5019 u106 106),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R Z1602 u96 96),Z6030,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2608,(R Z6979 u111 111),Z2608,Z2608⟩⟩,⟨⟨Z301,Z3806,Z301,Z301⟩,⟨(R u53 Z1027 53),Z5422,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z6274,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2763 53),Z7248,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z529,(R (R Z4438 u32 32) u96 96),Z529,Z529⟩,⟨Z1179,(R (R Z5595 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2159,(R Z6524 u111 111),Z2159,Z2159⟩,⟨(R u121 (R u90 Z2981 90) 121),Z7535,(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨Z662,(R Z4811 u78 78),Z662,Z662⟩,⟨(R (R Z1415 u26 26) u32 32),Z5719,(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2361,Z6768,Z2361,Z2361⟩,Z3331⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3620,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z888 u26 26),Z5050,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1724,Z6086,Z1724,Z1724⟩,⟨Z2680,Z7063,Z2680,Z2680⟩⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,⟨Z1093,Z5456,Z1093,Z1093⟩,⟨Z1924,Z6330,Z1924,Z1924⟩,⟨(R u53 Z2822 53),(R Z7304 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4468 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1235,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1235,Z1235⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z6590 u111 111),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3092,(R Z7727 u111 111),Z3092,Z3092⟩⟩,⟨⟨Z708,(R Z4841 u78 78),Z708,Z708⟩,⟨Z1458,(R (R Z5768 u106 106) u112 112),Z1458,Z1458⟩,⟨Z2404,(R Z6790 u111 111),Z2404,Z2404⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3686,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z950,(R Z5154 u106 106),Z950,Z950⟩,⟨Z1773,Z6154,Z1773,Z1773⟩,⟨(R u53 Z2721 53),Z7114,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4016 u78 78),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1121,Z5506,Z1121,Z1121⟩,⟨Z1975,Z6406,Z1975,Z1975⟩,⟨(R u120 (R u104 Z2904 104) 120),Z7393,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨Z599,(R Z4593 u112 112),Z599,Z599⟩,⟨(R u90 Z1325 90),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6676,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3158,(R Z7849 u111 111),Z3158,Z3158⟩⟩,⟨⟨Z724,(R Z4882 u78 78),Z724,Z724⟩,⟨Z1508,Z5804,Z1508,Z1508⟩,⟨Z2420,Z6852,Z2420,Z2420⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3462,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z734,(R Z4901 u78 78),Z734,Z734⟩,⟨(R u90 Z1533 90),Z5823,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2458,Z6874,Z2458,Z2458⟩⟩,⟨⟨(R u1 Z176 1),Z3715,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z964,Z5171,Z964,Z964⟩,⟨Z1790,Z6170,Z1790,Z1790⟩,⟨(R u53 Z2728 53),Z7128,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4138 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1126,(R (R Z5513 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2003,Z6418,Z2003,Z2003⟩,⟨(R u57 Z2921 57),Z7411,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z619,(R Z4624 u112 112),Z619,Z619⟩,⟨(R u90 Z1331 90),(R (R Z5640 u32 32) u96 96),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2306,(R Z6690 u111 111),Z2306,Z2306⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3527,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z760,(R (R Z4986 u32 32) u96 96),Z760,Z760⟩,⟨Z1591,Z5982,Z1591,Z1591⟩,⟨Z2560,Z6928,Z2560,Z2560⟩⟩,⟨⟨Z248,Z3763,Z248,Z248⟩,⟨(R u68 Z999 68),(R (R Z5245 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),Z6236,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R Z7185 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z464 u26 26),Z4368,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1163,(R Z5559 u112 112),Z1163,Z1163⟩,⟨(R u57 Z2089 57),(R Z6484 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u121 Z2945 121) u123 123),Z7453,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4737 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1372,Z5677,Z1372,Z1372⟩,⟨Z2350,Z6740,Z2350,Z2350⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3583,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z840 65),Z5028,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z6044,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,(R Z7031 u111 111),Z2635,Z2635⟩⟩,⟨⟨Z310,Z3833,Z310,Z310⟩,⟨(R u117 Z1058 117),(R (R (R Z5433 u32 32) u96 96) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1885 53),Z6286,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2784 117),(R Z7262 u111 111),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z540,(R (R (R Z4444 u32 32) u96 96) u112 112),Z540,Z540⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z5600 u32 32) u96 96),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2196,Z6550,Z2196,Z2196⟩,⟨(R u57 Z3011 57),Z7600,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z667,(R (R (R Z4826 u32 32) u78 78) u96 96),Z667,Z667⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5736 u112 112),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2366,Z6775,Z2366,Z2366⟩,Z3352⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3644,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u90 Z905 90),(R (R Z5116 u32 32) u96 96),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1736,Z6102,Z1736,Z1736⟩,⟨(R u120 Z2698 120),Z7071,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3880,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1105,Z5476,Z1105,Z1105⟩,⟨(R Z1950 u40 40),Z6342,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u117 Z2843 117),Z7353,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4512,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2243,Z6616,Z2243,Z2243⟩,⟨(R Z3102 u123 123),(R Z7763 u111 111),(R Z3102 u123 123),(R Z3102 u123 123)⟩⟩,⟨⟨Z713,(R (R Z4860 u78 78) u106 106),Z713,Z713⟩,⟨Z1473,(R Z5777 u106 106),Z1473,Z1473⟩,⟨Z2409,Z6820,Z2409,Z2409⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3471,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z742,(R Z4930 u112 112),Z742,Z742⟩,⟨Z1564,(R Z5851 u112 112),Z1564,Z1564⟩,⟨(R u64 Z2466 64),Z6888,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3722,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z969,Z5217,Z969,Z969⟩,⟨Z1803,Z6186,Z1803,Z1803⟩,⟨(R u53 Z2735 53),Z7137,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4202 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1134,(R (R Z5518 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u104 Z2013 104),Z6436,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u57 Z2928 57),Z7425,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z623,(R Z4666 u112 112),Z623,Z623⟩,⟨(R u90 Z1338 90),(R (R Z5645 u32 32) u96 96),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2320,Z6716,Z2320,Z2320⟩,(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3540,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z781 u32 32),(R Z4995 u112 112),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1595,Z6002,Z1595,Z1595⟩,⟨Z2585,Z6936,Z2585,Z2585⟩⟩,⟨⟨(R Z275 u78 78),Z3782,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u68 Z1008 68),(R Z5278 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z6250,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2752 117),Z7193,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z512,Z4414,Z512,Z512⟩,⟨Z1169,Z5584,Z1169,Z1169⟩,⟨(R u121 Z2125 121),Z6500,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2952 57),(R Z7458 u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z655,(R (R Z4758 u78 78) u106 106),Z655,Z655⟩,⟨Z1384,(R Z5688 u112 112),Z1384,Z1384⟩,⟨Z2354,(R Z6745 u111 111),Z2354,Z2354⟩,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3591,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z851 65),Z5035,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),Z6058,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7053,Z2658,Z2658⟩⟩,⟨⟨Z323,Z3840,Z323,Z323⟩,⟨(R u117 Z1065 117),(R (R Z5437 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),Z6306,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2788 117),Z7296,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z545,(R (R Z4458 u32 32) u96 96),Z545,Z545⟩,⟨Z1211,(R (R Z5605 u32 32) u96 96),Z1211,Z1211⟩,⟨Z2212,Z6570,Z2212,Z2212⟩,⟨(R u57 Z3015 57),Z7655,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z671,(R (R (R Z4830 u32 32) u78 78) u96 96),Z671,Z671⟩,⟨Z1429,Z5741,Z1429,Z1429⟩,⟨(R (R Z2395 u106 106) u112 112),Z6782,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3359⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3671,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z935,(R (R (R Z5120 u32 32) u96 96) u112 112),Z935,Z935⟩,⟨(R Z1760 u106 106),Z6118,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u120 Z2703 120),Z7077,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3884,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1113,Z5487,Z1113,Z1113⟩,⟨(R u104 Z1961 104),Z6370,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2847 117),Z7366,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4558 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 Z1276 121),(R (R Z5624 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z6634,Z2254,Z2254⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7788 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z717,(R Z4868 u78 78),Z717,Z717⟩,⟨Z1481,(R Z5789 u112 112),Z1481,Z1481⟩,⟨Z2413,(R Z6836 u111 111),Z2413,Z2413⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z752,Z4978,Z752,Z752⟩,⟨Z1568,Z5923,Z1568,Z1568⟩,⟨(R Z2476 u40 40),Z6901,(R Z2476 u40 40),(R Z2476 u40 40)⟩⟩,⟨⟨(R u65 Z213 65),Z3737,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u4 Z978 4),Z5234,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,Z6206,Z1814,Z1814⟩,⟨(R u117 Z2739 117),Z7148,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4248,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1151,Z5539,Z1151,Z1151⟩,⟨(R u104 Z2060 104),Z6454,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u121 Z2933 121),Z7439,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z640,Z4690,Z640,Z640⟩,⟨Z1346,(R (R Z5652 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2330,Z6727,Z2330,Z2330⟩,(R u64 Z3216 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3547,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z805 u78 78) u96 96),Z5011,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1599,(R Z6018 u111 111),Z1599,Z1599⟩,⟨Z2602,Z6967,Z2602,Z2602⟩⟩,⟨⟨(R Z280 u78 78),Z3799,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u68 Z1015 68),(R Z5297 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),Z6260,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),Z7223,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z518,(R (R (R Z4430 u32 32) u96 96) u106 106),Z518,Z518⟩,⟨Z1176,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1176,Z1176⟩,⟨Z2151,Z6518,Z2151,Z2151⟩,⟨(R u121 (R u90 Z2976 90) 121),Z7479,(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨Z659,(R (R (R Z4800 u32 32) u78 78) u96 96),Z659,Z659⟩,⟨(R Z1392 u123 123),(R Z5715 u106 106),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2358,Z6764,Z2358,Z2358⟩,Z3319⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3596,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z877,Z5042,Z877,Z877⟩,⟨Z1715,Z6070,Z1715,Z1715⟩,⟨Z2666,Z7058,Z2666,Z2666⟩⟩,⟨⟨Z330,Z3866,Z330,Z330⟩,⟨Z1076,(R (R Z5442 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z6316,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2819 53),Z7300,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4465 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u120 Z1221 120),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2224,Z6586,Z2224,Z2224⟩,⟨(R u64 Z3071 64),Z7700,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z705,(R (R (R Z4835 u32 32) u78 78) u96 96),Z705,Z705⟩,⟨(R Z1445 u96 96),(R (R Z5761 u106 106) u112 112),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z6786,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3376⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3682,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z942,(R (R Z5125 u32 32) u96 96),Z942,Z942⟩,⟨(R Z1764 u106 106),Z6138,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u120 Z2709 120),Z7098,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z3994 u78 78),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1118,Z5498,Z1118,Z1118⟩,⟨(R u104 Z1965 104),Z6388,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7388,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4584 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u90 Z1315 90),(R (R Z5630 u32 32) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2278,(R Z6644 u111 111),Z2278,Z2278⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7812 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z721,(R Z4875 u78 78),Z721,Z721⟩,⟨Z1498,(R Z5800 u112 112),Z1498,Z1498⟩,⟨Z2417,(R Z6845 u111 111),Z2417,Z2417⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z756 u111 111),(R (R Z4982 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1572,Z5966,Z1572,Z1572⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6913,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z225,Z3750,Z225,Z225⟩,⟨(R u4 Z986 4),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,(R Z6222 u111 111),Z1818,Z1818⟩,⟨(R u117 Z2743 117),(R Z7167 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z440,(R Z4344 u112 112),Z440,Z440⟩,⟨Z1158,Z5551,Z1158,Z1158⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6474,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z2941 121),Z7445,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4730,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1358,(R Z5664 u106 106),Z1358,Z1358⟩,⟨Z2346,Z6736,Z2346,Z2346⟩,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3575,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z5020 u106 106),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1603 u96 96),Z6034,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2611,(R Z6998 u111 111),Z2611,Z2611⟩⟩,⟨⟨Z302,Z3808,Z302,Z302⟩,⟨(R u53 Z1032 53),Z5428,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1864 68),Z6278,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7253,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z531,(R (R Z4440 u32 32) u96 96),Z531,Z531⟩,⟨Z1180,(R (R Z5596 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2161,Z6526,Z2161,Z2161⟩,⟨(R u57 Z3000 57),(R Z7561 u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z663,(R Z4812 u78 78),Z663,Z663⟩,⟨(R (R Z1416 u26 26) u32 32),Z5723,(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2362,Z6769,Z2362,Z2362⟩,Z3333⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3633,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z890 u26 26),(R (R Z5089 u32 32) u96 96),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1726,Z6088,Z1726,Z1726⟩,⟨(R Z2692 u56 56),Z7064,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u4 Z335 4),Z3876,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1100,Z5463,Z1100,Z1100⟩,⟨(R Z1945 u40 40),Z6334,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7316,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4474 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u57 Z1248 57),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2239 u123 123),Z6594,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3098,Z7737,Z3098,Z3098⟩⟩,⟨⟨Z709,(R (R Z4842 u78 78) u112 112),Z709,Z709⟩,⟨Z1469,(R (R Z5769 u106 106) u112 112),Z1469,Z1469⟩,⟨Z2405,Z6802,Z2405,Z2405⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3707,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z954,Z5157,Z954,Z954⟩,⟨Z1782,Z6156,Z1782,Z1782⟩,⟨(R u53 Z2722 53),(R Z7115 u111 111),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z387,(R Z4046 u78 78),Z387,Z387⟩,⟨Z1122,(R (R Z5509 u32 32) u96 96),Z1122,Z1122⟩,⟨Z1977,Z6410,Z1977,Z1977⟩,⟨(R (R u120 Z2907 120) u128 128),Z7399,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨Z602,(R Z4596 u112 112),Z602,Z602⟩,⟨(R u90 Z1326 90),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2293 u112 112),(R Z6677 u111 111),(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R u64 Z3171 64)⟩,⟨⟨Z725,(R (R Z4883 u78 78) u112 112),Z725,Z725⟩,⟨Z1509,Z5815,Z1509,Z1509⟩,⟨Z2421,(R Z6853 u111 111),Z2421,Z2421⟩,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z736,(R Z4902 u78 78),Z736,Z736⟩,⟨(R u90 Z1544 90),Z5837,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u64 Z2460 64),(R Z6875 u111 111),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3718,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z966,(R Z5173 u112 112),Z966,Z966⟩,⟨Z1791,Z6174,Z1791,Z1791⟩,⟨(R u53 Z2729 53),Z7129,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4140 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1127,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1127,Z1127⟩,⟨(R u104 Z2004 104),Z6422,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u57 Z2922 57),Z7414,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z620,Z4642,Z620,Z620⟩,⟨(R u90 Z1335 90),(R (R Z5641 u32 32) u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2316,(R Z6692 u111 111),Z2316,Z2316⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3530,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z762,(R (R Z4988 u32 32) u96 96),Z762,Z762⟩,⟨Z1592,Z5990,Z1592,Z1592⟩,⟨Z2576,(R Z6929 u111 111),Z2576,Z2576⟩⟩,⟨⟨Z249,Z3775,Z249,Z249⟩,⟨(R u68 Z1002 68),(R (R Z5246 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),Z6238,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z7190,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4370 u32 32) u96 96),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1164,Z5565,Z1164,Z1164⟩,⟨(R u57 Z2095 57),Z6486,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2948 57),Z7454,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z651,(R (R (R Z4738 u32 32) u78 78) u96 96),Z651,Z651⟩,⟨Z1373,(R Z5680 u112 112),Z1373,Z1373⟩,⟨Z2351,Z6741,Z2351,Z2351⟩,(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3585,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u65 Z843 65),(R Z5029 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z6046,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z7038,Z2639,Z2639⟩⟩,⟨⟨Z315,Z3835,Z315,Z315⟩,⟨(R u117 Z1059 117),(R (R Z5434 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1891 53),Z6294,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2785 117),(R Z7287 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z541,(R (R Z4446 u32 32) u96 96),Z541,Z541⟩,⟨(R Z1205 u56 56),(R (R (R Z5601 u32 32) u96 96) u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2198,Z6554,Z2198,Z2198⟩,⟨(R u57 Z3012 57),Z7601,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z668,(R (R (R Z4827 u32 32) u78 78) u96 96),Z668,Z668⟩,⟨(R u90 Z1422 90),(R Z5737 u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2367,(R Z6776 u111 111),Z2367,Z2367⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3647,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u90 Z908 90),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1738,Z6106,Z1738,Z1738⟩,⟨(R u120 Z2699 120),Z7072,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u4 Z351 4),Z3881,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1107,Z5479,Z1107,Z1107⟩,⟨(R u104 Z1951 104),Z6350,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u117 Z2844 117),Z7358,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4520,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5620 u32 32) u96 96),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2245,(R Z6618 u111 111),Z2245,Z2245⟩,⟨(R (R Z3103 u123 123) u128 128),Z7772,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨Z714,(R (R (R Z4861 u78 78) u106 106) u112 112),Z714,Z714⟩,⟨Z1475,(R Z5786 u106 106),Z1475,Z1475⟩,⟨Z2410,Z6825,Z2410,Z2410⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z743,(R (R Z4953 u32 32) u96 96),Z743,Z743⟩,⟨Z1565,(R Z5852 u112 112),Z1565,Z1565⟩,⟨Z2467,Z6889,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z207 65),Z3729,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z970,(R (R Z5222 u32 32) u96 96),Z970,Z970⟩,⟨Z1805,Z6194,Z1805,Z1805⟩,⟨(R u53 Z2736 53),Z7140,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4204 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1135,(R (R Z5519 u32 32) u96 96),Z1135,Z1135⟩,⟨(R Z2029 u111 111),(R Z6438 u111 111),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2929 57),Z7430,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z637,(R Z4668 u112 112),Z637,Z637⟩,⟨(R u90 Z1339 90),(R (R Z5646 u32 32) u96 96),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2321,Z6718,Z2321,Z2321⟩,(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3542,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z782 u32 32),Z5003,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1596,Z6010,Z1596,Z1596⟩,⟨Z2599,Z6937,Z2599,Z2599⟩⟩,⟨⟨(R Z276 u78 78),Z3786,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u68 Z1010 68),(R Z5285 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),Z6254,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,Z7198,Z2753,Z2753⟩⟩,⟨⟨Z514,Z4416,Z514,Z514⟩,⟨Z1172,(R (R Z5587 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u121 Z2126 121),Z6502,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2954 57),Z7459,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z656,(R Z4769 u78 78),Z656,Z656⟩,⟨(R Z1389 u123 123),(R Z5691 u112 112),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2355,Z6749,Z2355,Z2355⟩,(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3593,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u65 Z854 65),(R Z5036 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),Z6062,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u123 123),Z7055,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z327,Z3854,Z327,Z327⟩,⟨(R u117 Z1067 117),(R (R Z5438 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z6310,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),Z7297,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z546,(R (R Z4460 u32 32) u96 96),Z546,Z546⟩,⟨(R u120 Z1212 120),(R (R Z5606 u32 32) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2215,Z6574,Z2215,Z2215⟩,⟨Z3052,Z7656,Z3052,Z3052⟩⟩,⟨⟨Z672,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z672,Z672⟩,⟨Z1430,Z5745,Z1430,Z1430⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6783,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3674,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z938,(R (R Z5121 u32 32) u96 96),Z938,Z938⟩,⟨Z1761,Z6122,Z1761,Z1761⟩,⟨(R u120 Z2704 120),Z7078,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3885,(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1114,(R Z5488 u112 112),Z1114,Z1114⟩,⟨(R u104 Z1962 104),Z6374,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2848 117),(R Z7367 u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4562 u106 106) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u121 Z1277 121),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2264,Z6638,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7791 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z718,(R (R Z4869 u78 78) u112 112),Z718,Z718⟩,⟨Z1495,Z5794,Z1495,Z1495⟩,⟨Z2414,Z6839,Z2414,Z2414⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z753 u111 111),(R (R Z4979 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1569,Z5954,Z1569,Z1569⟩,⟨Z2507,Z6902,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z214 65),Z3738,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u4 Z980 4),(R (R Z5236 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,Z6214,Z1815,Z1815⟩,⟨(R u117 Z2740 117),Z7154,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4318 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1155,Z5540,Z1155,Z1155⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6460,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2934 121),Z7440,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z641,Z4692,Z641,Z641⟩,⟨Z1347,(R Z5656 u112 112),Z1347,Z1347⟩,⟨(R Z2342 u111 111),Z6732,(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u64 Z3218 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3548,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z806 u78 78) u112 112),(R Z5013 u106 106),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R Z1600 u96 96),(R Z6020 u111 111),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2606,(R Z6968 u111 111),Z2606,Z2606⟩⟩,⟨⟨Z281,Z3801,Z281,Z281⟩,⟨(R u68 Z1016 68),(R (R Z5418 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),Z6262,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),Z7229,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z525,(R (R (R Z4432 u32 32) u96 96) u106 106),Z525,Z525⟩,⟨Z1177,(R (R Z5592 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2154,Z6520,Z2154,Z2154⟩,⟨(R u121 Z2977 121),(R Z7480 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z660,(R Z4804 u78 78),Z660,Z660⟩,⟨(R Z1393 u123 123),Z5717,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2359,Z6766,Z2359,Z2359⟩,Z3323⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3611,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z885 u26 26),Z5044,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1720,Z6074,Z1720,Z1720⟩,⟨Z2668,Z7059,Z2668,Z2668⟩⟩,⟨⟨Z332,Z3868,Z332,Z332⟩,⟨Z1088,(R Z5447 u112 112),Z1088,Z1088⟩,⟨(R u117 Z1914 117),Z6318,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2820 53),Z7302,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4466 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u120 Z1224 120),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2230,Z6588,Z2230,Z2230⟩,⟨Z3072,Z7701,Z3072,Z3072⟩⟩,⟨⟨Z706,(R (R (R Z4836 u32 32) u78 78) u96 96),Z706,Z706⟩,⟨Z1447,(R Z5762 u106 106),Z1447,Z1447⟩,⟨Z2402,Z6788,Z2402,Z2402⟩,Z3378⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3683,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z944,(R (R Z5126 u32 32) u96 96),Z944,Z944⟩,⟨Z1765,Z6142,Z1765,Z1765⟩,⟨(R u120 Z2710 120),Z7103,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1119,Z5500,Z1119,Z1119⟩,⟨(R u104 Z1966 104),(R Z6390 u111 111),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z7389 u111 111),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4586 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u90 Z1317 90),(R (R Z5631 u32 32) u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6646,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7827 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z722,(R (R Z4876 u78 78) u112 112),Z722,Z722⟩,⟨Z1499,(R Z5801 u112 112),Z1499,Z1499⟩,⟨Z2418,Z6848,Z2418,Z2418⟩,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z757 u111 111),(R (R Z4983 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1573,Z5970,Z1573,Z1573⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6914 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z228,Z3754,Z228,Z228⟩,⟨(R u4 Z987 4),(R (R Z5241 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1822 4),(R Z6224 u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z7173,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z453,Z4352,Z453,Z453⟩,⟨Z1160,(R Z5552 u112 112),Z1160,Z1160⟩,⟨(R (R u104 Z2078 104) u112 112),Z6478,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u121 Z2942 121),Z7448,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z647 u78 78),Z4732,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1360,(R (R Z5665 u106 106) u112 112),Z1360,Z1360⟩,⟨(R Z2347 u111 111),Z6737,(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3237⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3578,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z5021,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1604 u96 96),Z6038,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2613,Z7004,Z2613,Z2613⟩⟩,⟨⟨Z303,Z3809,Z303,Z303⟩,⟨(R u53 Z1038 53),Z5429,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,Z6280,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7254 u111 111),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z532,(R (R (R Z4441 u32 32) u96 96) u112 112),Z532,Z532⟩,⟨Z1181,(R (R Z5597 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2162,Z6534,Z2162,Z2162⟩,⟨(R u57 Z3002 57),Z7574,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z664,(R (R (R Z4813 u32 32) u78 78) u96 96),Z664,Z664⟩,⟨(R (R Z1417 u26 26) u32 32),Z5724,(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨Z2363,Z6770,Z2363,Z2363⟩,Z3337⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3637,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u90 Z895 90),(R Z5095 u112 112),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1729,(R Z6090 u111 111),Z1729,Z1729⟩,⟨(R u120 Z2693 120),(R Z7065 u111 111),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z339 4),Z3877,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1101,(R (R Z5466 u106 106) u112 112),Z1101,Z1101⟩,⟨(R Z1946 u40 40),Z6336,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7328,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4486 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u57 Z1253 57),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2240 u111 111) u123 123),Z6602,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨(R (R Z3099 u123 123) u128 128),(R Z7738 u111 111),(R (R Z3099 u123 123) u128 128),(R (R Z3099 u123 123) u128 128)⟩⟩,⟨⟨Z710,(R Z4851 u78 78),Z710,Z710⟩,⟨Z1470,(R (R Z5772 u106 106) u112 112),Z1470,Z1470⟩,⟨Z2406,Z6806,Z2406,Z2406⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3710,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z956,(R Z5158 u112 112),Z956,Z956⟩,⟨Z1787,(R Z6158 u111 111),Z1787,Z1787⟩,⟨(R u53 Z2724 53),Z7123,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4048 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1123,(R (R Z5510 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1995,Z6412,Z1995,Z1995⟩,⟨(R u57 Z2916 57),Z7400,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z603,Z4600,Z603,Z603⟩,⟨(R u90 Z1327 90),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6678 u111 111),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,(R u64 Z3173 64)⟩,⟨⟨Z729,(R (R Z4887 u78 78) u112 112),Z729,Z729⟩,⟨Z1510,Z5816,Z1510,Z1510⟩,⟨Z2423,Z6859,Z2423,Z2423⟩,Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29073 ok29073)
