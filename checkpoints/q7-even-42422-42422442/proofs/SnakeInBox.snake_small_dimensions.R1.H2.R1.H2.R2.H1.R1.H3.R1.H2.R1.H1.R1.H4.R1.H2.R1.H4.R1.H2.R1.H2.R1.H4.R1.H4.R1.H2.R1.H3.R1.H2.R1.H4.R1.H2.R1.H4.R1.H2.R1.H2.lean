import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s17170 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123151745122344) (lf 155653) (lf 155653)) (node (lf 16443220133) (lf 747687708834709540) (lf 16443220133) (lf 16443220133)) (lf 1843421) (lf 3547567)) (node (node (lf 1243006692703223812) (lf 8264979114614571089974) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16980091067) (lf 1044942876427747396) (lf 16980091067) (lf 16980091067)) (lf 66527500509225) (lf 878304192119652376)) (node (node (lf 86441664369572064459407374) (lf 9298276015816687157320) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259970569) (lf 8560081977201117233194) (lf 57729259970569) (lf 57729259970569)) (lf 16980549875) (lf 878307492936286266)) (node (node (lf 89462576903014139050622984) (lf 8707610875103090622472) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9003002017000365523092) (lf 16779165886) (lf 864774695634173976))) (node (node (node (lf 9597689991) (lf 1116998268757737512) (lf 9597689991) (lf 9597689991)) (node (lf 101717107859607) (lf 828753601639153702) (lf 101717107859607) (lf 101717107859607)) (lf 942187) (lf 3457359)) (node (node (lf 10268893331) (lf 9150539923744552026166) (lf 10268893331) (lf 10268893331)) (node (lf 106115691405471) (lf 6936741473815424745508) (lf 106115691405471) (lf 106115691405471)) (lf 15906726059) (lf 878304192522305566)) (node (node (lf 15100813465) (lf 93469226459178) (lf 15100813465) (lf 15100813465)) (node (lf 1663051) (lf 6936804530807277813808) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 927848738507571264)) (node (node (lf 59927477723173) (lf 7231979435594699227144) (lf 59927477723173) (lf 59927477723173)) (lf 1630359) (lf 3211529) (lf 8265006119719660945432))) (node (node (node (lf 109961364447366) (lf 1008908577555300396) (lf 109961364447366) (lf 109961364447366)) (node (lf 66524279021593) (lf 1044928582776586282) (lf 66524279021593) (lf 66524279021593)) (lf 7315726437) (lf 3440993)) (node (node (lf 101715094462613) (lf 8265069188806141919290) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115691421881) (lf 7231970443788607258660) (lf 106115691421881) (lf 106115691421881)) (lf 1958119) (lf 105564055535656)) (node (node (lf 10773348923200854310916) (lf 950367286131720252) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1071971074416656582) (lf 8707709980683172020280) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1121531563521933496) (lf 1008916280780783688)) (node (node (lf 7449403407) (lf 6936714440123032567822) (lf 7449403407) (lf 7449403407)) (lf 14564368537) (lf 3490079) (lf 1134993975837786142))) (node (node (node (lf 1319049) (lf 113254932774956) (lf 1319049) (lf 1319049)) (node (lf 94905178124558541550665770) (lf 1044932980823097394) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15906676901) (lf 3277173)) (node (node (lf 1319067) (lf 8265069192104676802624) (lf 1319067) (lf 1319067)) (node (lf 46734412161093) (lf 6936768496512700645414) (lf 46734412161093) (lf 46734412161093)) (lf 7986913395) (lf 123156241842220)) (node (node (lf 31339370061863) (lf 936836692550746120) (lf 31339370061863) (lf 31339370061863)) (lf 1843409) (lf 8389615677) (lf 1135030262339436640)) (node (node (lf 12550824083) (lf 8707709957593427836942) (lf 12550824083) (lf 12550824083)) (lf 2056413) (lf 3309875) (lf 7822284265248361283614)))) (node (node (node (node (lf 1335431) (lf 900819985864507432) (lf 1335431) (lf 1335431)) (node (lf 1098981675520901284) (lf 828752502127525924) (lf 1098981675520901284) (lf 1098981675520901284)) (lf 794719) (lf 3260741)) (node (node (lf 10268876947) (lf 864791189114060854) (lf 10268876947) (lf 10268876947)) (node (lf 2072765) (lf 1062977066146562152) (lf 2072765) (lf 2072765)) (lf 13282196222757367775272) (lf 107212584878104)) (node (node (lf 855771900802154638) (lf 9150593980134220103758) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 99135754527527676485861384) (lf 8707691958588081111082) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136905641205973) (lf 927848738104918074)) (node (node (lf 15704875170) (lf 7010528434717234380808) (lf 15704875170) (lf 15704875170)) (lf 974919) (lf 8389599297) (lf 1134990677302935576))) (node (node (node (lf 13356032135) (lf 1008916274136809512) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 936839992696242214) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1990885) (lf 3375445)) (node (node (lf 10671546515) (lf 9298276005921082507318) (lf 10671546515) (lf 10671546515)) (node (lf 12819325111) (lf 8560054952304818077732) (lf 12819325111) (lf 12819325111)) (lf 16846250155) (lf 927848736225869854)) (node (node (lf 12953329817) (lf 129756533358700) (lf 12953329817) (lf 12953329817)) (node (lf 59928820162629) (lf 8560118009296671146032) (lf 59928820162629) (lf 59928820162629)) (lf 2023655) (lf 1008911880586788928)) (node (node (lf 4228259883) (lf 720657313769357326) (lf 4228259883) (lf 4228259883)) (lf 6510288981) (lf 3195157) (lf 8265042148516679974936))) (node (node (node (lf 5301854223) (lf 105558217064492) (lf 5301854223) (lf 5301854223)) (node (lf 136902151184567) (lf 801737501433020464) (lf 136902151184567) (lf 136902151184567)) (lf 7852630117) (lf 3195235)) (node (node (lf 7969822190145161576596) (lf 9298167921729048674362) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7121298999747529801888) (lf 8781496945983028166692) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16040960209) (lf 123156241842216)) (node (node (lf 3691307015) (lf 1062965523690389572) (lf 3691307015) (lf 3691307015)) (node (lf 1071970524325265550) (lf 8781695117560772362300) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1121530463204868280) (lf 113262784528460)) (node (node (lf 11142328850567259275278) (lf 8781397854696597929998) (lf 11142328850567259275278) (lf 11142328850567259275278)) (lf 16711885001) (lf 3260709) (lf 1116979577059901470))) (node (node (node (lf 1712289) (lf 138546787221548) (lf 1712289) (lf 1712289)) (node (lf 138001528610987) (lf 936849888300892216) (lf 138001528610987) (lf 138001528610987)) (lf 9003074085041038983332) (lf 3375481)) (node (node (lf 1319061) (lf 9150539929242110165056) (lf 1319061) (lf 1319061)) (node (lf 116561655931074) (lf 7674674288259443916838) (lf 116561655931074) (lf 116561655931074)) (lf 9224480056519836713138) (lf 138549404860460)) (node (node (lf 57728185999399) (lf 6125057697579801018376) (lf 57728185999399) (lf 57728185999399)) (lf 1990867) (lf 68727329366077) (lf 6715326495137909162008)) (node (node (lf 12416606373) (lf 747685509006147604) (lf 12416606373) (lf 12416606373)) (lf 2056395) (lf 3506487) (lf 8265042151815214858270)))) (node (node (node (node (lf 1409359877) (lf 864793387331960872) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 936838893184614436) (lf 1499191) (lf 1499191)) (lf 12986944728738600517712) (lf 3424585)) (node (node (lf 14295441557) (lf 9150449851752004452406) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244511) (lf 6494001601647080685604) (lf 35738356244511) (lf 35738356244511)) (lf 15638241481) (lf 1116999920173121560)) (node (node (lf 12953329823) (lf 9298276029010826690656) (lf 12953329823) (lf 12953329823)) (node (lf 128106595131529) (lf 8560136020396645777450) (lf 128106595131529) (lf 128106595131529)) (lf 16980549845) (lf 1116999922454822970)) (node (node (lf 33538393350187) (lf 8560081958509419560968) (lf 33538393350187) (lf 33538393350187)) (lf 1777875) (lf 3187075) (lf 9297978751853001097240))) (node (node (node (lf 40134926082057) (lf 1135043453861691432) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737953558553) (lf 1098969579281874982) (lf 35737953558553) (lf 35737953558553)) (lf 1892547) (lf 3359063)) (node (node (lf 12282159239) (lf 7822284280641524072506) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 7010555471708161441828) (lf 1581121) (lf 1581121)) (lf 13429788191944845590604) (lf 1134996726899245086)) (node (node (lf 352291) (lf 950356289807319082) (lf 352291) (lf 352291)) (node (lf 12249124504285802504260) (lf 7674692308155511570480) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 8121131113) (lf 1116999922857476160)) (node (node (lf 3288653839) (lf 828750301896310798) (lf 3288653839) (lf 3288653839)) (lf 6510288969) (lf 3408153) (lf 8265096191712208519192))) (node (node (node (lf 1171593) (lf 1116998268757737516) (lf 1171593) (lf 1171593)) (node (lf 16711622809) (lf 882802294725836848) (lf 16711622809) (lf 16711622809)) (lf 7852564517) (lf 3342697)) (node (node (lf 1269787) (lf 7822320312737077985344) (lf 1269787) (lf 1269787)) (node (lf 869299194036617376) (lf 6494019617145101828134) (lf 869299194036617376) (lf 869299194036617376)) (lf 15906709681) (lf 100066497314860)) (node (node (lf 126456052375714) (lf 720657313366704136) (lf 126456052375714) (lf 126456052375714)) (node (lf 53331750412361) (lf 8560172060188781084734) (lf 53331750412361) (lf 53331750412361)) (lf 16980599027) (lf 954876383787122766)) (node (node (lf 35737416605737) (lf 6789194530728616263694) (lf 35737416605737) (lf 35737416605737)) (lf 761931) (lf 3457321) (lf 8264961087021922041886))) (node (node (node (lf 3422724115) (lf 1135020364117164076) (lf 3422724115) (lf 3422724115)) (node (lf 9224218816401005428890) (lf 882808891795603516) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 16577798375) (lf 3375485)) (node (node (lf 1810581) (lf 9298276011418640646208) (lf 1810581) (lf 1810581)) (node (lf 5302198343) (lf 8707709970787567370278) (lf 5302198343) (lf 5302198343)) (lf 13724936103172250681444) (lf 878307492667850806)) (node (node (lf 57727649128485) (lf 8560027915313891016712) (lf 57727649128485) (lf 57727649128485)) (lf 102762974726248130400632900) (lf 1139548161054572732) (lf 83565836828696)) (node (node (lf 12013838485) (lf 828750302298963988) (lf 12013838485) (lf 12013838485)) (lf 6510321749) (lf 3473723) (lf 9298167906335885885470)))) (node (node (node (node (lf 4630683653) (lf 105558217064488) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407757334) (lf 1098968479770247204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123709823778976) (lf 3490125)) (node (node (lf 2080579607) (lf 9298059833138968330294) (lf 2080579607) (lf 2080579607)) (node (lf 4228341815) (lf 8560036937906308562980) (lf 4228341815) (lf 4228341815)) (lf 7315742763) (lf 89620801224734)) (node (node (lf 12953329823) (lf 950362885400789012) (lf 12953329823) (lf 12953329823)) (node (lf 8560226109437932765320) (lf 8560145027595900534826) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8121147447) (lf 900827140743299136)) (node (node (lf 59927477723179) (lf 8560117987306438590472) (lf 59927477723179) (lf 59927477723179)) (lf 1728711) (lf 3318163) (lf 7379562404179991855128))) (node (node (node (lf 79791760605869319544422404) (lf 1116992771199516716) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 66524279136281) (lf 846770199171924010) (lf 66524279136281) (lf 66524279136281)) (lf 1990851) (lf 3539291)) (node (node (lf 31337759285257) (lf 8265042167208377647162) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575929) (lf 6936804524210208047140) (lf 4362575929) (lf 4362575929)) (lf 138554371817700) (lf 100066497314856)) (node (node (lf 1400995) (lf 950362887279837232) (lf 1400995) (lf 1400995)) (node (lf 100949364644900102929465358) (lf 8707718983484380266544) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 136905641238745) (lf 927851485340483656)) (node (node (lf 2886000655) (lf 1062937482520002574) (lf 2886000655) (lf 2886000655)) (lf 8120901657) (lf 3359007) (lf 9298275989428408090648))) (node (node (node (lf 10805698697) (lf 954873077803057196) (lf 10805698697) (lf 10805698697)) (node (lf 34638710399027) (lf 1098975076840013872) (lf 34638710399027) (lf 34638710399027)) (lf 15638241477) (lf 3285391)) (node (node (lf 1269907) (lf 927847081589702720) (lf 1269907) (lf 1269907)) (node (lf 1614019) (lf 7674611237864660615206) (lf 1614019) (lf 1614019)) (lf 130857723297968) (lf 107215269134380)) (node (node (lf 26940786663461) (lf 792721504474628104) (lf 26940786663461) (lf 26940786663461)) (lf 1712335) (lf 2056427) (lf 1008922877850550356)) (node (node (lf 11289920813158002606098) (lf 8781451897892126474254) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1007643) (lf 3457327) (lf 8264979101420431556638))) (node (node (node (lf 7748434236364146507923) (lf 1117015860944044076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860077) (lf 1098981673909780540) (lf 68723570860077) (lf 68723570860077)) (lf 16577781927) (lf 3383707)) (node (node (lf 10551960965571011592206) (lf 9298086864632337252424) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15503843527) (lf 6936768498711723900970) (lf 15503843527) (lf 15503843527)) (lf 139104933028083) (lf 1116999922186387510)) (node (node (lf 31339370061833) (lf 6789149491433807593480) (lf 31339370061833) (lf 31339370061833)) (lf 9003002018649834406084) (lf 16846282943) (lf 954846689523728408)) (node (node (lf 16443220153) (lf 1044923084413141012) (lf 16443220153) (lf 16443220153)) (lf 8389369941) (lf 3375425) (lf 105557411594280))))) (node (node (node (node (node (lf 155655) (lf 136347495268392) (lf 155655) (lf 155655)) (node (lf 16443220117) (lf 765702107344224292) (lf 16443220117) (lf 16443220117)) (lf 16980353237) (lf 3178821)) (node (node (lf 10182981044251920580612) (lf 9150422830154240180278) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581245) (lf 1062957274937262148) (lf 1581245) (lf 1581245)) (lf 13282196222757368004680) (lf 864780748853870616)) (node (node (lf 720663361889681550) (lf 1117015860944044108) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 57729796874249) (lf 8707655929791062081578) (lf 57729796874249) (lf 57729796874249)) (lf 139104933028069) (lf 900822190994817082)) (node (node (lf 3959791659) (lf 6494019600652427411464) (lf 3959791659) (lf 3959791659)) (lf 729159) (lf 16510730430) (lf 954846689523761176))) (node (node (node (lf 11208302727) (lf 1135012667535654952) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669479) (lf 846768000148668454) (lf 135802102669479) (lf 135802102669479)) (lf 106994141370981130044981282) (lf 3490127)) (node (node (lf 10671562903) (lf 9298113876334496874550) (lf 10671562903) (lf 10671562903)) (node (lf 12953575611) (lf 7010528450110397169700) (lf 12953575611) (lf 12953575611)) (lf 16846282987) (lf 878307491057238046)) (node (node (lf 1581217) (lf 116009886548010) (lf 1581217) (lf 1581217)) (node (lf 5302231115) (lf 7010591507102250238000) (lf 5302231115) (lf 5302231115)) (lf 16712130743) (lf 954868685058244672)) (node (node (lf 90673421238059478307651620) (lf 7674701293364533772296) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 2023575) (lf 3293449) (lf 9150449835259330035736))) (node (node (node (lf 2885804043) (lf 1116994970222805036) (lf 2885804043) (lf 2885804043)) (node (lf 12953526455) (lf 1062942981286101034) (lf 12953526455) (lf 12953526455)) (lf 7852597349) (lf 3473761)) (node (node (lf 119309428007061) (lf 8265096210403906191418) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115691389105) (lf 7674692301558441803812) (lf 106115691389105) (lf 106115691389105)) (lf 16040911055) (lf 105557613084712)) (node (node (lf 15302172834) (lf 1044951124644003900) (lf 15302172834) (lf 15302172834)) (node (lf 936862535504150670) (lf 8707908139066776682552) (lf 936862535504150670) (lf 936862535504150670)) (lf 1121531563521802424) (lf 1117002671837872200)) (node (node (lf 11142112670088564097038) (lf 6494001589552452780046) (lf 11142112670088564097038) (lf 11142112670088564097038)) (lf 15101272265) (lf 3522847) (lf 864777994169057310))) (node (node (node (lf 1450121) (lf 116553870311468) (lf 1450121) (lf 1450121)) (node (lf 94905178124558541550600218) (lf 846777895753318456) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16443547845) (lf 3309941)) (node (node (lf 12684894363) (lf 9150512907644345892928) (lf 12684894363) (lf 12684894363)) (node (lf 97926681079912863791333380) (lf 7010555472807673069606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852679219) (lf 123158389325868)) (node (node (lf 26940786663433) (lf 1044923083607834632) (lf 26940786663433) (lf 26940786663433)) (lf 696403) (lf 8389566573) (lf 1135030264486920288)) (node (node (lf 16308986035) (lf 8781496933888400261134) (lf 16308986035) (lf 16308986035)) (lf 1810587) (lf 3326259) (lf 8265006123018195828766)))) (node (node (node (node (lf 1597575) (lf 1008906378532012072) (lf 1597575) (lf 1597575)) (node (lf 1098981675520901268) (lf 846766900637040676) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 778319) (lf 3293509)) (node (node (lf 1220755) (lf 7600923349557583544374) (lf 1220755) (lf 1220755)) (node (lf 1564735) (lf 1099005863165591656) (lf 1564735) (lf 1564735)) (lf 13282196222757233557544) (lf 927848735823216664)) (node (node (lf 855771350710796430) (lf 9298167932724164952142) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 128106595147973) (lf 7010609518202224869418) (lf 128106595147973) (lf 128106595147973)) (lf 16712114405) (lf 1008908582051905594)) (node (node (lf 128655344099490) (lf 6789194527430081380360) (lf 128655344099490) (lf 128655344099490)) (lf 581655) (lf 8389402689) (lf 7084369463003828371480))) (node (node (node (lf 7305658333200028598407) (lf 1135017065582231592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653868811560468630) (lf 1044926383753330726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876163) (lf 3391829)) (node (node (lf 12282159251) (lf 7379562422871689527354) (lf 12282159251) (lf 12282159251)) (node (lf 12819325087) (lf 8707628904894762926116) (lf 12819325087) (lf 12819325087)) (lf 15772246187) (lf 1008895937332641822)) (node (node (lf 15100813465) (lf 950352990869733412) (lf 15100813465) (lf 15100813465)) (node (lf 100344827939109294114947140) (lf 8707691961886615994416) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023607) (lf 1008911876090257472)) (node (node (lf 3288686607) (lf 738678309348737038) (lf 3288686607) (lf 3288686607)) (lf 5973385289) (lf 3277077) (lf 9298059816646293913624))) (node (node (node (lf 10671480967) (lf 927847081589604396) (lf 10671480967) (lf 10671480967)) (node (lf 136901614297241) (lf 828759099197292592) (lf 136901614297241) (lf 136901614297241)) (lf 7315693637) (lf 3309923)) (node (node (lf 7969822186296669536392) (lf 9298276008120105762874) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 869299194305118384) (lf 8707718976887310499876) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040960177) (lf 123158389325864)) (node (node (lf 88859811120682653817520134) (lf 1062977069569114216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 8781713131959281877052) (lf 1712209) (lf 1712209)) (lf 2056315) (lf 123158389325900)) (node (node (lf 3288703017) (lf 6936741461720796839950) (lf 3288703017) (lf 3288703017)) (lf 14564270233) (lf 3309861) (lf 1134993975837818910))) (node (node (node (lf 1712305) (lf 954876376337989676) (lf 1712305) (lf 1712305)) (node (lf 102816351084699) (lf 1044936279357980728) (lf 102816351084699) (lf 102816351084699)) (lf 7986815079) (lf 3449251)) (node (node (lf 1548449) (lf 9298113881832055013440) (lf 1548449) (lf 1548449)) (node (lf 125357748953282) (lf 8560118003799113007142) (lf 125357748953282) (lf 125357748953282)) (lf 2007157) (lf 138551552344108)) (node (node (lf 57727112241161) (lf 6272631650169745866760) (lf 57727112241161) (lf 57727112241161)) (lf 1728659) (lf 114852565098911132447113276) (lf 7084261376612771282968)) (node (node (lf 16443187379) (lf 765699907515662356) (lf 16443187379) (lf 16443187379)) (lf 1663131) (lf 3359035) (lf 9298059819944828796958)))) (node (node (node (node (lf 2483101701) (lf 1008908577555300392) (lf 2483101701) (lf 2483101701)) (node (lf 31339772796967) (lf 1044925284241702948) (lf 31339772796967) (lf 31339772796967)) (lf 123709823844560) (lf 3375437)) (node (node (lf 14295441557) (lf 9298023804341949300790) (lf 14295441557) (lf 14295441557)) (node (lf 4362592311) (lf 6789149506826970382372) (lf 4362592311) (lf 4362592311)) (lf 16712016073) (lf 1134996726496591896)) (node (node (lf 15100813471) (lf 950362884595482632) (lf 15100813471) (lf 15100813471)) (node (lf 128107668971721) (lf 8707709972986590625834) (lf 128107668971721) (lf 128107668971721)) (lf 16443547861) (lf 1135009371618508858)) (node (node (lf 59926672416811) (lf 8707655911099364409352) (lf 59926672416811) (lf 59926672416811)) (lf 1777863) (lf 3195139) (lf 7084387477402337886232))) (node (node (node (lf 9740061028098481635332) (lf 864791188308672556) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 66524816023607) (lf 792727003643379754) (lf 66524816023607) (lf 66524816023607)) (lf 1990891) (lf 3424599)) (node (node (lf 6715326495144419672198) (lf 8265006138411358617658) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592317) (lf 7674638258362913259556) (lf 4362592317) (lf 4362592317)) (lf 13429788191944845590572) (lf 1135014319085289502)) (node (node (lf 417827) (lf 950362886877184042) (lf 417827) (lf 417827)) (node (lf 61028331806735) (lf 8560136023695180660784) (lf 61028331806735) (lf 61028331806735)) (lf 66528306077753) (lf 1135012670153392192)) (node (node (lf 7449485351) (lf 855771899660582926) (lf 7449485351) (lf 7449485351)) (lf 8120967257) (lf 3424537) (lf 9298113859841822457880))) (node (node (node (lf 1319055) (lf 1135012667535654956) (lf 1319055) (lf 1319055)) (node (lf 136902151184537) (lf 936845490254381104) (lf 136902151184537) (lf 136902151184537)) (lf 6778560549) (lf 3244397)) (node (node (lf 3959676955) (lf 8265042170506912530496) (lf 3959676955) (lf 3959676955)) (node (lf 869298094524989600) (lf 6936741474914936373286) (lf 869298094524989600) (lf 869298094524989600)) (lf 15906513073) (lf 107214597963820)) (node (node (lf 126455045701766) (lf 738678308946083848) (lf 126455045701766) (lf 126455045701766)) (node (lf 53331750395977) (lf 8560226103384309628990) (lf 53331750395977) (lf 53331750395977)) (lf 16980599019) (lf 1008919579315667022)) (node (node (lf 1581233) (lf 6936768483318561112078) (lf 1581233) (lf 1581233)) (lf 761883) (lf 3391789) (lf 9150404802561591132190))) (node (node (node (lf 10134659219) (lf 1008922871206674476) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 1044938478381236284) (lf 1548349) (lf 1548349)) (lf 15638257863) (lf 3391869)) (node (node (lf 1810621) (lf 1135017065582264392) (lf 1810621) (lf 1810621)) (node (lf 13893181639) (lf 8781496947082539794470) (lf 13893181639) (lf 13893181639)) (lf 13724918087124272316500) (lf 927848737836482614)) (node (node (lf 31338833158153) (lf 8707601867903835865096) (lf 31338833158153) (lf 31338833158153)) (lf 102762089264516544363790356) (lf 1139548160517701820) (lf 819738698689347608)) (node (node (lf 16443138213) (lf 846764700808478740) (lf 16443138213) (lf 16443138213)) (lf 6510321741) (lf 3506491) (lf 9298275992726942973982)))) (node (node (node (node (lf 4630814725) (lf 927847081589604392) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957927) (lf 765703206855852070) (lf 101717107957927) (lf 101717107957927)) (lf 123709555343520) (lf 3359055)) (node (node (lf 3691192343) (lf 1116992771199696950) (lf 3691192343) (lf 3691192343)) (node (lf 34638576148511) (lf 8707610890496253411364) (lf 34638576148511) (lf 34638576148511)) (lf 16040960235) (lf 107212987269150)) (node (node (lf 123708011454623) (lf 1062965520469164052) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560262138234951729288) (lf 8707718980185845383210) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7986798647) (lf 105564055633984)) (node (node (lf 33538393350181) (lf 8707691939896383438856) (lf 33538393350181) (lf 33538393350181)) (lf 2023635) (lf 3326211) (lf 864774696439644184))) (node (node (node (lf 10268778631) (lf 1135007169977434156) (lf 10268778631) (lf 10268778631)) (node (lf 35737953443865) (lf 855777398426681386) (lf 35737953443865) (lf 35737953443865)) (lf 1990819) (lf 3318163)) (node (node (lf 10330573011789929414664) (lf 9150485882748046737466) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362575921) (lf 8560118002699601379364) (lf 4362575921) (lf 4362575921)) (lf 1957999) (lf 102265520603176)) (node (node (lf 1466531) (lf 1062965522482430002) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929432590) (lf 8781505959779352690736) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905641107641) (lf 927851487487967304)) (node (node (lf 7449436199) (lf 1098966279539032078) (lf 7449436199) (lf 7449436199)) (lf 15101272277) (lf 3408159) (lf 86864371712030))) (node (node (node (lf 11879587983) (lf 1008916274136809516) (lf 11879587983) (lf 11879587983)) (node (lf 33539064487979) (lf 828760198708920370) (lf 33539064487979) (lf 33539064487979)) (lf 15638241445) (lf 3482023)) (node (node (lf 1532059) (lf 1008911876090331200) (lf 1532059) (lf 1532059)) (node (lf 1630403) (lf 8707628905994274553894) (lf 1630403) (lf 1630403)) (lf 130857723101360) (lf 113260637044780)) (node (node (lf 31338833174565) (lf 828750301493657608) (lf 31338833174565) (lf 31338833174565)) (lf 15101206729) (lf 2056379) (lf 1117009268907638868)) (node (node (lf 12550856883) (lf 8781478919489890746382) (lf 12550856883) (lf 12550856883)) (lf 104576584825608356753915930) (lf 3506479) (lf 9297996769550045495326))) (node (node (node (lf 1220629) (lf 1135030259721961516) (lf 1220629) (lf 1220629)) (node (lf 68723839311917) (lf 882809991307231294) (lf 68723839311917) (lf 68723839311917)) (lf 15503777959) (lf 136352529055779)) (node (node (lf 10551960982613777399830) (lf 9298113886230101524552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1646665) (lf 7010555475006696325162) (lf 1646665) (lf 1646665)) (lf 136905641320661) (lf 1135007172595253302)) (node (node (lf 57728186064937) (lf 6936723444023752441864) (lf 57728186064937) (lf 57728186064937)) (lf 8117540287063797563540) (lf 16577847487) (lf 1008889885857480728)) (node (node (lf 12416491669) (lf 1062937482922655764) (lf 12416491669) (lf 12416491669)) (lf 8389369933) (lf 3408193) (lf 109955994976296))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138546786959400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16443023509) (lf 792723705108496420) (lf 16443023509) (lf 16443023509)) (lf 1810645) (lf 3195205)) (node (node (lf 1243039678052057092) (lf 9297996782744185028662) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16980123837) (lf 1098986071956291652) (lf 16980123837) (lf 16980123837)) (lf 13282196222757368004648) (lf 878307490654584856)) (node (node (lf 855771900802187414) (lf 1135030259721961548) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 99135754527527676485877828) (lf 6936804527508742930474) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 139104933028053) (lf 900827140340645946)) (node (node (lf 12483649698) (lf 6789167505832317108232) (lf 12483649698) (lf 12483649698)) (lf 729111) (lf 137455464202430) (lf 1008889885857513496))) (node (node (node (lf 11208351879) (lf 109956263641128) (lf 11208351879) (lf 11208351879)) (node (lf 105015642841255) (lf 855775199403425830) (lf 105015642841255) (lf 105015642841255)) (lf 1892581) (lf 3539279)) (node (node (lf 10268893319) (lf 9150593966940080570422) (lf 10268893319) (lf 10268893319)) (node (lf 12953575607) (lf 7231889378995314442276) (lf 12953575607) (lf 12953575607)) (lf 16040943819) (lf 900827138461597726)) (node (node (lf 1843361) (lf 116010289201200) (lf 1843361) (lf 1843361)) (node (lf 15772278987) (lf 7231952435987167510576) (lf 15772278987) (lf 15772278987)) (lf 2023667) (lf 954870336271843392)) (node (node (lf 11068532865974057410602) (lf 8560145008904202862600) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 1108004269683425430) (lf 3326217) (lf 9298023787849274884120))) (node (node (node (lf 1171471) (lf 1135009369000722476) (lf 1171471) (lf 1171471)) (node (lf 12416639129) (lf 1071950180540858410) (lf 12416639129) (lf 12416639129)) (lf 7047258181) (lf 3490145)) (node (node (lf 6789122479188201341064) (lf 9298113878533520130106) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691389089) (lf 8560136017098110894116) (lf 106115691389089) (lf 106115691389089)) (lf 1958095) (lf 107215269134376)) (node (node (lf 1368103) (lf 1062965523153518652) (lf 1368103) (lf 1368103)) (node (lf 1071971074416656526) (lf 8707718990081450033212) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 9187586568371679461560) (lf 1135017068199903304)) (node (node (lf 11142328850567661961230) (lf 6936723447322287325198) (lf 11142328850567661961230) (lf 11142328850567661961230)) (lf 16711950553) (lf 3178789) (lf 954849988058644510))) (node (node (node (lf 1712265) (lf 123151745384492) (lf 1712265) (lf 1712265)) (node (lf 105015911276715) (lf 855785095008075832) (lf 105015911276715) (lf 105015911276715)) (lf 16443547813) (lf 3342709)) (node (node (lf 1269909) (lf 9298086860234290741312) (lf 1269909) (lf 1269909)) (node (lf 97926681115941660810297348) (lf 7674638259462424887334) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16443662515) (lf 136350381572140)) (node (node (lf 57727649128487) (lf 1062937482117349384) (lf 57727649128487) (lf 57727649128487)) (lf 1745107) (lf 8389566525) (lf 1135043456478969976)) (node (node (lf 8929061901273685835922) (lf 8781505941087655018510) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 2056403) (lf 3359031) (lf 9150449838557864919070)))) (node (node (node (node (lf 1597587) (lf 1116992771199516712) (lf 1597587) (lf 1597587)) (node (lf 1098981675118133396) (lf 855774099891798052) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 778271) (lf 3342661)) (node (node (lf 14295408787) (lf 7822284278442500816950) (lf 14295408787) (lf 14295408787)) (node (lf 35738356244535) (lf 1099008062188847212) (lf 35738356244535) (lf 35738356244535)) (lf 16712016103) (lf 954870333587488792)) (node (node (lf 10805829785) (lf 9298276019115222040654) (lf 10805829785) (lf 10805829785)) (node (lf 128107132035271) (lf 7231970447087142141994) (lf 128107132035271) (lf 128107132035271)) (lf 16712114389) (lf 1008913531397734458)) (node (node (lf 128655344099490) (lf 6936768480020026228744) (lf 128655344099490) (lf 128655344099490)) (lf 974871) (lf 8120967233) (lf 8264961083723387158552))) (node (node (node (lf 1122313) (lf 1117015860944044072) (lf 1122313) (lf 1122313)) (node (lf 1515577) (lf 1062940782262845478) (lf 1515577) (lf 1515577)) (lf 1876131) (lf 3424597)) (node (node (lf 10671546503) (lf 864793388137316410) (lf 10671546503) (lf 10671546503)) (node (lf 12819292319) (lf 6789194542823244169252) (lf 12819292319) (lf 12819292319)) (lf 1941613) (lf 1008913529518686238)) (node (node (lf 303139) (lf 950356289404665892) (lf 303139) (lf 303139)) (node (lf 12249052440094493458500) (lf 7010609521500759752752) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 2039929) (lf 1008913531800387648)) (node (node (lf 7449485355) (lf 765699907113009166) (lf 7449485355) (lf 7449485355)) (lf 8120901717) (lf 3293461) (lf 1008889885857775640))) (node (node (node (lf 13892837519) (lf 954868679756480556) (lf 13892837519) (lf 13892837519)) (node (lf 12953526425) (lf 846773497706807344) (lf 12953526425) (lf 12953526425)) (lf 7315693605) (lf 3211625)) (node (node (lf 7969822190145161576584) (lf 900825483691229248) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 869299194305118368) (lf 8707908128071660404772) (lf 869299194305118368) (lf 869299194305118368)) (lf 16040927441) (lf 138549404860456)) (node (node (lf 127005875298439) (lf 1099008065611399276) (lf 127005875298439) (lf 127005875298439)) (node (lf 44535523156041) (lf 9003074060844199149628) (lf 44535523156041) (lf 44535523156041)) (lf 8389615675) (lf 136352529055820)) (node (node (lf 4362477613) (lf 7010528438015769264142) (lf 4362477613) (lf 4362477613)) (lf 16711884953) (lf 3326245) (lf 6863008537417445982238))) (node (node (node (lf 11879587977) (lf 1008919572671741996) (lf 11879587977) (lf 11879587977)) (node (lf 138001260109995) (lf 1062950677867495480) (lf 138001260109995) (lf 138001260109995)) (lf 7047274535) (lf 3187075)) (node (node (lf 1810593) (lf 9150593972437638709312) (lf 1810593) (lf 1810593)) (node (lf 1026937276696404162) (lf 8707691956389057855526) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 68727329415253) (lf 878304194132918326)) (node (node (lf 31339370061861) (lf 6789140484234552836104) (lf 31339370061861) (lf 31339370061861)) (lf 1744981) (lf 1139548161054703836) (lf 8264852997332330070040)) (node (node (lf 12685041829) (lf 792721505279934484) (lf 12685041829) (lf 12685041829)) (lf 2056347) (lf 3391803) (lf 9298113863140357341214)))) (node (node (node (node (lf 4630585349) (lf 1135009369000722472) (lf 4630585349) (lf 4630585349)) (node (lf 93694038668630720082395158) (lf 1062939682751217700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1013430876934635680) (lf 3391821)) (node (node (lf 1745045) (lf 8265042165009354391606) (lf 1745045) (lf 1745045)) (node (lf 35738356211743) (lf 6936723459416915230756) (lf 35738356211743) (lf 35738356211743)) (lf 1117020816129425608) (lf 1135014318682636312)) (node (node (lf 10805829785) (lf 1062965519663857672) (lf 10805829785) (lf 10805829785)) (node (lf 8560262142083443769540) (lf 8781496949281563050026) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9298276040563618513108) (lf 1135014320964337722)) (node (node (lf 33538124898341) (lf 9002803816279254106120) (lf 33538124898341) (lf 33538124898341)) (lf 2023641) (lf 3285391) (lf 8264979098121896673304))) (node (node (node (lf 9740205143286557491204) (lf 900819985864507436) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339772715033) (lf 801734202898137130) (lf 31339772715033) (lf 31339772715033)) (lf 1925315) (lf 3359067)) (node (node (lf 1253401) (lf 9150449853951027707962) (lf 1253401) (lf 1253401)) (node (lf 4362592313) (lf 8560081973902582349860) (lf 4362592313) (lf 4362592313)) (lf 16980484331) (lf 10939105320)) (node (node (lf 1351843) (lf 1062965521945559082) (lf 1351843) (lf 1351843)) (node (lf 100949364644900102929465414) (lf 8707709976285125509168) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 113643491687329514818043960) (lf 1135014321366990912)) (node (node (lf 7449485327) (lf 882793497424855054) (lf 7449485327) (lf 7449485327)) (lf 6510288921) (lf 3473689) (lf 9150593950447406153752))) (node (node (node (lf 1450127) (lf 109956263641132) (lf 1450127) (lf 1450127)) (node (lf 1116998273120780440) (lf 1062946279820984368) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 15906709733) (lf 3309933)) (node (node (lf 3959644171) (lf 9150485886046581620800) (lf 3959644171) (lf 3959644171)) (node (lf 1597507) (lf 7010528451209908797478) (lf 1597507) (lf 1597507)) (lf 15638077617) (lf 107214866432044)) (node (node (lf 1035927981061849222) (lf 747685508200841224) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1513254010252525640) (lf 16980598971) (lf 1117005970372755534)) (node (node (lf 1466419) (lf 7010555459613533536270) (lf 1466419) (lf 1466419)) (lf 679963) (lf 3457325) (lf 9297978755151535980574))) (node (node (node (lf 10403094675) (lf 1117009263874179116) (lf 10403094675) (lf 10403094675)) (node (lf 35738222026797) (lf 1062952876890751036) (lf 35738222026797) (lf 35738222026797)) (lf 15638257831) (lf 3416479)) (node (node (lf 990895282853200020) (lf 8265069196502723313736) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 15503794375) (lf 8560172046994641551398) (lf 15503794375) (lf 15503794375)) (lf 13724936101522781798484) (lf 1008906383028650038)) (node (node (lf 57728185999397) (lf 6272640657369000624136) (lf 57728185999397) (lf 57728185999397)) (lf 102762974726248130400632852) (lf 9335178535360133824700) (lf 864774695634141208)) (node (node (lf 12685090981) (lf 882793497827508244) (lf 12685090981) (lf 12685090981)) (lf 8389402717) (lf 3522875) (lf 100059182366760)))) (node (node (node (node (lf 1006706695) (lf 954868679756480552) (lf 1006706695) (lf 1006706695)) (node (lf 135802102669491) (lf 792724804620124198) (lf 135802102669491) (lf 135802102669491)) (lf 843877) (lf 3408207)) (node (node (lf 3691241495) (lf 1135007169977614390) (lf 3691241495) (lf 3691241495)) (node (lf 4228341791) (lf 6494019616045590200356) (lf 4228341791) (lf 4228341791)) (lf 16846266603) (lf 819744752982736926)) (node (node (lf 1319065) (lf 116009483894820) (lf 1319065) (lf 1319065)) (node (lf 8560262142083443769480) (lf 8707908131370195288106) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16712130803) (lf 107215269232704)) (node (node (lf 59926672416805) (lf 8560136001704948105224) (lf 59926672416805) (lf 59926672416805)) (lf 1728663) (lf 3350935) (lf 7600923333064909127704))) (node (node (node (lf 110511187370119) (lf 864793387331960876) (lf 110511187370119) (lf 110511187370119)) (node (lf 66524816023593) (lf 882798996190953514) (lf 66524816023593) (lf 66524816023593)) (lf 8929278100447367282850) (lf 3375457)) (node (node (lf 10330573028832560988180) (lf 9298059835337991585850) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362543153) (lf 8707691955289546227748) (lf 4362543153) (lf 4362543153)) (lf 7449960527) (lf 107214866432040)) (node (node (lf 1351717) (lf 950362887816708152) (lf 1351717) (lf 1351717)) (node (lf 100949364644899552838074382) (lf 7674728336952530599984) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136904835801273) (lf 954873085252239432)) (node (node (lf 4228210703) (lf 6125057700878335901710) (lf 4228210703) (lf 4228210703)) (lf 14564368585) (lf 3440927) (lf 864777994169024542))) (node (node (node (lf 14027071631) (lf 1117002666804314156) (lf 14027071631) (lf 14027071631)) (node (lf 32439015923739) (lf 846774597218435122) (lf 32439015923739) (lf 32439015923739)) (lf 16443613413) (lf 3178869)) (node (node (lf 10671579283) (lf 1116998268757835840) (lf 10671579283) (lf 10671579283)) (node (lf 1663171) (lf 6567833615037838524454) (lf 1663171) (lf 1663171)) (lf 130857454665904) (lf 116559171977260)) (node (node (lf 22542605918217) (lf 846764700003172360) (lf 22542605918217) (lf 22542605918217)) (lf 15101206729) (lf 16846315707) (lf 1135023667417153620)) (node (node (lf 12282388627) (lf 7231970431693979353102) (lf 12282388627) (lf 12282388627)) (lf 1810643) (lf 3522863) (lf 7379562407478526738462))) (node (node (node (lf 46730922074131) (lf 1135043453861691436) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953559227) (lf 1044939577892864062) (lf 12953559227) (lf 12953559227)) (lf 9076870068535266164902) (lf 878288798956634136)) (node (node (lf 10551960982613777399822) (lf 9150593976835685220424) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874309) (lf 7231916403891613597738) (lf 57729796874309) (lf 57729796874309)) (lf 16712114419) (lf 1135014320695902262)) (node (node (lf 57727649128457) (lf 7010510420318724866056) (lf 57727649128457) (lf 57727649128457)) (lf 9003002018649834406036) (lf 16779231470) (lf 1116976278524985368)) (node (node (lf 16443187365) (lf 1071944682177413140) (lf 16443187365) (lf 16443187365)) (lf 15101305045) (lf 3440961) (lf 5100634152))))) (node (node (node (node (node (lf 1204359) (lf 864791188308672552) (lf 1204359) (lf 1204359)) (node (lf 846777896962130068) (lf 801730904363253796) (lf 846777896962130068) (lf 846777896962130068)) (lf 2072797) (lf 3227973)) (node (node (lf 1243039678253408260) (lf 7379562420672666271798) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 16980123837) (lf 1044949473497514064) (lf 16980123837) (lf 16980123837)) (lf 13282128667113555558440) (lf 900827138058944536)) (node (node (lf 855771900802187406) (lf 1135043453861691468) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 99135164195684672269221896) (lf 8560118005998136262698) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16980582645) (lf 107214866579514)) (node (node (lf 128655344099490) (lf 6936741458422261956616) (lf 128655344099490) (lf 128655344099490)) (lf 680007) (lf 8389599329) (lf 1116976278525018136))) (node (node (node (lf 11208417415) (lf 927851479636181032) (lf 11208417415) (lf 11208417415)) (node (lf 9076626847213796245654) (lf 882796797167697958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1925349) (lf 3244369)) (node (node (lf 12282175639) (lf 9298167919530025418806) (lf 12282175639) (lf 12282175639)) (node (lf 12953575583) (lf 7674611236765148987428) (lf 12953575583) (lf 12953575583)) (lf 16040943787) (lf 107212987531294)) (node (node (lf 15101075617) (lf 116011094507580) (lf 15101075617) (lf 15101075617)) (node (lf 128656686538946) (lf 7674674293757002055728) (lf 128656686538946) (lf 128656686538946)) (lf 16577880247) (lf 1008911876090232867)) (node (node (lf 3288686631) (lf 9003056017858387312648) (lf 3288686631) (lf 3288686631)) (lf 1777753) (lf 3178773) (lf 7822320290746845429784))) (node (node (node (lf 43432789794827) (lf 900825483422728236) (lf 43432789794827) (lf 43432789794827)) (node (lf 16711622839) (lf 1098971778305130538) (lf 16711622839) (lf 16711622839)) (lf 7047258149) (lf 3514795)) (node (node (lf 7969714099905612644488) (lf 9150593969139103825978) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115557171377) (lf 8707709969688055742500) (lf 106115557171377) (lf 106115557171377)) (lf 16040960233) (lf 113262784528424)) (node (node (lf 3691323431) (lf 1098994320172548156) (lf 3691323431) (lf 3691323431)) (node (lf 1071971074416623758) (lf 8707908141265799938108) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 1121531562716496056) (lf 1135017070347386952)) (node (node (lf 11142328850567661928462) (lf 7010510423617259749390) (lf 11142328850567661928462) (lf 11142328850567661928462)) (lf 15101272217) (lf 3227941) (lf 1008893184392396830))) (node (node (node (lf 1450145) (lf 136347495530540) (lf 1450145) (lf 1450145)) (node (lf 105015911211163) (lf 882806692772347960) (lf 105015911211163) (lf 105015911211163)) (lf 15369543845) (lf 3252619)) (node (node (lf 1548443) (lf 8265096213702441074752) (lf 1548443) (lf 1548443)) (node (lf 97926681115943859833552900) (lf 8560081975002093977638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16846315699) (lf 136352529055788)) (node (node (lf 31338833174537) (lf 1098966279136378888) (lf 31338833174537) (lf 31338833174537)) (lf 1728707) (lf 8389500989) (lf 1135043458626453624)) (node (node (lf 12685090995) (lf 738678309751390228) (lf 12685090995) (lf 12685090995)) (lf 1728667) (lf 3424567) (lf 9298023791147809767454)))) (node (node (node (node (lf 106663500726406) (lf 1135007169977434152) (lf 106663500726406) (lf 106663500726406)) (node (lf 1098981675520786580) (lf 882795697656070180) (lf 1098981675520786580) (lf 1098981675520786580)) (lf 1843297) (lf 3408201)) (node (node (lf 1253525) (lf 8265006136212335362102) (lf 1253525) (lf 1253525)) (node (lf 4362592315) (lf 6272640672762163413028) (lf 4362592315) (lf 4362592315)) (lf 16712016101) (lf 1008913529116033048)) (node (node (lf 1319071) (lf 9298167936022699835476) (lf 1319071) (lf 1319071)) (node (lf 128107668906181) (lf 7674692304856976687146) (lf 128107668906181) (lf 128107668906181)) (lf 16980549861) (lf 1116994973108994106)) (node (node (lf 26941055131685) (lf 7010555456314998652936) (lf 26941055131685) (lf 26941055131685)) (lf 103367511432038938879508502) (lf 3162371) (lf 9150404799263056248856))) (node (node (node (lf 40133852209159) (lf 1135030259721961512) (lf 40133852209159) (lf 40133852209159)) (node (lf 35737953558569) (lf 1071947981517602854) (lf 35737953558569) (lf 35737953558569)) (lf 1925351) (lf 3473749)) (node (node (lf 12282224791) (lf 7600923351756606799930) (lf 12282224791) (lf 12282224791)) (node (lf 864796144299327646) (lf 6936768495413189017636) (lf 864796144299327646) (lf 864796144299327646)) (lf 68726792233005) (lf 1116999920575774750)) (node (node (lf 319523) (lf 950362886474530852) (lf 319523) (lf 319523)) (node (lf 12249124504285802504266) (lf 7231970450385677025328) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 8121147497) (lf 1116998271643877440)) (node (node (lf 4228259879) (lf 792721504877281294) (lf 4228259879) (lf 4228259879)) (lf 5973385241) (lf 3375385) (lf 9298086838244058185752))) (node (node (node (lf 113260302033030) (lf 1008911876090232876) (lf 113260302033030) (lf 113260302033030)) (node (lf 16711688377) (lf 855780696961564720) (lf 16711688377) (lf 16711688377)) (lf 7852564549) (lf 3309929)) (node (node (lf 7969822190145161560200) (lf 7600959383852160712768) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 869299194305052832) (lf 9003074047650059616292) (lf 869299194305052832) (lf 869299194305052832)) (lf 16040927409) (lf 138551552344104)) (node (node (lf 100066766635142) (lf 6936615357632695353352) (lf 100066766635142) (lf 100066766635142)) (node (lf 53331750412365) (lf 7674728344649111994430) (lf 53331750412365) (lf 53331750412365)) (lf 2072827) (lf 138551552344140)) (node (node (lf 4362477609) (lf 8781415869095107444750) (lf 4362477609) (lf 4362477609)) (lf 9150593986187708924056) (lf 3162407) (lf 7084369466302363254814))) (node (node (node (lf 14027202697) (lf 1117005965339246636) (lf 14027202697) (lf 14027202697)) (node (lf 9224227824150619963546) (lf 855787294031331388) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16040927463) (lf 3219847)) (node (node (lf 1548437) (lf 9298167925027583557696) (lf 1548437) (lf 1548437)) (node (lf 125358554259650) (lf 9002839861568947552294) (lf 125358554259650) (lf 125358554259650)) (lf 68727597867093) (lf 864791194952532022)) (node (node (lf 26940786647049) (lf 6936714436824497684488) (lf 26940786647049) (lf 26940786647049)) (lf 64327135043605) (lf 1139548161054703804) (lf 9297870665461944008728)) (node (node (lf 16443220147) (lf 801728704534691860) (lf 16443220147) (lf 16443220147)) (lf 1126020867216195738) (lf 3440955) (lf 9150593953745941037086)))) (node (node (node (node (lf 2483200005) (lf 900825483422728232) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730989123407855654) (lf 1071946882005975076) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 123709823844512) (lf 3457357)) (node (node (lf 1237015) (lf 9150485880549023481910) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 7010510435711887654948) (lf 4362592287) (lf 4362592287)) (lf 7449976939) (lf 107212987236382)) (node (node (lf 106113677910169) (lf 116009215361044) (lf 106113677910169) (lf 106113677910169)) (node (lf 7969930299079227113608) (lf 7231979454286396899370) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2023543) (lf 900825489529700416)) (node (node (lf 59926403964965) (lf 6936804508817045258248) (lf 59926403964965) (lf 59926403964965)) (lf 1777815) (lf 3293443) (lf 9297996766251510611992))) (node (node (node (lf 9740205152082650513412) (lf 1008906378532012076) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524279136297) (lf 828755800662409258) (lf 66524279136297) (lf 66524279136297)) (lf 1925283) (lf 3391835)) (node (node (lf 13745439023113) (lf 9298023806540972556346) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362592305) (lf 8707655926492527198244) (lf 4362592305) (lf 4362592305)) (lf 16980484325) (lf 13086588968)) (node (node (lf 1368227) (lf 950360688256548912) (lf 1368227) (lf 1368227)) (node (lf 100948774286038799349235726) (lf 8781496952580097933360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 136905775456441) (lf 109964249628744)) (node (node (lf 4228210727) (lf 936836692953399310) (lf 4228210727) (lf 4228210727)) (lf 5973286937) (lf 3490073) (lf 9298167903037351002136))) (node (node (node (lf 1712271) (lf 927851479636181036) (lf 1712271) (lf 1712271)) (node (lf 1531963) (lf 1071953479075741744) (lf 1531963) (lf 1531963)) (lf 16443580645) (lf 3342701)) (node (node (lf 1302683) (lf 9298059838636526469184) (lf 1302683) (lf 1302683)) (node (lf 565315) (lf 7231889380094826070054) (lf 565315) (lf 565315)) (lf 130857723298000) (lf 105564055535660)) (node (node (lf 1035927981061849222) (lf 765699906710355976) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14027448521) (lf 2056435) (lf 1135020368882270286)) (node (node (lf 11289668611578869858322) (lf 8781442890692871716878) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 614427) (lf 3440943) (lf 7084387480700872769566))) (node (node (node (lf 12013707411) (lf 1135023662652096556) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311931) (lf 1071960076145508412) (lf 68723839311931) (lf 68723839311931)) (lf 16040911015) (lf 3506557)) (node (node (lf 1302559) (lf 9150512912042392404040) (lf 1302559) (lf 1302559)) (node (lf 13490512007) (lf 6789194546121779052586) (lf 13490512007) (lf 13490512007)) (lf 13724936103172250566740) (lf 1008913531129298998)) (node (node (lf 57727112224777) (lf 6494001586253917896712) (lf 57727112224777) (lf 57727112224777)) (lf 134704470204565) (lf 1139544861982818492) (lf 900803493189976088)) (node (node (lf 12685090965) (lf 936836693356052500) (lf 12685090965) (lf 12685090965)) (lf 6241820749) (lf 3350935) (lf 102258474057768)))) (node (node (node (node (lf 2617319431) (lf 1008911876090232872) (lf 2617319431) (lf 2617319431)) (node (lf 105015777091751) (lf 801732003874881574) (lf 105015777091751) (lf 105015777091751)) (lf 942183) (lf 3440975)) (node (node (lf 3691175943) (lf 9298086854736732602422) (lf 3691175943) (lf 3691175943)) (node (lf 4228309023) (lf 6789167521225479897124) (lf 4228309023) (lf 4228309023)) (lf 15906726091) (lf 878301993499017246)) (node (node (lf 12953329817) (lf 116009618112550) (lf 12953329817) (lf 12953329817)) (node (lf 8560262142083443753096) (lf 9003074050948594499626) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2040055) (lf 927847087293972544)) (node (node (lf 59927477755949) (lf 8781496930589865377800) (lf 59927477755949) (lf 59927477755949)) (lf 2023623) (lf 3514795) (lf 7822284261949826400280))) (node (node (node (lf 13490135177) (lf 900822184887795756) (lf 13490135177) (lf 13490135177)) (node (lf 66524816023577) (lf 936842191719497770) (lf 66524816023577) (lf 66524816023577)) (lf 1876069) (lf 3408225)) (node (node (lf 10330573028832560988168) (lf 1008908577555447866) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11806208975238779568176) (lf 7010609514903689986084) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1958123) (lf 105557411561507)) (node (node (lf 10773348921001831055364) (lf 1062965522885083192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 131405532717199) (lf 8560136028093227171896) (lf 131405532717199) (lf 131405532717199)) (lf 1121531563521933528) (lf 1008916278633300040)) (node (node (lf 7449436175) (lf 6272631653468280750094) (lf 7449436175) (lf 7449436175)) (lf 16711885013) (lf 3473695) (lf 1008893184392364062))) (node (node (node (lf 14027202703) (lf 1135017065582231596) (lf 14027202703) (lf 14027202703)) (node (lf 94902964506261946789871642) (lf 882803394237464626) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 15906676933) (lf 3195253)) (node (node (lf 12550660251) (lf 1135012667535753280) (lf 12550660251) (lf 12550660251)) (node (lf 1613893) (lf 6789194543922755797030) (lf 1613893) (lf 1613893)) (lf 129757943038128) (lf 116561319460908)) (node (node (lf 57727112241189) (lf 882793497022201864) (lf 57727112241189) (lf 57727112241189)) (lf 1712329) (lf 2072701) (lf 1117015865977405536)) (node (node (lf 16308953267) (lf 8560136005003482988558) (lf 16308953267) (lf 16308953267)) (lf 1810635) (lf 3162419) (lf 864777994974527518))) (node (node (node (lf 46730922074117) (lf 7084387493895012302902) (lf 46730922074117) (lf 46730922074117)) (node (lf 1548475) (lf 936856485370658884) (lf 1548475) (lf 1548475)) (lf 1908841) (lf 819744752580083736)) (node (node (lf 10551960982613777367054) (lf 9298167929425630068808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120437257) (lf 7674638261661448142890) (lf 44535120437257) (lf 44535120437257)) (lf 139104664576213) (lf 864793393975787578)) (node (node (lf 57728185999369) (lf 8560036922513145774088) (lf 57728185999369) (lf 57728185999369)) (lf 9002984002601856041108) (lf 16779231422) (lf 1134990677302902808)) (node (node (lf 12684927125) (lf 1098966279941685268) (lf 12684927125) (lf 12684927125)) (lf 16980386013) (lf 3506497) (lf 113254932512808))))))
set_option maxRecDepth 524288 in
private def p17170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x150c2a384fd0a052f86051855297bf103404c80fa96bb00c45ae4bdd8b6602fa308c66b0c212d7e5af80be97b70edc05f4bd98146045401f80c697af0d344324bd5898a15f42c08bd38a560aba049c3c1012516de15685b697a31314026857d073e0d1a1b9c36306e5176632d85d9038d2f2628f8542978f16f42f382188b2f001431d8596812714440494b55881a0a7c5aa42f385e61fea30dc6790c352db609c8b6c835300c40d44bbb8a7e2dcc2814b5f8b6617f2573c3970746150a4bec15d1315201628f857e81270d94201809290072b9c0bf8b5e8bbb18042ee4801828e086220dc65b0bb1104e20981251005104e40084130835200e5e38bc9082620023fec0af055a2d5a3fcc0a7048a023c064441b8ff2106c401858d100100ee01d800e8827104c20d88030b0e20143fbc54f0a560a942bf47f586ca25f22f6c6750bd91eee1b182e106e1179633c85e48b730f1c20b44138826106c40185b9100a161c40086b78802049c5e045b98826101c14385b91002049c20c8b81072a1ad62a78573099215f2318c6790c620e3a2dcc413050e101c3fa841b10061ad435b83b30a9e15c42b9845d096a1ff41f98bbb0f762f3c2dc857f01a60a8c3fb4bcf8a4a14a421e4bbb82222eec15383a30afd199e1b2866688272f2420d88030ff21634092880087870d6c1e18412979b023c5e5c407051203d2310c65b0c412f2620d88030ff216344008bc788022f023ffc54f0afd16e6206841b1006161c402854f0afa15fc262828b0ffe2d542dc86790c7a10441a787fc978b09340624bc3850a09341694bc186c210622b6c2a70ab62efc2bf455385562d62049c09306f9154624685530aa215c21a3c359068d154e247843d096a154c2b64bbf87460a845ac45c38c02170a2f3c66b0bcd2ef632085b38cd616ca5c7c5210a3a10f220dc41b0ff92d9604c8b8e8ff713141a04771854e04141f6857e817b026c14d80bc8837106c3fc8b850fee147c5b28b9510020fcc5de85430a820e5c1d383cd0ff61dc45c387bb02222eea5c3c40901a6104431e867901320a745c34bbd8836093c3fc4bbb854e2d5a3fdc35309261fea5cccb990b7102f61da840901a602f407d4bb98ab2155c21e4b7386d22dca59bc1bf166d2ede2ad82ab0b092ed61b2837c94af295c51981bb14392e2e04e8b8a971b02bc5cd437986ca0de220dc51f16ca2e3429f8bb50afa131c2668bb7100a162c400812508352ede203856c976b147c5b28b8d0a7e1ad435b85570a052ece0928416971b2d941e28801171a162c4028bb18a9e2ebe1448570817b2d6c05e4ba981322e2a5cdc10f16ad2e3640084071719140e247850296cb2e6c40083c517522d9428f86b50d6e044c27e850b173e140c2c1857d0a8e156c12382ae975b12fc5d5c4fd0a1610f25cdcb9b1753048c5b24b8f81a6103414e80fa96cb2e3c5b24ba789fa142c5cf4b9b97361fe25c7cb9b0ff22e3c5d2c24f1747074c1694ba1880e15ca5cfc4bf098210f25cec3cd01912e6e2c588050a3e2e3c35a86b70a9e101c2b9857d0936130427c4b998cf218f25c3c5b901f5012e056804a8c8b0ebc1b18b868bff191432385fe972f0f242498546972b0f145c84b93811e03d25c8c12717112de61548b78811302240074b8f81d60a0c3fc8b8f16cb20042008b64971f0a245c6c58b100919ce33a86729717103414880d301f52e2620084168c5718ac307c6750c1d18b6335862c970f0dd405e85b18c5619d42d84b858ab6147c5c1c2a30afd11be237857c8a07147c246843d0ab212fc2be44f989f2140c21e45c18c8e17025c0c3ff082d17e62dc86790bf12dfe28f850d16fb0efc2a14b7b876a104223dc23f077202fa23cc47b08f20e925bcc55b0b6f14ac2bf4155826e11ec0aa44a18c8e16da185c459061612520c3c4a1030d1dce23a8b70844b04ec11281508c1718ec3054141825a0502332c2d706de0b922cec13b085e10cc0ab800703c9055601481548a93167433245418a820e542a4458f8b1e0012210c4210965164e2c9800481cf09fc07980e70ee6062c25483ee96ef197c337864c96eb0b5c227836f05cd177e33685de810b13d404285998b32198a2b7c56f07c215da177c2d905dd2dce2ab84e88cc318242cac6590cc1164603884e30266180c30485910b2a177c2d5866103b213cc11c808296e300940a946578b3a195a2e7c66d0b9d2dbe24e849f07dd050e09a8143084e06225b6c4a10311075e03881d696d711945b4c135028516b616c846705d916662cc85ac931f04d422d8142863f04cc0b48213063e000c0ec497d877a199e202837c8c0f199c3034653826a119c0a145c78ca6199c2e34977889a005c0a047738956062a253c4a7031108ce33c85b8836f08f4119823f0ee506be11b82410f1506a60d48975130606bc4c441a9836e25f40d48976836f06dc0d3898e96cf0e441f7435d87860d7420a404b80960c3a5b2c3c5082d0c3e06b810286170c3c18583a4894b12a40c4431f88da052a18cc31f07260c62251c4a509460fba5b1c0d9001d122e31f84898cea18aa20ec48b083a1222311c3230659167e2cf862296c3156c2c04b5f92ee262c0b48990831b129c0c64b5d817e2d6e2dc86790b5d033e0c2818901b612a425583ee818b033c1cb80c496b3037c0824b5781ae04125aac09d01f5) (ReplayFast.packedGroup 6 0x301e23b8c06985f0ce41e8c3d1082130b62c085830a522ee2615c4c506b21372608cc110c7d0c761de831c985306ac0da8a44984f0a9c167408d96c60232054c0a9021202b40074c25979e160a611c04b0152003a1abc357098a13725c1c55b170516c617883050c2216c2610c0df020d307e0ce8aa28b63190442840dd81ba16c2054c0a916ad307609182ce9837121c60cc037182f168c3274c1586460ce2336c0ad0cd9304e1ba8417072a0e5c3b8437587c60f841538375166b0a9c2bf4b13805a0c5a198c3f705c20cc2334c18f033a066c5894535832a065c59a43138cd214d2186c313061a0e92608c615065d143e287856e981f0d3c1794c0d97322142605c34f064601245c34bf98792124c18a47c38a3e1f0a306c24f17910016306800497e713442a047ff90960a1c203854f0ae6117406d82a316c209bc3ff849b02720e6c5e78beb85ba0fba5eec7850f12161c3c34857898a215a429c123078d21461f88410909f2ee42be484d81a60a7407e484b8a9e101c14385708daf0a945dc857e8aa315443c183b510e515461d783a90f090f1e36b8551078e2fac5c4462f88be0baa198c3710c5e0cc2424c54d0b351b5e2a886d70126214225ac4b70969211e191859a8daf2fe442786d710a11b661ca83a3018d1b5e423884d07e20ea436b86d910920d4c170854f10a60dc4314861b10962fcc2be4853880e2f72428c84f0aa21b5c36c88530b0e18dc428484b897613144258c0985e20cd2603c02502ad2f8e28f8be28113012c0444c058a9e300628f857c88cf119c1774bf98aa200fc5fc4bff8c42190a5fcc551011e2fe21b9c373091218fc2084bfd869e0cd25fccbeb0aa20d7c1e580c707422fbe18b831d08b20bba5f5c11d0aa12ece14d80d31765028605280a097cb0ab40824bdd89d62eba1bac3a3020902ee05d8374860f1844183497797ba25da5ecc54f0ae52f5629582ad0b092f461558bbd8ab615fa5c3c57f0afa0a2c25d80ff0672149e31085be83bf149c0ef83688c5710041e14309861207763158370815702ac0ee49778b7a187c07c4679979e15f219fc4a3067e0c9a31dc09b047202fa319c2f1066d121624286330c9902c6058863a8c5f185c31746758096015c5fe466f812a1452307c3050c1e0caa336c0a9001d19ae1cb830e83bb077403c465f88c60baa32dc323066d16c605480788b2f153c2c044238b2e108a05dc5b10175196626286518a9e15f219ac3230669192e2a786008b27004403e80370b261682324c235177918ee055800e8c730cac19a861b0c2503e620580f88c6f0f345f2460197a22f52067c139019d0bce1da8b8683af0d5c17941af847a06ba099c13303ad04b6096897681fb103407e41d982660762171c2d705c50b9616b82e485cf0b5c173433788160cda1bac36306e90dc61b183708203103408040ff881a03fa19ec40b06790cee205833a866b102c19a433988160ce209fc12d027d17d630085f48c6719bc31945938cde164a31ac66f0cbd181633786048b5319bc2d446178cb6185a2eac65b0ba9174632d85d0829719ac0a5438f8cea0e3a30ac6750c29174e33a85d28b3719e42cd45eb8cf217aa2fbc5f70ca118362fb860c8b4718ec2d145ab8cb216aa2c7c66d0b1d108e32584228c67192421143db8c720f6a2cdc63507b50e3e31b83da829718cc1c740058b360012097c12f02952ece04e80fb881a03ea5bac3b5082310242084b7187962f62274c01916e9129e09b8b70894b04e4253436b827212920c6c13903190bb616c82ec86d30da4274407986d601e20abc13702ad061609c818482a704dc0a94151826e05420a7c137029d0e061b2838086f70d941bd437f86ca0dfa193c2dd064d0ba616c82e885d70b64175418b8272062a0c4c1390311079609d81e4974f153c4024b738a4a2dca0c3c139030d1dce09b8772907b0474050c00f0112028406345518aa220ce200812517811e0620083c5176515465d38bef0aa21e023e1c57f0b0615642ab84c10a062eac2a04551909e104c36b86d917d608d44198c03108e154442983f5076a2e345bc87c3107a2fe45c34beb9806211c0188bff17d621325ffcc03108e0fc45ff4551880e141c14485510a812ffe6008bfe98070f242498bfb8a3e151a1bec3bf080a0d9404a837c974f2fbc4278bfb1762214c1fa822d0f02104c6008ba7108e00c45ffcbf916f52e9e3c08c0117fe2e9c4264c018132026c3e18b8d10652ffe28f84930a1a14fa5d3c51f092614fc275835f045a1b5c36c864500f607e45d3850b09fa0f841f68b9f01ea019c26e4bfd801e02a41874ba78a3e14fc5d3857c81f303e41eb833686fb14341be4bfb9762214c1fa878108260f24423803117f208b41238833177b026c5bdc3b5081202fc5de8b7a97f30d4c4244bb1880e141c5d84bf1892614fa5c6c2ad17192fbe427885117e22fba5fbc09b043111be294846e97eb153c2db4ae9828e2ba25f8cbf10dae1b645f9c54f080e0a242bbc577096a15ca5f8c6d70db214062a7857d0a9e101c14485770ae214045cf4bef8b0e214a046c40501ea023400744b5896a2f3a2bbc4b70a1e15da5f6cbcb0116003a5f5c3bf0dae1b6428f85430a8e13ec2814be982d62a52323c5ed0b75186633b86470c31188e178862317cf0c1c307c60f0c292f9628f825117c7)) (q (ReplayFast.packedGroup 6 0x188431e8c2e81c716342c381230936237c0718587023a126c65a81230b1a224c399852d0f4a32241ef8365080a075c06d855b09fe0fbc2928395012a144c5e78b9f00d2019c24f84da83af0fcc45b8bb3046618f40eb8b7487bf0fcc09180e30b1a161c24d88930a3204743d28239196a0ecc20688eb06c6128c06d855b09fe0e541cd839f0c2e0f7c2bb88e5069e21445bd863d005a18c417888d706be2fba30bc12311d60fcc1f7832100c201a45f788d706a60b844288617065915de1ac87fa8a0301a403384de89ff156c2be84c518162392251c8b701a60a6c0eb80fa8937128c091849a8947097c091854f080e16341448cbf0aee15cc65384ad0c85038e091858d0b0e038c46f812301c6126e2c6854f080e0a242b9871d0e36140212fc2890a22025464c856e81c70fcc091811d0b1a161c5bc80e30f4a22dc17981d786a60d3c46b88e50c020fa40eb40e396f2038c144854f080e048c325858d0ae612b465f8643194d038e2958b790b1a0ecc2a7857d0976101c091836504be126c07183ef0946331a24dc54f0ae615c424d845d09fe331212fc3f3069e104431e861b04bd331e3258326998b192c260871f0e4210f2647cc8f0afd330e2f68262998312ec6524cbf8a9e1c943918ca08aef153c2038c730c0215dc631c0db18c532f60cb8a389977004c226813e99730b843d84bc187fe2f025e3c21f0afd2dce2be8b73173d200604e829f10012d5604e829f16aa051c5e34cb7869e097e0248c14844f191c13141458b7616fc2f6841b04be070c0ea8145044d32d604c809d0f2132ce1cf857c98130d346044307860e190232dc34f0cb532c617083ad07ee0dc222fc54f19410bb622f82ec995f2a6416c863a995b153c655c2af0afd32a61cd857c994f153c38f872119413296295857c99470c8c34f4ca18512101c2b98501896a140264fc1cd0825199e29485848b27051c2c945138a26199a2cdc60b05c90cd6191861b0b360e1c19a4c97898a325a64cc40507021fd464c82ea993b2de44644c7f829e0544013847881cb03941f74b43854631fc20b426f81b6156c137499b96862af40bb899a993714ac2c14c9988ba117c1c0469d881a1a7260ec27d0546307264bc3590689325622e8514864b13141924679880a0fba164c1d302460b22248c40507010c960eb835707d20c94248867899270a8c5b042f585ea11f206cc2a5059502ae06c80aa8aef13142a785770af9324615182ca811302245b8407380e62d5a63fc39517792f1608f808f17892fb603182c8878304d41034091878202425adcb6317d90bde17b8bee969b060c1314b1f8a4e0cda23dc2910132316c5ad847a86f710041dd837a96072adc2318b02959f2c7c5a68195159d31ee16d83670749197e54c83c10cbe0242609c13b026e089a424c03f18fe31ea34fc36307ee0e3a0eec1dd06091a76069884889cb083c10384e503c9029634e869f001d00f6052803d018d2e4e06d827f172502460488666976b0a242b94675880a036c13f80ad812a03d2039c0ad00e6003a31dc11d176914d603486748113043c04440e78272039a231c18f0a690ee61dc863a84c3118c1304105814604125f2c0af17c90dce1d483f106e516e609085b88237046c609404b821e012a5b9c1e316e5323e294852517722e7c2c0433f867e0fba31cc3230c71323606f810299170b64202837b812a0dea282c3230a093226644858b0b0e1cc2644c7350b1a1d9a643c36705b60f3428f83a4990b1c942c5875c9907048c1438ba29903048c141808f018a018c1694c7f886210ac63e84949533101454c4c7d86be31d263dc2d905b60f2c18d426784ce0fba63cc36705b631ae2958c6a98d3101c16e836718d1277659789dd03562c3263bc34b17f21d263a4834f06a61cea3a4c74906a21cda54cc3c1153130462a782dd06ce101c06b83ee8c870fcc1a783231822214230bc6170c8531d616c82db007e0f2c18b4c7386b231c616e82db0ff531be005835f00812fe616c82db17f131b61e6836705b6148c635c0a70749303612983cd179103ee60680fa845302bc1144c698aaa036c1f743d985060b321bbc71d05c21c92130c37705d9097e13083d904bd16e620085b898cf090c0a84c6588be0bba631c13b027209c2630c42716d1317e10f8c5d88ea054262dc0d317bd31663f082e10fb9315e011815698ab11dc0a84c53804a053a628c02302a5313e011814e989b11d40a94c4b88a2138c278412f803e04ba624c4970ace12ca623c829104e0d3c412485187522142622c3291049310e40f881b069e20621c6c477094d085e1e68546842b085c1c682148a0b0bc41a8833686f30efc201850506f1130e26182f906810c46188845905d93106177831686630eac1984c3f88aa117429f407580ea003a5ccc383071610445cc80fa976b024420283c106f62ed423182eb014300fc05080c6953302441bd4971987e2aec54c816712e130fe61f815b02e625fa61fc99902ba2baa60ec1d318392c0655a8b11158a063c5994ab5956a06440cd8aa8956b2ad40ca8b00987b258c515815d142530ee03b81e497430a1c2a785811742132c60e4ba1850e153c5d04b2d95f62ac40ca8b2c987311845b44105822e0412606c3a9181930de0c18ad49863060c6184c35832e27ea619c299028e2892618c1cb1539) (ReplayFast.packedGroup 6 0x57409f80ef0fea02e451b80c7095a27a40ce819702ba03bc3fa84510b9216542e285df00e2076410882c70ac6312a163c4ad13d206740cb815d01de1fd4519813f017228dc16380b50a5a09520aec0ef002d04fe0cb84ad13d22554226801306da04fa00bc17702e605745208017146d0db62e485cb0b56168c50e82fb010e0db41744a1d8072000c04049f793ee283a506ca09032e28da4feca03142a066450549fb948e065c54649f79506065c51e47f5986a27aa177c45905d61fd417749e993d2068465e49e99486065453a495581de27aa492c1f914310f4e1e9841c923f10cc25c408586de006404249178096003a3e6c2751699197e32f82e88ee32874502815d12b11ad65f283ed17a9199e1f28c008cc3147c5dd46578a3e0b9429f4181828e06022eec5dd0c49191e28f8bbc8c1b0efc286860c8c4f147c5e8461f814604546464619857e17e45d4460785c22cf212cc10d04b1180e17085e3895e2a0a255c64707110c2e1cb830a888b111425545e1821a0c3a2e6c15118aa199a2e3c2e509ad166e1a988508967047c2594549852e0a4c14787cc8a7b0b8446a4537898a3002183c51f089e12fc26083068a1f2de4254818d0af913ce15b8a6e86ab30241d883f306a9133603380550205118e266866908c62be2266caaf158e064c55044b3849a2fb45e24475899e0b92238c08f16d6081a184c2e10611115e25b850e88a704545f0444f899a0b9219fc54f080e035c0898b8107220e541cb857d067e0c3a21fc10f00962d6a210c1110599105e28c8b5486eb0a141ff86b4822f012419b41058c3215aa039c2a70506044406b837500e603d2010c2a7022e028c08281090ee20e54010440d81a62d521eac4b5099619421c4c54d04f22d321aacbff08210cf61c4833c8667103430f86250296170c1ea430b88020c2a186c401078a0c2e0898416860f2eac29f42e58a06155c60042598146023c1288b9c84470ec41788351060e1042110c50b08aa150210dc51f0b0507f637286e7185905562c68c0110f9039e19482ff05c5031e0f38a34807b0dbc332866109e5005e063803d131e005c4f389e901ce13444fd41418052054a073c7731352245c23a8141089a054c011802912a20e94009853d09aa0c2c4fb89f505fe0ca417186070c4e055426789fc802f00f40738016837b26ac50681bd140505561998354810b138c038808482830e5c110812c8267158c27840e798be11d40a884cf1935005e01e801709a228b200bc03d002e288c07381f91461039e01e898f1402133c5178497089a005c51181330b9a195c2b184b3032e039a099c98f1402005c5118cd501cf286c48f80e6802f263c5008017099e28bc2688a2d089a171a01ec0c713da287401e8c5d0436292422d84750266125417d8925042208841858a51003201c40fe8a5903b2113c1b7859b0bc104ce23a8925026500f650e8475124a031c01e81338a7a091c096c15502ae009c1d2403d93da281400b8a1d08ea249406382230266055c12a8027016a00f4185849514a210fc22b845514b229541b781411492079c52681a10ad204b42e485cd0b2a195c21084f482830754669413388ea24941088221043e086c1858a4f149229440a08a5908ae125417d830d14a604cc52a84c70b0504ce229801706520b8c30185df026609640fc8a4c8283114c038801706de138c0ec85e10bc6177c30585490b8a13a417284f502820bec257849508aa2952111ca1d08ea319a063c471018e088c0a8421d85060b3a063c53708e20e7c1d1839513d228742688a2d1892031c4aa8011099e28bc24b84d51452289c66d86531402113410e82c70b8e288a10ec44d04aa084410e8a1f0b8e05040388a230b8a07e42ef81d91461336e1cd86531402065c0d08a1b01ce288a514ca2912aa0b7c22582ff06520c5c17184950c16115c32a8a310ac612c2624c0631439171e0d08c490b8e050266ccc8919af1cb43b185890ebd33560cb812c99a7294452c8a4913da29542b1808283b3138c0ec445188a2005c09f4075842601d2668c049199f027407f4b99854e2e8258fc10f061d1666024829701fa2e6458f408380e20dbc27180830b3213d2251c08309460b9a64fc071010104be0e78c9e80eb173c2ef812f083e0762010c0cd0192008403a432d85c20cb2666c0d3013a0a6c080407381d201ca665c11101ae101404a828301e933261a580fa998f035c27f4cc584860b3265fc4c5180932d61e68542994f28644f3836f141d12a6254818a9933146411b880098f30e840814c2f88aa12521eac3d502012d5e0898b569847156c2be44ab86020b8a24dc4ab03110e16069829101f9092e05385230496304a19dc0ff01fa0e1424d41d78b7e075c31083830675127e1d4849e807b0f2c01e4bef821e308a184c3ab06111b5e29586d681770ebc05d4623869a188a5f5c55b18012f3e04e81cf028e012407f85d98bb216fa19cc0490671181602486048ff72ffc19b464980621922321c09901fd0b2e12782ca8c2f0f2c63c4605852e03fa289c29d10fd13fe1b38bea878304ec1e044a38b56182224fc3f106e10f4e302864c8157022c05543d18b7e08cc310863d07a20cda0e2c0fd038a106c2df43398afa15fc25d828b03ae03f41e983d708222ffc19c449b87a610421efc61b0c7a2dd20ebc5bf0466))) (q (q (ReplayFast.packedGroup 6 0x21c079810700e61f2414f801114fa161c03a8085010e03cc08380730f920a7c0088c5d144902f603a8085010e0a7c2c38011045a210c05e84bb098a21bc0248ccd0b7a16fc2f3841b042a072412d8283144502f62c38843017a0fd4042810701e601d4043822d0182115426d834b05e6030e1268bdc8183104c5dc84950afa0c9428b886f100201242f485c1199902f60428075010e0044116842508de1304294847303fa0f841f283ed0ab60b0415380f510861f2403d80bd17ba030c06083a4824301d4090815118aa109421784b909b104860088a2a823f054462a85290ca1041e37086e50b0e1ba2079c6e30dd6161c37340c78212041c1d183ed166902a60a88c53086202a2042c075010a0ac42dc8254810b1adc1e34083872a0dd420c40118022020c09383c68107004403a82b102420952008c083018e02142a780e7078e004437286e71941039e1628ba0818f00f41e3811f0f0e161c3c240858f1200e40424087907220dc2c3883a810b047c1e34083816a01d4091825480eb090c04183c70b1a01d441980048107006403a40818dca117a03ac07504860f1a03ac833007a00e200ec3c7007a007401c40718b1a0062021c2bf0bfe214201ec58b0b1221e201cc87b0b1a21f201bc03706a22f5a01bc85b069e215201ac3f3082100ce1ef8c08803b004400cc6e50dce117a008c58d000b1b8c370845e800700741808037182e1072000c003000200e40028a0f003228340c98a05095a27f40358a1100c601544a989ab003a03bc4f380b9002200f4019803502fe0bec509845905d500f607789e7002202e42d085a50b5217dc64f8a0703de28641778a130a660c0c0bf841c807300640028001032600e43298a51007a01ac53f403d81de064c528898f150208045428a6713ea07b452f803d00c6257a01ec17f0a6601c418180b90022107432685a9010100e60028001033200e200cc0050002064c0cc8003095a00644fe80398ca629c200cc1f5140a01544d580c7135606e45008c55043e06f2002c0010326000c0438005003200e40fa8015089612645028a1309aa284419480e70c1619542588563124900e600c802d000a021c0008003007a28345098083018a279c05c801505ae00e40f78a0700e2010c2d380808087010c4d587731402059c03a40398326281400a844b0072039c26a8a1080730b7c6538a1913ce02e42258039010a158c3d940858c1216542af828509ee1e7c11e8778810703bc04340438262010c00e858e807b00640028087131e03bc1008a8b14d600544fc80b9007a07b4530403d86de112c0388083095e128a00cc005010e00040c98003010a00f44c78a6b04022a2c0ff81ed13f20064530403d800600040c9803c818f06fc50b408583ea00f6502806312a500e60798380800b001417e8301007a00e200cc36f0032112c2c882e7095e021201ec06300d6258201cc00505fa0c04000819312b201945294005810e00040c98003000a281410081ff03ea29644f68133149500160438001018e11fc22582df05ae04c45b581ff03da07d4031805500d6031409f83190072010c4ad8a6913e2296c00a801d01ce01c40024039807227fc4b380b902fe1dda01cc533007a25444f784e3007104fe4dd89a9026626c2063c47f05be000400180c7140201544d581bf037a285c62a821f00c601ac506895314220c640bf8c44818f000c236813f00c6254c0b580c6827f000c043801901de279a099c5330079031e00f8c190896121a043c4ad000627f40008199032629344c78b6b14e629e404389f30a62031c01ec0190896057401e860b083e193c24140878332064c5268b6b14f22da4212898f14e607ec0f88a6314ba021c063c30100c62572043c4e30a66066401c895d010e10740b48c511445021e27185330896193431a8132807314cc225801502fe0f4c17184af09e22ddc20e40018006280c01c82fb027e28f40008a37018e07ec4f54001827e28f4225803905f6000c50180870006280c01c82fb027e28f42258b6b148e28e44c7856916d229042128533018e27ac0f88a3509c613c432e86630b9e177c305831f143605cc1718001002a07644ab821118ad05ce09f8a3d1472067c519832900d628fa063c98f14820064063415d80321992043c08703fe00644f5413f8006194c501408783fe08044f58a47010e199201cc003140600e44c78a40807300e44ab80031406194c51e84ad060204fc1028a4703fe07ec51c8a370ad205fc2b7882a827f00e44ab80031406194c51e8301002a031c4f540878402291c1b78086818f194c51e844b16d6291c1b786650c1216540438a390ad213dc27a853309c628dc0f48a34810f07b40fa8a350b2228da01cc0031406263c520844100c628cc0cf8a390402291c4c78a410ca628f40f681ff03ea28d44f58a3709c60064299803d05fa019451f4003832e000c4ab819d002f018c5194003827a005c5068173095a031c4fb8013032e0674519844d197617242e585ab0c16168c0738a3f0006111426a8a40800705cc00989e901de1fd405c8081010e000c1708038802f12b409e80c713ee065c226819d13d207e40fb81e713f61fd400b8a3508a20dbc27185c90b96165430584f5095e13a2063c197033a12b44f4815d027e03bc3fa80b9146e031c0fc8a46818f06740cb84ad13d2) (ReplayFast.packedGroup 6 0x3060268b1e81770a0c259408381461782002c833000901d63188629196101c61ff8b91024e020a01ec3ab05c20d3417881dc807328ac0ba8a008067148424685468023262c4bc815912d900160088005078e0a1c002885300790016002801100e22ec40084021869e03ea00cc011000a16346028018802300140108075078e00e4019851f00222e5c42f86e90dd6150465a844f05ca11d43c484c5082608ec43881cf017500ce0108075078e00e400886e90dd600cc29c8be281770d445934033804200140198075078e00e403a83c70022147c2a3839309d62e5c42f86e90dd613f42858b9f02aa0fa42bb887106a2214431f8489093e0b844344075856204ca019c021006621dc03a837d10f901d6010803310ee00142c683c700ea332c3e540758b1a0f1c14180e30b1a00f61e38011174500ce00280110a9e00cc01e851110ea1b7c36e858d078e2e643e28407050e038c2b983d505a500f62a7803d08062eba01ec033000a21d42c6803c80670014008851f180a12ec2838b7d196a2f243c183c910b219644318075006621aa040c6250b860e1201ec84b078d0016010800510f500de1538420804300dc01e83c703a600dc040801100421f1c01e83c7054e02ea010c081006e157c01e83c700422f7400880c10132030c420829d01a604042de85e701e60a0c06c40f390f204c441b40c3806e00f41e3801104fa3242040c037007a0f1c2c38081183a210a040c037007a157c2c3802117ba0fd406187c905e6020442e835310cd02062af8021006e00f407981070b0e0fd45ee80c30f920bcc1e381d3064a020443740c3878e004415381d3017704441684037806e02ec2c581d3078d02ce005800d016631ea05dc0370b160f1c0088853018500de209801101762f241e485410a3e2df401087850dc61b8417284c5091e113c267848d098e21b401b81cf078e1b5c41b8c55046a051c576856315dd00de3c2885b082600c443981210622219401b8606824326542b189928177048401087850dc61b8428f80110a1a154443983f9172e2f8c260885b072630041f4857710da104c01880ba8267214c008811e82431b8c370850b17722eb460040218042048405ec6e30dc218da010c1210dc20044371803d078e00843e380c110f202f415282a3106e210466685bd0bce04c664c84128243162c1e380111901047e0e980c385060b4a05ec12907b102a614f8cd081030d3c433407380622f6a008c0110f0201ca03dcae113a606e457c40738022091c039801101020f3412783c700f61e242c5878480f7104c040801100e6093c1e3853b077e0f241d3822d0152162c41b885b10e600c403d40bb90ca0b84311407b87f2026c1498147039e02fc2d785b50b6617942e885fd042a060415f81d5027a09cc2b2820d00f602ea054c87b1076217c43b83f10c920d4c434408180220204043cc550cce31fa040c0730022147c209822d010e0a2c0408b8318460aac1e384bb039e1314054858b10761f2c43881470092176466840a9906e1f1c4368147013a03040e385db0bae17042cf85e7020208641eb833c81030044127808700e6004420983c7055e073c054858b1076051c04084c510e2130425f86e90dd6147c5d583070a7e124c267885f06a22b92040c073078e162c42286e90dd6004428f81550cae0b941f6855909522eac0fc81eb08fa02f404040a988260f1c0e782af0a3e1b84371883710f621040a382770152300432b82e507da156437186e1175607e423e8ae1017b0e8426640a9878e21ec42082770dc61b8428f84bf09822eac330853f03ce133c570408780e6004412783c7010e162c05440878a3e15fc2ab821b0dd61ba404340a98a3e15fc2ab821b0dc21b8c043c503173e142c29f408582e22a5a040cad115c2096c56e403387e600ca03ac03710ae0d4c43040739762004200ec21f18a900460088085082621e403a8837003a048404280110dc61b84039801c802300740428075082608b400886d301e62e643ff81308023021c00e801100ea1ffc05e80810a5e104c240822d015220d4206883e8153021c00e801117420b0c5cc8075023e02f423f841306ae117c00481350da21b6c02781470092270c0b889bc810f00740088b990d32117a008c4130102161c00e8085002201d404381070186211409987cb054e02a461941338102161c03a8011003a021404380c3108a034c05e841300ea0214043852f045a2d52061c4130ab615b415185cd0f96051c14f8a2481030074008807508261b9441c808100e61f240a3829f0186156c15185cd1449030e00e8075107221f414f83f5017a11fc042884301a609345ee82f317be0d2c2df81d309ba188425d84c510ce32dc437401d810a007205ec085003a02f403a80c30da61b4422f40c380ea021405e8b9917420b0408f87ff0022104c116813101861a6437086e50766146464c884b0bca13ac18941318d361b5437380d3082d030e2098147080e2f6425a8651098e28aa05ec08500ea104c04380f3020e051c05e887d00e61f2c14f8c990bd2170460e884501a62f7c06140bd810a041c0798075010e104c05e887900e604863e38c990bd217040608ccd183a2102060c045009221b42628c97068e0fa465940bd810a041c07980750b0e01cc3e480c105860a8c0908c5d017903062c38075010a)) (q (ReplayFast.packedGroup 6 0x1d9a049c55f0e9a0b8416c843508561b9c25c85e280e31d3416c8435085631a4092862b0ece056437384b90e86180c3ad402d8ab6049a010cc690ece0fd45ba863d0c3630543a64019805a008400c807101261aba038c02d003220cc3af8021006e0b6406980bb0d222a6403880a50eb61be414d809d01f502ee00c802d10661d7c01b83b501761be45d982330c7a00d43a640bb806e008407b800b054a013c14e8049024626ca038c35118fa1d0a016c83300e206f43b1854d01761a3c01680d30042095c01b840b053a2f7c2dd85bf0b8618843a583230d3e0fec3ac83db19160e1c1de812303a61d041a68c0902ba0cda038c02d004206f405d80d30fee01c434786f70a3208e45aa86ca837b00b407b8257006e10d400580e3031600140278049030626b205dc02104ae003421580a50506023c5b4824d09c9029615280ba805b029401088330d5a00b4088c5870d6500b60e98257086a10c4005855f0fee00b40ab818b0d36060c34b80d1828e072c56840a58042024e0e982830222309a040cb0f15fe066c553402d801a002c0528c110df9008604980210b1a03440108081012600640de862b0d1e0b641af852b171a1ab423d802d19ae0c6432884070a9e131c5da41bd81a2185c04040d18042020404980d118fa18ac347835f04ae0b6416d85890ec630443568cad08f60e5458940d18042163404940218032024c0e3803701021d7c63e8691037a1d6c64484070a9e304427f86af0e9a034414880990041071e3158080837b06f43af83fd078506f60de82d9153106f634883b519121d3401a8c110c7a1abc1198ba8810320cc0404181812a12420b9c28f0f99057621a818b037e06d4519408181260064040815d0b1a304466b40818126006401b8173006e024c2c687410d5a0bc43a58323069a0124356803701020cda0b9c75f0d5e1d0c06983510e9a0c8c1f9859882bb05743af409382e6006401b873101261a8c0c0871919120bc41d9854f0e3a00d431e82330c362ecc5fe8cc10de1060604986a310921a1438e83f3181d024e36287310862002c049871910920d7c342824119122fd438e86f102ae09541a78ae881273224215843105f61254362873109020b640058bf50de2055c0a3823715ea2bac1bb809304a905ce419872c82bb304464441598776322a0aac1330e7902ce178835107a1006600c812305062e9200ccbb10f020064396871d07e600dc099871906a202cc342840b0e6a15340aa86a301a62dd431e8233066a2f7c25d828b0435055600c87350f021cb438e83f3006e04cc38c835104ae10d4218800b171a043c0c5815702aa12bc1e341558e3a0bc416c837d06ee18e451e81bb144d04fe31e8034820327944e7810113920b0c0d389d6820327644ed8213139102ce3c08019006e04040594117828e30da080c253190102ce08b872d06a20b64080873506f21c941f8871d064602cc309832c8167186c0598c088203040438e411798fa1c62080c3230e5a0d3c16c8a990e4a321c0518c7d0d4605cc38c40b38976301200cc117078a055409f8019006e0564080851f0165040606982910242025c09e86890d0e0c8c178834d00920cdc293810082b316e408bc155027e045c00c803705b21a3c0ae832302b21d8c63e8741069a05cc54c875882e70fec1b182e107561a7430986290656158c1b8415984ae05620aec1170e95055608b801904b20c34347413f822e1ab400c85b90cf9045e08b813f0b16095c0aa86b302b30f34158836705b6147c6358cac82ab045c09f858b0522034c63b815501f6025c643415585b60d9c1e68c6b0a3e0ac412b82d9195a2a643ae413f8b16006408b867d006e0b6434a8c7706f21a341d4851f0a9e0ce208bc58b0032304434a80f38146321a00cc0190b16045c05a82b1182231dc5c686fd06fa32141f8813f0e8e19243674019822e0c3400c837d0eb1006608b830d003230443b14019887200dc08b8257001a2e3414781e5061a10d412b818b0a9a02d420582d9027e1d0400c8c01021e12ec3a58c0906460b8430e8a5f01e628f209fc2d905b60f242498bf918de0c6a00cc2d9021e1d2c1708a7b147a15e40c18018827b0d6c5fc4117827a162c08b87810d59045e09e858b006e1e0408b834b17f21d041a6874a822f04f42c580370f022ea42df86210b76034c2a6874b08160c8c1fd838f070e045a09ec13d175208cc31e8781176200dc3b183b50e9e00d61a78034827b2ec4359413386be2fe2093c40101b613fa090c523026503662aa80d8806f00dc39088330ea616342c581210ea9036606f84fe806f036401b87ff0ead00de01b8755024e161c3a9412781b2030e09380c281b303643ab80370eaa161c3a980d90eae00dc3aa82d906f61d4427784390856145420081270862002c2dc868b06ba1cec36384950082120401889a681b303643798709006e1d545cc86a9176616f42f38c990d8d036606c87f70ead036606c8753006e161c3aa40d9854a0362099c3c518f504865d88756806f00dc090413193d227f201bc283049e04c401b86a88263095c5ca87530506093c306875108720034069851f02621bcc0f2829b026611c460641338de6027407b80b307921d2407d41318506093c15282c882432e143844107869631d43a440f384ba1a7a06cc12705063312061c4011685) (ReplayFast.packedGroup 6 0x39e4c780e7190508460408191156507fe587818f1661039e0e98187000a07fc07381fc83ff039c002821103a6061c0ff421183a6061c0ca819b01ce28ca106c1fd03fe06540cd8a3283ff28140c88a0283fb282c51c818f149907e616d82dd0682002a0fac00503df118c0f781f50322067c55541f5956e066454e41ef88c619a40d08b02830f101c3ff8287030d04061fb8100830f061c254857283db07b455c8b05031e2c820f6c1ed15ee066c54f41ed832a064455641eb951e2a440c88a9483c7078c569818f15c1078e0cd819515a107762058ca283b306c456941d5800229b20c9c19303a9075e0008a4283ab2ac459c819715f5073e06982271765064e0c98acb031e2c6a0c9c193183d00e60e780391441073e0e78a6b02b6284a0e7c15f02d22822084c6b5071a04220e4c3e90af20d220e3c1e306d106f602481d6836f162c40341a98a9206a414c829f0fad06a628987ce82f705b40db823b045e1e3a0bcc3c90a3e2fc20b6c16d0eea06dc3be416d82da201c11c882082db08c40db880c82cf2e5c1e481f90a7d058e2ab8559173e30920b0c587112105761a8864882b3092c37d41578b1222920aac58b0fa1052e1488295110904fe14b828f0fb504f60dc81bf15e5049e23180048243163446541118222252a08cc91b129a0dbc4a44111929a14cc49f40cd8232049c4988933022224ac61c8935033e0012065c39d0722032c07480cc82230f94088812102670e6c095c4cb0af904460028111023224ca093c0671245048649881191266066c002411b87ca32a208cc0eb124504460d081951269042e48c80b91225041e1b2867882030eac3dd40fd8fde162c3f940f991a6235407187dc81e724042c588fc81bf0e7c2bd834081b3240c482858911b5031e44e88890b12226a061c8dd11b6161c46f40bb994a0aba05bc26904cd00f61fb803c814b14ac287407f857613ca03acc71001501c6639800a80bb129c217818880b3156c5b9404f853a12aa023cc65063a18ba01bcabb02d62a4a008c771002200dc500401182c60584008403782da2882016c02d006e200c0bd817912fd00de016897915be05f4575402d805a00dc0b18165133100de016898b02d62ca2016c16102d2059c4c84021804228bc0d68a1a804306cc0d38a44801b012414b80fc8017002c0064019875a0d8c20582f100e9002e60e800a801b006400680210a5a335c016800a80330034010852d19110036634800b8032002c419870c8017006400587010b1a0082005c01910661c34023802101c6074c00c88330e1a00dc383834f00420064419870d0766011c07b8037086a10e400684310016161c38a804f03162e843fb854f00920ce44d6828b0af61bb40f28157135e06b408040478042006403880590e1a011c2008cc700fe1c042a7805c80ff011c00c805900e2046c3864071808e01c403f805918d200842968cd680ff011c185807e81270e8c5e8407f808e0aac5ab405d8b121c5202cc047004214b400c803705b20b6c2c680930e02322406f855501b20aac5e885810e3a100c1ca83a309760d3c2a9810b00b201fc02e8316812700842c3801900e22e6438a4071823215b2023c021008e1ab400c86a102221ab43ff858d0d45011e00c86a1008e31a43594047808e1a8c2c48020808f006406186a0804301c400c802101261a82010c047005a0294010804700322e5438040a5808e008400c8037014a04846368097016e1a0409e87070e0a1af4178834d076e012411d803112ed02de5bc80a5808e0064052802d0dd90296005843102ae01c402782950562006401b804901260abc4e381470d79024e016804780e2011c0108019006e1c3404982a90d5a1bdc04e80490ab6147c3a58323170e0d2c1a68bf90e81024e02380190e1a191c010407d80022952038c04700420064038830d0e1901c63138020808f0084038807d0c4e006401b800b01e61a040238701054e046410d83d9018e06341248c070d7a04cc0e98705008206a2023c04702661c12023c34f06aa12ec602804680fb0064313870680e3008400c807d00e200dc00c802100fa2fac09987070e0a0ec401a863d0c360124282407d82661d2400c8037097601f404986a706aa1a92049c13301261cdc1d88749006e147c2ad8338812704cc3a4803706fa024c30d863d006a21441d88154812712ec65b407f8e321c946048bff10a101f638387050762302430d813e80e32fac35040478b161c52017ca43145a06e40d389b900aa2952010c0210e9a00643888037008e1d7c63e8743069a00bc22986ae805f04ac01b80190e2200bc00580f7009e0d844db4047806e00643888021005e1d3416c800b020e114c0278a99023a1d6c4da82e1008e1d0a017c0450092187c35740218e9a00dc00c871100e21d7c01787430042048c03e40218d220064388802100fb31a46444021806e0d3c00c87110042011e35780370016013c024835f136d00861508bbf1842011401084bb176d00be017875b0cea0bc43a680710ebe0d3c34883b5021e00d4357863d013208cc30d804901f100be178874d00e21d7c1a783f30d220ed4191867b08160b541b182e10126043c1b9803504461abc03f807d0c7a18fc320802f016e08cc30d8615091218440a580f918120cac24f830509c211ac02384970892108a049c09318d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2fda02dc1af02d9015e20081130cd6105200ac05700aa005202bc05b002a0e340128c4d00ae1372023c52b178d00a621282dc804f118425c401580b604dc02e8c39002a01ac031821116da134426581d3004e0b6c16c81f902ee0b9c25a81b2804f00540e9805d0996016c0358211026e070408d8beb18020fb424e8027043e088425c4027829e0abc01384cc802b01740148b6d002900a602e84c700b611dc62884c902a600a40238319187205bc5b684c513ba06ec00e800485df012447142dd885e12e216dcac9138206fc55042498a7a030a0fec1fd06a60d3c46741a7844207aa03dc393073e30fa02dc07b00a6016c02e8b6d1872132c0d3407b80b601745b684cb00f508e63d08239111d078e28f81e284230b6c16e824880b701745b6805a81bf0d0406f82f9109d07f6469834d11c1069e0fe800480b7016c0d341c1896a19420d3c07b00a6070200ac015042105be0b78aaf131a05dc599407b834e01ea173c65103650b8e5b4898f08ca15020b0c1611125042e085893c832f2c145a0819715710796074813081e703cc2c6858911fd06ee62382fd05fe267202ec05d03ca06ea15bc2b7168d0796252806703c90b665a48b11037e277a16bcb0b157e065c5a2413d82a210945b4405b80b604f216acb61095216020d8cbeb03610ade5628197162107e64c3899f037e253a02dc05b03830adc511411b8236326c2c1839518fd06ee02e81bb00d6135a0ddc00500ce0b0403184d503f204e40c4849b030a0dac213842f05ca036c24a8c23020e0e541cf8c40827b04f45798ad3037e271209ec1c1027a06ec4f141c1962a07044e542d1921a238c2c58908824f13ec5be405d80ba0b4426f898f024d0b4625282d085a7148c1238b9685a301a40f2c2c100090766336830e8357091c2a040e1864e03820d3c1ab1396069c4e241ab835607620dac26d09ce0792093c4a5024d06ce0b8881f02e2208c2c38820835b0e4c1ca847d109d017626c898f00b905c60b8882d0b1620c20cec94712820dbc48c41718b1216344174015802a06b40d589e282df05bc4b7817d158905be0b8816f1339017602e893905ae049a02ec19d00b9038607680e107dd067600281b3033a06d20d9c1b3169506d60d98ac880bb049c1688aaf15922a5402e81b513810b46002812705a20b64002812700ba0b5416942d992720b5e52680ed019d0b56002819d036a2d2a169c9d3033a2782168cae1033a2bc2167c88f028e207a164c8db11ce0b8446941c9898a0722163c7ad19721ea200dc35f0035099e13388c6858b31643ef42c1800229d215ec429123d0ade53b81bb14710ad62c48c9c855316243f841498306286a04fc149013e0862153cc6908bd05ee158817a8027004c32541c78aba071a005c4c1097e1314005843c854b301425f84c1197e002c27c42a183f2171a143c33304990a162928caa83c3078406e427d8b16241a126c323049909a63dc82311151099e0c1887884bb0efc284848f0a7d094e1df853e849b0d34319424b86a61922124c3430015090e118823b1015089e205884683ff17e40ff4223844e088a11bc397074614fa10ac77f03a200120a0c3a508f20502084c76f04761f02053c0a7048a0ab410a8115021107fe0e881fe845318fc01a4227857a0ad4527422394960adc53242158a560ab411441c9839215f2108c9d3166e2be2059c24b18da18da03accc900e9003602480b30019077e1238541091a123c2818bb903bd07fe11782be83d72ee460041e3879214fa0b1c163191d06c62548c00830f060c0eb4129855a058c2db40938126154a073c15f12f102065f4896e807f1314087803e809b1634387403f809a0d641a2834707d631e2009c1d3002604a45e1401f87c609c200ec081003a06540ff401d84222b0a00dc03f079620f465782f680270a1c009845716d1004e00d80130246074c502401b8026039c0e981870fee001400f801b00ca014426e89bf18aa06c40f5401b803e061c009801b036226fc0298a028037039c0e981870fee0014580801f002625ac0be81ef096e006c0f5801d095a1fdc0e9834b06c20d7c1ac84c900d20b4c167822d0516090a00fc1d3030e039c3fb8005002606440d381eb003e01a4505401f83a6007662a84dc80370bec175801b03222b0417e8301158601944b7401b954a0bf4180808100ca25aa009c18703a6039c00281ef096e2c0400e819b031e004c17d82eb161a0bf4180808100ca261a009c7f701ce001400e818f0336074c0c38b0100360d7c26e823702e2111c0d889cb00a2261c009801e8037039c0e981870fee0014580801d02e2063c0cd844703de12dc1758b0d0036085426e8c5503c6007c4c380510362272a10ac0691471007607381d3030e1fdc0028b01088e07bc25b84ad0446007410a8013044e0d2c1b0835f06b2132403482eb05a60b3c116828b04920c0400f824284932cbc0ca8afc848720a44138777104a202419183f301360cbc30985e50432145c328422783a6061c3fb80e7000a007410a80131602088c22381ef096e1374113801f046f31540f1422785f60c0c18082eb1679007e00f846d183500760c381d300c2019402882d3059e137400e81e3146606540dc89d28447074c0af817703c6313c10ac98d032a260a109c393072a11f200acb15036a272a001c0150005) (ReplayFast.packedGroup 6 0x80c65a403b850620cc01d809111de1e8406088b305aa1f8c02783c681832de401d4091807614ac13f83c7002e091c1be8b9705aa01c404184eb01221e943c9879f0ed61e6402f85ef0c5a04043cd4091878e005c01d82d500e2020c28584fd0a56091c5cb837d04fe024437f88b111561f5c3e18be300160a2c1c98ca503d60fa4060885106960d4426188ae818318f41198643009215dc457409180760f1c00b82d500e2020c28584fd04e6024439987e70016034c0c18b65053a32942dd854b198502461da83c7009e0fd416a8071010613ac2958247172e0df43f087dd012218fc2cd87de81231f8424482c506e1020e123852b03be2b9c609403b9066017401d888f01061f8c13f83c711660a6c15782cf012a024410d4083906600ec02e80830c4e22ca041c03b00ba147c041808910660b3c12b804b078e02540a782c9030601be1748ad68077017413f803b00de1e2c3c9876b05361dd41e382af012a086c053c1470123060c62a8ad480df017401d827f0f4a147c0448799012a0f1c13f879303061dd40e5878b028e012c01f814f0f3a1e6c5688351095e035201dc05d04fe147c044803b116e21fc40888ab07ea092c456403b80ba147c01d8089076a02440b7882311261f9c46b809b00dd024601d83c70122013c3e7409180ba147c13f803b01120f1c04882af04361314053804f0fb9029e1fa824b02ba2362048c04f0f7901be5ae8bb280770f1c02e827f0a3e022404a803b1046224c45b88d70062051c0c1804b007e053c47280d112ea0d440378ad88077017428f8089076a0f1c1be827f07ea00ec4588811115600c401f88af014e22b201dc3f500ba147c04483b506fa102401d809101822234443803107ea0f1c01f888b1112029e1a880a6818300ec204805d06fa0ed428f808904fe02541fa8091078e012c087814f0181035656d84d315b103060a38148814f0bc419182e1013f12bc5f3832a8123153440e8807102e026c0484095831a06c2048c3630d7e1b0c1e3883304e600fc621881b10320bc419182e1095e183c08281530236110c276851b097a1212044c49302cd020e28f850d077e09745bf817903ee0bac1bf405f81a6070202ec017078d00f600b8004807714b401d8004803309fc420401780760064141827f1196005c0c18b8d1152043c0258833122200fc0c2890d120e0d3c01e80831062053c0a3805f01a100f6478826901a9005e01d8019050609fc46587f3030623c40e6829104e600f4047811d03760abc12280a5002e031201ec8cb11e207343f982910f72186411d8830807700ec2c6803d0076006414188330ec21d8c13f81cd119220bc147818300ba028c0538083011203044538045120a23fc485814703861774126405d905e08f4464828f0ec61d8402e82af012a229a02ec11d011e0914048403d8076163400c88330f6e00ec139823f039a09fc464828f0c321fc45c6810f03060a0c0c280d480770a0c00c803b04fe22dc0c187350e6620cc477803f030a239446f834f021e14d451f403b80320a0c13f88b70e6a1ccc41988ef0fce038c01e882303060a7401d809f112500ee04787350e6602ac122803b018900f613f88b70fce034c41988ef01c609cc3d2818316ca0a7411a85bb17a617b4131854b0c0215f447284bb009207140e58822803301740c0808304fe03ac0518185011e1ff401e8019050620cc0258b710182053c2c5817101e6036416888a504ce051c068834d00bf017c56c4181807a09fc02e80eb0ffa006414188330b16061445287b504ce08c406ac255146d00f602e801905061cbc39880d50146022404180c111ba011447184af007903564198283003223b43d183b500ba03ac13f88b5030a00fc47180d5018500f641980c3064623b41a7827f116a15341fa827311aa093430e86150ce60cac01e856a81ab0c8c1a78183030e00d451f863d06be134c264861b11aa28cc614863280bb01742c5828304fe006445a854d0fca01741fa840901d609cc06a88910536060c0e740d58a9a034c0528183009e0a741c489210f4617cc2fa83db0ff217041908393109a15dc177405d9066006402e87ee813f0abc04ac147035e058c56a842502a1024605280c500c62bda02ec8330506006413f88c711da0a442a680eb04e601744528267039d017641988c701a623b4148854d04e6099c0528263039a00040c385f10bda28cc26885d50bf629040d182bf02ea06ca01ec2df049213ac0c088e880330a0c41985890b0e33643948019012206cc02e87e3007e022431d88e111b6234c473848100790176419809104fe22cc2a6827301a60a741c485eb0ce20b6446d40198b0e162441987a104fe22cc39487270e5609cc16d87e3171a00fc447823911c2060c02e88e70032236a02ec04b021e09fc04a800f030a03740f38a3680330fec14c809b0a3215341b184ef0032191416c86710cee179411384a1013e017406a859307710b6e419804f0f410b6625783fb0ad5024627584ef0122239a16ac0eb0ff908d60c1829d037507e60c181cb18622bdc0ad8ad083830a741c4404f81a6013c5b241bb835e28ea08dc2e107ee046a0d7c18d05a905be41182351125054e19182f1069a18c4309832a820b0fec082832a82370bc431c402380460102089c889046a206205ac0b5035e08d4448405d8a32)) (q (ReplayFast.packedGroup 6 0x2de24d80b70309036606c82b6837f0af464a419b83362a8a0ddc1bb0332065456541bb9546068458d41b992ae06544a94073847601ca0d8c54f080e0a942b8407b8a6e0fa4262807a81bf14dc1f484c506b201ee2bb82a100f6037a07fc323069e0a5c024803501fe0cec1c587fa83030ae400a417b887606c204fc26d013d04a62c682b4811b043c04640af815e04a205ec0bd054d05b61a7848105c20ecc2d840df81be060200fc3e1003d017e2168135086e12e40f7405b80b605ec0b6805f0f45065e0cb81b9153e068458441b9832a066455e41b1822a071a0d7c08b001d059645a88b301c61f5a01ac2330c7a16fc31080350706196a042c165010906b61d481dd045101e603c800e834f101c09dc00d17b100f609d8135011e094401e41a584f602520d1c10f0125063e06681a30322063c49741a39272065449640e583b6010a050c0f101c901c603880a0832701c448b408d80e20232041c0710105006e038801a830f01c40d340df80e2037a0c1c071035906060388c2c82e701c40ec417180e207aa094c071025105be0388b8e82c701c40b1416780e219b20aec07108e9056603882e482a701c421f414980e22d6a02cc07100b10516038845e827f01c419240b180e202c2097c07117dd04b603887c2824f01c425a411b80e218da08bc07117c504560388baa821b01c4281410980e22d8a082c0710879003e038800e820325b44cb8195034226145b6899a81b303645668195163903660d08199155103560148c2e80eb0544014807481a30e6c2a140c980ce2822060c275000902f614080bc815f14ac09b813b055a02bc11540bf8ab6318a02bc05500d6015a05ec55518c502d617e89a480fb01f416040b385760052056cafb15c606e44ea40a1823a0f2c05040a7880a003405640a381ae04345e6408d8096023203ec07d0322075a04fc49b04d62d9a04dc0e30fa901de0228077008500e66278038812f2bec59d81bf13a9025600680148123166c2458100811304ec09a80428043008452b407598aa317426c406f87ee0c22036c00d09c9017e11d80b480bb003416540518a3a049a027c00d04150116006820e80870034104403d801a081a01dc00d078100ce03280510422043c0ec400d8512003200cc0a5055e06ba00bc54f0176165a006c00d05aa00ca006c833001a006401e87610ec618dc3db801704fe232400282730fe2024441740339066003400c88a7007a0df4487827f1192001428f8095030620bc044814711fe012c0a7890505c201ba00cc03d0a3e003400b883304e600cc00c827f06fa1c2c38688c30c6e1e541d7803b0fb2204c04c81d1047601141698297008501164198795102608ec04c82731102022414a804380ba22e201dc83304fe0df4461870d0e1618dc3ca83af0032147c4098089117200c41fc883304fe00fc4608043117d00664198018806700f40068017056220cc12b837d006600ec0228071012a013c059808305a61db43d884eb0f52017c2f7862d02021eb2027c2570a3e20cc0d482af043631540278251196a085c10084cf098e064a027c77b022e1e32022c0bd0f0900ee12b883304e601c404a803b0156091c04184fd0a16001402280910d56140c5f1800b03d606b40a6800e808b013c3df403b906604bc12b82b104e6090c00281a9055e186410d87d1014e1efa019c03d06fa095c28f800d002e20cc01982d5012a022401d8785030620cc3bd878d028e1e14025814f058e1eb456b84af05da2b6a01dc12f00760012021c2e1069a0bc4191809e8077012c08780330a3e022412b8095106600ec39f86c90082060c018895680770b54025814f00e2043c12b809500762f8c0c181871466132c11084d1035900ee038804b03ee079c06e800e801b005c139803d0a3e09fc1be803b0b1600140068713118a1f6c38a83a90c6e20543cb81d10476026409f82bf0bfa16cc02180be801b005c01e858b000a0df4139806d0522034c04d800d008a18dc36680a302b10116643809700e900360698291000a147c34986950f660ea43bf821501461e4412382d317c61f0c3d58393072e060c00687af039201140a2838481470a440ff8b8a813701b400b858b000a09cc04886cd002e00f401d858b000a01b413f837d0522034c04c8075175216ec2f6809b03be13f428581730016152c600409b81a6147c1588cab0a9605ca048c29103a208ec30c407580ea1d72036c017007a00ec2c5800506fa147c3f686b10d660ea431b81090f821dbc0e88091048e0b4c05287eb030600c451b8af700da2612048c76f0f82042413987d501120a3404d87eb00bb0afc0188b5e807700f413f851f002e09cc12c82d50b16001401d8797110a0ed414981cd013608c415f85fd0b6602fc40a8043811200c445e403b802e00f42c5800504b200ec0e682d50f220df43d9828f0a3e09cc3bf8089045e1eac0218351007e1eba01dc273002e00f41be827f012a0b542c5828f0a3e00ec044805d11462264407823b00860d4401f889e80bb00141398231057e17ec2e980eb030600040d2403b825e005a019c2510a3e02440514017850600ec00b80b300b9005e01d827f078e005c1e682510a3e09645fd8033195632d41f28201025a03040388095055e18dc10d86c1099e07e2060c6ff0e0218da051c251079a028c08a80c88123) (ReplayFast.packedGroup 6 0x8ec4ad858d016622a4525815d05c600e201dc08d106600ec051c58b0f1900ee03a803384760414016c27b0009004603e804f002210b421d86ef0df600ec044866f0b161e0437a4011821e01d4019817318a60154016898f00210236047811d009e001401e80a3026a04e40468060814716e405d80a3000a32bc038865f016d02ee03e88a702ae223a05bc07d02c204742c688a91142225c13d82e1020d028e03e80c6809f013c051803d009e16e405d87d1016e03c2027c0f10176013c08781250fa22ec405bc58d0fa5013e03e804f17620952027c04f01e202ec03a823b0cfe054c3b4404f800a01d407881d1080e02dc02780c9019e04e40a240cf82b6018c268810102ee04c2027c40700ea013c61c813d019e039a05bc0eb044624dc05b812d18720382078c07d01761bbc0a987ce817701f405d80f101ee223a078c0bd017603c407bc125178103c604a80c1110102ee5d8807d017603c405e887e81e302ec2c680bd110502ee03e8257081e03dc20380950276001465682750dde049a03ac075101e1ae40a2407580ea20cc405407580fa06da022c04500ce01840788169019d0116033804500c2129403a408d885a073a014c07d09961344031806b00ce0af4014804308ba12e421b8559030e058c28a8151011a02ea021c07d00520af426584d1008a010c5f981511876329464d83e1044a106401b81b282a301f45bc8c2302a20e5401b8b89036504be05980d91645048e123811f855e01f6091811f02ea01f4161812f094a324a0bac12302ea08720becc3900ed05d6151807c801b00340ba4165801a05920b4c00d0389059e00681b082b700340cb4131801a065200fc00d003d02ce00680b2817f003405f4101801a0402046c00d011904be006826e825b00340f6401d801a0072083c00d14e103d600680f4820b003453140f9801a09c2075c00d164101f60e481d300f9039e000815a80fb00340918005030a01f2072c42f02e10386070819903222caa070caf7033e2c22068c557050901d60c4849b030a0dac03a84270866041c5f580bd0a29032e1028b6d019503360068b2d0322066a015c05500c600aa065c0e9039502d60258169032502b600681f5031e156c06d8455185603840e540a1823209d413d88ca813f058c230845b001a140403e4085801a059c4ae8b6d037101fe031898f0ca60c6203bc00d00f900f601e811a80eb036c0c2405f80be1502030c00d0261017e4c7804500ee017c0218061093606140da80f10142027c0684061801a032a02fc00d008a03a40728185026100de0668971006e039c4b6403782ee00da02ec1c70209000e0068005000620142ab83ed07c20174030810d025a07ec28080f480bb000c09a800d00c1005613c8004800700145d3864704360034265818500be191c5d3805d1066003400a851f030a086c26484c50996131c0e681e304a614fc1cb816305d2118455a801d173606ac0d4807500062cb4042807f1885017610d84cb00b9018610d8647031a20cc00a8ba70c8e06ec1598061012e04bc05688b70ace1594567850b02c502b65d38279053a1f9a04bc6ff04f21cca030c24f059a03a401d812c80a702d40d089a2800706a4001806700a62db40568c55012d000e0e081a900c201a418c8b6d00a62c644e68989162e05fc0be80030a5a03ac09280b301f107060068005024a075a0d0cb4f06022d4a05ac0b513420c0c5a840b585fe02d20bac13900bd03364b881750199037606e8192833b043c0b9418b80ce07520c0cb2516520c044c540fd81fa1634154417f962e26241808b1882d700d40544169835e0782090c27501db048446440e181da2dbc070416792a625740d0896482cb0acc00a415f921a09ec4714133822a150208cc16504f21f9c47880e311dd026e04d88a8822309d413d871282170f2429f82f5022903be0b58a0081b300340c040cb83ca0112040c081001a0362040c08102ee057c00681c28103032c040816b038225bc075895281032a3c0cc808101d62802066c16902fe25a2040c08102ee057c4bd40cb95362b340b5897281732ab44be8ade80cb0aac0b3404f80c603bc07581dd019603bc002898f01d2042c027819902860332027c0ef01d2263c08c804f03ba0d9403285ad129224fc4a5891512360c0405c87a68217013c0ee836500ca16b44a089130216250c18087a681df001408c813301de08140f881df0222062c0004133801a0762027c04f02330f94099404f809e07c4006836500ca16b402781f3033a0f9408c839b000a066406684a5031609942c24119809e0d9403285ad03e207cc08c404f83ba076c02781df87ce0f94077814304e1076e002818b019a077c07782050222066407781da82230e6c1c881dd131e15141f283dd0aea062c066893b022225144a6825b0aca232a0efc1dd009f2dac027418b98c2062a0eec3dd001a0f9c0fd806701e901961b2846700c9076e074892683b30f9c1ee80f480cb0e641c8898f0636019418a41d7832200520e7c437097107260e981c8839b11740b141c996da048c0e441cb801a08320e4c00d000a30e410641c5925224740d08926838726044bd819912e9059e0b38b5882b729b451681c302b6263c50a41c394da28b40b48a8880570e4c1cb802a837706ec16b41c192d606644b94195960e2cfc0ca8c391575))) (q (q (ReplayFast.packedGroup 6 0x2600380d9016600f400f851f172e02540048137026a010400780010171003e35d82770d99001e01e851f172e00e45bf8007001204dc09a808901e603c407084eb001e03dc0208036801f11fc07b803101d60d4c0374007822e001c0ac8539098e017c00240078a82142c00780af005e130460083ed07c2045c1098397003e00940748029000e2da40364029822e003c01784c10426150428580af029d009608180f5004a06ba007c02f0982147c014802f0982045c109814d0156003a017c5410a1604cc25f8170805714e4086808300f9007e05f8beb0982147c25f817b021a04ca00bc27504f62322005c11502de0172000c00d0002069c05e84cb002d00064198005000202fc03280948003002c4198005001a007c5bc80a5012a009c031803b00560fb405383e500d614ac0008033005e0184029807f079d00ce0058833000a003400f8b79012a009c031802b07da029c083806b0a56132c2688c39037e010c2c18085043e01ca015c00b000a20cc00f809516f200ac13a827b009500ae0058833020e007c5bc8101000a003404a802700c600ec29580c3016a00ac04d811100f60264605402b994a133c295812b000a018c05282410056056c0238080805701ac03f8071010d009e08480570141002e00f80ab0106091c0ae84fd0a16045c005817103060534007401f801a007c0ae851f0052315425f84c10266045411b853f004e07a40fd802b009d009e006851f005212fc2608115099600cc0ae837d0006047c02c82e908d1007e00f8833001a00140338063004e023c36c8029099e12942658c550102041a014cc23023e160a013c08d0052011200fc01f004e016c0a18c3900a1009e002811d00c6009a00fc005011a047400f405183160012006c10f0019012e09488ca807f05f40e54027811e031400fc051028607a400f8b9280430d7c01c400d8042003421b80050126035c04a803f00ca0c9c2038bcb0a9e069c5d783ef01960e742664021800a024c0c2817300aa072c00280d1012605cc02a81850042009c03b40218096024c0d780dd02e601540c280d717ca12fc2ce802081a3012c0a440b5818209e405a40878ca601ac0318067063200e404380d105fe2a02068c06b00ce2a1a043c06300ce258a019c49302f2147c1e480870066142c072810a80fb01f406840a180fa0282088c07d02bd042603e811880b701f402d401780fa005a00cc07d0031030e03e80c2820f01f40d9410580fa0b3a080c07d0c0103ee03e871e81ef01f436040f380fa1ca2078c07d0d0503be03e889281d701f438d40e780fa238a071c07d11c1038603e872281bf01f447240d380fa23ba067c07d11d5032603e88f0818f01f43d140c180fa1e9205dc07d0f4102de03e88b4816b01f43c940b180fa22ca051c07d0dfd026e03e87e4812f01f43f1409180fa1f9a046c07d04a9022e03e889080f701f4476407980fa22da03ac07d111d01ce61e817701dd01c6240803880cb01f4088809680af09d40944053826e31fc058814080a301440c28c39023a01da028c07d011e263c329813500c6019c035805500e200ec0ce803903520abc0294039807220cc039400d80ae001419f800c8077091404780c4807301f401c80d70076014407a87170116064a028c07d007200ec4198717080e235c03288ab002a025201dc10f007301f43ee883300721c5c04a807511aa059c06f837d11ae01442b2856100f222ac5bc8beb0076233425d81fd037a02a203cc07d11a220cc01c80d3035a233203ac07d106600e438b8587028a235a039c039012a01d403c862700e501e62c6858b00f2030445e4075807216340b2858b012a01d403c88bd12021fac3a2811b01a60df43d588fb013203ec1a5807b11e60d3c0284079800a09d43818167117501d601c858b017a1fac01c858d0b16156c05e89010a6e014407f88f280e702f4079403980fa00e4469807301e500e603e80391172156c469873f16f2225414980b50fd22fac29b84bb00a22f3c414403980fa234c039803911fd01ce39f814480a301f4467807311f201442c488f680e71ce40a2405180a220cc47a405180fa233c2c588f90e72059a027c10900f100ee1be80bf007600b403e888f111a221c048888880772fac019c179098212fc08a401180fa013c008883300661f540aa87ce806701f404680330f1620cc3c6804f014500ce03e803b006620cc008804f00ea014407180b70176162c04c809b0296221462d85bd0b6601cc6018898816f01f4019805101c600ec4198011009e02dc05dc88d1122222403e8893012a15946018091110d02de2c5855b0136227429b80ff113d014603e8833009e229c44781a5000900ee03e80331066004401d86ef0f9e223c0718051112100ee419808d009e00ec3c680a38b161e4201dc075009e0044419803b006501461df8051021a2fea01dc37d0076026c453403b8476001403381d104f603aa01cc277012900ce019807d007220cc0278893111e161c1be8890807301f403a804f106600cc00887cf011a1e2c01c8893111e161c448888d012a159460188870122044a01cc07d1126223c2c38891013222341fc86ef1806037c443888b00620d445bd4033906602340278075007200cc3c888a7006222642c68c03115100ce01980a2807301d4027808d106600ec37d8791114e) (ReplayFast.packedGroup 4 0x2e340028027014a00fa00fc58d0055006604a801f005a00640698015802a02c200cc005005a025400f8003005e161c0778079003e025400080090532003408f8019013e0332017c0b704f20322016c01f012a000c00581210009007e04a80090006068c011801f01fa00bc016890b00631624484402d8006025400481a30046007c07e802f005a162445380a90b7a179c64c8106805b000c0d1801f01fa02540048023005e00b4488402f8b1a162c483802b81fe243200fc003012a00240d18023003e0094014808b013602a40248035001d00a600181a3012a002401180250b0e0ecc07780910a32027414f8049001e00a401c801b018200d4321402985e20a1a012c0df0b0e039a00fc003012a00240d1802300f6007c0714023800213146158359027e035426d401f80ea025c14f8049199e01d414f809d0a3208b42de85e7020a0862007c0c3001e24142c48902801f163413e400b812a16242c58277118d001e2c380968007001c04a80010012000c5f584bf0982002c06d855b000a129405681e901f1000e00680070246000a004c0bf00ca0012003c007007a0024007802f0982045c109854101b202cc28f8b970072007c13080230002060200fcc0107da0f8407a800100d21372007c009022e001c06c80b3003e0574015810f1495)) (q (ReplayFast.packedGroup 3 0xbc2c3807905e6009c657801b019e041c0b68038802b001c024800900062de4014816b0115004605f80648017000c0048019012a0acc2c5858d025e1d94002827500160aac07e800f0046007a004c0090022034c00a80948023002404a8017000900260018009034603f404b400980562de400c8003012a0004008802d0062002401140318062038a016c0030092041c5bc8019028e02a42de85e7193201ec05980d913a2314c56f402b80062de406989110ec2229c04e8107193217a401185c10c0a242a003c003000e0242005c003001603b2003c0070135009e00180c10176161c063401980060254000801916f2) (ReplayFast.packedGroup 2 0x83300022ec40014001800602f40018013000a00040a2870b009a028a000c0030a9e101c5d784eb034e12b4000825f012a09d40a28135027203cc07580e101f60d3c00e83310041000e0008005001a0254008800b00060024003800f07e6008c012834f002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17170 : (runProg 6 (evenMask 217) (s17170,get4 s17170 0) p17170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h23 h64 h70 h72 h78 h84 h87 h90 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s17170 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5322 u84 84) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z1351 90),(R Z7293 u16 16),(R u90 Z1351 90),(R u90 Z1351 90)⟩,(R u109 (R u78 Z2359 78) 109),Z3620⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5658,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u78 Z1555 78),(R Z7378 u16 16),(R u78 Z1555 78),(R u78 Z1555 78)⟩,Z2648,Z4080⟩,⟨⟨Z750,Z5814,Z750,Z750⟩,⟨Z1853,Z7573,Z1853,Z1853⟩,(R u90 Z2979 90),Z4516⟩,⟨⟨Z1010,Z6802,Z1010,Z1010⟩,Z2206,(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z4956 u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5379 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1394,(R Z7310 u16 16),Z1394,Z1394⟩,(R u49 Z2499 49),Z3684⟩,⟨⟨(R u107 Z542 107),Z5695,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1601,Z7414,Z1601,Z1601⟩,(R u113 Z2714 113),Z4212⟩,⟨⟨(R u78 Z816 78),(R Z6241 u16 16),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1890,Z7643,Z1890,Z1890⟩,(R u107 Z3033 107),Z4564⟩,⟨⟨Z1113,Z6856,Z1113,Z1113⟩,(R u107 Z2239 107),Z3352,Z5016⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z5459 u86 86),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z1433,(R Z7327 u16 16),Z1433,Z1433⟩,(R u49 Z2523 49),Z3760⟩,⟨⟨Z594,Z5733,Z594,Z594⟩,⟨Z1652,Z7454,Z1652,Z1652⟩,(R u127 (R u120 Z2818 120) 127),(R Z4274 u84 84)⟩,⟨⟨(R Z908 u26 26),Z6574,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z2043 u111 111),Z7737,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z3100 u128 128),Z4604⟩,⟨⟨(R u23 Z1167 23),Z7073,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u107 Z2272 107),Z3465,(R Z5206 u84 84)⟩⟩,⟨⟨⟨(R u72 (R u70 Z390 70) 72),(R (R Z5481 u86 86) u102 102),(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨Z1488,(R Z7348 u16 16),Z1488,Z1488⟩,(R u113 Z2555 113),Z3847⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z5769,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1742,Z7503,Z1742,Z1742⟩,(R u49 Z2895 49),(R Z4350 u86 86)⟩,⟨⟨Z994,(R Z6773 u16 16),Z994,Z994⟩,(R u120 (R u72 Z2095 72) 120),(R u64 Z3162 64),Z4702⟩,⟨⟨(R u90 Z1286 90),Z7141,(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u109 Z2316 109),Z3560,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5354 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1355 90),(R Z7297 u16 16),(R u90 Z1355 90),(R u90 Z1355 90)⟩,(R u45 (R u43 Z2383 43) 45),Z3637⟩,⟨⟨(R u78 Z486 78),(R Z5664 u102 102),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z7388 u16 16),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,(R Z2653 u56 56),(R Z4092 u102 102)⟩,⟨⟨(R Z775 u111 111),Z5844,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1863,Z7593,Z1863,Z1863⟩,Z2986,Z4528⟩,⟨⟨(R (R (R Z1091 u69 69) u86 86) u87 87),Z6810,(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87)⟩,(R u43 Z2222 43),(R u64 Z3277 64),(R Z4964 u86 86)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5385 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1411,(R Z7314 u16 16),Z1411,Z1411⟩,(R u113 Z2508 113),Z3707⟩,⟨⟨(R u107 Z551 107),Z5705,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u127 Z1611 127),Z7418,(R u127 Z1611 127),(R u127 Z1611 127)⟩,(R u113 Z2725 113),Z4228⟩,⟨⟨(R u72 Z820 72),(R Z6278 u16 16),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1955,Z7647,Z1955,Z1955⟩,(R u127 (R u107 Z3042 107) 127),Z4570⟩,⟨⟨(R u23 Z1150 23),(R Z7037 u16 16),(R u23 Z1150 23),(R u23 Z1150 23)⟩,(R u43 Z2243 43),Z3413,Z5024⟩⟩,⟨⟨⟨(R u23 Z320 23),(R (R Z5465 u86 86) u102 102),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1446,(R Z7332 u16 16),Z1446,Z1446⟩,(R u49 Z2527 49),Z3767⟩,⟨⟨Z614,Z5745,Z614,Z614⟩,⟨Z1672,Z7458,Z1672,Z1672⟩,(R u120 Z2869 120),(R Z4294 u84 84)⟩,⟨⟨(R u23 Z953 23),Z6638,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R Z2048 u111 111),Z7788,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R Z3104 u128 128),(R Z4624 u102 102)⟩,⟨⟨(R u23 Z1174 23),Z7092,(R u23 Z1174 23),(R u23 Z1174 23)⟩,(R u107 Z2276 107),Z3493,(R Z5219 u86 86)⟩⟩,⟨⟨⟨(R u72 (R u70 Z394 70) 72),(R (R Z5486 u86 86) u102 102),(R u72 (R u70 Z394 70) 72),(R u72 (R u70 Z394 70) 72)⟩,⟨Z1507,(R Z7356 u16 16),Z1507,Z1507⟩,Z2574,Z3858⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z5776,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R (R Z1779 u66 66) u102 102),Z7525,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,Z2942,(R Z4362 u86 86)⟩,⟨⟨Z998,Z6779,Z998,Z998⟩,(R u109 (R u107 Z2140 107) 109),Z3176,Z4925⟩,⟨⟨(R u90 Z1335 90),(R Z7174 u16 16),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u109 Z2325 109),Z3578,Z5280⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5363 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1360,(R Z7301 u16 16),Z1360,Z1360⟩,(R Z2457 u16 16),Z3654⟩,⟨⟨(R u78 Z498 78),Z5669,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1575,Z7399,Z1575,Z1575⟩,(R u120 Z2666 120),Z4112⟩,⟨⟨(R u78 Z806 78),Z5866,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1879,Z7600,Z1879,Z1879⟩,(R u90 Z2991 90),Z4544⟩,⟨⟨Z1097,Z6824,Z1097,Z1097⟩,(R u107 Z2226 107),Z3318,Z5000⟩⟩,⟨⟨⟨Z161,(R Z5415 u84 84),Z161,Z161⟩,⟨Z1419,(R Z7318 u16 16),Z1419,Z1419⟩,(R u113 Z2513 113),Z3716⟩,⟨⟨(R u107 Z558 107),Z5711,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1625,Z7426,Z1625,Z1625⟩,(R Z2755 u56 56),Z4246⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6402,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1969 u6 6),Z7654,(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u64 Z3063 64),Z4580⟩,⟨⟨(R u23 Z1154 23),(R Z7058 u16 16),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u43 Z2247 43),Z3433,Z5042⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(R Z5470 u86 86),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R u90 Z1455 90),(R Z7336 u16 16),(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u49 Z2531 49),Z3800⟩,⟨⟨Z618,Z5755,Z618,Z618⟩,⟨(R Z1676 u128 128),Z7489,(R Z1676 u128 128),(R Z1676 u128 128)⟩,(R u120 Z2879 120),(R Z4322 u86 86)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z6748 u16 16),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2054,Z7798,Z2054,Z2054⟩,(R u109 Z3137 109),Z4652⟩,⟨⟨Z1212,Z7108,Z1212,Z1212⟩,(R u45 Z2299 45),Z3512,Z5253⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z5492 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1517,(R Z7363 u16 16),Z1517,Z1517⟩,(R u113 Z2603 113),Z3873⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z5786,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u43 Z1789 43),Z7535,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2968 u26 26),Z4476⟩,⟨⟨Z1002,Z6788,Z1002,Z1002⟩,Z2176,(R Z3207 u128 128),(R (R Z4937 u84 84) u86 86)⟩,⟨⟨(R u90 Z1341 90),(R Z7178 u16 16),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u45 Z2330 45),Z3594,Z5305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5374 u84 84) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1385,(R Z7305 u16 16),Z1385,Z1385⟩,(R (R Z2485 u111 111) u128 128),Z3677⟩,⟨⟨(R u43 Z519 43),Z5678,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u23 Z1583 23),Z7406,(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u49 Z2688 49),(R Z4194 u86 86)⟩,⟨⟨(R u72 Z811 72),Z6198,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1886,Z7607,Z1886,Z1886⟩,(R u43 Z3009 43),Z4556⟩,⟨⟨Z1104,Z6843,Z1104,Z1104⟩,(R u107 Z2232 107),Z3326,Z5012⟩⟩,⟨⟨⟨Z165,(R Z5451 u86 86),Z165,Z165⟩,⟨Z1423,(R Z7323 u16 16),Z1423,Z1423⟩,(R u113 Z2518 113),Z3741⟩,⟨⟨Z579,Z5720,Z579,Z579⟩,⟨(R u64 Z1638 64),Z7444,(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R (R Z2785 u86 86) u102 102),(R Z4266 u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6458,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2020,Z7663,Z2020,Z2020⟩,Z3092,Z4594⟩,⟨⟨(R u23 Z1160 23),(R Z7064 u16 16),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u43 Z2252 43),Z3460,Z5054⟩⟩,⟨⟨⟨(R u72 Z384 72),(R Z5475 u86 86),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1467,(R Z7341 u16 16),Z1467,Z1467⟩,(R u113 Z2551 113),Z3823⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5761 u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7495,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R u120 Z2888 120) u128 128),(R Z4332 u86 86)⟩,⟨⟨Z990,(R Z6767 u16 16),Z990,Z990⟩,(R u120 (R u72 Z2085 72) 120),(R u127 (R u109 Z3145 109) 127),Z4676⟩,⟨⟨(R Z1278 u26 26),Z7125,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u45 Z2311 45),Z3540,Z5263⟩⟩,⟨⟨⟨Z455,(R Z5500 u86 86),Z455,Z455⟩,⟨Z1528,(R Z7368 u16 16),Z1528,Z1528⟩,(R u113 Z2616 113),Z3881⟩,⟨⟨(R Z746 u16 16),Z5800,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1827 107),Z7569,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2973,Z4504⟩,⟨⟨Z1006,Z6796,Z1006,Z1006⟩,Z2202,(R u127 Z3252 127),(R Z4946 u84 84)⟩,⟨⟨(R u90 Z1346 90),(R Z7183 u16 16),(R u90 Z1346 90),(R u90 Z1346 90)⟩,(R u45 Z2335 45),Z3614,(R (R Z5317 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5324 u84 84) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z1352 90),(R Z7294 u16 16),(R u90 Z1352 90),(R u90 Z1352 90)⟩,(R u109 Z2361 109),Z3632⟩,⟨⟨(R Z483 u26 26),Z5660,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z7379 u16 16),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,(R Z2649 u56 56),Z4082⟩,⟨⟨(R Z772 u111 111),(R Z5829 u102 102),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1856,Z7574,Z1856,Z1856⟩,Z2983,Z4518⟩,⟨⟨(R u23 Z1044 23),Z6806,(R u23 Z1044 23),(R u23 Z1044 23)⟩,(R u43 Z2212 43),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z4960 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5380 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1395,(R Z7311 u16 16),Z1395,Z1395⟩,(R u49 Z2505 49),Z3686⟩,⟨⟨(R u107 Z545 107),Z5696,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u127 Z1602 127),Z7415,(R u127 Z1602 127),(R u127 Z1602 127)⟩,(R u113 Z2718 113),Z4216⟩,⟨⟨(R u78 (R u72 Z817 72) 78),(R Z6242 u16 16),(R u78 (R u72 Z817 72) 78),(R u78 (R u72 Z817 72) 78)⟩,⟨(R u45 Z1892 45),Z7644,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u107 Z3035 107),Z4566⟩,⟨⟨Z1117,Z6857,Z1117,Z1117⟩,(R u107 Z2240 107),Z3357,Z5018⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5461 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1440 90),(R Z7328 u16 16),(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u49 Z2524 49),Z3761⟩,⟨⟨Z607,Z5738,Z607,Z607⟩,⟨Z1656,Z7455,Z1656,Z1656⟩,(R u120 Z2819 120),(R Z4275 u84 84)⟩,⟨⟨(R (R (R Z932 u66 66) u84 84) u86 86),Z6582,(R (R (R Z932 u66 66) u84 84) u86 86),(R (R (R Z932 u66 66) u84 84) u86 86)⟩,⟨(R Z2044 u111 111),Z7759,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R Z3101 u128 128),Z4612⟩,⟨⟨(R u23 Z1169 23),Z7083,(R u23 Z1169 23),(R u23 Z1169 23)⟩,(R u107 Z2273 107),Z3467,(R Z5212 u86 86)⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),(R (R Z5482 u86 86) u102 102),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1490,(R Z7353 u16 16),Z1490,Z1490⟩,(R u113 Z2556 113),Z3848⟩,⟨⟨(R u78 Z700 78),Z5771,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1754,Z7504,Z1754,Z1754⟩,(R u49 Z2902 49),(R Z4352 u86 86)⟩,⟨⟨Z995,(R Z6774 u16 16),Z995,Z995⟩,(R u45 (R u43 Z2103 43) 45),(R u64 Z3169 64),Z4704⟩,⟨⟨(R u90 Z1287 90),Z7142,(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u109 Z2317 109),Z3561,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5358 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1356 90),(R Z7298 u16 16),(R u90 Z1356 90),(R u90 Z1356 90)⟩,(R u45 (R u43 Z2393 43) 45),Z3639⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z5665,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1572,(R Z7390 u16 16),Z1572,Z1572⟩,(R Z2654 u56 56),Z4096⟩,⟨⟨(R Z776 u111 111),Z5845,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1866,Z7597,Z1866,Z1866⟩,(R u90 Z2987 90),Z4534⟩,⟨⟨(R (R Z1093 u69 69) u86 86),Z6819,(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,(R u43 Z2223 43),(R u64 Z3280 64),Z4992⟩⟩,⟨⟨⟨Z139,(R Z5388 u84 84),Z139,Z139⟩,⟨Z1412,(R Z7315 u16 16),Z1412,Z1412⟩,(R u113 Z2509 113),Z3708⟩,⟨⟨(R u107 Z554 107),Z5708,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u127 Z1614 127),Z7419,(R u127 Z1614 127),(R u127 Z1614 127)⟩,(R u113 Z2726 113),Z4234⟩,⟨⟨(R u72 Z821 72),Z6298,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1964,Z7648,Z1964,Z1964⟩,(R u127 (R u107 Z3044 107) 127),Z4571⟩,⟨⟨(R u23 Z1151 23),(R Z7053 u16 16),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u43 Z2244 43),Z3417,Z5027⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z5466 u86 86),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1449,(R Z7333 u16 16),Z1449,Z1449⟩,(R u49 Z2528 49),Z3773⟩,⟨⟨Z615,Z5750,Z615,Z615⟩,⟨(R Z1673 u128 128),Z7464,(R Z1673 u128 128),(R Z1673 u128 128)⟩,(R u120 Z2870 120),(R Z4296 u84 84)⟩,⟨⟨Z960,Z6674,Z960,Z960⟩,⟨Z2049,Z7791,Z2049,Z2049⟩,Z3105,(R Z4632 u102 102)⟩,⟨⟨(R u23 Z1202 23),Z7098,(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R u107 Z2277 107),Z3495,(R Z5220 u86 86)⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),(R Z5488 u86 86),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1509,(R Z7357 u16 16),Z1509,Z1509⟩,(R u49 Z2577 49),Z3861⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z5777,(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨(R (R Z1780 u66 66) u102 102),Z7526,(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,Z2946,(R Z4364 u86 86)⟩,⟨⟨Z999,Z6780,Z999,Z999⟩,(R u109 (R u107 Z2141 107) 109),Z3183,Z4927⟩,⟨⟨(R u90 Z1337 90),(R Z7175 u16 16),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u109 Z2326 109),Z3589,Z5283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5368 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1362,(R Z7302 u16 16),Z1362,Z1362⟩,(R (R Z2482 u111 111) u128 128),Z3671⟩,⟨⟨(R u90 Z501 90),Z5670,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u23 Z1577 23),Z7401,(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u120 Z2671 120),Z4114⟩,⟨⟨(R u78 Z807 78),Z5994,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1880,Z7601,Z1880,Z1880⟩,(R u90 Z2992 90),Z4546⟩,⟨⟨Z1099,Z6825,Z1099,Z1099⟩,(R u107 Z2228 107),Z3319,Z5002⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5444 u86 86),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1420,(R Z7320 u16 16),Z1420,Z1420⟩,(R u113 Z2515 113),Z3719⟩,⟨⟨Z559,Z5712,Z559,Z559⟩,⟨(R u64 Z1629 64),Z7428,(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R Z2756 u56 56),Z4248⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6414,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2006,Z7655,Z2006,Z2006⟩,Z3067,Z4582⟩,⟨⟨(R u23 Z1155 23),(R Z7060 u16 16),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u43 Z2248 43),Z3434,Z5045⟩⟩,⟨⟨⟨(R u72 (R u70 Z381 70) 72),(R Z5471 u86 86),(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨Z1458,(R Z7337 u16 16),Z1458,Z1458⟩,(R u49 Z2532 49),Z3813⟩,⟨⟨(R u45 Z634 45),Z5756,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1677 u128 128),Z7492,(R Z1677 u128 128),(R Z1677 u128 128)⟩,(R u120 Z2882 120),(R Z4324 u86 86)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z6764 u16 16),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2060,Z7803,Z2060,Z2060⟩,(R u109 Z3139 109),Z4656⟩,⟨⟨(R u120 (R u72 Z1247 72) 120),Z7109,(R u120 (R u72 Z1247 72) 120),(R u120 (R u72 Z1247 72) 120)⟩,(R u45 Z2301 45),Z3528,Z5255⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5494 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1519,(R Z7365 u16 16),Z1519,Z1519⟩,(R u113 Z2604 113),Z3874⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z5794 u102 102),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u107 Z1815 107),Z7536,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2970 u26 26),Z4488⟩,⟨⟨Z1003,Z6789,Z1003,Z1003⟩,Z2177,(R Z3208 u128 128),(R Z4940 u84 84)⟩,⟨⟨(R u90 Z1342 90),(R Z7179 u16 16),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u45 Z2331 45),Z3595,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5375 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1388,(R Z7307 u16 16),Z1388,Z1388⟩,(R (R Z2486 u111 111) u128 128),Z3680⟩,⟨⟨(R u43 Z522 43),(R Z5684 u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1584,Z7407,Z1584,Z1584⟩,(R u113 Z2708 113),(R Z4196 u86 86)⟩,⟨⟨Z813,Z6218,Z813,Z813⟩,⟨Z1887,Z7608,Z1887,Z1887⟩,(R u43 Z3019 43),(R Z4558 u102 102)⟩,⟨⟨Z1106,Z6844,Z1106,Z1106⟩,(R u107 Z2233 107),Z3327,(R Z5013 u102 102)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5452 u86 86),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1430,(R Z7324 u16 16),Z1430,Z1430⟩,(R u113 Z2519 113),Z3756⟩,⟨⟨(R Z587 u16 16),Z5722,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u64 Z1640 64),Z7448,(R u64 Z1640 64),(R u64 Z1640 64)⟩,Z2787,(R Z4270 u84 84)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6518,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2021,Z7664,Z2021,Z2021⟩,Z3094,Z4596⟩,⟨⟨(R u23 Z1161 23),(R Z7066 u16 16),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u107 Z2269 107),Z3462,(R (R Z5193 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u72 Z387 72),(R Z5476 u86 86),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1471,(R Z7343 u16 16),Z1471,Z1471⟩,(R u113 Z2552 113),Z3830⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5763 u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7497,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R (R u120 Z2890 120) u128 128),(R Z4342 u86 86)⟩,⟨⟨Z991,(R Z6769 u16 16),Z991,Z991⟩,(R u120 Z2092 120),(R u127 (R u109 Z3147 109) 127),Z4684⟩,⟨⟨(R u90 Z1281 90),Z7134,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u45 Z2312 45),Z3542,Z5266⟩⟩,⟨⟨⟨Z459,(R Z5501 u86 86),Z459,Z459⟩,⟨Z1534,(R Z7370 u16 16),Z1534,Z1534⟩,(R u113 Z2617 113),Z3962⟩,⟨⟨(R Z747 u16 16),Z5805,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1837,Z7570,Z1837,Z1837⟩,Z2975,Z4506⟩,⟨⟨Z1007,Z6797,Z1007,Z1007⟩,Z2203,(R u127 Z3255 127),(R Z4947 u84 84)⟩,⟨⟨(R u90 Z1347 90),(R Z7184 u16 16),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u45 Z2337 45),Z3615,(R (R Z5318 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5325 u84 84) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z1353 90),(R Z7295 u16 16),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u109 (R u78 Z2362 78) 109),Z3633⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5661,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1558 90),(R Z7381 u16 16),(R u90 Z1558 90),(R u90 Z1558 90)⟩,(R Z2650 u56 56),Z4084⟩,⟨⟨(R Z773 u111 111),(R Z5830 u102 102),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1858,Z7588,Z1858,Z1858⟩,Z2984,Z4520⟩,⟨⟨(R (R (R Z1089 u69 69) u86 86) u87 87),Z6808,(R (R (R Z1089 u69 69) u86 86) u87 87),(R (R (R Z1089 u69 69) u86 86) u87 87)⟩,(R u43 Z2214 43),(R u127 (R Z3263 u111 111) 127),(R Z4961 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5382 u84 84) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1397,(R Z7312 u16 16),Z1397,Z1397⟩,(R u113 Z2506 113),Z3688⟩,⟨⟨(R u107 Z547 107),Z5699,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u127 Z1605 127),Z7416,(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R u113 Z2719 113),Z4220⟩,⟨⟨(R u78 (R u72 Z818 72) 78),(R Z6246 u16 16),(R u78 (R u72 Z818 72) 78),(R u78 (R u72 Z818 72) 78)⟩,⟨(R u109 Z1930 109),Z7645,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u127 (R u107 Z3037 107) 127),Z4568⟩,⟨⟨(R Z1119 u6 6),Z6858,(R Z1119 u6 6),(R Z1119 u6 6)⟩,(R (R u107 Z2241 107) u111 111),Z3359,Z5019⟩⟩,⟨⟨⟨Z300,(R Z5462 u86 86),Z300,Z300⟩,⟨(R u90 Z1442 90),(R Z7329 u16 16),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u49 Z2525 49),Z3762⟩,⟨⟨Z612,Z5741,Z612,Z612⟩,⟨Z1657,Z7456,Z1657,Z1657⟩,(R u127 (R u120 Z2821 120) 127),(R Z4276 u84 84)⟩,⟨⟨Z936,Z6586,Z936,Z936⟩,⟨(R Z2046 u111 111),Z7772,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3102,Z4614⟩,⟨⟨(R u23 Z1172 23),Z7086,(R u23 Z1172 23),(R u23 Z1172 23)⟩,(R u107 Z2274 107),Z3488,(R Z5216 u86 86)⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),(R (R Z5483 u86 86) u102 102),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1503,(R Z7354 u16 16),Z1503,Z1503⟩,(R u113 Z2557 113),Z3849⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5772,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1755,Z7506,Z1755,Z1755⟩,(R u113 Z2928 113),(R Z4358 u86 86)⟩,⟨⟨Z996,(R Z6775 u16 16),Z996,Z996⟩,(R u109 (R u107 Z2129 107) 109),(R u64 Z3171 64),Z4722⟩,⟨⟨Z1306,Z7149,Z1306,Z1306⟩,(R u109 Z2323 109),Z3572,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5360 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1358 90),(R Z7299 u16 16),(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u45 (R u43 Z2395 43) 45),Z3641⟩,⟨⟨(R u78 Z492 78),Z5666,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1573,(R Z7393 u16 16),Z1573,Z1573⟩,(R u120 Z2659 120),Z4100⟩,⟨⟨(R u78 Z804 78),Z5850,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1869,Z7598,Z1869,Z1869⟩,(R u90 Z2988 90),Z4536⟩,⟨⟨(R (R Z1094 u69 69) u87 87),Z6820,(R (R Z1094 u69 69) u87 87),(R (R Z1094 u69 69) u87 87)⟩,(R u43 Z2224 43),(R u64 Z3283 64),Z4997⟩⟩,⟨⟨⟨Z141,(R Z5409 u84 84),Z141,Z141⟩,⟨Z1413,(R Z7316 u16 16),Z1413,Z1413⟩,(R u113 Z2510 113),Z3710⟩,⟨⟨(R u107 Z556 107),(R Z5709 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u127 Z1617 127),Z7424,(R u127 Z1617 127),(R u127 Z1617 127)⟩,Z2734,Z4236⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6302,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1965 u6 6),Z7652,(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z3052,Z4572⟩,⟨⟨(R u23 Z1152 23),(R Z7055 u16 16),(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u43 Z2245 43),Z3418,(R Z5031 u102 102)⟩⟩,⟨⟨⟨(R u72 Z335 72),(R Z5467 u86 86),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u90 Z1451 90),(R Z7334 u16 16),(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R u49 Z2529 49),Z3794⟩,⟨⟨Z616,(R Z5753 u102 102),Z616,Z616⟩,⟨(R Z1674 u128 128),Z7479,(R Z1674 u128 128),(R Z1674 u128 128)⟩,(R u120 Z2872 120),(R Z4306 u84 84)⟩,⟨⟨Z982,Z6694,Z982,Z982⟩,⟨Z2050,Z7792,Z2050,Z2050⟩,(R u45 Z3115 45),(R Z4640 u102 102)⟩,⟨⟨(R u23 Z1203 23),Z7099,(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R u107 Z2278 107),Z3496,Z5247⟩⟩,⟨⟨⟨(R u72 Z396 72),(R Z5489 u86 86),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1510,(R Z7358 u16 16),Z1510,Z1510⟩,(R u49 Z2579 49),Z3866⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z5780,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R Z1781 u66 66),Z7527,(R Z1781 u66 66),(R Z1781 u66 66)⟩,Z2952,Z4472⟩,⟨⟨Z1000,Z6783,Z1000,Z1000⟩,Z2155,(R Z3205 u128 128),Z4932⟩,⟨⟨(R u90 Z1338 90),(R Z7176 u16 16),(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u109 Z2327 109),Z3591,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5371 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1381,(R Z7303 u16 16),Z1381,Z1381⟩,(R Z2483 u111 111),Z3672⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5675,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1578,Z7402,Z1578,Z1578⟩,(R Z2678 u84 84),Z4116⟩,⟨⟨(R u72 Z808 72),Z6014,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1884,Z7602,Z1884,Z1884⟩,Z2993,Z4548⟩,⟨⟨Z1100,Z6827,Z1100,Z1100⟩,(R u107 Z2229 107),Z3324,Z5007⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5445 u86 86),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1421,(R Z7321 u16 16),Z1421,Z1421⟩,(R u113 Z2516 113),Z3733⟩,⟨⟨Z565,Z5714,Z565,Z565⟩,⟨(R u64 Z1632 64),Z7429,(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u120 Z2762 120),(R (R Z4254 u84 84) u86 86)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6434,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2017,Z7656,Z2017,Z2017⟩,Z3076,Z4584⟩,⟨⟨(R u23 Z1158 23),(R Z7061 u16 16),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u43 Z2249 43),Z3436,Z5048⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),(R (R Z5473 u86 86) u102 102),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨(R Z1464 u84 84),(R Z7339 u16 16),(R Z1464 u84 84),(R Z1464 u84 84)⟩,(R u113 Z2549 113),Z3816⟩,⟨⟨(R u45 Z638 45),Z5758,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1678,Z7493,Z1678,Z1678⟩,(R u120 Z2885 120),(R Z4328 u86 86)⟩,⟨⟨(R Z986 u84 84),(R Z6765 u16 16),(R Z986 u84 84),(R Z986 u84 84)⟩,(R (R Z2072 u8 8) u56 56),(R u109 Z3141 109),Z4664⟩,⟨⟨Z1254,Z7110,Z1254,Z1254⟩,(R u45 Z2308 45),Z3531,Z5256⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z5496 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1521,(R Z7366 u16 16),Z1521,Z1521⟩,(R u113 Z2605 113),Z3875⟩,⟨⟨(R u78 Z720 78),Z5797,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u107 Z1818 107),Z7547,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2971 u26 26),Z4494⟩,⟨⟨Z1004,Z6793,Z1004,Z1004⟩,Z2178,Z3209,(R Z4942 u84 84)⟩,⟨⟨(R u90 Z1344 90),(R Z7181 u16 16),(R u90 Z1344 90),(R u90 Z1344 90)⟩,(R u45 Z2332 45),Z3596,(R (R Z5315 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z5376 u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1390,(R Z7308 u16 16),Z1390,Z1390⟩,(R u49 Z2490 49),Z3682⟩,⟨⟨(R u43 Z531 43),(R Z5685 u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u23 Z1586 23),Z7411,(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R u113 Z2712 113),Z4206⟩,⟨⟨(R u78 (R u72 Z814 72) 78),(R Z6234 u16 16),(R u78 (R u72 Z814 72) 78),(R u78 (R u72 Z814 72) 78)⟩,⟨Z1888,Z7623,Z1888,Z1888⟩,(R u107 Z3028 107),(R Z4560 u102 102)⟩,⟨⟨Z1108,Z6851,Z1108,Z1108⟩,(R u107 Z2234 107),Z3328,Z5014⟩⟩,⟨⟨⟨Z176,(R Z5454 u86 86),Z176,Z176⟩,⟨Z1431,(R Z7325 u16 16),Z1431,Z1431⟩,(R u113 Z2521 113),Z3758⟩,⟨⟨(R Z588 u16 16),Z5723,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u64 Z1643 64),Z7449,(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u23 Z2803 23),(R Z4272 u84 84)⟩,⟨⟨Z883,Z6534,Z883,Z883⟩,⟨Z2022,Z7667,Z2022,Z2022⟩,Z3098,Z4600⟩,⟨⟨(R u23 Z1162 23),Z7068,(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u107 Z2270 107),Z3463,(R Z5198 u84 84)⟩⟩,⟨⟨⟨(R u72 Z388 72),(R Z5478 u86 86),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1483,(R Z7344 u16 16),Z1483,Z1483⟩,(R u113 Z2553 113),Z3842⟩,⟨⟨(R u109 Z657 109),(R Z5765 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7501,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R u120 Z2891 120) u128 128),(R Z4346 u86 86)⟩,⟨⟨Z992,(R Z6770 u16 16),Z992,Z992⟩,(R u72 Z2093 72),(R u109 Z3150 109),Z4688⟩,⟨⟨(R u90 Z1283 90),Z7138,(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u109 Z2314 109),Z3543,Z5268⟩⟩,⟨⟨⟨Z463,(R Z5506 u86 86),Z463,Z463⟩,⟨(R u78 Z1548 78),(R Z7372 u16 16),(R u78 Z1548 78),(R u78 Z1548 78)⟩,Z2626,Z4056⟩,⟨⟨(R Z748 u16 16),Z5808,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1849,Z7571,Z1849,Z1849⟩,(R u90 Z2976 90),Z4508⟩,⟨⟨Z1008,Z6798,Z1008,Z1008⟩,Z2204,(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z4949 u84 84)⟩,⟨⟨(R u90 Z1348 90),(R Z7185 u16 16),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u109 Z2356 109),Z3616,(R (R (R Z5319 u84 84) u86 86) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z5353 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1354 90),(R Z7296 u16 16),(R u90 Z1354 90),(R u90 Z1354 90)⟩,(R u109 (R u78 Z2365 78) 109),Z3635⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z5663,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u78 Z1561 78),(R Z7383 u16 16),(R u78 Z1561 78),(R u78 Z1561 78)⟩,(R Z2651 u56 56),Z4088⟩,⟨⟨(R Z774 u111 111),(R Z5835 u102 102),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1859,Z7592,Z1859,Z1859⟩,(R u90 Z2985 90),(R Z4524 u102 102)⟩,⟨⟨(R (R Z1090 u86 86) u87 87),Z6809,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,(R u43 Z2216 43),(R u64 Z3276 64),(R Z4963 u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5383 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1410,(R Z7313 u16 16),Z1410,Z1410⟩,(R u113 Z2507 113),Z3691⟩,⟨⟨(R u107 Z548 107),Z5700,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u127 Z1608 127),Z7417,(R u127 Z1608 127),(R u127 Z1608 127)⟩,(R u113 Z2720 113),(R Z4224 u102 102)⟩,⟨⟨(R u78 Z819 78),(R Z6258 u16 16),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1939 u69 69) u102 102),Z7646,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,(R u107 Z3041 107),Z4569⟩,⟨⟨(R u23 Z1149 23),Z6876,(R u23 Z1149 23),(R u23 Z1149 23)⟩,Z2242,Z3412,Z5023⟩⟩,⟨⟨⟨Z315,(R Z5464 u86 86),Z315,Z315⟩,⟨(R u90 Z1443 90),(R Z7330 u16 16),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u49 Z2526 49),Z3763⟩,⟨⟨Z613,Z5744,Z613,Z613⟩,⟨Z1662,Z7457,Z1662,Z1662⟩,(R u120 Z2867 120),(R Z4288 u84 84)⟩,⟨⟨(R u23 Z941 23),Z6594,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z2047 u111 111),Z7787,(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R Z3103 u128 128),Z4616⟩,⟨⟨(R u23 Z1173 23),Z7087,(R u23 Z1173 23),(R u23 Z1173 23)⟩,(R u107 Z2275 107),Z3491,(R Z5217 u86 86)⟩⟩,⟨⟨⟨(R u72 (R u70 Z393 70) 72),(R (R Z5485 u86 86) u102 102),(R u72 (R u70 Z393 70) 72),(R u72 (R u70 Z393 70) 72)⟩,⟨Z1506,(R Z7355 u16 16),Z1506,Z1506⟩,(R u113 Z2558 113),Z3854⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z5774,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1756,Z7507,Z1756,Z1756⟩,(R u113 Z2937 113),(R Z4360 u86 86)⟩,⟨⟨Z997,(R Z6777 u16 16),Z997,Z997⟩,(R u109 (R u107 Z2139 107) 109),(R u64 Z3173 64),Z4724⟩,⟨⟨(R u90 Z1334 90),(R Z7173 u16 16),(R u90 Z1334 90),(R u90 Z1334 90)⟩,(R u109 Z2324 109),Z3575,Z5275⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z5361 u84 84),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u90 Z1359 90),(R Z7300 u16 16),(R u90 Z1359 90),(R u90 Z1359 90)⟩,Z2435,Z3653⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5667,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u23 Z1574 23),Z7398,(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u120 Z2665 120),Z4104⟩,⟨⟨(R u78 (R u72 Z805 72) 78),Z5855,(R u78 (R u72 Z805 72) 78),(R u78 (R u72 Z805 72) 78)⟩,⟨Z1877,Z7599,Z1877,Z1877⟩,(R u90 Z2990 90),Z4542⟩,⟨⟨Z1096,Z6821,Z1096,Z1096⟩,(R u43 Z2225 43),Z3317,Z4999⟩⟩,⟨⟨⟨Z150,(R Z5410 u84 84),Z150,Z150⟩,⟨Z1418,(R Z7317 u16 16),Z1418,Z1418⟩,(R u113 Z2511 113),Z3712⟩,⟨⟨(R u107 Z557 107),Z5710,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1619 u87 87),Z7425,(R Z1619 u87 87),(R Z1619 u87 87)⟩,Z2754,Z4244⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6314,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1967 u6 6),Z7653,(R Z1967 u6 6),(R Z1967 u6 6)⟩,(R u64 Z3057 64),Z4578⟩,⟨⟨(R u23 Z1153 23),(R Z7056 u16 16),(R u23 Z1153 23),(R u23 Z1153 23)⟩,(R u43 Z2246 43),Z3432,Z5040⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u87 87),(R Z5468 u86 86),(R (R Z352 u69 69) u87 87),(R (R Z352 u69 69) u87 87)⟩,⟨(R u90 Z1452 90),(R Z7335 u16 16),(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u49 Z2530 49),Z3799⟩,⟨⟨Z617,Z5754,Z617,Z617⟩,⟨(R Z1675 u128 128),Z7484,(R Z1675 u128 128),(R Z1675 u128 128)⟩,(R u120 Z2873 120),(R Z4308 u84 84)⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z6739,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2051,Z7797,Z2051,Z2051⟩,(R u127 (R u109 Z3134 109) 127),(R Z4644 u102 102)⟩,⟨⟨(R u23 Z1206 23),Z7104,(R u23 Z1206 23),(R u23 Z1206 23)⟩,Z2294,Z3498,Z5248⟩⟩,⟨⟨⟨(R u72 Z398 72),(R Z5491 u86 86),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1516,(R Z7362 u16 16),Z1516,Z1516⟩,(R u113 Z2602 113),Z3868⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z5781,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R (R Z1782 u66 66) u102 102),Z7529,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,Z2958,Z4474⟩,⟨⟨Z1001,Z6784,Z1001,Z1001⟩,Z2175,(R Z3206 u128 128),Z4935⟩,⟨⟨(R u90 Z1340 90),(R Z7177 u16 16),(R u90 Z1340 90),(R u90 Z1340 90)⟩,(R (R u109 Z2328 109) u111 111),Z3593,Z5304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5373 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1382,(R Z7304 u16 16),Z1382,Z1382⟩,(R (R Z2484 u111 111) u128 128),Z3675⟩,⟨⟨Z512,Z5677,Z512,Z512⟩,⟨(R u23 Z1580 23),Z7403,(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u49 Z2682 49),(R Z4192 u84 84)⟩,⟨⟨Z809,(R Z6170 u16 16),Z809,Z809⟩,⟨Z1885,Z7605,Z1885,Z1885⟩,Z2999,Z4554⟩,⟨⟨Z1102,Z6839,Z1102,Z1102⟩,(R u107 Z2230 107),Z3325,Z5010⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5449 u86 86),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1422,(R Z7322 u16 16),Z1422,Z1422⟩,(R u113 Z2517 113),Z3735⟩,⟨⟨Z567,Z5715,Z567,Z567⟩,⟨(R u64 Z1634 64),Z7430,(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u120 Z2771 120),(R (R Z4256 u84 84) u86 86)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6454,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2018,Z7657,Z2018,Z2018⟩,Z3087,(R Z4592 u102 102)⟩,⟨⟨(R u23 Z1159 23),(R Z7062 u16 16),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u43 Z2251 43),Z3437,Z5049⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(R Z5474 u86 86),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1466,(R Z7340 u16 16),Z1466,Z1466⟩,(R u113 Z2550 113),Z3817⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5759,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7494,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R u120 Z2887 120) u128 128),(R Z4330 u86 86)⟩,⟨⟨(R Z988 u87 87),(R Z6766 u16 16),(R Z988 u87 87),(R Z988 u87 87)⟩,(R u120 Z2081 120),(R u127 (R u109 Z3143 109) 127),Z4668⟩,⟨⟨(R Z1275 u26 26),Z7115,(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u45 Z2310 45),Z3539,Z5258⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5497 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1523,(R Z7367 u16 16),Z1523,Z1523⟩,(R u113 Z2614 113),Z3878⟩,⟨⟨Z724,Z5799,Z724,Z724⟩,⟨(R u107 Z1819 107),Z7568,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2972 u26 26),Z4496⟩,⟨⟨Z1005,Z6794,Z1005,Z1005⟩,Z2201,(R Z3210 u128 128),(R Z4943 u84 84)⟩,⟨⟨(R u90 Z1345 90),(R Z7182 u16 16),(R u90 Z1345 90),(R u90 Z1345 90)⟩,(R u45 Z2334 45),Z3613,(R (R Z5316 u84 84) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z5377 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1391,(R Z7309 u16 16),Z1391,Z1391⟩,(R u49 Z2496 49),Z3683⟩,⟨⟨(R u43 Z532 43),Z5691,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u23 Z1589 23),Z7413,(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u113 Z2713 113),Z4208⟩,⟨⟨(R u78 Z815 78),(R Z6238 u16 16),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1889,Z7628,Z1889,Z1889⟩,(R u127 (R u107 Z3031 107) 127),Z4562⟩,⟨⟨Z1110,Z6853,Z1110,Z1110⟩,(R u107 Z2238 107),Z3337,Z5015⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5455 u86 86),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1432,(R Z7326 u16 16),Z1432,Z1432⟩,Z2522,Z3759⟩,⟨⟨(R Z590 u16 16),(R Z5727 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1646 u16 16),Z7453,(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u127 (R u120 Z2815 120) 127),(R Z4273 u84 84)⟩,⟨⟨(R Z907 u26 26),Z6554,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2038,Z7736,Z2038,Z2038⟩,(R Z3099 u128 128),Z4602⟩,⟨⟨(R u23 Z1164 23),Z7069,(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u107 Z2271 107),Z3464,(R Z5203 u84 84)⟩⟩,⟨⟨⟨(R u72 Z389 72),(R Z5479 u86 86),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1487,(R Z7346 u16 16),Z1487,Z1487⟩,(R u113 Z2554 113),Z3843⟩,⟨⟨(R u109 Z660 109),(R Z5766 u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1731,Z7502,Z1731,Z1731⟩,(R (R u120 Z2892 120) u128 128),(R Z4348 u86 86)⟩,⟨⟨Z993,(R Z6772 u16 16),Z993,Z993⟩,(R u120 (R u72 Z2094 72) 120),Z3158,Z4700⟩,⟨⟨(R u90 Z1284 90),Z7140,(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u109 Z2315 109),Z3553,(R Z5269 u102 102)⟩⟩,⟨⟨⟨Z474,Z5653,Z474,Z474⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z7377 u16 16),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,Z2628,Z4074⟩,⟨⟨(R Z749 u16 16),Z5809,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1850,Z7572,Z1850,Z1850⟩,Z2978,Z4514⟩,⟨⟨Z1009,Z6801,Z1009,Z1009⟩,Z2205,(R (R u127 (R Z3260 u111 111) 127) u128 128),(R Z4950 u84 84)⟩,⟨⟨(R u90 Z1350 90),(R Z7186 u16 16),(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u109 Z2358 109),Z3618,(R (R Z5320 u84 84) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17170 ok17170)
