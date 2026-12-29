import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s33205 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 203021) (lf 11704606938150) (lf 3589)) (node (lf 10069198377856014) (lf 7048713514014736) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 104131) (lf 14595931543592) (lf 104131) (lf 104131)) (node (lf 48671) (lf 28363488294) (lf 48671) (lf 48671))) (node (node (lf 9808646663) (lf 212283) (lf 31972686908) (lf 9808646663)) (node (lf 5370334616419582986) (lf 39866392) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 53843595) (lf 8458841213675566) (lf 53843595) (lf 53843595)) (node (lf 61197991) (lf 31999188030) (lf 61197991) (lf 61197991))) (node (node (lf 10615537167) (lf 203119) (lf 10615537167) (lf 10615537167)) (node (lf 14914706987) (lf 14041878648860) (lf 14914706987) (lf 14914706987)) (node (lf 10891858449) (lf 30117249096) (lf 10891858449) (lf 10891858449)) (node (lf 6597710796860988462) (lf 13487288907784) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 4973805503337735172) (lf 47269428) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 47532693) (lf 8456090287101982) (lf 47532693) (lf 47532693)) (node (lf 111255) (lf 16795907975176) (lf 111255) (lf 111255)) (node (lf 15733664309) (lf 11289068849166) (lf 15733664309) (lf 15733664309)))) (node (node (node (lf 99975) (lf 217369) (lf 15965762904106) (lf 99975)) (node (lf 84643) (lf 8949356815739920) (lf 84643) (lf 84643)) (node (lf 8036632798268098) (lf 24204306476) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 58947) (lf 29975148586) (lf 58947) (lf 58947))) (node (node (lf 13763258682500) (lf 209221) (lf 13763258682500) (lf 13763258682500)) (node (lf 8245948021818506) (lf 12527377345560) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 27567950477) (lf 8458017385254964) (lf 27567950477) (lf 27567950477)) (node (lf 16524007557320) (lf 5850244757067784) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 7259959083474570) (lf 213919) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 16378768215182) (lf 14042952394780) (lf 16378768215182) (lf 16378768215182)) (node (lf 32405562063) (lf 32266313806) (lf 32405562063) (lf 32405562063)) (node (lf 8953355324476622) (lf 5780426305054732) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 14430743) (lf 55674452) (lf 14430743) (lf 14430743)) (node (lf 48058007) (lf 7471889933956126) (lf 48058007) (lf 48058007)) (node (lf 25473609) (lf 14526153525262) (lf 25473609) (lf 25473609)) (node (lf 31254071) (lf 16786641681422) (lf 31254071) (lf 31254071)))) (node (node (node (lf 18098693) (lf 204069) (lf 15966836646960) (lf 18098693)) (node (lf 15691169481860) (lf 8950868644239376) (lf 15691169481860) (lf 15691169481860)) (node (lf 10890808901) (lf 14041890199596) (lf 10890808901) (lf 10890808901)) (node (lf 100003) (lf 31730751536) (lf 100003) (lf 100003))) (node (node (lf 44906123) (lf 214357) (lf 44906123) (lf 44906123)) (node (lf 8200149517) (lf 14588961663000) (lf 8200149517) (lf 8200149517)) (node (lf 106063) (lf 25012237366) (lf 106063) (lf 106063)) (node (lf 62772939) (lf 10188752431112) (lf 62772939) (lf 62772939))) (node (node (lf 9575653213215756) (lf 39880216) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 7933291059) (lf 17481623703580) (lf 7933291059) (lf 7933291059)) (node (lf 8459670569717904) (lf 34154282096) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 15195742769) (lf 11426239368204) (lf 15195742769) (lf 15195742769))) (node (node (lf 19253271209992) (lf 19337852944) (lf 19253271209992) (lf 19253271209992)) (node (lf 5660817894048289818) (lf 32253730846) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 42571) (lf 29969382420) (lf 42571) (lf 42571)) (node (lf 65922747) (lf 16237689075732) (lf 65922747) (lf 65922747)))) (node (node (node (lf 10231303) (lf 198961) (lf 16245742149680) (lf 10231303)) (node (lf 15828877395078) (lf 14039194286104) (lf 15828877395078) (lf 15828877395078)) (node (lf 31329718981) (lf 6556823522405422) (lf 31329718981) (lf 31329718981)) (node (lf 61196965) (lf 29981968444) (lf 61196965) (lf 61196965))) (node (node (lf 23257750149) (lf 221537) (lf 23257750149) (lf 23257750149)) (node (lf 31720818828) (lf 21237873692) (lf 31720818828) (lf 31720818828)) (node (lf 8389164252632206) (lf 28502960186) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32408718029) (lf 8174200038640648) (lf 32408718029) (lf 32408718029))) (node (node (lf 7088659) (lf 13770109259806) (lf 7088659) (lf 7088659)) (node (lf 8201201189) (lf 34124394524) (lf 8201201189) (lf 8201201189)) (node (lf 8599858840176788) (lf 15348369744904) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 16593399697616) (lf 16786373238796) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 41760403) (lf 10877036149776) (lf 41760403) (lf 41760403)) (node (lf 8471211567) (lf 13768073439272) (lf 8471211567) (lf 8471211567)) (node (lf 104091) (lf 28362964004) (lf 104091) (lf 104091)) (node (lf 51572699248) (lf 16239836553252) (lf 51572699248) (lf 51572699248))))) (node (node (node (node (lf 9735) (lf 206095) (lf 12254362756134) (lf 9735)) (node (lf 15277104901262) (lf 11839108831248) (lf 15277104901262) (lf 15277104901262)) (node (lf 5840188786643076100) (lf 54041640) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 114335) (lf 15971282112550) (lf 114335) (lf 114335))) (node (node (lf 9808654857) (lf 205117) (lf 16244131530812) (lf 9808654857)) (node (lf 5372024291182003210) (lf 7893139524179992) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 105037) (lf 30110433326) (lf 105037) (lf 105037)) (node (lf 64868007) (lf 16246167885892) (lf 64868007) (lf 64868007))) (node (node (lf 23526186631) (lf 199029) (lf 23526186631) (lf 23526186631)) (node (lf 14910508559) (lf 45111324) (lf 14910508559) (lf 14910508559)) (node (lf 15192072777) (lf 34143796296) (lf 15192072777) (lf 15192072777)) (node (lf 32409245359) (lf 16373517940744) (lf 32409245359) (lf 32409245359))) (node (node (lf 28635900563) (lf 17480967322678) (lf 28635900563) (lf 28635900563)) (node (lf 16791892478100) (lf 6556271619103774) (lf 16791892478100) (lf 16791892478100)) (node (lf 114375) (lf 28356671500) (lf 114375) (lf 114375)) (node (lf 13096641922902068) (lf 19074670606) (lf 13096641922902068) (lf 13096641922902068)))) (node (node (node (lf 83603) (lf 212253) (lf 22833297450) (lf 83603)) (node (lf 84517) (lf 7261743893483536) (lf 84517) (lf 84517)) (node (lf 8036632797480068) (lf 24472742956) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 124645) (lf 14527771484202) (lf 124645) (lf 124645))) (node (node (lf 71179) (lf 216393) (lf 71179) (lf 71179)) (node (lf 8200149547) (lf 25004373016) (lf 8200149547) (lf 8200149547)) (node (lf 29717011085) (lf 27427641396) (lf 29717011085) (lf 29717011085)) (node (lf 32273452232) (lf 7327988395808776) (lf 32273452232) (lf 32273452232))) (node (node (lf 2285640201) (lf 203137) (lf 2285640201) (lf 2285640201)) (node (lf 15179472425) (lf 13768341875740) (lf 15179472425) (lf 15179472425)) (node (lf 32401365705) (lf 15421648453716) (lf 32401365705) (lf 32401365705)) (node (lf 8953355323415726) (lf 8313701114325004) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 48050839) (lf 62971971) (lf 48050839) (lf 48050839)) (node (lf 48065177) (lf 7895064474849310) (lf 48065177) (lf 48065177)) (node (lf 23368217) (lf 16385203297294) (lf 23368217) (lf 23368217)) (node (lf 66973415) (lf 11427313110036) (lf 66973415) (lf 66973415)))) (node (node (node (lf 43324037) (lf 200999) (lf 27938289712) (lf 43324037)) (node (lf 7394316839) (lf 8459661820870672) (lf 7394316839) (lf 7394316839)) (node (lf 11964549641) (lf 14179329154092) (lf 11964549641) (lf 11964549641)) (node (lf 30724709) (lf 28366634034) (lf 30724709) (lf 30724709))) (node (node (lf 3896777221) (lf 214359) (lf 3896777221) (lf 3896777221)) (node (lf 14645746213) (lf 30104666136) (lf 14645746213) (lf 14645746213)) (node (lf 6020685853485732934) (lf 27428165686) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 8812479994762410) (lf 8384069322156040) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 38084237) (lf 26218093596) (lf 38084237) (lf 38084237)) (node (lf 5516420955041973266) (lf 53516316) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 108227) (lf 15343537888264) (lf 108227) (lf 108227)) (node (lf 29678161) (lf 11701117801484) (lf 29678161) (lf 29678161))) (node (node (lf 40184457) (lf 12526286288912) (lf 40184457) (lf 40184457)) (node (lf 33603544234) (lf 14041878648872) (lf 33603544234) (lf 33603544234)) (node (lf 114397) (lf 16246155302932) (lf 114397) (lf 114397)) (node (lf 33355375) (lf 11429460593700) (lf 33355375) (lf 33355375)))) (node (node (node (lf 37556871) (lf 208177) (lf 16386939738160) (lf 37556871)) (node (lf 5513169417) (lf 39860248) (lf 5513169417) (lf 5513169417)) (node (lf 31327621769) (lf 12805208044590) (lf 31327621769) (lf 31327621769)) (node (lf 64342725) (lf 31197024316) (lf 64342725) (lf 64342725))) (node (node (lf 11839114384516) (lf 207203) (lf 11839114384516) (lf 11839114384516)) (node (lf 6589011471) (lf 24979722268) (lf 6589011471) (lf 6589011471)) (node (lf 10892384841) (lf 32261070906) (lf 10892384841) (lf 10892384841)) (node (lf 16524545476812) (lf 7330049980126216) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 47000211) (lf 51199006) (lf 47000211) (lf 47000211)) (node (lf 15717393957) (lf 13765120643102) (lf 15717393957) (lf 15717393957)) (node (lf 61017) (lf 28355623944) (lf 61017) (lf 61017)) (node (lf 124531) (lf 14312462645260) (lf 124531) (lf 124531))) (node (node (lf 49100427) (lf 12801165250576) (lf 49100427) (lf 49100427)) (node (lf 17062196783) (lf 14592978742312) (lf 17062196783) (lf 17062196783)) (node (lf 25475661) (lf 15972892200996) (lf 25475661) (lf 25475661)) (node (lf 203659) (lf 22027991076) (lf 203659) (lf 203659))))) (node (node (node (node (lf 69253) (lf 216337) (lf 15965226039334) (lf 69253)) (node (lf 78481) (lf 7893275889392656) (lf 78481) (lf 78481)) (node (lf 30789702341) (lf 30096277544) (lf 30789702341) (lf 30789702341)) (node (lf 59093713) (lf 16383598976038) (lf 59093713) (lf 59093713))) (node (node (lf 4758337233296296964) (lf 205119) (lf 16245742149692) (lf 4758337233296296964)) (node (lf 25144153739) (lf 7259958260816920) (lf 25144153739) (lf 25144153739)) (node (lf 14651005453) (lf 8953346571952174) (lf 14651005453) (lf 14651005453)) (node (lf 16270021193) (lf 16248990390376) (lf 16270021193) (lf 16270021193))) (node (node (lf 23529856651) (lf 203659) (lf 23529856651) (lf 23529856651)) (node (lf 32123999911) (lf 14179586563100) (lf 32123999911) (lf 32123999911)) (node (lf 6056784125626454032) (lf 30118297676) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 34288819919) (lf 8177086256685064) (lf 34288819919) (lf 34288819919))) (node (node (lf 12389946041476) (lf 52528712) (lf 12389946041476) (lf 12389946041476)) (node (lf 10911423350197270) (lf 8948808938970142) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 102039) (lf 14521858541582) (lf 102039) (lf 102039)) (node (lf 32946899124) (lf 12251141530638) (lf 32946899124) (lf 32946899124)))) (node (node (node (lf 3412485) (lf 213279) (lf 16240641865770) (lf 3412485)) (node (lf 5263725831013024772) (lf 13763254194192) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 27041351) (lf 7471891813004332) (lf 27041351) (lf 27041351)) (node (lf 124647) (lf 16385210637354) (lf 124647) (lf 124647))) (node (node (lf 11279883) (lf 213327) (lf 11279883) (lf 11279883)) (node (lf 6051088909) (lf 13764327936024) (lf 6051088909) (lf 6051088909)) (node (lf 31863442061) (lf 30112006196) (lf 31863442061) (lf 31863442061)) (node (lf 28628523) (lf 9776431897608) (lf 28628523) (lf 28628523))) (node (node (lf 10876100105) (lf 13424763366416) (lf 10876100105) (lf 10876100105)) (node (lf 15179469329) (lf 24459111452) (lf 15179469329) (lf 15179469329)) (node (lf 32401365649) (lf 34146942036) (lf 32401365649) (lf 32401365649)) (node (lf 29679213) (lf 11288800937996) (lf 29679213) (lf 29679213))) (node (node (lf 48053911) (lf 66684542) (lf 48053911) (lf 48053911)) (node (lf 95803) (lf 27421874206) (lf 95803) (lf 95803)) (node (lf 56994457) (lf 14522128550932) (lf 56994457) (lf 56994457)) (node (lf 31780469) (lf 15962810114068) (lf 31780469) (lf 31780469)))) (node (node (node (lf 51714693) (lf 216361) (lf 32779565104) (lf 51714693)) (node (lf 5299825134215644166) (lf 8953342545420304) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5912387943877872648) (lf 30109909036) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 28625477) (lf 15972895871026) (lf 28625477) (lf 28625477))) (node (node (lf 10346576397) (lf 212315) (lf 10346576397) (lf 10346576397)) (node (lf 31855040165) (lf 34131213336) (lf 31855040165) (lf 31855040165)) (node (lf 28105873039) (lf 30112530486) (lf 28105873039) (lf 28105873039)) (node (lf 12814822679300140) (lf 11288260397064) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 54862479) (lf 26894700572) (lf 54862479) (lf 54862479)) (node (lf 25146779283) (lf 28485658652) (lf 25146779283) (lf 25146779283)) (node (lf 15727897109) (lf 15346490689544) (lf 15727897109) (lf 15727897109)) (node (lf 29676081) (lf 12250870472716) (lf 29676081) (lf 29676081))) (node (node (lf 78473) (lf 15412515321872) (lf 78473) (lf 78473)) (node (lf 17205014647962) (lf 12805191785512) (lf 17205014647962) (lf 17205014647962)) (node (lf 113307) (lf 15346766466084) (lf 113307) (lf 113307)) (node (lf 17557085609182) (lf 11704339026980) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 39657095) (lf 205107) (lf 16241715607602) (lf 39657095)) (node (lf 14103629321) (lf 11977602125848) (lf 14103629321) (lf 14103629321)) (node (lf 8177095005538440) (lf 26889195566) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 118375) (lf 31733897276) (lf 118375) (lf 118375))) (node (node (lf 14041895736452) (lf 209257) (lf 14041895736452) (lf 14041895736452)) (node (lf 14911036967) (lf 28476198940) (lf 14911036967) (lf 14911036967)) (node (lf 13040393801) (lf 8458294947518536) (lf 13040393801) (lf 13040393801)) (node (lf 16317982808236) (lf 13487288901640) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 76309) (lf 99880) (lf 76309) (lf 76309)) (node (lf 15719492117) (lf 16513910198302) (lf 15719492117) (lf 15719492117)) (node (lf 48711) (lf 14527762571272) (lf 48711) (lf 48711)) (node (lf 65923827) (lf 16786373244940) (lf 65923827) (lf 65923827))) (node (node (lf 9996488740972556) (lf 15412515328016) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 17062194719) (lf 13768878748712) (lf 17062194719) (lf 17062194719)) (node (lf 24418845) (lf 16385209064484) (lf 24418845) (lf 24418845)) (node (lf 209815) (lf 16239836559396) (lf 209815) (lf 209815))))) (node (node (node (node (lf 99973) (lf 206101) (lf 22832767018) (lf 99973)) (node (lf 18979) (lf 8948807059921936) (lf 18979) (lf 18979)) (node (lf 30791801541) (lf 34124394536) (lf 30791801541) (lf 30791801541)) (node (lf 58981) (lf 28364529706) (lf 58981) (lf 58981))) (node (node (lf 27017941639) (lf 200005) (lf 16386402865212) (lf 27017941639)) (node (lf 31590274699) (lf 24199063576) (lf 31590274699) (lf 31590274699)) (node (lf 5984022775292528652) (lf 7893830477048884) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 6489413298765219880) (lf 16799283079276) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 27829026447) (lf 215971) (lf 27829026447) (lf 27829026447)) (node (lf 31989781670) (lf 45636636) (lf 31989781670) (lf 31989781670)) (node (lf 28105874065) (lf 28508203086) (lf 28105874065) (lf 28105874065)) (node (lf 34288293551) (lf 8319473013542920) (lf 34288293551) (lf 34288293551))) (node (node (lf 14592727393412) (lf 53577292) (lf 14592727393412) (lf 14592727393412)) (node (lf 10915272581729302) (lf 6556821374921758) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 25473621) (lf 14523737596942) (lf 25473621) (lf 25473621)) (node (lf 32943220916) (lf 15962004813838) (lf 32943220916) (lf 32943220916)))) (node (node (node (lf 5511685) (lf 220447) (lf 8319477576945706) (lf 5511685)) (node (lf 30783396517) (lf 7895337473710096) (lf 30783396517) (lf 30783396517)) (node (lf 60661447) (lf 13767012290604) (lf 60661447) (lf 60661447)) (node (lf 120515) (lf 58488880) (lf 120515) (lf 120515))) (node (node (lf 53287563) (lf 201041) (lf 53287563) (lf 53287563)) (node (lf 14641550861) (lf 8950869717981208) (lf 14641550861) (lf 14641550861)) (node (lf 8317833031813260) (lf 47247412) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 65919723) (lf 5780425768183816) (lf 65919723) (lf 65919723))) (node (node (lf 10884489741) (lf 13421544225816) (lf 10884489741) (lf 10884489741)) (node (lf 10703752285149200) (lf 15420031537180) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 32405562001) (lf 17484844953696) (lf 32405562001) (lf 32405562001)) (node (lf 15195755089) (lf 8314800625960972) (lf 15195755089) (lf 15195755089))) (node (node (lf 19244814706696) (lf 7891764060893200) (lf 19244814706696) (lf 19244814706696)) (node (lf 8202769947) (lf 15414400696350) (lf 8202769947) (lf 8202769947)) (node (lf 15422343712920) (lf 14523739169812) (lf 15422343712920) (lf 15422343712920)) (node (lf 33355323) (lf 8597238751192084) (lf 33355323) (lf 33355323)))) (node (node (node (lf 6907426824589445) (lf 204075) (lf 31972686896) (lf 6907426824589445)) (node (lf 31052357287) (lf 20411594776) (lf 31052357287) (lf 31052357287)) (node (lf 28104298121) (lf 34136456236) (lf 28104298121) (lf 28104298121)) (node (lf 26511909) (lf 16795918985266) (lf 26511909) (lf 26511909))) (node (node (lf 4830535840239196676) (lf 213345) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 31720821924) (lf 12528165338140) (lf 31720821924) (lf 31720821924)) (node (lf 32132404879) (lf 34139077686) (lf 32132404879) (lf 32132404879)) (node (lf 12814822677714988) (lf 8314800089090056) (lf 12814822677714988) (lf 12814822677714988))) (node (node (lf 54862473) (lf 83484) (lf 54862473) (lf 54862473)) (node (lf 8527149196461202) (lf 32243769372) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32939281045) (lf 15347295998984) (lf 32939281045) (lf 32939281045)) (node (lf 32409246417) (lf 14312462639116) (lf 32409246417) (lf 32409246417))) (node (node (lf 79387) (lf 17474107488272) (lf 79387) (lf 79387)) (node (lf 8201198109) (lf 15416541862952) (lf 8201198109) (lf 8201198109)) (node (lf 108235) (lf 29973569572) (lf 108235) (lf 108235)) (node (lf 33354353) (lf 22027460644) (lf 33354353) (lf 33354353)))) (node (node (node (lf 52252295) (lf 213303) (lf 26324532284) (lf 52252295)) (node (lf 14105727497) (lf 14588952203288) (lf 14105727497) (lf 14105727497)) (node (lf 104011) (lf 8458428896812078) (lf 104011) (lf 104011)) (node (lf 29150759) (lf 32807643196) (lf 29150759) (lf 29150759))) (node (node (lf 10607664647) (lf 207213) (lf 10607664647) (lf 10607664647)) (node (lf 8468059687) (lf 20508) (lf 8468059687) (lf 8468059687)) (node (lf 13040393745) (lf 27701320776) (lf 13040393745) (lf 13040393745)) (node (lf 17074804303) (lf 16373517934600) (lf 17074804303) (lf 17074804303))) (node (node (lf 11416121877) (lf 45696558) (lf 11416121877) (lf 11416121877)) (node (lf 47539861) (lf 6415396690745374) (lf 47539861) (lf 47539861)) (node (lf 111315) (lf 15972884860936) (lf 111315) (lf 111315)) (node (lf 65922739) (lf 8601223407130636) (lf 65922739) (lf 65922739))) (node (node (lf 9998691925764108) (lf 17474107494416) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 11197297448213534) (lf 16519547359272) (lf 11197297448213534) (lf 11197297448213534)) (node (lf 30122813644) (lf 14523743888422) (lf 30122813644) (lf 30122813644)) (node (lf 206089) (lf 8317827504185380) (lf 206089) (lf 206089)))))) (node (node (node (node (node (lf 5637) (lf 204045) (lf 22295896102) (lf 5637)) (node (lf 5155429569463331854) (lf 7189451003418640) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 100933) (lf 16520084232232) (lf 100933) (lf 100933)) (node (lf 115423) (lf 29974101030) (lf 115423) (lf 115423))) (node (node (lf 5509489161) (lf 219451) (lf 32779566140) (lf 5509489161)) (node (lf 5372024291182269986) (lf 17475181236248) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 61710027) (lf 28499814446) (lf 61710027) (lf 61710027)) (node (lf 64872167) (lf 32002333758) (lf 64872167) (lf 64872167))) (node (node (lf 4866635141830415366) (lf 205711) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 14910510607) (lf 14179318126620) (lf 14910510607) (lf 14910510607)) (node (lf 15192072781) (lf 16519549476936) (lf 15192072781) (lf 15192072781)) (node (lf 6597710796859939886) (lf 14311925774344) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 4974933053048890372) (lf 51210292) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 64318117) (lf 11840987879454) (lf 64318117) (lf 64318117)) (node (lf 108231) (lf 15346491738124) (lf 108231) (lf 108231)) (node (lf 16271067733) (lf 11426507803662) (lf 16271067733) (lf 16271067733)))) (node (node (node (lf 75403) (lf 218393) (lf 16240641859626) (lf 75403)) (node (lf 85667) (lf 25002275856) (lf 85667) (lf 85667)) (node (lf 7473132551373956) (lf 6556823253969964) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 6381115388755739682) (lf 28364536874) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 13764332424324) (lf 211273) (lf 13764332424324) (lf 13764332424324)) (node (lf 8245948290253962) (lf 24467500056) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31863445133) (lf 13768086032436) (lf 31863445133) (lf 31863445133)) (node (lf 32273452260) (lf 9638992943112) (lf 32273452260) (lf 32273452260))) (node (node (lf 7259959083474566) (lf 210303) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 6589012521) (lf 47212572) (lf 6589012521) (lf 6589012521)) (node (lf 30253883025) (lf 8953350866919502) (lf 30253883025) (lf 30253883025)) (node (lf 8953355324476590) (lf 5991532539160588) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 14429715) (lf 16522790363232) (lf 14429715) (lf 14429715)) (node (lf 64843431) (lf 7894102402167838) (lf 64843431) (lf 64843431)) (node (lf 31769177) (lf 15971275821070) (lf 31769177) (lf 31769177)) (node (lf 33353271) (lf 6274108103346196) (lf 33353271) (lf 33353271)))) (node (node (node (lf 18106885) (lf 207141) (lf 16241715602480) (lf 18106885)) (node (lf 15692243223684) (lf 8458424870280208) (lf 15692243223684) (lf 15692243223684)) (node (lf 9816541705) (lf 27425544236) (lf 9816541705) (lf 9816541705)) (node (lf 8530729332999330) (lf 31733897264) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 53302923) (lf 218453) (lf 53302923) (lf 53302923)) (node (lf 14645748269) (lf 28494047256) (lf 14645748269) (lf 14645748269)) (node (lf 10892381711) (lf 8949636793922614) (lf 10892381711) (lf 10892381711)) (node (lf 62772907) (lf 6906325683415048) (lf 62772907) (lf 62772907))) (node (node (lf 9575653213215752) (lf 51195928) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 5514450355327091730) (lf 14183613110300) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 108115) (lf 66649208) (lf 108115) (lf 108115)) (node (lf 29678185) (lf 8174200575511564) (lf 29678185) (lf 29678185))) (node (node (lf 40185481) (lf 11839088900112) (lf 40185481) (lf 40185481)) (node (lf 25145726619) (lf 8953344424468510) (lf 25145726619) (lf 25145726619)) (node (lf 42523) (lf 14526155098132) (lf 42523) (lf 42523)) (node (lf 65918651) (lf 16787446986772) (lf 65918651) (lf 65918651)))) (node (node (node (lf 18619911) (lf 201009) (lf 16248963387440) (lf 18619911)) (node (lf 15829951136902) (lf 14176633763864) (lf 15829951136902) (lf 15829951136902)) (node (lf 31325522569) (lf 24473267246) (lf 31325522569) (lf 31325522569)) (node (lf 64346853) (lf 28374507580) (lf 64346853) (lf 64346853))) (node (node (lf 27552717445) (lf 197987) (lf 27552717445) (lf 27552717445)) (node (lf 89647) (lf 41434140) (lf 89647) (lf 89647)) (node (lf 8389164252630158) (lf 15418158792762) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32408717997) (lf 11700577260552) (lf 32408717997) (lf 32408717997))) (node (node (lf 13380115) (lf 14044987168798) (lf 13380115) (lf 13380115)) (node (lf 8201201173) (lf 66649116) (lf 8201201173) (lf 8201201173)) (node (lf 8600133718083732) (lf 18275399688) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32408983760) (lf 8315762698642444) (lf 32408983760) (lf 32408983760))) (node (node (lf 41760395) (lf 21244165136) (lf 41760395) (lf 41760395)) (node (lf 8471211551) (lf 16516862994472) (lf 8471211551) (lf 8471211551)) (node (lf 128667) (lf 29973576740) (lf 128667) (lf 128667)) (node (lf 197891) (lf 16789594464292) (lf 197891) (lf 197891))))) (node (node (node (node (lf 9739) (lf 211217) (lf 22296426534) (lf 9739)) (node (lf 81561) (lf 23123220496) (lf 81561) (lf 81561)) (node (lf 5840189336398889988) (lf 15421642156072) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 115297) (lf 15972892725286) (lf 115297) (lf 115297))) (node (node (lf 4757210232804084740) (lf 207165) (lf 16381571008572) (lf 4757210232804084740)) (node (lf 25144679083) (lf 23125317656) (lf 25144679083) (lf 25144679083)) (node (lf 10354461197) (lf 8952247060316206) (lf 10354461197) (lf 10354461197)) (node (lf 60657319) (lf 16383606840388) (lf 60657319) (lf 60657319))) (node (node (lf 27821153927) (lf 202101) (lf 27821153927) (lf 27821153927)) (node (lf 14914706959) (lf 17477865592860) (lf 14914706959) (lf 14914706959)) (node (lf 13040390673) (lf 8458432923343948) (lf 13040390673) (lf 13040390673)) (node (lf 34288819943) (lf 16785836374024) (lf 34288819943) (lf 34288819943))) (node (node (lf 28628560517) (lf 48842298) (lf 28628560517) (lf 28628560517)) (node (lf 93751) (lf 7471065300229150) (lf 93751) (lf 93751)) (node (lf 126687) (lf 29967284236) (lf 126687) (lf 126687)) (node (lf 13096848483985460) (lf 19075194894) (lf 13096848483985460) (lf 13096848483985460)))) (node (node (node (lf 99987) (lf 215325) (lf 13491852310570) (lf 99987)) (node (lf 7125357093) (lf 7472850127589392) (lf 7125357093) (lf 7125357093)) (node (lf 101959) (lf 7049679344792620) (lf 101959) (lf 101959)) (node (lf 117443) (lf 15971283161130) (lf 117443) (lf 117443))) (node (node (lf 3938827) (lf 211277) (lf 3938827) (lf 3938827)) (node (lf 6588487181) (lf 8949632767390744) (lf 6588487181) (lf 6588487181)) (node (lf 31864494733) (lf 27696077876) (lf 31864494733) (lf 31864494733)) (node (lf 32273451208) (lf 8172413332232200) (lf 32273451208) (lf 32273451208))) (node (node (lf 6581132813) (lf 26210220048) (lf 6581132813) (lf 6581132813)) (node (lf 15179472401) (lf 14043220831260) (lf 15179472401) (lf 15179472401)) (node (lf 28105347729) (lf 30120394836) (lf 28105347729) (lf 28105347729)) (node (lf 8953285932850350) (lf 5992632050796556) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 41758355) (lf 63014512) (lf 41758355) (lf 41758355)) (node (lf 93849) (lf 8458014432464926) (lf 93849) (lf 93849)) (node (lf 31765017) (lf 16795909548046) (lf 31765017) (lf 31765017)) (node (lf 66973367) (lf 11702187873300) (lf 66973367) (lf 66973367)))) (node (node (node (lf 51712645) (lf 202023) (lf 31165806640) (lf 51712645)) (node (lf 13838864935) (lf 15412521648144) (lf 13838864935) (lf 13838864935)) (node (lf 14112033289) (lf 27693980716) (lf 14112033289) (lf 14112033289)) (node (lf 27576901) (lf 29977246770) (lf 27576901) (lf 27576901))) (node (node (lf 6047408653) (lf 217431) (lf 6047408653) (lf 6047408653)) (node (lf 14641547789) (lf 32252157976) (lf 14641547789) (lf 14641547789)) (node (lf 6020121941324106766) (lf 27696602166) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 121453) (lf 8595175556261896) (lf 121453) (lf 121453))) (node (node (lf 28089589389) (lf 24470383644) (lf 28089589389) (lf 28089589389)) (node (lf 25146780339) (lf 16520352668700) (lf 25146780339) (lf 25146780339)) (node (lf 124627) (lf 14519709476872) (lf 124627) (lf 124627)) (node (lf 29678129) (lf 6907838048785420) (lf 29678129) (lf 29678129))) (node (node (lf 78485) (lf 13763241588752) (lf 78485) (lf 78485)) (node (lf 33603544218) (lf 23116929064) (lf 33603544218) (lf 33603544218)) (node (lf 113363) (lf 16383594257428) (lf 113363) (lf 113363)) (node (lf 33349183) (lf 8174203796737060) (lf 33349183) (lf 33349183)))) (node (node (node (lf 39654023) (lf 197939) (lf 16799258171440) (lf 39654023)) (node (lf 14103629349) (lf 10878088920088) (lf 14103629349) (lf 14103629349)) (node (lf 31329718921) (lf 25010140206) (lf 31329718921) (lf 31329718921)) (node (lf 64342693) (lf 31703737916) (lf 64342693) (lf 64342693))) (node (node (lf 14038137640068) (lf 199017) (lf 14038137640068) (lf 14038137640068)) (node (lf 14911036971) (lf 26862440476) (lf 14911036971) (lf 14911036971)) (node (lf 13040393805) (lf 48820282) (lf 13040393805) (lf 13040393805)) (node (lf 16524545476780) (lf 8174474916549640) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 47001235) (lf 17480961031198) (lf 47001235) (lf 47001235)) (node (lf 15717393941) (lf 14177439076382) (lf 15717393941) (lf 15717393941)) (node (lf 45591) (lf 29966236680) (lf 45591) (lf 45591)) (node (lf 32303731) (lf 15961736378380) (lf 32303731) (lf 32303731))) (node (node (lf 12803069781130) (lf 13763241594896) (lf 12803069781130) (lf 12803069781130)) (node (lf 17062196767) (lf 15417615608872) (lf 17062196767) (lf 17062196767)) (node (lf 25475613) (lf 16246159497252) (lf 25475613) (lf 25475613)) (node (lf 205711) (lf 13491047004196) (lf 205711) (lf 205711))))) (node (node (node (node (lf 71301) (lf 220433) (lf 16240104994854) (lf 71301)) (node (lf 115353) (lf 8456225847008272) (lf 115353) (lf 115353)) (node (lf 27567426181) (lf 58769448) (lf 27567426181) (lf 27567426181)) (node (lf 15491736383696) (lf 16385209588774) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 4758337233298133510) (lf 209815) (lf 16383181627452) (lf 4758337233298133510)) (node (lf 31590275755) (lf 7893276963134488) (lf 31590275755) (lf 31590275755)) (node (lf 12502469133) (lf 45674542) (lf 12502469133) (lf 12502469133)) (node (lf 16270021161) (lf 16386429344872) (lf 16270021161) (lf 16270021161))) (node (node (lf 23529856647) (lf 211321) (lf 23529856647) (lf 23529856647)) (node (lf 32123999887) (lf 15416541862940) (lf 32123999887) (lf 32123999887)) (node (lf 28105874121) (lf 32265789516) (lf 28105874121) (lf 28105874121)) (node (lf 34288819887) (lf 8317823746088968) (lf 34288819887) (lf 34288819887))) (node (node (lf 14588969297028) (lf 14595960645708) (lf 14588969297028) (lf 14588969297028)) (node (lf 10915272581735462) (lf 7893690085304350) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 126615) (lf 14522126978062) (lf 126615) (lf 126615)) (node (lf 32946890932) (lf 19075201038) (lf 32946890932) (lf 32946890932)))) (node (node (node (lf 5509637) (lf 215327) (lf 16378081343530) (lf 5509637)) (node (lf 5263726380768838660) (lf 26881331216) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 54366919) (lf 25009615916) (lf 54366919) (lf 54366919)) (node (lf 118467) (lf 16795916888106) (lf 118467) (lf 118467))) (node (node (lf 37558923) (lf 215375) (lf 37558923) (lf 37558923)) (node (lf 14641550885) (lf 26883428376) (lf 14641550885) (lf 14641550885)) (node (lf 31867640461) (lf 8952247865622580) (lf 31867640461) (lf 31867640461)) (node (lf 29152811) (lf 9776435043336) (lf 29152811) (lf 29152811))) (node (node (lf 10884489743) (lf 16518884679696) (lf 10884489743) (lf 10884489743)) (node (lf 10699422554935312) (lf 47737884) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 32405562057) (lf 16522770702432) (lf 32405562057) (lf 32405562057)) (node (lf 15195757137) (lf 6907425731921932) (lf 15195757137) (lf 15195757137))) (node (node (lf 48049799) (lf 10464695169040) (lf 48049799) (lf 48049799)) (node (lf 8471737907) (lf 27690310686) (lf 8471737907) (lf 8471737907)) (node (lf 59093705) (lf 15346762271764) (lf 59093705) (lf 59093705)) (node (lf 31779433) (lf 16237689069588) (lf 31779433) (lf 31779433)))) (node (node (node (lf 43330181) (lf 197931) (lf 26324532272) (lf 43330181)) (node (lf 5299825683971458054) (lf 37810192) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5912387943877871624) (lf 16515791380524) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 28625445) (lf 16246163167282) (lf 28625445) (lf 28625445))) (node (node (lf 4829408839209325572) (lf 221531) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 31855040141) (lf 21216902172) (lf 31855040141) (lf 31855040141)) (node (lf 32132931271) (lf 8952248134058038) (lf 32132931271) (lf 32132931271)) (node (lf 6561189211801688108) (lf 11288263542792) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 38083209) (lf 28505319452) (lf 38083209) (lf 38083209)) (node (lf 32664022707) (lf 55617564) (lf 32664022707) (lf 32664022707)) (node (lf 15725791765) (lf 14522125405192) (lf 15725791765) (lf 15725791765)) (node (lf 15194169905) (lf 18806235148) (lf 15194169905) (lf 15194169905))) (node (node (lf 56963721) (lf 16512031143952) (lf 56963721) (lf 56963721)) (node (lf 8202775085) (lf 13767268129832) (lf 8202775085) (lf 8202775085)) (node (lf 114379) (lf 14522669618212) (lf 114379) (lf 114379)) (node (lf 34291182814) (lf 7330053738222628) (lf 34291182814) (lf 34291182814)))) (node (node (node (lf 43851399) (lf 212277) (lf 16379155085362) (lf 43851399)) (node (lf 6587435529) (lf 12527360036888) (lf 6587435529) (lf 6587435529)) (node (lf 8177644761352328) (lf 27426068526) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29151847) (lf 31999188028) (lf 29151847) (lf 29151847))) (node (node (lf 14041896524420) (lf 199021) (lf 14041896524420) (lf 14041896524420)) (node (lf 8468585999) (lf 30089957404) (lf 8468585999) (lf 8468585999)) (node (lf 15187877449) (lf 27432884296) (lf 15187877449) (lf 15187877449)) (node (lf 16524543891628) (lf 14311925768200) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 3898878483) (lf 45172268) (lf 3898878483) (lf 3898878483)) (node (lf 15717386773) (lf 21237878814) (lf 15717386773) (lf 15717386773)) (node (lf 36375) (lf 14311929716744) (lf 36375) (lf 36375)) (node (lf 64349875) (lf 14312462646284) (lf 64349875) (lf 64349875))) (node (node (lf 9998687764228108) (lf 16512031150096) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 17062190623) (lf 48788520) (lf 17062190623) (lf 17062190623)) (node (lf 59095765) (lf 14522670142502) (lf 59095765) (lf 59095765)) (node (lf 222127) (lf 16377276037156) (lf 222127) (lf 222127))))) (node (node (node (node (lf 71303) (lf 211225) (lf 22833291306) (lf 71303)) (node (lf 20003) (lf 24196966416) (lf 20003) (lf 20003)) (node (lf 28642216581) (lf 66649128) (lf 28642216581) (lf 28642216581)) (node (lf 54887) (lf 29975142442) (lf 54887) (lf 54887))) (node (node (lf 27015844485) (lf 202053) (lf 16386939738172) (lf 27015844485)) (node (lf 6556273527833738) (lf 8949220450527256) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 5984586550283113484) (lf 24474840116) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 6489131342348980264) (lf 16799551514734) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 6132957785691270) (lf 219513) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 16378768215182) (lf 17478134029340) (lf 16378768215182) (lf 16378768215182)) (node (lf 30253883081) (lf 15420843147342) (lf 30253883081) (lf 30253883081)) (node (lf 34288291535) (lf 9776968768524) (lf 34288291535) (lf 34288291535))) (node (node (lf 14592728181380) (lf 54085198) (lf 14592728181380) (lf 14592728181380)) (node (lf 48064167) (lf 7893827524258846) (lf 48064167) (lf 48064167)) (node (lf 23374409) (lf 28357195790) (lf 23374409) (lf 23374409)) (node (lf 126583) (lf 16236883769358) (lf 126583) (lf 126583)))) (node (node (node (lf 9705989) (lf 198949) (lf 8601227433662506) (lf 9705989)) (node (lf 30781295237) (lf 8458287431325712) (lf 30781295237) (lf 30781295237)) (node (lf 54365831) (lf 26888671276) (lf 54365831) (lf 54365831)) (node (lf 120483) (lf 58489904) (lf 120483) (lf 120483))) (node (node (lf 40705675) (lf 203089) (lf 40705675) (lf 40705675)) (node (lf 8200149541) (lf 7895475986406424) (lf 8200149541) (lf 8200149541)) (node (lf 8318658068976780) (lf 34138553396) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 62248651) (lf 5850794512885768) (lf 62248651) (lf 62248651))) (node (node (lf 10884489737) (lf 26212323352) (lf 10884489737) (lf 10884489737)) (node (lf 10703752285147152) (lf 16519547359260) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 7895689420968080) (lf 34150087776) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 15195755057) (lf 8385169370662924) (lf 15195755057) (lf 15195755057))) (node (node (lf 9857674860046344) (lf 10464719286288) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16524801579) (lf 30106239006) (lf 16524801579) (lf 16524801579)) (node (lf 47691) (lf 28358768660) (lf 47691) (lf 47691)) (node (lf 66975475) (lf 19880507412) (lf 66975475) (lf 66975475)))) (node (node (node (lf 69127) (lf 207147) (lf 32779566128) (lf 69127)) (node (lf 31050256007) (lf 11977602119704) (lf 31050256007) (lf 31050256007)) (node (lf 31325523593) (lf 6415948594047022) (lf 31325523593) (lf 31325523593)) (node (lf 62247653) (lf 16797529598002) (lf 62247653) (lf 62247653))) (node (node (lf 23257750155) (lf 215393) (lf 23257750155) (lf 23257750155)) (node (lf 16241060825228) (lf 14039999593500) (lf 16241060825228) (lf 16241060825228)) (node (lf 32132402831) (lf 26892341306) (lf 32132402831) (lf 32132402831)) (node (lf 32408721101) (lf 11425699351560) (lf 32408721101) (lf 32408721101))) (node (node (lf 14313150027912) (lf 34332) (lf 14313150027912) (lf 14313150027912)) (node (lf 8527424074368146) (lf 62971932) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 8600134121530564) (lf 28355616776) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32409244369) (lf 15961736372236) (lf 32409244369) (lf 32409244369))) (node (node (lf 8141339) (lf 6062589015505936) (lf 8141339) (lf 8141339)) (node (lf 11122461266434076) (lf 45636648) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 128723) (lf 14523743364132) (lf 128723) (lf 128723)) (node (lf 33354337) (lf 22027984932) (lf 33354337) (lf 33354337)))) (node (node (node (lf 6977933276680327) (lf 214327) (lf 27938290748) (lf 6977933276680327)) (node (lf 10421727417093128) (lf 15413589069848) (lf 10421727417093128) (lf 10421727417093128)) (node (lf 20748875) (lf 14179597589550) (lf 20748875) (lf 20748875)) (node (lf 62771943) (lf 29981968446) (lf 62771943) (lf 62771943))) (node (node (lf 6316368399) (lf 209261) (lf 6316368399) (lf 6316368399)) (node (lf 6319525391) (lf 34124353564) (lf 6319525391) (lf 6319525391)) (node (lf 15187877393) (lf 28506630216) (lf 15187877393) (lf 15187877393)) (node (lf 17074789935) (lf 12250336224264) (lf 17074789935) (lf 17074789935))) (node (node (lf 11422413333) (lf 45647406) (lf 11422413333) (lf 11422413333)) (node (lf 64318131) (lf 7048715393062942) (lf 64318131) (lf 64318131)) (node (lf 114393) (lf 16246152157192) (lf 114393) (lf 114393)) (node (lf 8813030826419378) (lf 10189557213198) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 10069194215795726) (lf 6133919832889360) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 35395) (lf 26875039784) (lf 35395) (lf 35395)) (node (lf 49759) (lf 15348377609254) (lf 49759) (lf 49759)) (node (lf 208137) (lf 8319476771639332) (lf 208137) (lf 208137)))))) (node (node (node (node (node (lf 9733) (lf 206093) (lf 22296420390) (lf 9733)) (node (lf 41760407) (lf 7259819748120592) (lf 41760407) (lf 41760407)) (node (lf 11428729413) (lf 53516328) (lf 11428729413) (lf 11428729413)) (node (lf 114383) (lf 14526159816742) (lf 114383) (lf 114383))) (node (node (lf 9804456457) (lf 198973) (lf 14319978842172) (lf 9804456457)) (node (lf 5372023466279846922) (lf 7048714587756568) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 54367883) (lf 8459665847402542) (lf 54367883) (lf 54367883)) (node (lf 62770887) (lf 32807643198) (lf 62770887) (lf 62770887))) (node (node (lf 23526186635) (lf 209263) (lf 23526186635) (lf 23526186635)) (node (lf 8468057615) (lf 14591636559900) (lf 8468057615) (lf 8468057615)) (node (lf 13040392721) (lf 32264740936) (lf 13040392721) (lf 13040392721)) (node (lf 34288819947) (lf 15961199507464) (lf 34288819947) (lf 34288819947))) (node (node (lf 4974933053049678340) (lf 47793718) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 64318101) (lf 23126890526) (lf 64318101) (lf 64318101)) (node (lf 126675) (lf 14522663326732) (lf 126675) (lf 126675)) (node (lf 16271059509) (lf 8385307078052878) (lf 16271059509) (lf 16271059509)))) (node (node (node (lf 83595) (lf 220441) (lf 16790399770666) (lf 83595)) (node (lf 87715) (lf 8949631693648912) (lf 87715) (lf 87715)) (node (lf 8036082504795268) (lf 7260510700989484) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 118501) (lf 29975149610) (lf 118501) (lf 118501))) (node (node (lf 13764334260870) (lf 213321) (lf 13764334260870) (lf 13764334260870)) (node (lf 88621) (lf 8949357889481752) (lf 88621) (lf 88621)) (node (lf 31864494789) (lf 26890768436) (lf 31864494789) (lf 31864494789)) (node (lf 16524007557320) (lf 9638996088840) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 7259959083209862) (lf 211867) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 6589012497) (lf 17478939338780) (lf 6589012497) (lf 6589012497)) (node (lf 32401366673) (lf 54063182) (lf 32401366673) (lf 32401366673)) (node (lf 8460704723606702) (lf 10189285632012) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 14433815) (lf 58803808) (lf 14433815) (lf 14433815)) (node (lf 16929599868054) (lf 25005945886) (lf 16929599868054) (lf 16929599868054)) (node (lf 25473561) (lf 15972886433806) (lf 25473561) (lf 25473561)) (node (lf 66973427) (lf 11289874155540) (lf 66973427) (lf 66973427)))) (node (node (node (lf 37032581) (lf 208165) (lf 16283696) (lf 37032581)) (node (lf 8034429470852228) (lf 27686640656) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 14114132549) (lf 8950872402335788) (lf 14114132549) (lf 14114132549)) (node (lf 117349) (lf 32002333744) (lf 117349) (lf 117349))) (node (node (lf 7118946179815563) (lf 221525) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14642600461) (lf 8951419473799192) (lf 14642600461) (lf 14642600461)) (node (lf 14919441935) (lf 7895067696074806) (lf 14919441935) (lf 14919441935)) (node (lf 65918635) (lf 7328538151626760) (lf 65918635) (lf 65918635))) (node (node (lf 9575653213214728) (lf 26213891100) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 5516420955310679586) (lf 16520084232220) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 43603) (lf 15343269451784) (lf 43603) (lf 43603)) (node (lf 15195230801) (lf 11701114131468) (lf 15195230801) (lf 15195230801))) (node (node (lf 78487) (lf 11976528377872) (lf 78487) (lf 78487)) (node (lf 33737762475) (lf 41480222) (lf 33737762475) (lf 33737762475)) (node (lf 38427) (lf 15971277393940) (lf 38427) (lf 38427)) (node (lf 17488499299514) (lf 5992772710976548) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 10235399) (lf 203057) (lf 16386402865200) (lf 10235399)) (node (lf 8104935922943110) (lf 16513104885784) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 31329723081) (lf 8949360842271790) (lf 31329723081) (lf 31329723081)) (node (lf 62245573) (lf 29985120316) (lf 62245573) (lf 62245573))) (node (node (lf 27560059533) (lf 200035) (lf 27560059533) (lf 27560059533)) (node (lf 6589011495) (lf 23365963804) (lf 6589011495) (lf 6589011495)) (node (lf 8389164117101710) (lf 30113579066) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32408705709) (lf 11700580406280) (lf 32408705709) (lf 32408705709))) (node (node (lf 39660179) (lf 14594742986782) (lf 39660179) (lf 39660179)) (node (lf 15719492147) (lf 11978407432222) (lf 15719492147) (lf 15719492147)) (node (lf 45651) (lf 28355622920) (lf 45651) (lf 45651)) (node (lf 32408981712) (lf 18806765580) (lf 32408981712) (lf 32408981712))) (node (node (lf 49102491) (lf 8947707548285968) (lf 49102491) (lf 49102491)) (node (lf 17062196791) (lf 24190674984) (lf 17062196791) (lf 17062196791)) (node (lf 8811378329097370) (lf 14526159292452) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 199555) (lf 12254094320676) (lf 199555) (lf 199555))))) (node (node (node (node (lf 34315) (lf 213265) (lf 13491315439654) (lf 34315)) (node (lf 81553) (lf 7048850952969232) (lf 81553) (lf 81553)) (node (lf 5840189336935760900) (lf 55617576) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 12391577405141072) (lf 16246160021542) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 4758336132710927364) (lf 208189) (lf 16793889441852) (lf 4758336132710927364)) (node (lf 23533541003) (lf 6556270813797400) (lf 23533541003) (lf 23533541003)) (node (lf 14651005509) (lf 16516059815982) (lf 14651005509) (lf 14651005509)) (node (lf 8671741968485542) (lf 16795923703876) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27824824975) (lf 205173) (lf 27824824975) (lf 27824824975)) (node (lf 5444222897855679502) (lf 13767268129820) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 15187874321) (lf 27702369356) (lf 15187874321) (lf 15187874321)) (node (lf 32409243343) (lf 14311925775368) (lf 32409243343) (lf 32409243343))) (node (node (lf 28635902613) (lf 51213370) (lf 28635902613) (lf 28635902613)) (node (lf 8470160935) (lf 8456227726056478) (lf 8470160935) (lf 8470160935)) (node (lf 114327) (lf 15972885909516) (lf 114327) (lf 114327)) (node (lf 32943483573) (lf 14312731074574) (lf 32943483573) (lf 32943483573)))) (node (node (node (lf 6836920372497540) (lf 220445) (lf 14316489177130) (lf 6836920372497540)) (node (lf 5262036981152760836) (lf 7895062595801104) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 20746823) (lf 7190416834196524) (lf 20746823) (lf 20746823)) (node (lf 117411) (lf 16246161070122) (lf 117411) (lf 117411))) (node (node (lf 11278859) (lf 212301) (lf 11278859) (lf 11278859)) (node (lf 14642600491) (lf 7472851201331224) (lf 14642600491) (lf 14642600491)) (node (lf 31867640517) (lf 28501387316) (lf 31867640517) (lf 31867640517)) (node (lf 120427) (lf 5217063493704712) (lf 120427) (lf 120427))) (node (node (lf 10876100109) (lf 13421542128656) (lf 10876100109) (lf 10876100109)) (node (lf 6588486161) (lf 14180660309020) (lf 6588486161) (lf 6588486161)) (node (lf 32405562061) (lf 32267886676) (lf 32405562061) (lf 32405562061)) (node (lf 123505) (lf 11288797267980) (lf 123505) (lf 123505))) (node (node (lf 48049811) (lf 83576) (lf 48049811) (lf 48049811)) (node (lf 92825) (lf 13765133242398) (lf 92825) (lf 92825)) (node (lf 59093717) (lf 14521860114452) (lf 59093717) (lf 59093717)) (node (lf 64868023) (lf 11702191019028) (lf 64868023) (lf 64868023)))) (node (node (node (lf 39131781) (lf 204071) (lf 31703726128) (lf 39131781)) (node (lf 5298136284355380230) (lf 30102568976) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 14114132489) (lf 7895890987624492) (lf 14114132489) (lf 14114132489)) (node (lf 27576869) (lf 14526162962482) (lf 27576869) (lf 27576869))) (node (node (lf 10342375949) (lf 221527) (lf 10342375949) (lf 10342375949)) (node (lf 14645746189) (lf 8953343619162136) (lf 14645746189) (lf 14645746189)) (node (lf 6020685853485732878) (lf 28501911606) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 15195216429) (lf 5851894024521736) (lf 15195216429) (lf 15195216429))) (node (node (lf 38084233) (lf 26220194844) (lf 38084233) (lf 38084233)) (node (lf 25146254995) (lf 27680349212) (lf 25146254995) (lf 25146254995)) (node (lf 108179) (lf 15344343197704) (lf 108179) (lf 108179)) (node (lf 15195218481) (lf 8315212942824460) (lf 15195218481) (lf 15195218481))) (node (node (lf 40184457) (lf 14038120544272) (lf 40184457) (lf 40184457)) (node (lf 33603540122) (lf 45111336) (lf 33603540122) (lf 33603540122)) (node (lf 113355) (lf 16795911120916) (lf 113355) (lf 113355)) (node (lf 6885977045520137278) (lf 11704335356964) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 43848327) (lf 199987) (lf 23907039282) (lf 43848327)) (node (lf 6587436553) (lf 10878109891608) (lf 6587436553) (lf 6587436553)) (node (lf 8177645701663940) (lf 8949635720180782) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 60132005) (lf 31730751548) (lf 60132005) (lf 60132005))) (node (node (lf 7189451020506244) (lf 201065) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8468586023) (lf 27400359964) (lf 8468586023) (lf 8468586023)) (node (lf 15187877453) (lf 34140126266) (lf 15187877453) (lf 15187877453)) (node (lf 8460567284127916) (lf 18269364232) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 47003283) (lf 83496) (lf 47003283) (lf 47003283)) (node (lf 8201194005) (lf 14589757509662) (lf 8201194005) (lf 8201194005)) (node (lf 42567) (lf 14526151952392) (lf 42567) (lf 42567)) (node (lf 30729779) (lf 16236615333900) (lf 30729779) (lf 30729779))) (node (node (lf 8194897421) (lf 14038120550416) (lf 8194897421) (lf 8194897421)) (node (lf 8470158879) (lf 47737896) (lf 8470158879) (lf 8470158879)) (node (lf 24422989) (lf 16247770109988) (lf 24422989) (lf 24422989)) (node (lf 206083) (lf 14315683870756) (lf 206083) (lf 206083))))) (node (node (node (node (lf 75397) (lf 202005) (lf 16377544472614) (lf 75397)) (node (lf 115345) (lf 11976547785744) (lf 115345) (lf 115345)) (node (lf 30791799493) (lf 62971944) (lf 30791799493) (lf 30791799493)) (node (lf 52837) (lf 16795915839526) (lf 52837) (lf 52837))) (node (node (lf 4758337233298133508) (lf 222127) (lf 16795500060732) (lf 4758337233298133508)) (node (lf 25144678027) (lf 11977621527576) (lf 25144678027) (lf 25144678027)) (node (lf 14649952781) (lf 17478134067246) (lf 14649952781) (lf 14649952781)) (node (lf 15194165801) (lf 16798746208360) (lf 15194165801) (lf 15194165801))) (node (node (lf 27824823943) (lf 213369) (lf 27824823943) (lf 27824823943)) (node (lf 32123997839) (lf 16516057685020) (lf 32123997839) (lf 32123997839)) (node (lf 30253883085) (lf 53538892) (lf 30253883085) (lf 30253883085)) (node (lf 32409231023) (lf 8388192490790920) (lf 32409231023) (lf 32409231023))) (node (node (lf 14592728181394) (lf 27431596108) (lf 14592728181394) (lf 14592728181394)) (node (lf 10915272581735446) (lf 12390743697438) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 8670640303869078) (lf 14522663851022) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 16868812368052) (lf 13488094214158) (lf 16868812368052) (lf 16868812368052)))) (node (node (node (lf 9703941) (lf 217375) (lf 16790399776810) (lf 9703941)) (node (lf 5263726381305709572) (lf 8950593766330384) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 60658375) (lf 8949635451745324) (lf 60658375) (lf 60658375)) (node (lf 118435) (lf 29977240624) (lf 118435) (lf 118435))) (node (node (lf 40704651) (lf 216399) (lf 40704651) (lf 40704651)) (node (lf 8199099917) (lf 8950594840072216) (lf 8199099917) (lf 8199099917)) (node (lf 8318658068976836) (lf 16516865122356) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 28087851) (lf 9776435567624) (lf 28087851) (lf 28087851))) (node (node (lf 6581131785) (lf 42803216) (lf 6581131785) (lf 6581131785)) (node (lf 10703752285149224) (lf 16517668303900) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 30253879953) (lf 32271032416) (lf 30253879953) (lf 30253879953)) (node (lf 15195757105) (lf 7329638200133644) (lf 15195757105) (lf 15195757105))) (node (node (lf 6414433838244998) (lf 6132545443344400) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8471737899) (lf 8458839066191902) (lf 8471737899) (lf 8471737899)) (node (lf 59093657) (lf 14522665423892) (lf 59093657) (lf 59093657)) (node (lf 13237654830239832) (lf 16787446980628) (lf 13237654830239832) (lf 13237654830239832)))) (node (node (node (lf 51718789) (lf 199979) (lf 31165807664) (lf 51718789)) (node (lf 5299825684776764422) (lf 34129116176) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 31325523653) (lf 32257400876) (lf 31325523653) (lf 31325523653)) (node (lf 30722629) (lf 16247773780018) (lf 30722629) (lf 30722629))) (node (node (lf 4830535838627795972) (lf 207763) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31855037069) (lf 11840967949340) (lf 31855037069) (lf 31855037069)) (node (lf 28105870991) (lf 32260022326) (lf 28105870991) (lf 28105870991)) (node (lf 12814822679287852) (lf 7329637663262728) (lf 12814822679287852) (lf 12814822679287852))) (node (node (lf 28089588361) (lf 42790940) (lf 28089588361) (lf 28089588361)) (node (lf 6556824359486610) (lf 16522768597020) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 6128138514200037396) (lf 15346759126024) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 29663793) (lf 18806759436) (lf 29663793) (lf 29663793))) (node (node (lf 111257) (lf 19358824464) (lf 111257) (lf 111257)) (node (lf 8202775069) (lf 14042147085352) (lf 8202775069) (lf 8202775069)) (node (lf 128735) (lf 15347303339044) (lf 128735) (lf 128735)) (node (lf 34291178718) (lf 8174478674646052) (lf 34291178718) (lf 34291178718)))) (node (node (node (lf 52240007) (lf 219445) (lf 16791473518642) (lf 52240007)) (node (lf 14105727525) (lf 13764315336728) (lf 14105727525) (lf 14105727525)) (node (lf 8177645701663880) (lf 7473266470984750) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 27577895) (lf 32002333756) (lf 27577895) (lf 27577895))) (node (node (lf 73231) (lf 200045) (lf 73231) (lf 73231)) (node (lf 14914708015) (lf 32241635356) (lf 14914708015) (lf 14914708015)) (node (lf 10892382737) (lf 7473269960645704) (lf 10892382737) (lf 10892382737)) (node (lf 122479) (lf 15961199501320) (lf 122479) (lf 122479))) (node (node (lf 3898878469) (lf 51206188) (lf 3898878469) (lf 3898878469)) (node (lf 10844766129644564) (lf 41439262) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 60951) (lf 15352396292104) (lf 60951) (lf 60951)) (node (lf 65924851) (lf 8316999649232908) (lf 65924851) (lf 65924851))) (node (node (lf 9998691925767188) (lf 19358830608) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 11197297449266222) (lf 14045636759592) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 59095757) (lf 15347303863334) (lf 59095757) (lf 59095757)) (node (lf 216327) (lf 16789594470436) (lf 216327) (lf 216327))))) (node (node (node (node (lf 75399) (lf 213273) (lf 13491852304426) (lf 75399)) (node (lf 22051) (lf 6556819495873552) (lf 22051) (lf 22051)) (node (lf 30789700229) (lf 7259960945171500) (lf 30789700229) (lf 30789700229)) (node (lf 58983) (lf 14523744937002) (lf 58983) (lf 58983))) (node (node (lf 10464723799172) (lf 204101) (lf 16799258171452) (lf 10464723799172)) (node (lf 8245948290520738) (lf 6556820569615384) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 28105348749) (lf 25011713076) (lf 28105348749) (lf 28105348749)) (node (lf 32407670473) (lf 5005819820644360) (lf 32407670473) (lf 32407670473))) (node (node (lf 7258857692533894) (lf 199555) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 31989781646) (lf 12531118139420) (lf 31989781646) (lf 31989781646)) (node (lf 32401366729) (lf 30118821966) (lf 32401366729) (lf 32401366729)) (node (lf 34288291503) (lf 9776971914252) (lf 34288291503) (lf 34288291503))) (node (node (lf 77335) (lf 54101582) (lf 77335) (lf 77335)) (node (lf 48064151) (lf 12528182651934) (lf 48064151) (lf 48064151)) (node (lf 31765077) (lf 29967808526) (lf 31765077) (lf 31765077)) (node (lf 33354359) (lf 16374323247118) (lf 33354359) (lf 33354359)))) (node (node (node (lf 18094597) (lf 199973) (lf 23906509872) (lf 18094597)) (node (lf 12392634598532) (lf 14038132103184) (lf 12392634598532) (lf 12392634598532)) (node (lf 8106588688450694) (lf 7473128763594796) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 124611) (lf 29985120304) (lf 124611) (lf 124611))) (node (node (lf 44899979) (lf 211285) (lf 44899979) (lf 44899979)) (node (lf 6588484109) (lf 27688737816) (lf 6588484109) (lf 6588484109)) (node (lf 8318657665534092) (lf 7894105623393334) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 62248619) (lf 10188748761096) (lf 62248619) (lf 62248619))) (node (node (lf 9573450028423176) (lf 14594741413912) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 10703752284622864) (lf 26875039772) (lf 10703752284622864) (lf 10703752284622864)) (node (lf 8458639374389392) (lf 62976112) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 29679185) (lf 8596275604768780) (lf 29679185) (lf 29679185))) (node (node (lf 19253271211028) (lf 20438855696) (lf 19253271211028) (lf 19253271211028)) (node (lf 8471209515) (lf 8952244912832542) (lf 8471209515) (lf 8471209515)) (node (lf 63069) (lf 29969381396) (lf 63069) (lf 63069)) (node (lf 66975467) (lf 13488899520532) (lf 66975467) (lf 66975467)))) (node (node (node (lf 3936775) (lf 208171) (lf 15969252575280) (lf 3936775)) (node (lf 12530342511750) (lf 12527360030744) (lf 12530342511750) (lf 12530342511750)) (node (lf 31327621829) (lf 7893692232788014) (lf 31327621829) (lf 31327621829)) (node (lf 64344805) (lf 55344188) (lf 64344805) (lf 64344805))) (node (node (lf 27552717451) (lf 217441) (lf 27552717451) (lf 27552717451)) (node (lf 31720821900) (lf 15414394371100) (lf 31720821900) (lf 31720821900)) (node (lf 8389164252632262) (lf 27429214266) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32408721069) (lf 11425702497288) (lf 32408721069) (lf 32408721069))) (node (node (lf 75283) (lf 99868) (lf 75283) (lf 75283)) (node (lf 8527424342803602) (lf 17486992433180) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 7755433910044820) (lf 29966229512) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32408720081) (lf 16236615327756) (lf 32408720081) (lf 32408720081))) (node (node (lf 15481371) (lf 6555170228419600) (lf 15481371) (lf 15481371)) (node (lf 21723557161004) (lf 17478134029352) (lf 21723557161004) (lf 21723557161004)) (node (lf 108187) (lf 28362962980) (lf 108187) (lf 108187)) (node (lf 33350241) (lf 14315683864612) (lf 33350241) (lf 33350241)))) (node (node (node (lf 70153) (lf 219447) (lf 31165807676) (lf 70153)) (node (lf 87595) (lf 16513104891928) (lf 87595) (lf 87595)) (node (lf 28089931) (lf 27694505006) (lf 28089931) (lf 28089931)) (node (lf 64869095) (lf 31193878590) (lf 64869095) (lf 64869095))) (node (node (lf 10611335695) (lf 197999) (lf 10611335695) (lf 10611335695)) (node (lf 14910510631) (lf 12530044393500) (lf 14910510631) (lf 14910510631)) (node (lf 13040392777) (lf 8459669337063496) (lf 13040392777) (lf 13040392777)) (node (lf 6597710796861000750) (lf 7330599735944200) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 11416119813) (lf 51207214) (lf 11416119813) (lf 11416119813)) (node (lf 32930883237) (lf 7189452882466846) (lf 32930883237) (lf 32930883237)) (node (lf 111303) (lf 16247762769928) (lf 111303) (lf 111303)) (node (lf 125557) (lf 10189557737486) (lf 125557) (lf 125557))) (node (node (lf 10069198377858070) (lf 6415394811697168) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 101059) (lf 52465704) (lf 101059) (lf 101059)) (node (lf 48719) (lf 28363487270) (lf 48719) (lf 48719)) (node (lf 198925) (lf 8390120394250276) (lf 198925) (lf 198925)))))) (node (node (node (node (node (lf 5639) (lf 200975) (lf 15965226033190) (lf 5639)) (node (lf 41760399) (lf 8456088408053776) (lf 41760399) (lf 41760399)) (node (lf 5839625836689654788) (lf 14596199980072) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 130783) (lf 14527770435622) (lf 130783) (lf 130783))) (node (node (lf 9808650761) (lf 203069) (lf 15969252575292) (lf 9808650761)) (node (lf 5372024290913567754) (lf 7470927055968280) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8247326714725514) (lf 15416548180014) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62770855) (lf 15971289976900) (lf 62770855) (lf 62770855))) (node (node (lf 27821153931) (lf 218023) (lf 27821153931) (lf 27821153931)) (node (lf 14914706983) (lf 23116929052) (lf 14914706983) (lf 14914706983)) (node (lf 15187876369) (lf 52490312) (lf 15187876369) (lf 15187876369)) (node (lf 32409245391) (lf 16236078462984) (lf 32409245391) (lf 32409245391))) (node (node (lf 28628560531) (lf 51211318) (lf 28628560531) (lf 28628560531)) (node (lf 32930876053) (lf 6415534129699870) (lf 32930876053) (lf 32930876053)) (node (lf 108183) (lf 29967278092) (lf 108183) (lf 108183)) (node (lf 13096848487663668) (lf 11701385712654) (lf 13096848487663668) (lf 13096848487663668)))) (node (node (node (lf 99979) (lf 211229) (lf 8315766725174314) (lf 99979)) (node (lf 91811) (lf 7191375148781584) (lf 91811) (lf 91811)) (node (lf 8036632260609156) (lf 12530061700140) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 120549) (lf 14526160865322) (lf 120549) (lf 120549))) (node (node (lf 13764334260868) (lf 214345) (lf 13764334260868) (lf 13764334260868)) (node (lf 6588487205) (lf 12802255254552) (lf 6588487205) (lf 6588487205)) (node (lf 28105345677) (lf 7895342305548340) (lf 28105345677) (lf 28105345677)) (node (lf 31333140680) (lf 9638996613128) (lf 31333140680) (lf 31333140680))) (node (node (lf 74257) (lf 219519) (lf 74257) (lf 74257)) (node (lf 6589010449) (lf 12806265531420) (lf 6589010449) (lf 6589010449)) (node (lf 30253882057) (lf 34145369166) (lf 30253882057) (lf 30253882057)) (node (lf 8953355324464302) (lf 10189288777740) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 14429703) (lf 58820192) (lf 14429703) (lf 14429703)) (node (lf 93877) (lf 8949633572697118) (lf 93877) (lf 93877)) (node (lf 31765065) (lf 16383592684558) (lf 31765065) (lf 31765065)) (node (lf 64874167) (lf 8596276678510612) (lf 64874167) (lf 64874167)))) (node (node (node (lf 39129733) (lf 197927) (lf 26324531248) (lf 39129733)) (node (lf 85543) (lf 28491950096) (lf 85543) (lf 85543)) (node (lf 10890807817) (lf 8458428628376620) (lf 10890807817) (lf 10890807817)) (node (lf 28627557) (lf 28366633010) (lf 28627557) (lf 28627557))) (node (node (lf 72205) (lf 210263) (lf 72205) (lf 72205)) (node (lf 8199096845) (lf 15413595389976) (lf 8199096845) (lf 8199096845)) (node (lf 14918915655) (lf 26891292726) (lf 14918915655) (lf 14918915655)) (node (lf 61707947) (lf 8313700577454088) (lf 61707947) (lf 61707947))) (node (node (lf 19499129481) (lf 23396637724) (lf 19499129481) (lf 19499129481)) (node (lf 5516420680164066322) (lf 27411912732) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 109267) (lf 14518904167432) (lf 109267) (lf 109267)) (node (lf 15195230769) (lf 11701117277196) (lf 15195230769) (lf 15195230769))) (node (node (lf 40185481) (lf 12388846811152) (lf 40185481) (lf 40185481)) (node (lf 25145463962) (lf 34132786206) (lf 25145463962) (lf 25145463962)) (node (lf 6237280849675981850) (lf 15972888006676) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 130687) (lf 11429457447972) (lf 130687) (lf 130687)))) (node (node (node (lf 4722237929827078151) (lf 207153) (lf 16798721298480) (lf 4722237929827078151)) (node (lf 6587436581) (lf 20432566296) (lf 6587436581) (lf 6587436581)) (node (lf 29180138121) (lf 7894104549651502) (lf 29180138121) (lf 29180138121)) (node (lf 62245541) (lf 31193878588) (lf 62245541) (lf 62245541))) (node (node (lf 27560057477) (lf 202083) (lf 27560057477) (lf 27560057477)) (node (lf 8468586027) (lf 24172843036) (lf 8468586027) (lf 8468586027)) (node (lf 107089) (lf 8952248670928954) (lf 107089) (lf 107089)) (node (lf 31869737645) (lf 11700580930568) (lf 31869737645) (lf 31869737645))) (node (node (lf 40708755) (lf 42810398) (lf 40708755) (lf 40708755)) (node (lf 7126927893) (lf 12528165343262) (lf 7126927893) (lf 7126927893)) (node (lf 45639) (lf 29966235656) (lf 45639) (lf 45639)) (node (lf 32408457424) (lf 13487825778700) (lf 32408457424) (lf 32408457424))) (node (node (lf 49100435) (lf 11976528384016) (lf 49100435) (lf 49100435)) (node (lf 8471207455) (lf 47212584) (lf 8471207455) (lf 8471207455)) (node (lf 25475669) (lf 15971281588260) (lf 25475669) (lf 25475669)) (node (lf 201987) (lf 8597240898675748) (lf 201987) (lf 201987))))) (node (node (node (node (lf 4650039322884967428) (lf 215313) (lf 14315952306214) (lf 4650039322884967428)) (node (lf 115359) (lf 7259957187075088) (lf 115359) (lf 115359)) (node (lf 28642218693) (lf 16522768597032) (lf 28642218693) (lf 28642218693)) (node (lf 59095761) (lf 16247770634278) (lf 59095761) (lf 59095761))) (node (node (lf 4758337232222555140) (lf 197951) (lf 15970863194172) (lf 4758337232222555140)) (node (lf 31587130027) (lf 7048852026711064) (lf 31587130027) (lf 31587130027)) (node (lf 10891856397) (lf 32257925166) (lf 10891856397) (lf 10891856397)) (node (lf 119401) (lf 16385220598864) (lf 119401) (lf 119401))) (node (node (lf 27829019279) (lf 207221) (lf 27829019279) (lf 27829019279)) (node (lf 23533014671) (lf 14042147085340) (lf 23533014671) (lf 23533014671)) (node (lf 15192072721) (lf 28507678796) (lf 15192072721) (lf 15192072721)) (node (lf 32409243311) (lf 7331836686534664) (lf 32409243311) (lf 32409243311))) (node (node (lf 28635900549) (lf 14595423774792) (lf 28635900549) (lf 28635900549)) (node (lf 15988452903) (lf 23395327006) (lf 15988452903) (lf 15988452903)) (node (lf 126663) (lf 14519711049742) (lf 126663) (lf 126663)) (node (lf 32946899156) (lf 15962004807694) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 68101) (lf 210207) (lf 15965762910250) (lf 68101)) (node (lf 5263726381306497570) (lf 8458012553416720) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 19172871) (lf 7260785578898476) (lf 19172871) (lf 19172871)) (node (lf 120551) (lf 16383600024618) (lf 120551) (lf 120551))) (node (node (lf 19667467) (lf 210255) (lf 19667467) (lf 19667467)) (node (lf 8199099941) (lf 7895063669542936) (lf 8199099941) (lf 8199099941)) (node (lf 29715958413) (lf 15417353486388) (lf 29715958413) (lf 29715958413)) (node (lf 29153899) (lf 5991119685426184) (lf 29153899) (lf 29153899))) (node (node (lf 6581132809) (lf 26210226192) (lf 6581132809) (lf 6581132809)) (node (lf 15179471377) (lf 15417615608860) (lf 15179471377) (lf 15179471377)) (node (lf 30253882001) (lf 55636052) (lf 30253882001) (lf 30253882001)) (node (lf 15195757161) (lf 11288800413708) (lf 15195757161) (lf 15195757161))) (node (node (lf 41758343) (lf 99960) (lf 41758343) (lf 41758343)) (node (lf 47802520) (lf 26885001246) (lf 47802520) (lf 47802520)) (node (lf 56994505) (lf 15346493835284) (lf 56994505) (lf 56994505)) (node (lf 17487962426550) (lf 19879976980) (lf 17487962426550) (lf 17487962426550)))) (node (node (node (lf 43326085) (lf 208167) (lf 31972685872) (lf 43326085)) (node (lf 5299825684777029154) (lf 32250060816) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5911824443228325896) (lf 28499290156) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 30726757) (lf 15971285258290) (lf 30726757) (lf 30726757))) (node (node (lf 10346570253) (lf 210267) (lf 10346570253) (lf 10346570253)) (node (lf 23264578189) (lf 39907352) (lf 23264578189) (lf 23264578189)) (node (lf 6020685853485730830) (lf 15417621921846) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 12814822679300172) (lf 5992631513925640) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 28089589385) (lf 26221245468) (lf 28089589385) (lf 28089589385)) (node (lf 32664021683) (lf 54041628) (lf 32664021683) (lf 32664021683)) (node (lf 109141) (lf 14521856968712) (lf 109141) (lf 109141)) (node (lf 29676113) (lf 8596687921632268) (lf 29676113) (lf 29676113))) (node (node (lf 56963733) (lf 14175560022032) (lf 56963733) (lf 56963733)) (node (lf 17205014647962) (lf 12530312829992) (lf 17205014647962) (lf 17205014647962)) (node (lf 128733) (lf 14522132745252) (lf 128733) (lf 128733)) (node (lf 34291445487) (lf 11704338502692) (lf 34291445487) (lf 34291445487)))) (node (node (node (lf 52236935) (lf 202035) (lf 13492926052402) (lf 52236935)) (node (lf 14105727527) (lf 21246262296) (lf 14105727527) (lf 14105727527)) (node (lf 7614145052117128) (lf 7895066622332974) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8601235784829092) (lf 31703744060) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 14041896524426) (lf 207209) (lf 14041896524426) (lf 14041896524426)) (node (lf 6589009423) (lf 27669319708) (lf 6589009423) (lf 6589009423)) (node (lf 10892384785) (lf 7262026287585352) (lf 10892384785) (lf 10892384785)) (node (lf 16524545464492) (lf 18269888520) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 7400970914441363) (lf 34344) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15719492133) (lf 15414394376222) (lf 15719492133) (lf 15719492133)) (node (lf 42519) (lf 14311926571016) (lf 42519) (lf 42519)) (node (lf 64875251) (lf 16374054811660) (lf 64875251) (lf 64875251))) (node (node (lf 8194894349) (lf 14587878461456) (lf 8194894349) (lf 8194894349)) (node (lf 17062194735) (lf 17479207775272) (lf 17062194735) (lf 17062194735)) (node (lf 24422941) (lf 16383598451748) (lf 24422941) (lf 24422941)) (node (lf 207763) (lf 15964957603876) (lf 207763) (lf 207763))))) (node (node (node (node (lf 83589) (lf 205077) (lf 16789862905894) (lf 83589)) (node (lf 30106267792) (lf 23391656976) (lf 30106267792) (lf 30106267792)) (node (lf 28641168005) (lf 61480) (lf 28641168005) (lf 28641168005)) (node (lf 54885) (lf 16797526452262) (lf 54885) (lf 54885))) (node (node (lf 27015844487) (lf 198981) (lf 16248963387452) (lf 27015844487)) (node (lf 31590276779) (lf 23393754136) (lf 31590276779) (lf 31590276779)) (node (lf 5984586550283113540) (lf 34136980526) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 16267907625) (lf 16386966215788) (lf 16267907625) (lf 16267907625))) (node (node (lf 27829018247) (lf 214393) (lf 27829018247) (lf 27829018247)) (node (lf 23532752014) (lf 23385365532) (lf 23532752014) (lf 23532752014)) (node (lf 32401366733) (lf 34144844876) (lf 32401366733) (lf 32401366733)) (node (lf 34288293583) (lf 8599298724896776) (lf 34288293583) (lf 34288293583))) (node (node (lf 7471476828873860) (lf 53560908) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 10915271640894486) (lf 24200636446) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 111193) (lf 29967802382) (lf 111193) (lf 111193)) (node (lf 16868812368052) (lf 14312731080718) (lf 16868812368052) (lf 16868812368052)))) (node (node (node (lf 18092549) (lf 218399) (lf 16240641866794) (lf 18092549)) (node (lf 24338844293) (lf 7262018771392528) (lf 24338844293) (lf 24338844293)) (node (lf 52792967) (lf 8458016311513132) (lf 52792967) (lf 52792967)) (node (lf 124651) (lf 55343152) (lf 124651) (lf 124651))) (node (node (lf 44898955) (lf 221519) (lf 44898955) (lf 44898955)) (node (lf 14645746219) (lf 27420301336) (lf 14645746219) (lf 14645746219)) (node (lf 7754883078391948) (lf 32259498036) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 62773995) (lf 7328125834763272) (lf 62773995) (lf 62773995))) (node (node (lf 10876099081) (lf 51191824) (lf 10876099081) (lf 10876099081)) (node (lf 5480321169996402704) (lf 48788508) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 32401363601) (lf 58781792) (lf 32401363601) (lf 32401363601)) (node (lf 29679209) (lf 8174063136557068) (lf 29679209) (lf 29679209))) (node (node (lf 78361) (lf 7469551592681488) (lf 78361) (lf 78361)) (node (lf 8202774059) (lf 28495620126) (lf 8202774059) (lf 8202774059)) (node (lf 56988313) (lf 29969375252) (lf 56988313) (lf 56988313)) (node (lf 128635) (lf 12251946837012) (lf 128635) (lf 128635)))) (node (node (node (lf 51726981) (lf 203051) (lf 31703727152) (lf 51726981)) (node (lf 24607805063) (lf 10878086297624) (lf 24607805063) (lf 24607805063)) (node (lf 31327621831) (lf 45150252) (lf 31327621831) (lf 31327621831)) (node (lf 30722597) (lf 16383602121778) (lf 30722597) (lf 30722597))) (node (node (lf 4830535840238408708) (lf 211297) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 23264315532) (lf 12390725860380) (lf 23264315532) (lf 23264315532)) (node (lf 32132931215) (lf 47771702) (lf 32132931215) (lf 32132931215)) (node (lf 12814616116631596) (lf 8174062599686152) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 54862477) (lf 51179548) (lf 54862477) (lf 54862477)) (node (lf 8527424343074466) (lf 58769436) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 6128983214411523092) (lf 14522662278152) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32409246441) (lf 13487825772556) (lf 32409246441) (lf 32409246441))) (node (node (lf 56963721) (lf 37763088) (lf 56963721) (lf 56963721)) (node (lf 8202770973) (lf 14179586563112) (lf 8202770973) (lf 8202770973)) (node (lf 114331) (lf 28362956836) (lf 114331) (lf 114331)) (node (lf 34290130142) (lf 8315216164049956) (lf 34290130142) (lf 34290130142)))) (node (node (node (lf 43855495) (lf 210231) (lf 16241715608626) (lf 43855495)) (node (lf 14103628297) (lf 14039194292248) (lf 14103628297) (lf 14103628297)) (node (lf 8177645701662856) (lf 7895478939196462) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31252071) (lf 32804497468) (lf 31252071) (lf 31252071))) (node (node (lf 10607664651) (lf 203117) (lf 10607664651) (lf 10607664651)) (node (lf 14911036943) (lf 31477788) (lf 14911036943) (lf 14911036943)) (node (lf 15192072783) (lf 8458432386473032) (lf 15192072783) (lf 15192072783)) (node (lf 17075330639) (lf 16236078456840) (lf 17075330639) (lf 17075330639))) (node (node (lf 7121154581) (lf 14179608861742) (lf 7121154581) (lf 7121154581)) (node (lf 47539877) (lf 17475986542622) (lf 47539877) (lf 47539877)) (node (lf 6165082517612825622) (lf 15971274248200) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 64874163) (lf 8317824282959884) (lf 64874163) (lf 64874163))) (node (node (lf 9998691925767180) (lf 37769232) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 11197297449262110) (lf 14595394670632) (lf 11197297449262110) (lf 11197297449262110)) (node (lf 58043085) (lf 29974093862) (lf 58043085) (lf 58043085)) (node (lf 201993) (lf 16239836560420) (lf 201993) (lf 201993))))) (node (node (node (node (lf 83591) (lf 214297) (lf 14316489170986) (lf 83591)) (node (lf 26147) (lf 24465402896) (lf 26147) (lf 26147)) (node (lf 30791797381) (lf 23398997036) (lf 30791797381) (lf 30791797381)) (node (lf 58987) (lf 28364535850) (lf 58987) (lf 58987))) (node (node (lf 7047339141565572) (lf 206149) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 8245123388097674) (lf 7049401782529048) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 31863445189) (lf 7895067427639348) (lf 31863445189) (lf 31863445189)) (node (lf 32407669449) (lf 5216926054750216) (lf 32407669449) (lf 32407669449))) (node (node (lf 7259957204161670) (lf 201607) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 31989779598) (lf 12805997094940) (lf 31989779598) (lf 31989779598)) (node (lf 28105872017) (lf 16520354783310) (lf 28105872017) (lf 28105872017)) (node (lf 34288279215) (lf 7328126371634188) (lf 34288279215) (lf 34288279215))) (node (node (lf 8139287) (lf 55658068) (lf 8139287) (lf 8139287)) (node (lf 64843443) (lf 24469072926) (lf 64843443) (lf 64843443)) (node (lf 23374361) (lf 28357196814) (lf 23374361) (lf 23374361)) (node (lf 31780407) (lf 16786641680398) (lf 31780407) (lf 31780407)))) (node (node (node (lf 9710085) (lf 202021) (lf 14317562913840) (lf 9710085)) (node (lf 15692245060258) (lf 27418204176) (lf 15692245060258) (lf 15692245060258)) (node (lf 102985) (lf 8458291189422124) (lf 102985) (lf 102985)) (node (lf 124579) (lf 31197024304) (lf 124579) (lf 124579))) (node (node (lf 53288587) (lf 212309) (lf 53288587) (lf 53288587)) (node (lf 14642600485) (lf 7895888303269912) (lf 14642600485) (lf 14642600485)) (node (lf 8318658068973708) (lf 12806281786422) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 65920747) (lf 10188751906824) (lf 65920747) (lf 65920747))) (node (node (lf 9575649051678728) (lf 42807320) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 91699) (lf 52465692) (lf 91699) (lf 91699)) (node (lf 8459670569719952) (lf 17486992437360) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 29679153) (lf 11426236222476) (lf 29679153) (lf 29679153))) (node (node (lf 19253271211016) (lf 10877012555792) (lf 19253271211016) (lf 19253271211016)) (node (lf 5660817894048293914) (lf 16513912332318) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 47643) (lf 28358769684) (lf 47643) (lf 47643)) (node (lf 66975419) (lf 14313536387092) (lf 66975419) (lf 66975419)))) (node (node (node (lf 10228231) (lf 216367) (lf 16244131530800) (lf 10228231)) (node (lf 15829952974498) (lf 13764315330584) (lf 15829952974498) (lf 15829952974498)) (node (lf 28104297097) (lf 24204830766) (lf 28104297097) (lf 28104297097)) (node (lf 61196997) (lf 28371355708) (lf 61196997) (lf 61196997))) (node (node (lf 27560057483) (lf 220075) (lf 27560057483) (lf 27560057483)) (node (lf 16241060825228) (lf 16513910193180) (lf 16241060825228) (lf 16241060825228)) (node (lf 7825252091006094) (lf 27697650746) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 31871310509) (lf 7329775102217224) (lf 31871310509) (lf 31871310509))) (node (node (lf 6040083) (lf 34142485532) (lf 6040083) (lf 6040083)) (node (lf 92725) (lf 61468) (lf 92725) (lf 92725)) (node (lf 8600134121530516) (lf 14523736024072) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32408983784) (lf 16374054805516) (lf 32408983784) (lf 32408983784))) (node (node (lf 15482395) (lf 8455126335372304) (lf 15482395) (lf 15482395)) (node (lf 21723555584028) (lf 12805997094952) (lf 21723555584028) (lf 21723555584028)) (node (lf 128715) (lf 29973575716) (lf 128715) (lf 128715)) (node (lf 31777377) (lf 15964957597732) (lf 31777377) (lf 31777377)))) (node (node (node (lf 9802355207) (lf 210235) (lf 31703727164) (lf 9802355207)) (node (lf 7931189803) (lf 20432572440) (lf 7931189803) (lf 7931189803)) (node (lf 54368971) (lf 8951010109725742) (lf 54368971) (lf 54368971)) (node (lf 61198023) (lf 31197024318) (lf 61198023) (lf 61198023))) (node (node (lf 10615529999) (lf 201071) (lf 10615529999) (lf 10615529999)) (node (lf 8468059663) (lf 13766999693340) (lf 8468059663) (lf 8468059663)) (node (lf 15187876425) (lf 15420037840968) (lf 15187876425) (lf 15187876425)) (node (lf 6597218146260130862) (lf 18269894664) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 11422415381) (lf 47212579) (lf 11422415381) (lf 11422415381)) (node (lf 32930883221) (lf 7259821627168798) (lf 32930883221) (lf 32930883221)) (node (lf 126681) (lf 16383591111688) (lf 126681) (lf 126681)) (node (lf 16271074901) (lf 11289065703438) (lf 16271074901) (lf 16271074901))) (node (node (lf 10069198377858062) (lf 6556132301101072) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 102083) (lf 17481623703592) (lf 102083) (lf 102083)) (node (lf 65119) (lf 29974100006) (lf 65119) (lf 65119)) (node (lf 199949) (lf 11704603792422) (lf 199949) (lf 199949)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f7921d872cffa8889d8a5909e2e2a78aa678787fa87252135909e2e3fe9e26327a2227628de647992123c48a9e2a99e1e1fe8cda872c852244a2113fee2227629e065909e2e3798442333848212185a21bb9dd23fe9dfa10e876e3b682c61a4a1ca88cd0de48890ad887cf12244a21d88bcd5e339a22b368a22731191e648e91c5881e206435622311087021218cc23339e223b39e267798e8e1c08de665b621f2a78aa62149e1d03ac0ea2ca621b1fe8851885c0f22ca62135909e2e7898c9e7798db23968e8e852a20a788620f33d8d49882ccf6351513b1fd881a3c4913a481921986fe1be1ee620748e9109880cda219aa1ff5ea91e9590d64278161f703984c1855c6723ffcffe5ead23e43156e312e84be00d8c5e15156435b89d6a1678cd616884425ea9d527898de602b846e0299e1e25c9d8a24a83de5905d6b335844275a56e333584425b89d6b1c1847d5b8ccd611096e216e809e5eac70612156e37748cd61109e065b887621db9dfa1be9d6a00a84855b8c7065ea4ffb7749de65b885d23fe80e675b57ab16a9d527819dd210e8cd6379844212180220299d8a8708ffb7749de611085c65b885d61308d0e78a4de711086be8558ffa1d88de615297aa121802a87f9e2e87d9d6a1689dfa774876e78161ff1af84425ea84860299d8a1b89e055eacde6152a1563fe8cce5eaa1fb774987f8799e05379c6be779844211f847a333809e789987e37961e71da9e1947dcdb23f8cfe247d61db48e908d855c43a77486be110a1565ea8cce168847d855c442152a1da11e57ab87d8de65ea9e2d3fec6be77984423fe854a11f847a333809e789987f1629d513fec6be1108ffa33384860299e0676286e21b19e2e77e8ee63c84ffb1af946e78787f61109e2687d9e2e327a1fa37997aa774987e121805e02780a67549d8a056892a3fea1b6143587f87d9e2e37997aa7749e263279de63309e223a3a15e479a1e63f290a6872546f11080ae3368485379e1f678b9e261af9de61109d5e11f847a7878c4a330802202780a67889d5225c9d8a3a3892a61f8de61b5946e3b09dfa1cda15587ee1f678b9e261af9de61108d5a3578d6278a9dd25ea9d5e11e9e1e009809e14f9d5225c862624a8de55eade261af9de6110859e7819d521b286e277e9d8a02982d21218c523308cda85086b67889e1e25c8736145892a76f97aa78661f778986be7798442335847e121802a00c805e02780ae0299d527878972762892a87da1fa3568d5e3589e2a7749e061b19dfa3b99d6a1ac8c86145873633d9e1a76f9e225eac4de17697a987de1f678961fb7898ca224a87f63358da647b8fd244d881a2a79e061b18f2a77e61f73a59de587ccfd242549b71ff80ea26d8d0a21e61ef358850587acdd235dcd7235d8bc9872c54a8729de5879ddd277985ce78661e319aa1df423923a43061db0279d52779a1d71609e05874c4423358ee6122802a1ac61cf3a88669872e1c61419d5235885aa78961c7056855614050ab48f90a9438c2c61a14fd73f590e1870c3de056856a1ed850286fe1b644261bb1fe80ae336884940cc7fa02b8cda2134fdf3f7903186dd23a42950db424923e436497f00d853d25cc97e2e68971402d1aa4025dcf488913575acee61ad5d5f11080ae3368481685d1ee67bd22241f59df329807e11a57933638186150546f51b9dbd3fecffa44b81ae0bf881951bc4de5e451cf3f491ce3115407429923a4794de77549d6e0ad82565014ddf3778c4e379545f4059453492905d091caee4199232464424309080360914f2b3b986fa3ca544f76a9e061b69d8927fd45251b944e27f89d25215453677944e51789da51459df67799e227799ed677ca0e27d99dd51bca1a28089ea685544f51b9476279944d5dfcf665df587302f8cea12857975e58d2a61c577f3a19a795d6d75a5df9dce1749d695dfc5e61739d5d5d6ddde75885fe771575705e8d7a15156e73438d6e39556d33018c223e88bbe26e4d5735596d25d68d265d5515348391515b8ddbe77985ca7744d5735596e634896e1355cd2a34b977d354cd563128d5186ccc062a38b5a2ca5daf13784ce76b61af3018a2a23f89bd230cc0a86048ab23088aa2ca61ab3618e49869cd8a14f4f878688e4123bcf863e08c850f1e15a10483c601648e323b8afa23861a33608d7e2f2619f490917d866cbde2aa83e6460a19748c9055864cbd60f98c1a863d05249091b124cc8f624c618b2d98c0628da17e2e68c25861cc0a21988fe28989bd860c866271617f2198c0628d89bd85ecf7e3ea61773018a4e2fa8c2585cc8fe25a616f7769dba1769dfd85acf7e3bc86b5394cd861514e4f3948c5e39361670dfa163417924a40d524f41b91be49351730ee87aa1df479344c923e45c478f1e48bc61e3615f3588da1856c3560f08411855c62a13261531a0872939cce72399a12d853c34a0fe614b78a9e2639a9de5851c16a05c8bc9850c2d21ac613f10c84617fecca232c9ff9) (ReplayFast.packedGroup 6 0xc29dd206b84c60af9daa3188d0e3409e2a7888c9a0b641af1d89ae26ba802200e80f203b80e606b9d6e3bb8ee61a78b2a0b59e2d0c2dde603282ba0c285c60af9daa1889e2a781857639f87750c2c736113830a06b84b90b6c44e0af9daa10c854e1758d6614190ae488907e11784621af807e8509d8906bc736113803a1ac86be78181ae41f922244382be76a85760b6430b1cd844e0c242d70af9daa32b8432174854e058850242b922241f845e1b99d8a0e783210aec0ca1cd844e0ae82d60c2cc6212f42d711387361ae803a12e42bb77980ca0c287360ae844e24f892600e80e61ae9d6e3148c6e781a25a06b907648e90a60b59dd2214a2461dd493f77980ca0c287360ae844e3178d0e340a25a78a9e2239d877678142d705882d5249c0ca1cd844e13148537889de603287360ae82be76a862278a8e7678185761ddc1ae1dcd07a5ea86690c2c7360ae844e0af9daa00d804605486aa1ae86f23189d8a78184ca01f857606b907641f923a48890a640082d6774861e05b9d6e75483070f7902d0b5c2be76aa1e687e42bb11385c60ae803601184ca31886b90aec5c611382ba132803a03986ba75b8c6e174a2510aec5c63178d0e1519e2a1759dd1032dde676f80ca1769e19032dde6032923a41d9e0606bc2be76a843215d81ae78b86f60ae9e26329845e118944e01780860b4a23e78742bb1138ee60b586f60af9daa10c9ae26ba8cc60ae845a118944e32c8c9a8509e1e788873e1fe80aa2ac88aa21342bb33182be76a805e021807e01d9e1e7629d521fe8ab224941af10c8cae1b7845d032ddbe779867e11382be76a843242390a60c282ba1af86f21bd9d8a7819e2e01f8576116907e48891ee21481ae77483061dd876a1dc8dae0af9daa10c807e1169082481921a32b9ae66b7893e1428c3630f8d6a12784a23c38f120328f3e2a8872a2e390f249091a124fc2be76a8cae10c800e05684a27548c3a33a8f127888aa632d9e1e028893d36bc2be76a8cae779857689741af0af9daa10c9de6781857601f845a41f922247b8cae06b8d8635e987d06bc2be76a84327799e0615d807e116907e488900241e923e4318dae75483de40b9d6e05e854215185c21899e2a33c866a1288e760039e2232d81ad36bc2be76a8432779857601f845a4209206486907e48891ee41e923e4318cae05b854215185a6789987e1899d6e0308666128824e30d8c3a36b8f122448aa607580a2787587f7899e2a85297bf3578da140bc15609581a5214c2be76a84327798576762807e116849b41f922244382d90c2d11e429908e11382be76a84321c5a24a1268ce230a8c3633c9e1a000800e0309e2a75b830a118850a41e9dd248f8d86189817a43185461d8866a1fa8e5a3e38e450c2c2be8959da90aedde611382be76a82ba1aa86b23b99e2e89582be76a8cae1d8843278186de893845d0c1d0a642385061408c3600384a10b6c7621ee9e050aed0a6779844e0af9daa10c804600a80560ae82da0b49d8a01f97be87286ae3148c6e3b48ef23b99e2e32b86e6119907e420922248191ee40b921a896987e1509e060af9daa1b98cae0c19e268878dad0c1c2be76a86e601f9ae26ba85a675483de0c18a9e2a99e1e0c2885161fc2be76a84324299dd261f8505897de263a5a15d896c2be76a854a153854277461cb0af9daa872a25715d9e05872c7620af9daa762807e10c85067749e06513845a41e907e48f9222431910e19a86661ed824e0f79d5207485a687257bf0af9daa0b49d8a01f908e76f9de610c8c2e30d84a200380c275b97be1d89e065138576119a24f41f922244387b987ec43215385015efcc2e35682be76a82d2762807e0119de611384321ab8c523b99e2e1b9846641e907e48f922243190028939e265ef81ae87e624f3568d62893a2531519dd106bc2be76a807e15085a61529d5278183de06b866a2448e5a374624f3588d5e774862678a624b0af9daa10c87161cd9dbe133849d0b5c6f61ce82d61ac62473968d45890cb5e2ca623f2ac833188ecab23cc623703c84c5888cd6e37562130f483ce01661d710e876a87061cb3a59e253f1cfc6007564318780e614f8c5e13252130958665435c5ea19a504b0f387953fed08e48e90c21994fd33338dd53f2d2224434ed70f787b5379cd8a2f2495b48891ed24fca9e2a99e1e1fe89272588851245c7f632a8aa6206430b256893e2f242bf77984420af854a0c28482027a1d6754430b0af9de63339e261619e050afde065909e2e3f2805e0279d5202b9e1e02982be76242c348e90d50afc3de3799ae66b787be2a98caa1fd910e3f4902a44d92160c1830a205881a3c482be0b08b5224989163b58b8e469837e3f9cfe64124fcb781964278b8de677984428889d8a3fe9e263278e9688486ee77e843e3b682c64848fca43586921db9dd288d84821679d520f780721ef8fde4468fe2872623733084723b398a9884c442121996e3308ecd487cbbe25d4fdf3c48306)) (q (ReplayFast.packedGroup 6 0x112a1a585ecc0e85e616b113a169394c44a394448b1108489121c44212148431fe8841213c7fa2134ef72a58ef50b7ca9a0b7447f110847d120c442120447b1108479131c44613144cb11184c914dc44a14d4c273018c25130c44613044bf11184bd12ec44612e4ac72a38ac52aeca8e2ae4ac32a38ac1243c80224348471fe8845212c7fa21249bf30289bd21ec7fe21e4547112854514ec44a14e4543112854114fc44a14f49c330289c126ecc0a26e49c730289c5272cc0a2724fa33038fa13eacc0e3ea5dab0af9da977ec0ca77e46b711386b51aec44e1ae46b311386b11abc44e1ab6143113a1413ebcc0e3eb627f3d2a27d444c44a4445793112979185dcb6685d615b304a159229ca02229441330484118e2c86a2ca63870fd8b8a26562970d09e232d28bf60dfa296788638323f89758dfc08a04e637b0ac81491ccc3421cc614b3d4a1498ddccfa353637330288662ca636f7529e821389ed58dac8b62ca63670d0a21d44dcda6256c95a44d62ab301a2a948ad22a3da636389a83718d7c8fe2fa8a2a25a635b300833e0fe633b278a3398d5c8b205263530b88371453d232453512b2d4837d416d12a41654030449401860ce2a86050df48890dd407c10e40748a734b810e20288a5762cc1276251474579145860cc12860634f0718059860c2328604aab2a28aa98d2c19a0fb63470cf82ee2f78f0a887634304382898cfdf627ad83de825501f8c282864539232407586f3498d2e61b633b21688a18cdd15e40562ef2f8a2ed872c2fe87263330bf83e98cbd06643d87313f6c01e46a8fd98caccb632163270cf83798c8c1060df614f30087e28535dbf3039dbd8a1cc021f6a14d46fc8668a1501b4149019461d1be461502744a90258c7c3728a4901d8c6d036457d24a457550b041810e542623b02281d10e0c44a88e43730e08ad60dc63171f7a2fd20ecc0e20e63132a28b3a0bf8f0a2f78aad2adca8e2ad630f06689de0a05e1b2a39e198c2cd2e2d3810e21689ea228483b3898fa902cc83a02c6307777a00a1349fb58c0cc6601662b72cfa2b58bfc4921cc62fb28e88c142fd20e42f6197899837940fcbe2066903e86583e58bdcc120d883ca10462f30ee87aa0bb83e98bbc19a0f962eb23f8bc98b9c2fe2f78f0a87262e33019dbd8b7cbde0bc833e88762db2e78ba21e562d726b824148ae19e48a62d31ca90f31df90f2440d24244062cf02281d943bd24a43b62cb38ca2c5463d24a4638aed8b1cf4a3d48c858b0cc062998b66309516b48391698afca6225d62bb042837d8adc2f20de61533cfa15145cc68245c622f23ba22d8acca962f2622f1e5879a1a9a22d8abca4a27162ab2fa8a5a30962a704283758a8cb422858c198a7c21e861493f2a3893d41cd12a41c50f748c90f58a6c37a8a5d1b68a4d23240f628f2bb9036492918d8a2d24a43b8729485d222485628738889b9891c3421f1a28588fcbf60ef8c1a46b924a0cf87ce88f505f891905d8a1cb4a2fd83be89783f98a0cf7a3dd8c8589fca963dd8ef589ec6068274abf2a38bee2af62772a38abd2adc81e2ad627332d8dd589bca8e2ad520335b8eae480626b0faa2674149039898c3b60cf9e2a0fe625f8588379053cc0e3898fad052c14a008814d896ce3238e8c85895c2f2872ca8a8724f2f32e8f2d894c6961e3624b3828e16321624749291ad88fd05e0fe621f2cf8a8a887623b35e853d491d24a491623709483e588bc52e321517f229914b45f9242452518348c9181887caae0dea1fb45f924240e4fa73038fa5879d17e4909061872caae460923241583e9852ccf63e85e2f07e828541bd1be41b5053490905178ac3ea789d05e492904d788cb4a30644630218461786cbee2078ab9779cd163448b29774cd863915dbf3df9d8b3d58fa575bcc923d98d316bac446345a23548dd236411d1be4115ae705b81d16b8cb222375adf0b0907561fce7e19c57ab334a2395b4ccb6351544f30a8c2e37e521b32e8d45480ccb6376513f1528dd5002c4321a1800a11a50974258f96488920237e511335e816e1698541429d7aa41e508f3318de1079c1822f241df0778026079507f448920642c4fcb3f2907d25fcd0e361897e1324f0f3348f2116fcd6e16f4daf3598606058850935acafa2bf96d12acd2064444aa333d8e4524fcbe62af49271fd892a206486f11386f63b986b1214d1aa44f477732d8dd11aae1da41d45073148c6e378449b25189662f2439f02683210c2cf9637e42db33e8c850b5ce5e88b41af21b8059032c44e0af9daa10c9ae26ba9de603284ce13a9dbe788873634084c600d803a03b81ae1aa86ba1af86f21bd8c5231b8eee7629e2e896807e32b846a4218d4e46a887e22a913e78782bb1fd8aa620541af77982be76a80ca1339dbe1cd844e13a9e2234084c603b80f200e84326b89aea06b86b21af86f21bd9d8a7819e2e01f8cae15d849a11a41af3148eee1a78b2a1d78b6e35340cb779844e03287360ae8762) (ReplayFast.packedGroup 6 0xee98969548c1a27389e22759876621a54f208a54d954cbde2a291ae46c9196414a19e23d83e62aa988606388063708979953cdc225a64ef58482f25438bde2a28f6262a98a262b98b26148bf63cfa1ca303834240d903a8a49452463a19e46d8aaa306888261da54e5c2841a93b9415953c3b6891a286952d866951e4f260f638729882b53d8cf626276237858a42945fc02604f4f635459612949a546107842a3d88fb262b505b0cf83b62cf82f22f7a3862ab917a4629452416a2360fd4f635c28b3e0bc8bde2a28c020ed833e62b941662c8f563e98b9e3db8bbe9529876286810a348a3860dd917e3d89036621918e514885621683f662581ea28a89bd952cbde2a28b6685d8c266218a3606698960f988f6465904d879c3fa8798aad951d5162f78a8a107842a0bc8b3e62b94165c2985230083b60cfa1ca3cf903640e945246390520fd88560f981ea07e819a625a1ae6216543614a53f872a53b858a14d936e4da413653702781d1481c17a481653308c89c994bc6560a1652b361862214f4fd335e8fd1949e4be62865232908e2a3b2651f2e68c25946c16e14f651743b9035944ce2a943ca2e270650b036a37d941c8022f264ff93f98a1940ccd63c764ff62ca4fb3ed98ad93dc2020fd64f3389a17993bca0a27c988662588fe46f64cb1f9a4c993acbce30664e738889b9938d036514a42a61964df38f8fad936d45290a64d72c98411934c4ae01664cf1f6a4cb07d8401931e2823e864c3349866204184f592fcfbe62b64bb1f383fd92dd4528a164b3331a4af35b8c8592ac10678864a746788522044e373d58e3690664a31a5a49f3df8795926c62a392642707ea426266649707e827d924c1fa0fd641b8a08fa5626c3be906551300884c5543d5125438b4a62655132cf8b32544648f3c29841922c1068a56487450908938bce3638b8c85920cf3e3da614f0eda14d91fc3b60fe647b21e8b2991dd04e514915e90be42e0fd64738c38e6a24d646f3188f213b8cee23c8646b05981d1919cf7e3e8646321989b9917c3b60fa645b189a1a9915c8f646564530288845913c0a2334884d912c85a89864472138cca25d422710482230888226016617328ba171910d05e306643f336a21990eca0a30664372aba19e90cd1b2306642f2b9899590ac7c60efa391909cb8a0fd642341483e5907cb1e272517f2028bda45f8aa9906c7d68d664170288849904cef2850640f0cf81fa0dda40b8a499dd901c85a07ea40667763878e18aad901d14e22864032ef89798ffc1ea10463fb034813d8fdc03a0c863f33df8fa58fbd16a41a63eb025808a25c63e702681d18f8caee45488a18f7cc86383c90638389b98f6c3ca10463d70118321677d06645999dd8f4e2c63e861a3201897126ce1a226c890d8f3c85626763cb240896d8f1c3420df63c321689950d9ccc6375435b0d983598efc0a207863bb0cf83b60fd43570d580598edccd22124f3323f89b93c9cf323148f258ece13e42986798ebcb8a26563ab0d582dd452d14a22763a78688e498e8d9ee84f61ef2f882f287b639f3d58fa58e6cb66309639732f88498e1e1fa0dd631705b81e18abcbe62d68c258a8c0ae3368489898c8f626462572f5a38d88fc0aa21261ef2028aaa4628fe68ad61d72fa8c25872c3428ad61c72f7a38e46da1c38a4a2b5866ccbe2106193007900176bc0de2ca435b0d68059677cbfa8e1501f27a901d61ccbde87256e3300a261590cbde895513b32a9139492c43a87043c730483c5490ca8a866523f2fda191229cb36229523b3d1a31548ccb4a88f522f173a1d546fca3a46f5223302a2ad483cbf68a8446332c8461482c44a5b852071129641249cca2249497f112897d47ec4da76b50e310f90e147ac4e261c51e310ea1c5474c43a87b51cb10c99dd0ffcc020ff468f10f868d1a2c43e1a2469310f86911a1c43e1a144a310d84a112ac43612a449f10d849d142c43a142450310e8501143c43a143451310e8511204c7f620448171fd8815203c7f6203481b1fd8819117c432117446b10c8469265cbfa2654aaf2a28aad101cc0210143f730083f5100cc021004f9b2ff8f99267cbfa26749932fe8991266cbfa266446710c8465116c432116401f488801d40ad22240a4fef4888fed466d23e466513348f913141ed23e41e51c748f91e9033d20e03350234839021428d20e4284fcf48c8fcd46ad23248b51934909191456d24245650e749090e5465d24a46550ff49290fd449d12648251a744991e1450d126450501346a90113fcd1aa3fc51234819121311d23a3114fc748e8fc5468d23a47e511f48e911d311d1c6311519f4748c45466d1ca3114b8f4698b8d465d19e2e351934688b8d2bbd1962bb4feb4668aed3f3d1922bb40cf3fa80cd007cfce00744a710d84a58e4c34a0fecc020fe638f2d28c1b2fd8c192adcb5e2fb8ab5852cc0e852618328ea181245c0822454daf10e8dad87dc44687d57571129755874c6fa87461a7))) (q (q (ReplayFast.packedGroup 6 0x343a1f56d4c076116424b3028c1209247271718c0a30485ce1799c626d4824b05e80e609247231c98aea1c8672305e861e14f671f01aa13d9c6c0f203989bd9c5da16369649b35b8d0e3ac89ae926670f030a70d9c4c62614f4fff3ff81a99c3ccea877c5de19ba1de1284c2b30a8c36369670b08ca2f59c1cee61ac6657022828e9956703386887226e66ff2fb88fe28b8dc220c8969925c8c632f809621342cf277a49505dc2ce05d80590b5cc8e0b566fb039a6399bddea67ec859682666f314e854605b85c1212c09632f88c621266ef35e8cce1688dd99bac59e02781e19b9c2a60ac896d9b8c5a20fc667f1ae871176dd67634995d55f1d5ea34895d55f0d7c634897c1766ddb613a84de13c9d9976de67e13b84d676d667f99f9da19b7c58e1359e7d9b6dfc61639ec17eadfaa8179fde153a0957eae6da15485767ea66db7ef855e810651b361a51979bde6e7f79ed615ea09579be6da7ad857679b66db16385827ef586f3888a763b357975e6986e5e598a59a6c08e051456726f8e49158c5629a69e8e1599e5d9a6c5729a645637b69fe2158a0619b5e6d615a858e7eb66d77a6855e79c66d31f6a5959b3c02601183259b2c02200e83259b1c4d61379fb19b0ceae5b4440f103817608d43930e481399afe0367ed855e8225fef9afa6c27fb85867f466c315d857e83f66bf7eda0ae164a0899aec0929adccce12064372cca4359acd02647066af18884bd955cb3295558731ea98719aac19a0a266a728a8c259a8ccd611f669f7f69ed215ea0919a6c5967e7669702784799a4c4221d7668f91083f59a2e1468f9668786383ed865cb460cfa19590cd05290c6683361853999fc4e27e364db2f5a4da917667b0d0a6772d2a19599ce14697c81d199bcb3a8b9666b3c292290fcccce11f43e30f88b7e0fc66672668b7630666633ea8fae3d4a281997e2c6906665b028a65705981d5994c16e075664f3b389ae3af664b0298ac5991c0a602b8ab9990cc5a00b8c7e0c88f2289d663f3138e4998ec4ca3d48d0e3e8663785181d598cca366554b8341a916a4198c0207e885a3f38b822656423908906198bd0620668be2908662b2d58379989ccc63c8661789ba61689d66231ab8ef23bb8fa5987c3ca10b661b3c88cd22ae661702a8321984cb9e2e88799983c51616c660b3898fae3ea8afe3d48b9e2aea276334a281981c19a280827d980c90a0164b2327189c22c88bc21045e1b2d79e1997fdeaa0f7a08997ede920f7a05197dc53e3618d7a3b165f302680a22ae64131e6a4121e365ef8b18fad97ac20a08480597d0c7da7d065e7059823d978e2828b2cfa68b28fa9788ca1678865df28e8e223b2500f3889955261d1a642248832ef8969031c3423cf8bce2a28b4a2fd82f287283b6965903640ea2921f69452463905286791b60fd83e62aaa4ea26180c6055807a096888224782062049132403421721d821626f64871b287298eae48620443c30f0a3a9976c51616e65d72cc8bd64189452414a19e46b83e62aa891e30650eb3c2a3120bf87aa1a090e9974d5461a09551973cd36047a5cb3fc91dd8e8c67a329a3a243261970bb8bd6865a2f1971c9ae29f65c302281d596fcfbe56565bb6958fb66986153854a59a90a65b7145878d96ccbbe3ea65af0f386b10d5c35e0d565970bc8b3e0eda59543cc6821f190f285465ab2ce8b4e55655b30d0833e56c65a752a8fb252765a33898ebd8f8cbfa216a3e148acb3a48a8aad967c3b68d661530d2a151966d06e43e61531f1a151965c34a897a391903c85a90365933ef996d43ad0ea1ba658f67b9001962cf3e3ce99b1961d9da3ed99c97c2c5e617a85da7c265838128f66810657795da586960a0321639e89961c54e15e85767a3658315785627a9657795d9fb2796856a7e6657795d9e561609f9d95fc54e15f8576818657b15785668266577155855279757138289ec215aa0495c3c0a633584891f4d7125c387e61f497315c3d70e1f598c15c4d74e1f287e25c4574f1f687c21f7974d232cb4623265730cfa25e8d6656f02aa219788c10a788640f042a40d55fc34a0d094d9232cb3a2d5957d22bc8ca22b8b2933eccfe33e8b29694cbce2ab55835608b4a694656b0cfa25d3f2cfca1ef65670d08379958d9ae957da861f89789956cf0a50d554b3ce8f3e55265473ce8f3e669654352a8fb652664ef3ed9975923c5a60e0589f1458799461c52632150eb46190e942ad0aa4314f633d8989d543c2ee0de4f63545950e107842a5848f6292398a9938c33e93b9899923e48e938970a0bc8bde0cfa21e62b8f0a1d39841938e5425c2648f62ba4e25c294161d3a48e41664e35c2a546614a4e28726547614833e8729036514941662ca4ce9516557417a4e90cdc1060dc432b0cd802a0ca6553041940193eca0a066923d93be1c2419550f543a4fa628550f545950e5848bde3d882f293b98aa62892e64ba98b22fd8f5676f8fa63eb98662e78f6e2ef8f76388a24a) (ReplayFast.packedGroup 6 0x6b384da13c9bfe7348b123408b9216e420b2eb87ba1c08b1a1bb82de2c58baa3bd847211b844248d875a1d38726627a7263018c122bd8b1216e8b922e984b6082842d2e4c4c601080e63218d6e18e4b13147851a12d9ab12bdcaf613695392bdcc0e3019a8a5f79a991eed2361d38baa2eb872662785c69c9854a1af8af62c4844211b84721bb87021679aa213c87ba1369bf66ff9bea2e49c1d1eecb162ea8ef61d387261ee9cd234084c635180423648c856ace76613147bb2c68bae0b7874e2ea8726627854a1af9d066ac9ac21eea30272d5ac38c09ca91eecc9e1ee5ab32ea8bae1c9989e1d39d0671247bb6ac87ba1db9c956accd62171910a446a1b63f891d2142a15e1db81523969ca212d8d456a8dace6ac9afa6b08b931db9c792c4cb121399d066b54b137419bc52bdd2361d3a7262ea8b162e48af616a98da111997e3408cb61318d4600880422c48dba3728c868868ef61bca27565fd97e6bc84e66f4597f13a9aa148dc74e2ea8bae1c9989e48d98f37419c755ccc5a66c352371d398f239e973248d875a2ea8bae1c9989e3038c062e48af67419bc67428702950a2766e0a2be73d8aa6648e5ba6974ba711187262eb8ba62c6846e1bb85aa0b7818a12d58f35cc875a1d387269c98bae2c698f2137997e6f19c06110846e1bb870203682de131992214684b5661cd0e131430701c830565fc7261d38baa2eb989e741592303684c604e8d0e12d820a18e58f31d38baa2eb872662798f15ccc74e2ea8bae1c9989e9c984ea5cc98f37419cfd5cce7261d384ce2ea8bae1c9989e39e953b7419c0548dc74e9c9870648d9c729e19bbe39e98f148dc70a1c1875a1d387269c98c06304923654e842e64882a60a683de1709b065cc84ea6c659233018c1210b82a60ac829a16b85c25cc9c161888eca6488eaa39f9d1d5ccce7a9db553b6d784ce13a9b6639e9b8d48dc70a2c68bae1bd82de1c18efa1d6874e2ea8726627a7261af9c6a6db9c7603e8c0e30487666d28d1e39e9bee1c6997e54e99865cc8f3a2d5833e0df92363da5b4b6ec807e1529c1671f84463269b4a11a9b0e42083de963cab21ed6543168a74618c64d323481418c0c76e8c053a34ea93b23ed93a18afcba62e488c6212814a35481ca8af63033038c0686fe5866755d073038c12741998267687e25d25d073038c1274199b21f1978d741c7d61f2973d722d3623ed934d364cbaa2e98e123645c7b86f91d170be58e11a44b731984b60165c276ec9aba13b9c7d6d2c08a036813a13181b68c05b2f34084c52c4cb122bd8d023ae88de35358f313a9cd15d3c51a9344e7b3408def03684c51f4cd6214247279c98dee1d39b2e1f484be12e872634080da63c47d339e86ee6cb874e37ba7262eb8baa1e587d270184de17885ca73f9d069cd9c491f4cc0e30485da5d387d26ff9bf61d999851c9c5ea63b8725648cc0e30196ba5aa8fb65ac57df0f797235af96c63ed96ad5b9e5425294e7b1d38dee9c9992239e84ce5b99c269e1854a1af8bae2ea9c0617a97221d887961ee86f61bc910e70b9b6667b8cae01f846939ee72637b99225b997de39e9bc5648c74e12f84ba34080da6489bd26a8c4f26a8592313a84e69df58f71a19ade11a4def37b874e9c99c8a63b9bee64884926cb58ef34384bd37bc74e9c98dea37b99226cb98ee1249c3663d9bed6cbcc0e3019a9364b991264acfb664959233038c0663fd9ae6688fb666c58f712f84ba34080da71f8ebe6ae85a213b9bb163bc60617e9a926fb4e7b3038c1264b971e1f898c537be72637b98ee6cb9a926fb8c0e0a89c7671e8f961838e7a64858ef3038c0671d86163e5971b64a99223ef991537bcc0a30482426cb8dee1859c7537bcc0a301971a63f8dee63b8fb663d511740291156aac0e612e5a936a49aaa6cb5a936aa9a926d28d026e8c74e12f5a9313c9a921d3a7796aac0e61d384b963cdad613c9cfd636d8da13384da6a858db6aa84e66e8571b3028c12509971a07e98f1632cd5e36957233038c121f4972263698c99e1dbbe71c84ce6ff678303684c19dfc4be12e8d020369af19dec0da12e50ab42a86719cecd0213056e75b985b29cda73a70556e73028c0e9d196e6705e77a9df9ba213a9c159dfc4de1339bd19dedbb271f84d66fb6727301a77a6f8d82e3ed98255b5d6d69c957df6e885e26f856ef09586795b3d6ce5bb87da5f756cf1f987de5b3677b30398359ddd24e3e656d73028c1207f81f65b56773093842d9dbe74618f676b1aaa74d963e58e06967670108c85092c61e092676302fa7419d7c5fe0588509129c0be129675b35985099d5ce769d4cce634d674f03086129d0674b0368059636c7c6636674733d8c0a3038d6e3ab8e419d0ccf212858ff3028c0e304972263f81fa50c47d33038c121f44dbf36f8c859cfcfb669a673b3028c0e3618d0e39567373028c0e3618cf6395673305e8e519cbc3b62f583e59cad1ae93acb3293a67273028c125b281fa5eb5c63)) (q (ReplayFast.packedGroup 6 0x91257eb5fa99e234b98055facd2634897e9a06c8326fb68133c98bbe2e78ee220ca811a05cbbe2e78ab62078ee2a04ccc625a4f0f2ae8f0e89d680f0cf83f5a02ca6e3b3647707e88f691d83eda01c8062386803145a6119ffce2263e67df23da7dd9fde7f6658638b3d6a3899fec59e933484333288419fdcf0a695552307d81fa54867f387c90019fbcb669ed67eb363890d24cc9de24c67e723b8bc99f8e10a24a9ed19f7c9de26567db2c28fa124fcb5a24f679f9e7996d9f5c47216c67d308e862d06bc7fe06b67cf2d6a5f29c967cb3328cb623667c73d5814d9f0d45e0a04d6b3888a4235a8c259eecc029ee67bf3d58fa19eec8f607e89de76d83f62b6919241867b728d8c25350ccb635067b33d48fa19ebc852205626323d915e4658ada8984c7f3168c7e3c867ab044837d9e9c09e917646f312a46d9e8cc5631e8f219e7cf0a696679b77984c59e5cc563198d45512cc4a5124c6b3168c6a351679300881d953cc0d208d536f53c810e4db643f02ba43d9e3c74e668678b1c0a77f02984859dbc8d2354652f029a52d9d9c1f60fd67470b486b59cdc4ba12f80ee77967272d6893e8ed9b0d9c4c186151670f35e85419bac44211285ad65ed97a1f587c6669597b67387e265e66c33968d265f0639722ea3959adc2d21bc86b19abc1f619582819a9ccce121660335e8dd1512cc5e374543b51287d61f8943943fc0d204e477f43f877d562d58a2029569881e2061ed65bb0cfa49196acf563eb657b303979205b8bca3de854195bcee683b65573318cca2b1654335e853994bccce12264cf05b81d9923c5221e6645f3358485241ce222416437419a29272a623788d9ca98fbcc0a21989b18f4ca028f1c85a76d635b1458631407c64e407634b05e863d241d1be9778bbe2418d3e8f4630334f8de18afc7ce2e9624336e8c8561bccbe61b8ebd5d3c63e5d38639741ca3a74161e7332a56d083c86608361df0368141846dc6a47e60ef3358f21838c78e1cd86311e0cf0a2ab44ff1e984fe1e0604f008802608d5db723d81fa0fda3ee2655d2f7f09c8681157c77209d2239d9d2d1dac76a81ba0ee1dba0fd1dac76a8188766813476b1de876a83841c376d8d2e5f141b706d81c20164b175b48cb62c561077b08aa6792600f3138c5e3535f97823a0a22a99f5d7dddf7683c8aa68415dc3823a092246a099747e0fe83c891a83d5d0b23a88de32fa21904ac0d20228141049c1260008129741ce2a9185cff4b392d20165cf73d58f4a1ac5cf30878e3e27154eb3498d2253a5ce3137a70d43cc3be43c5cb72f8a349543c3425435cab2d5a321728cb5692044b711184b50e4c08e0e45c972f3a435721c54e95e5583232958171fc34a9335c7b2d5a3c571dcbd69175c6b33da6c1712cd0e9ab5c432faa6a570dc16e9ba5c272d5a5a946fcc0e46f446310c8461249c07a249497f188897d6c3cb5a6c3570f1c3970d707c9c627088769805c073d48f4a8a0a24a3ea49b32a3a24105fcbca05f89b16ffc10a94b5bf7846a13a24a9ee16fbcb5a2f9a26d6fac7fa2008bea29789696f8c7fa1ff8c663158b6629a8d462365bdb1fe8c7a3158b622aea26e0c68f216e3c032315848147edd9a6e391fa7e584e67705bd31148562164a6d56f1e6f216c5b1b2f79b196ecca4a6eac8021ffa4e56e3dd9a77a9fbe134a00d6e0cbce9a1a4e96decc86242935e3215b6f1ea83ba0fa5b67895a18e8bc5b5f0cfa6756d2e5560fe5b1b0bf83b6879490b3ef934d083c20e24289bd6c3cbe62ae5b07145847216b56432cf964160ec1fe4ed53f74fd983a07d94094fdc20207e93f56bec17a361a7116a6dafa6a69c4215d9ba96a6c5526a65afb71c9bb21579c352bdcaf671c5af329481496b7d11218e58f363c9ade15d85927215adf6ec85866f64e133878e12321591b6de9cf22a99cc1512d44a1f194415c6d71a646990e3ec9909646cfb63ee99196b5d2f24be8c856b3dbe260d5ac305ba48d6aec0c287751eb10d91e96acdade1a4597f036813934cd97e70949872618d316a8c44a1508c720165a9b1539bbd6a2c02e07858f37389c7215f9bbd636c09e9ad57df05b85355ccccc254ec09e120523734084bd442ceda1a44d933649b0e6c585766c14d933649bb21609bbd364c57a1639c712e9c3be8d64b933308b1b02484812c5cc5e37647bb2a996a51c9c98a52142df2eb8baa627420b1c9a7263018c121d3875a48d820a1c182de636997e3408cba1318d4e35180e61ee862210b8a6e0ad85a63b14af76b384e66ef42df082870a2c68bae1bd82de1c192361d387269c986be6ae9bb27099c6a6db84d232e9bee34084c6039802211182c66ec9c721529c761d987ba2c48ed21a482c241d910a47287b672183de5cc47bb16ca74618e420b1d38baa2eb872662798f248d875a9c98c0630487ba08285ae17098da65f824a3408cb63518eba0ad842d082c7ba48d874e1c9a7262eb8baa2c58b1a110846e11c86ee1c08ef60b7820a) (ReplayFast.packedGroup 6 0x448106515536f4db9559213ccbe213675f358a75da72c91a2238811a71caa665651cb329807e47286e5a3accb644f4ddb1528dd931bcc6e37567af399898a288676b2c087427f34c3342b99ee4378c318dac8d68da60eb37289717f3daea13180ee2ca51cb4218aa69eb46e71b991c97f2da1611a5f730eda32d7d3c8c68e65f479da8465507c266262941d1b7c03600981411b6c5a22e446d37d186da1b486de1b09f717d1df467d39fea1b59fc97d3c6c61b89fcd7d1df467d286ca7d346d31b69f6e1b49f851b6c6e61b686ce83a66d7a3a959d795c0360098139158c5629b5859a15b9e55a70ce6a63269bf8239fd6133a0193bbcede3bb871142dc74639e43af0eb88d6052468f3b6868d404ccae1b9807e11942070588dae081901242d69bb00d8026130851a12069b7128800e14269b3996a65623769af2f184118e6ccbe35362bb29aa39906bcb528ae41332db81ae016813223769ab2f48a0a8e369a738a8ec5a68c0d2979642f45794520eda42d0c0c2c60c0699f21a88e5a66c04e00c81d9334ccd290546ff1bfa141a65ccba3c8698b00e804608f5347009a989242c90a4d1699360b8fbe60a698f6ba84c634088e5a62c17aa4c6987a5e96bd4a7d29e4a687c64a269832f89a2134ce73612f8d0234c697f51b848633088e5a5ecfbe5ad668f0ed8b462f5a68da5de6b20a0677f0f2a3f285e8b266be84119bec65280266c30249943330848514dc17a14d57c39b097c234b99419bdc70e9df663b0e8813979ce6f679c64d705fa4d58d2c53a8d285410d7e63a9be835e10469733628541986cb622fba61a2af461b1248619a5bc036130696b0248485a59c0720f781a5a58c706917695f03085de128695b0368145a4bc3de58066f7a4ba6f615d857a7b666f7a4b9eba163a6f5a4bc592165857e7a95e7379ca92e796859a9bd692f161a92d79cdfc279c85827f85de7779a479a55cd8a14e56e30bb96e1915cbfa2f4a455562c8f627781fe266a3368c3557356295716ffca1a6ff6953282a44271f694f3cfa2fd263cada2639191a50ce2aa40440327ca9422b391ae100647323d89de07e8be206683b60fda866418906a456902291c694b32ea46e35368df00a80221ac8c6213168cf22588119c4c16214058730ee9871363cd8e14f4b7f0bca571100c4020ff8ad62df516b4579452a374acf41aa8ce45a8ace267642707e94524578fae37aa425694cb32694412b0a3812999ccd8e9c44b131118b11990ca8e99c4053014a6419b7c5769b74b8327a8b8187bcb3e87b641b3d5a419a51c83a389814e3de8ec6370a2c5907e41e3eb672b27ca9429ca686707ea866266694327ca8e5a4fda0a3ee9a11a4ecdc23b369377869a0da4cc5ba9a985ada4bc58a79753df4f7810a5fb448b02984897c6de3e09a9f195fdd3ea04297f5a4ad9763ee996da49d5963ee95a1a48da423ee9a4da47da7a3ee9a858a5c1128a5691b010804e1ff823626f68e7457945207ea3af10083fe2b9a3ad1e0cb461e0622fa39a22d73cca3e73c420f28f820da42cd3ea426917027a7f9a44cb468c9690f1938285a42cd3a32165072a4a505a41e13a81a855a82869030878a32a3fc8fe27047832f38781a3ec33e98a670338a8f31943c8fe94366ff2a38c0a23f8a2e9c0a6fd8bacc0a8ba483720d8ab9741c8fe74168f730288fe28ba70285c8dc236da2b1944c8fe94468f30809489a3bc14a35491f9a3acfb656868e712c863da38d13247668df07ea4279098ae626768db07d9bfd92ec3be92e4a2723f8a2691867e727c8bd230691ae514915e90b643b2f4a4399bfe6fe9f94e0f28b88fe9c08c0a2198e0e8ac8dc2208a1718accc8623ba2b12dfcb7e30668d796a998190bc8f607ea42da34d47e27c9a19a33d06a514916a46ba665939c8fe28ba4e5a32cd3e23668c751189f266f64bb07da4b9a30c8fe46f68bf292a4e5a2ec2ae3b3522321c9221a20c866a2068b734e88e1493d24e10168b389fa2492abc2f22ab68af89d8ac62d7a1b9701dc063e968ab332a219891c2e289168a701a8ca611942d30b483330298331a28d12642763b72aea3b689d689f029847947fd1c647f689b11384461d246971a5a5b5a25c3b60bba571a24c46e16b688f136a761a22c1ea8615cf32199cf1a21c44e112878da20c21e38a9221a1fd15246e687b37285c1227c85a274889da1dc63aa1cc0e613162ff0d287da8bf686f3328cc689b632f0d287da8a184928cb686b0268325a19d16e41c83f5899e2668c96863786870a2ad685f3178dd5a16cc7637568570cfa1660fd6853295881e25b684f0348059a12c33e0d29545a11c51616b684321da1ada0fd6a659f880a5a4683b5239466202947d911e44625b6837253a451023c08e0c968335178285a0bd8fa07e942d9f0e7c20ff682b2988971a09ca160a26823326846930cc69230c8469596c1960fb565359489d2596681f0398235912e5f20754d6b35a8e222908b9a2e789ba2c78fa1678c9d2)))) (q (q (q (ReplayFast.packedGroup 6 0x41810e547589764a992d624dda61369f91452c2329444f932f089690c6c31a2b042cf27782cd24dd15624d4b872f78b524528aa92e0cb823f38b869244adb2f883b62ff88f62779db6924a8662b690623e49191623c3b6a83a2ed621cb528a9584307e89ea216833e90281ad101c33e07d984210158832d49877042a405619cb6a8aa585f8859de55bdc3b607d96f5614c05600c83229c9584f8ab893e6fb8cbe02aa39622e8a5a35243fb0ed9c7678983f9612e18e72d46ff3b986fd48ec34248e58435179bfd60fc7d65b8570b68584615c1cbd2a5457032f583b6910a2855bfc06ea3356f7195819a9f056f396a8e16906561334fa939583c10a21681fe27a82868cd899d581c3f646b8ad6306512b044912926dcb2a26d84112dfc3b62cf8b7d57fcb4a543557f2d295170d0a321542cbee9bf54178bfa59a71f541312f98ee3448fad41bd06e90a540f01380560f5a505502ca3a91854033cf9f714ffc7aa8b953f732e8f1e3188d4d4e1c2fe50252e758492e654598ae4fd9386109985294984161d6979a3cf970a61098aa0eda1528cba5494e1d2e693f842654552e74e18c164b9a4fd4feca0a92252e762b93864fd836e92f8f625e698524ba92e662a8f3e58493fa505841a5c283b68cb983e93ca60a89198654fecbd60d08b4a8c8a29246da9aa621a25648389f261da8c2625538762c98a24fd836e3d8979a107842a8ab89ce4e1984e55f9412583970604183b64fe8662629950a29698920b398814fed4128ab89ce500989207ea83292453878ab8be64fd836e107979a2d5938658493fa5c29416041a9ee198940262553fb2d5841e66a97025038f3e0ed8106a7ba32ea15988e60f93b707aa5b14e1cb56273841e8b08a4295493b656c95aa4e195fe5818d2e90153b79548b5610793b64fe96f2a7b98494edcf3e2d5841e71e9036410945245493fe4ed96f68c296fd4ffc3b68cba42a60fa4f24ffa9ee61758b362c836e3d8a4fe107842a8ab970a93f98ae5e68b563ec941662a9612041a9ee290989560ec2f61e0579790da4c95d6c1068d8540b2f7a6694fdd8ae1d5a666545979a2d593f662c8fb262a841e5c2950a625aa665058106502550b290a2ae3d8540ba7b96114fde6664fd983e1d595162d5979a8b88f56107a4de5c29896a99941607eaa694fdc75654593f662b54038aba7b6290814a354979677a53f760eaa66171a6661d5979a2d5841e5c2aa6e8b88f56a748fae500940a61793f6a9654035e68f628aba7b626b814a5d6950a5006a6f0cf8b565e6941604181f672aa85640d83b6514a4ca585583b60eaa6710aa66560ee66662b841ea99820260e6a6726085c6090aa66a9b6a5b041aa59a9bcb565e6aa6b5058106619aa5a5c26a6776f970a5e694161939f161f998b1999c7561d3979a949a4fe76fa66696a6a5b0efa855999cdea6289516610986662aa7c6388983e62591ba505841a5c2833ea9651bb2d2810619389f207f8286405902245791ba9996a63296a2ad91dcbe291d6a5f0eda5713facbfa3fa6a5b99d96118b4cad28b4558b2f48c1937dcdf65626a5789589ce3b16a5332d8eae3756a4f253a395a92ccbe9056a472ca87469e66a430229e560746a3f2d8a26d0aec0820ae664b1529d5d029c0a61c084790e3cbee99240d7035838e04e6a3b00d81d1367c95a367510b0b191099a8c54a9a8547751d81a24e96a33a8c8196067968da8dc1a251f6a3351e81a24ea6a2f15281dda8acaa60208fdf0b18eda1b58fdda89caa60208eda1b591398ebcb6628da51e918516345890628eb664b02ba649a88c3562ca6a1f21689ea2676a1b39a8e8e7494aab0bc8aa987bc33e87b4aaf2f78aad96cce3e907e5b290742cf066a42e40582cd9edcbe62d6a7b504fc08a04faa1700d81d5a84cbde0bc83e524ccbe206689318d0c65a8d064770ed819a277a475a83e42e4136a0b38f8fa9a81e4ba282a441a80c58a7836827042a825a7fc1ea09e61670cfa165870e1c24154a572f08ba22958826071896da7ec8fe861886625b828e23769f7253a6599bdccd69bd68cf325a8cda7cc3ca3df8799a6dccf235985faa6d69ef0ed81faa1567b312f98ee9ec69eb2fb881e25a461b1938619a79c0e618784b9079d79235e81e615069e329f8ab62a069df05a81d500fc03e012823da76d72e70bd78a3c2976d001c77a00145971658ca670b685f312a85d956d4a6956948da75c44611286359e7e79e69e69d376fa9569a08fa13a2ca628e54e733a28e728478e5e8484e8b849a1323a2a135721e9d295f9c8680c69d37ec9fe21569f9da73cb3e0ed82fe95c61670418b3e8598ba5923c05a884a48d8cccc0e3d58b2a2ed8fa563dcbde8cc401727d9169002c3aa0e28b29001c00a42b850e001801663d400b67b90de00244a701a84a61aaa13d955c5e237f4feb2168b563fa8fe606b64a73708c856acc7f6929555b30b8c3e6ac8469515e5562b1a2762588b5e90553df1878d0287d536f4db93de) (ReplayFast.packedGroup 6 0x1549ed915cdeba15c9e8a15b9ea515cc59a15ca0317aedeba811856a82664cb86ea6f689b64bf28099f5927cc4a3138e45918c0420138235417d05e92e56f728396f5841c17a08d45bf3919dd216f60d3118882e84451778b4888e77391769eb42db3d382d97abe1067ab60cb918a0ca3a1a0d1918ce6239ba0c5910c3ca927641ba0b81f6a3c640f1d5842d4c7c65e4c74fcb3f28469890c1660a589ae039a241507cb269da42071818205165c0761654ae317b941d263cae2263640b6eaa9454d1c1664d1532302193218f4cb5695963ab32aaa29614cb5261453fb2f493f92aacb3e2aa63973d5a9d18b4cca2a72440307e84016f4ccb26f4416315681613f4c5a23f4510b1b591098a9cd6ea9462630a5a9f52abcb3e2ab42bb32a82b9891c092a56622f3b7a99587bcbd6a605d8b2009d89636c092a5845ab16a98d9863c1869fa4d8f0618d8d6eadbaa1c25bb36ec8709790c61e87d8c5e9c85e27a75a22d5d3e9d65d35de72d5a5712fecbfa8984e3738da5a976dc1caa1e5d8ba468709709cb4a8c95beb2fba8516f8cbe69f35bd302188196d9de2672d5ad72f59db561dc33e61d5a470d283f9678c08a91a553754d82f2592592b79c933b17092e54c9c08a05b82aa074495b2568db14c8ccb28ea846118ac62a718482f329a13d058c5d205887d1209c82e2098bf120dcbee20d52eb15e92e54a7c47e11e8c4e009854149ecca69c74d9f3288d9e2065257189a731490d9aa12498292dece3e08ca41d242c41685497750f9c7aa1a087c60ef834a5b8aa5e2dea2d1064cbde06482fa0f9470b1c2890a4ae83b64a7935e722a3f23cd9dbe31c8c7a3198c56891a4f24c39ad68cb92e12e1cf0603142e70b9801d1c2cc7a3158b863c887fa1c28f1d2e1d2ba4a7890a4ce8b864a29be249b92ea4a293568b8a1764c393320d2a4712e1c7fa6fb93424ae933a4d7890a2e187562fe8a8a2ce9322216930e3cf834a463917a8c492552e1d3221fe9bee2e192424b09331490dc264d58d22279992a4c9927a0cf924261d948d490cc72315924164ad2860bc985264a4b871fe9bee244842a2e1470b1c29b0d614c9ea90356077939e4a15d9e414c7c1960a0490b691890a4d353133df9d892e1d28649b92ba4d093324c8a18e277885a2028b854bad35e4d88fb24d5490b24292d14b5cf3e0d0918d1c3e26e1c38ab94b2c6f28b652c71fe803201583229e88ac1242c90a4c6935e3ed93620f28c1601380428fca17a106a2462c98e2608f84114b0c42a8a9528b2d987fa00c87fe0108a66237842a109813949dd27649752436fa92424a252bf1f88f469dda14d4a9cb42678915e6f452a3470902609f529f24293194a4cc1610b528b1fe88022978bea25b52730cf83b693d51632f583b627c81fa2b3916a581490b4d791622428c16891490b458933a24284264d592ba1fe92726c3a2ae0b89286107842a2738b564b4926e0cfa472903933285d932149cd2864d08b5610782f24b4842a49ba56a73f52571d69305242d16224252430728dd5458d2424d391624ce92ba49592862f583ba2d187fa4a2a38e56289e24cc932283a92724a483ea415a2928c992d54a4c2e20bc9e1a4d0528b2f591ae46c9452414a2f24c1874e4c3a42a4b552731eb92e9495d26e4ae91624ce8bd627c92866d993061d392e2922930d458c422490934e1d8933a49b841649c91624a292564a787ce9f19291458d27227c8b462f58c1a46b91624b487c69098f564c3516349c91623ed87564c4527327c8b464ae8bd630691aea3992d1495cfb64af5243109842a4959272779a2a649592a2107928a49692c249098524b252a310792c5495d33a10a9de68a998524a193320cf83be4a9931e49592a14c7e1ee4c852a74a9948e4c7810a0b358531fe9b0e6fb870a61452578f4925580fc1fa8cd5fa7816a03e15d9fa5779c7fa00c87fe0108b66299a39549ddde649d60eb29881ca83a64072fb9bd98e5c13a237633b2948dcaa7a63372d5aa598c8db0e5c39bed8a9c7fa00c88020138bea8aaa1762968b5a911896a37281d189cdd8a0d8a9ad89ac1fea43624731c8c7a3208c663159b7a4d5624318a823d885c3ba2f5a25606587ae9a1618f4a19de7042932173fc3be96e5bd346b95894b5c41a73f45636f48561458c7c61f292d52b2cbd223d89f22fe83be07e91629f98aca4645db7910a47d73fc032015804e0109cfd691c032015804e010841e73f52731079271685c33e9ee592b10a926d562c9d656258b30eda26a8c958af6c3870a6fb431b2d8831962ac3b698ba47d2eacbb62ea8b29629cb428ce57873578ca63689a169c7565b528978607e9a45381e9763064e031eb965930dce0230d8e05628cbd66d945131de8511620c33e62057a70ab81dd41fcdc689045131fa907e14451473318c8535dcd7689c4c9332488960ae4f2b3358f29265c1669e4a5e5227c85a20288f6227914626552430ee8b52202819a0bc9241547d51e538810a5e9551f)) (q (ReplayFast.packedGroup 6 0x4b98c9e06986be2a3a3aa1ef9c4e446a43e3f889120728db24eb866257c40ff0699c3e70c808e6e98bb22a38b966c2833203f86ee1c19b6a70e9c660f7a3aa713a43e40ca49622f9d5e7159c5225d8ea637296b50ccdaae0239ba60699c3270f9b0a160833211c85ba09a84422939c5671a88ea7179be699985e21368ff9293dc3e6c2808e6e981a61c09b6a0f787067199c3213c8f6657b48eb2a58a92340907e351433370c808e6e9979a13c84da7159be63308d021d39512120432f0a690fd069cbb62ee879a70f8a962a686b670e9c461d983320699aae0239ba60279c326509c560cb84f294197e10ccca9a0239ba62a383326c29c3e2a58a9a1ad9c3a71187666da83de1b1963d0cbca8e2c18af223988ea253a43d069dc3e069808e6e98a8e63680fe51b9c666daa9c671341a70239ba61b186ca6daa6f671940ff0248a8e2a687020e6832d023c0fe0239b69049cf9659640ff03f83a20699b2a01f8126715a5521149c3216b84ea02282a695990768768a2265f9be5288cceaa5741a701f812671580fe954845228883a270c84ea959908a46985ae022a0468fe844621f9be63a881a5288c28e16b49ff025a8a9135c0da98e41a732684d633a8d35049c08e0499b69023c08e03f412706980fe0499c52210c8d21b9c3a20524127069812603f8a8e9259c4e95484522a59c3216b86e66ca82665238aa63c79c651b9c0fe02281a6199c3a243f41a7069845216ba551023ca8e2a6839a02341a70a980fd049c0fe32d81260a9a55211485b5049ccba7198cb671680fe2a3a4967138cb2021a5521528126234814a1b7839a6da86e62a9908621489262069b0a244a5c1049ccb631680fe95484520499b2a81185b5049c0fe2a3a4967138cb632e8b962ec896a7169c52246947e719a552152825a6c283a2288814a6da887e47240ff70c9aae01aa55215284e6959907a43180fe71482760499c5e3a0866e17a9c45049daae03f9c5209d806a139a56641e90c6954854a0499c563a98679049daae03f9c5209d806a139a5664218ff22a38cf6049a54a111802e6f980be047887e223884e71341276ab80fe714827601a84e6959907a431a5521529c5a3a6867903fdaae01a84e6959907a431a55211481260699c562108cf603f9b2a09786666f984469a1a54a16d4667954854a177866503fdaae04981a671588423ad887e03f89ae0a88a81210daae04981a6715887e01a84e695990768769c5e9999be63408d4a2938e6a71641276ab806a139a5664218ff2954845293f9b2a0499b0a16d826a04780be6f9a49a7178e7e29341276ab84e601aa5664218ff293f9b2a03f82960499c5621089fe2938eb69714a4f6aba72671749ff396a5c69444843954854a29e4127139806a95990863fca4fe6ca908a46990768768c9a9d59c5e8909be602f8cea47a811e1958d3503fdaae98b80fe7158126069e552114a50621085b5049daae03f9c563269c3298b806a139a56642291a64218ff293f9b2a04981a66c2826a0a893d5069cea234d8cea3399be68909c5d049dc326ab84e601aa5664218ff293f9b2a03fa62e2c18af229a8a4e239a26201a9c32139a5664218ff2402a55215284522a39b0a16d826a879811e049948e6da800e0bc81a503fdc3298ba55211480fe5fc9c5e93d8a6a29985ae01a84e6959907687697f2717a6666f98d024218ff293f9b2a039844698b8a922a68166016809a27f64f770c806a139a56641da1da9999be6340a5521148d4a16c57f3139806a95990863fca4fe6caa62e33d8eb618a9be602f811e048824e09a836e6c28a2227fc9fe6da4a7b244894e4c89c4d27fc06a139a566421885227f88ba71382ba4869c6527fc4e601aa5664218ff293f9b2a29e97f23a59c5903fdc3298b887e27f80ba02f80fe6ca9be699a862a71749ff21f9c3298b806a139a5664228fe24218ff241da1da954854a9bf824e09a825e0429b0a6caa4f67138cb229e9c5a3a5a7267178cf626ba2426f98eb627f891230a8da61288d5a1718e499c9c06a139a56641e90c6954854a9c94a7b01a84e6959907a431a5521528eba2558a7a26b9c5e39fa7274359c459bfdc3298b806a139a5664218ff2045a66a7178cf63ad8d4a70ca62e954845271685b60db8a8e3a582ae288948e4e982f26da6687954854a8909b2a71185e6199666b01a84e6959907a4319076876a552152a6666f98d023529c5a39a866e17185ee87d9b29352ccb63ae8d49999c5e2a23662f2e58af230948432a3887e2259c4e2528841959e552152a13e1168cae32686be719a566715659b33da54995accbe23765072a3a50561ecaa624a9879959ca962a38f2d954dc3270f85764b9654b2a58a9232da4ad949c5ae3d8651339f9c5d941c87e225889a713a83671464ff02e825e04764f72a380a2213aa4e21f9c5209d8125811c08a2a48a9a059a84d27fca7a27f9c51288ca8e2a6a8691e4c8121e48a2145dc26245d5ebb2fb897545dc91a45d5e8b) (ReplayFast.packedGroup 6 0x32142d700784aa004808e2a38ce234082d613c9d261bb87067279d2a733843e3b685820f784521689d5e5828aa6743445374a9d2239a8d5e3278da24ada2250b5cd0200784aa004808e1149afe6bb9aca16083de1bb87066af9b0210f8eda14a85a26bd92b60b5452b2a39d5e5828aa66b64453004808e31280921208a922a6844a036805a148851a1d39209007c4aa004808e11286be2a48a9a6e58596114852a3128d026e284f20079a961c19b7202480da6e69b7610f8eda120805a16085a205e851a6e49b1e17b92f60b5452b1af8012023859611484aa6e5844a2a58a9214a9a9613c801e6e29b724f78cc26dd9b1e321858217b92e6149851e63587666df452b112818e2ee8bb62ec8a922a68b0a2c38b96024a782036805a187852a146a9ba3e884126df9d5e3339b921a2897a162985a5be87d662245971128a962a48a8e1409b5a15e84ea1399b8a6a593de340a4966c79b86055825632c846a421900a06a868a143cd7a8ca44ab004808e12a850e6d6859613384e66d89a9634385bf188a781165c01202384aa140850e6d6857a1659b1e112818e1af8bb62a58a922c2845a41e90c629e9b6234386221e785c241f8fa616f459712a850e6d6857a1408012023844a06386be6be862a6d885c2133a59a1169b8a41e90c61739b7d143c4aa1408012023844a06386be1439afa15285c2966862a1659bfa6ee8102116907a431844a6be818e170a59a6fe8102733854a72e85cf176a1cd165c012023844a12a850e6be925606385c218aa59a1d8854a18985020f7859604085ce17695c9173c4aa004808e1129afa0639256170a59a140854a1d8862a16581021af87b644399ee6d49bc1040c4ce04045971af85966e7845a9639081165c62a2a1450f12a8012023869216083de1ef8a4e1439b226c984e634386229e09a8d143c4aa1408012023818e1af8156095902e40099ee14385c21e79b9e1659c19143c44a96685ce1438d0e2a1db9e13a9c11173c6be1c485ce6e787367124a4f1ef858212a8502004808e1af8a8640b900240199ee2ac9b526e78a4e1d887b52a1c6be6c89b261168a4e420876296347bf16084aa004808e112818e1ef84aa1408582004808e1128a8613386be116907a4318a7a6d18c9a1af8fc92a1c5820639b2240b900287c87be6f38a231378a211efe59a4ce469312a85021a487be6ee854a1af84ce116907a4319b3629ec5de48447bf1a484aa004808e06387bd293cd0e188a96e39447bf1129bfa1708d0e188850e1c4873612f479f3438622a5ba5291a4c4aa4ba9bb912ac7061bb8012023844a361879e1af8bba2ed8b0a2c387964958a4e1d287be16086927009b626fc9b2601c83de1d984aa40b46931608bb62ee87962a18a7a1a49b7216887661c698452a1db3e73e8306137a7f22884a7b0f78a7a6cc87661c6964d29ec5da0f78072160902e401900a2ac90ce1ed92121d984de72747bf7239cee6dd9cce72e9b361ef9bf9293cd861128a962a48d0e1888c8611ca6811efc2c61c684de28890da1a3479f2a58a9233d8cc232146936c79b8a1a49b910c1dcba6df83066cf46930958e8e738468b6e4892a6e1468715e85826ee45cfa08846a32b9d29140c07601c9b59004c50200486be6dc9c8e48b9c91140c6ee17344fb1be9ced007c6ee6d64013007876e2ee818e2ed84fa19f879e1a185562a58a922a380126d884461408d0e1d68f6216b847292b85b9140c01e1db8bba2ed84fa19f879e1a186926c78256155815a0049b621a2850286d90c261f9b951a4c01e1db8bba2ed84fa19f879e1a1855605680126d8868a140a1b643080e618a9b9615584fa0638a8e61f824e09a9a9603f83a2949468b17185d61749b967189b1d1a1c55605686be0f795d2492864ea5984ab44587b5004c01e1db86be172924a1af8556007876e05685ca14090ae437a1f2004871a6df40131a1868a0048c3a12a45cf13e818e16b8a4d143ca962a4a4b110ecd661ef8e7633990ba0d3d12637e418b2eda7d9040c4de6f3401f007877a72e40cf11c92e5007c556056801e0339bba1c19b766fe9cee172910a88c8501033c55605686be01d80ce0b19b75007c01e155815a1af9b7601c82c66ee80cf5568c32143401f6dd8556056801e3f590b214085ce72e401f0b1807219f855605684fa10e818e1af86924388c4230f8f4214390ae00780b606281ea13e871602d99860d384461558bba2ed8a922a68b0a6cb84ba3e887a2033a5ea08881022179ac9040c26a04093d1217c75a43f410309a84f24ee943a73e40cf02d848e2a18a8e2bc80ae11b8092a63979a618986a6158bfe0408b3621780ce2bb418b1118bba2ec8a922a6818a016846e4b94a4f15592e523ac36e0cb47bf175a759069c24e09581420349b1d03fc09298e408f0239ba6069870203f9b690cce20643840ff0699c3e0239ba62ee8bb62a386ee1c1875a70e879e71980fe711876667082f255440ff70c9c3e03f808e6e985aa7168586))) (q (q (ReplayFast.packedGroup 6 0x1878535004d7ba1f896c9003c00e018818e4ce86be007800e1408062040845a41e90c612a80126e58e7e4359b7d004c6be007800e1408062040845a41e90c64208ab212a80121d88ed67398e7e4359cb9004c6be004808e12a801e018800e1408102116907687690822ac907a43181b235e9086402975615181520b582565bba96639f9ce50b5c00e14086be0078062040845a421900a41e90c612a9b4e39f90d60c141b34b98a962a685c6145866a4848ea239f9b4e7499ce618780960f79c227408ce21ed849e1d987161ae9cad069c5ee19b410300384aa6d6801e6ee83de6f78bb62c28fa257d8f966f040631a1800f003801e004808e2ee8bb62a38af2040854a16080627579b767338cce1659cbe1208026024a70e6b2a99e22587965fb8aa613e4103003801e12a8012023979a16881027369b925f183de045cebe57a4103004808e007979a168800e12aaa1a3af9829018c5821629cd9003c18e040869200784aa0038116018868a0f795ea0699d122a395e22a9870674c41a724a8e6a745406312a801e040800e045818e2e58bb21a4897a57681a60f79b966a59b9239a8061045c18e2e58bb21a4897a7369ce672f8e6a24a9805003c18e2e581022ec869225e801e2a3800e0459cda6dd9cbe24a95da60082f20e894ed045c00e06381021a4801e04581a72e4854a024818e2e581022ec869225e801e12a95da0f79b966e49b8632880ce01e91ee47c9dce402881221f81a64f681aa0a681566c7400f0638b960408bb21a4897a00784aa00381b26a59ada6bd83de24a95d906cce5a06381021a4801e01881171a283de57c4063160818e2e581022ec869225e801e12a95da0f79b966e480626e18ca20334063018826a47991f23f8a1da40290d299981aa19b9b6205585c6340a1f66c7400f7369aca6dd9ce672f858a09a8062328892a03391ee47c9dce3fb900a24981aa06c800e0bc8115040ccc2004808e0638bb22e58d7a16881023ae9d5e25b8de1040c0123f4808d007c01202382d60c0833200784ce6ee80120238302007810213384da6a78a8e9259b5a35e844a0638bb22e5845225b8eba9db44530f78a8e9259bca1dd8a962a48a8ea42a83d0c0c2d600784da133818e2ec8a8e2e583026d681026a79bd6925897a6f2892a170a92e6ee43030c082d600784de136843612a801202386ee1c1850e6e29d267279d2a0f78cf23b68451143cb960638bb21a4897a1739a966bd9b020f7850d173c18e2e58bb21a4897a0248b921739b927299d3274483de8ea45cf10d85ce6e59b866dc9b9a33c8d5e1fd8ca20338eda88945cf1128a922a680720f7850e74d9d1a1788ca224a80ce58791f2146900a016902e0349b55143c43632792b65a4892a7459c9a33c8e6a3578eda88a430300784de10d84aa0639b767369ce673386ee1c18d5e33c86927239cee72f8eda3278aa61fd919e21489250b5c5821629cda160854a00784da1a1a6ba6b2401f00782d61609bf90b5c2d6007818e2ec8a8e2e5850e0c0a43e40c869225d9c1222f84f26a94303007850e70682d66d8807212a9c2206386be2ec8b96702897a328892a03391ee47c9dce40a900a2459bfa70a83de1be902e06c96026fc9b2609a846e0c088ea6a9450f0b58012023833316892e50b5c01e6d8807212a9c22004808e1af8a8e6e7857a13a84e67049aa69259c0a32c846a4228fe20339c1a35e82d6244891e7038eba1dd42d71af9b9e6d8807232c846a42188522a38812245887e4fd9c29033ce6a357892a36940971128a962a4850d007c0ce00784aa004808e1af86860b58c4a340852a0f7843e01c8bb62c28332a79a77a1718fa20259bde6f39b2239d8256855902d025cb0ea798bba9de84122a58a9a13a9b4673e902e17390022c499ee025846a32c9d0d14adbba13a9ccd0ccc71614a87366ed83326f0452b1c584ea1cd9c9e73e83331d9833110fc43e13a84e66bb443f6a784f26f342d76e880ce1a18bba063801e12a80120238bb62c28b0e1878fa2104874e13180da14a82d617383de10f9bb90b5ca962a685160b5a67d173d5fa58587e256a452b6f084e66b4443f1399ac90b5c44a2a58a92147914617040cf0078012023844a0638bb22a38b960b58596033843e9e087ba146a9ba7578cd625e9cda73b9cbe162987910fc0ce6b280ce1c1801202382d6165801e13c80720639cda73b9cce1bb93de1a49c8e6cd9cbe10f82c605580ba1fd8aa63f1912e24940cf004808e0b5801e12a85ce1c183de160844a2a58a920338c86a6e87ba6bf9b0214a851e87d963217b9a8d1eeca922a680929d245cf16584f21c183de160807206385ce74a86ee4f7869272c9b56746843e0b1815602e902e1fda191173c26a0f7818e17393de1a483de2a386ee1ef87ba72647bf0f7807210f82c68ea85826d0815602e902e4ada1911a4cbb22a38b9690f903222e8975173ca8e7499d221bb8e6a727a3aa5ad93ae7438ec2298a43d165c44a2a58a9235e8cce) (ReplayFast.packedGroup 6 0x69a89e627d89da680949a68888ea6faa9ea2ad81ca0d9450f0a0821a064850e69a9a3a38f9912249899e173899a5dd499f2738a1a2839a02a059a21266c2ee0cfa2be419a29298a9a6d249c19223ada5669b88632cf87bb0ee93fd143c9ce0648b9e8ab8c262be8b2e2d989ce0ee87aa0bb8bbe107842a1ed850e26f81ea1ee9782286975d1eec33e0fd906241990528a483e209b8375143da4228699f10a0c9ce08681920bb836e3898e220a09a3a63e841e10aa2ae5d98242906832a1f39ef90a0c9ce064821a0a08b5227a89d2143a2ae10a87b70ee87aa529a2e6523450f6ea8f762ef8b9e4d29a228928dc23b38cbe25a42832739baa3898e1608681923dd8f7a3df82824d29a02143a24aa4289de526a80a41f8cca33392e69a088e20a9a5750a0c9ce2e7841e8b0a2ae0a09a0e8d199f5143dbaa3dd8bbe2e7934a688850e68045cf107837b10694990a0cb9e5dda2c210a975e27a93c5086c1923dd8f7e2f18bbe3db8b9e2f5821a0de870a0a085ce0ce8ade0cf84124b397665d2a24a8bc83ba628904e91589ce2789762953975d173c1920868282396a6760de870a3df99be21889ce27889d623a42830de8b4a0bb8f7e173a67666f99d227b8281173cf7e2f1833a0cf84125e0974a1ed98a10decbc6388837a0ce833e10487650dece223dfa6761a2421b3df821a0ce85ce0dea6764c545cf0ce8f7e99d93190dec1ea0de89ae388833a2f58f763df8e2e1ee98a2173a4aa5f947bb0ce8b023df87ba99d87bf5118a1e67447bb07a8f7e2e787ba2848a0699d99b666e8822a7e437b0ce8f763df870a0de88621ed892626699be52293361ef499b0ce88621ed89ce1c289e2275a67623a49271ee949d23acf763df931667499b666e961289248632d282ee0a0e29a895421b07a8dea3df8282086886289598a246b99be5119452457899e2668ae62e283f61069749218c70a0a08f762ef8b9e27387b6218926a522949e89289e22759466953947d218c7b6273870a07a8f763df87ba218931666fa24a27889d666d961266e486307a87b61ee89ce1c28f7699e8862665930a27889d6892998e5849991218c1ea1ed87ba1c28f9e3dda89a1efe24a2f5a2f241383ba2738bf63db841a99d8ade0cf91965d988f62789762584975d1eecbd63df99d28bc83ba4139452106a80e5e047b727b86933ef9a49086c2823df8e221a2a6760cf869208687675e08fbe5e246935278fbe529468b6748fbe67545cf07aa25662891ae5119452086a3ba5d2428307a8b4a3e78f763df8b9e0de8e3e38889ae173a25662891c24c6931663599d24098e2e195931e0a092e6063819a1d999b9173ca1628799d268287aa0eea3ee696a2e669e437b37a8f762ef8b9e1c2837a2738a1627c8a0a2879a4267c9336686850f953a2490decb4a0bb8f7e89598a246b91b666f915e8a4899e2b98379064cf7e2f18f6e303993a4bf96460ee850e5cb841610795326588bd617394361a28f560d8841207a869237a87b665299721ee995627ca25646b91b24578bfa414a19e267899a215886223e89b265681922ab8aaa3bf8f066ac47bb591850e5cb85ce1a28bc61059532107996250d836210486921ed994a65c8bbe46fa5911edcdea07a93024c18f7e64e8b9e042850228591ae470a21645790264b9aa1e981827e65599520638e3626b8767373a3811a4e5aa1a2c4161d745cf143841a5cb450f5918f7e64e8bbe143994a173868a54c833e2d4869264d87c610a99626b58a12278996e655a8be3888b1e3eb46931a4842a658469396a869228489e2403996d1a4cbd63d58f7e64e923262f814e151468b143994a3df993a59183ba4c084266588b421d597ce64d99720d287c63cf8fbe6b5a32e65b89ce27e98be9029951173c50e65296463df993a50d85ce10999621408a1646b945290aa4ba64d98be3d5a4de9099955173d5320cf9436143994a59185ce6588bd678845cf143994a54c943617386876109955173d53250d850e6528f7e64e96460ee8d6a65b85ce6549c422bfa4de62f84071f38405173cd6a65b94365918f7e64e859662fa4de3d5875d165c7ce5bd450f3df993a59183ba3db8b9e143a1762d9a2ba1099952309943654c8be2685a631143d9623df993a14387ce1f198be64da7c6151450f59199622f58f7e64e8bbe1659436173906643d850e07d868637a8f9e458995646f996e287868a48c95311a2cbb62dba3720cea68e65c468796a993665c8613a5397cd143d646658859650d98be65c8fbe65b8e2614345cf2e9a42a54c875664d45973dd8b9e10895322d2aa5e2df82e26568b5e3c3454765b8fbe65c450f4c093063df993a3dd8f7a2ef8f6e2e7a2c2502a90a65899563b28aca2949951140cbd648344fb2d68f0d12acb623c3449f7db877a7d6445b0ea83963c34453801861282743df16b830795d92e50c0c5b272192e50b5d06e44141b377684e28254103805a08a13384de1369fd283ea6c277f40633299fca369401f)) (q (ReplayFast.packedGroup 6 0x3dea3926b59062273a19e8c499c23ef8b6297b99d2a1b8ec50ced9826358f3e0ce42d70ed9c7663d82e212a9a5e67090f2666421b0fd82d608680160648f7e143a5aa13f450f0cfa6760bb8f7a3df8b9e4c693166758fbea44a346674a2926708fae97b91b62bfa86ea9544ff5d283ff99e973d0fdc2d6064821a0bb80163df83f667297760f9a5aa66843f70b5819208682ee0058f7e3dba5aa10a84fe1ea974a51183b60cf83fea3e903651483f692481ea907832113fc0160b58192086842a96a82ee3df8f6e0ff8b563eb84fe0ed833e8c9903651483f607aa41e0c8a492143944513fcb560bb8f7a3df92ce4b4974a5cf93c68b183ba1a0950e43a903a5db90524399cb61ba97623bea8190ffc2ee675978a0f999ad0b5c21a107819200582d63df99ca69b886269587aa4d2934e0bb8f7a2ef8b9e96a8fae97b99a22bfa86e8f4903a414a2f20f8a1ee063883225e42d73df8bd60b590528bc83fe46da29257fa8d50ffcf7e2efa2562738fae2c789ba106a8c50b5d03a46c95fe89589ce2efa5aa3eb8b1e26e841a0b2d99627c943d086c016064821a537841e5648bd60b295460b591b210795925678b462ef8c1a2738fae2c789ba106957a27c93790b5cf7e554821a537959e43a958610795922f583ba1ea8f762e790520fa82e23c38afe3eb42cb005a5a9086cf7e5548f6e96a9546014c7c60b59171005c1923df8bbe3db8dea0868016014955256487aa0ee959e2d182ca537a2e656185ce55e83fe54b8e2696f43ff08087ce0ff90622b3910227889ee27584fe559959655ba33a4b945cf388a5bd0b2c21a0058052564959e2d18bd63df95520ee81921ea927e4a18dea3dd8bbe2e782ca1aba16a9d1841a856937a07aa2e65618f0e2d7956614091ae46c915e414aa1e0fb9cb655e818e55b8e3626b883225b42cb014821a3e781923df8bc613e954697482c913ec3621d2862a10442cb014821a5678f7e55481921ea80165648fbe5658e260b2952d0d9d8d60cee32e5f9405306480160144283672977669b828266840533df80526729a6e1d5890a6684053108841637a8f7e0ce836601482fe5db9a5e4588fbe11640533df83662f58dea01484fa17399c25db87aa71d45cf2f58f7e0d98dea01484fa10185ce61c9c9666f8e221ef45cf70b8f0a71d87aa67544fb1019056414918246c8c1a287845a1e09a7a3889a49116da323889a59101cb462cc9a5d0d9d4465238b321ed433b3dd8b9e116432366f9a4a66597660a0c7aa43c40532f589f2458974a5e287aa0ee8b4690c83e9005cb9e086842610794de3df95520ee81921ea8f760a0801654b842a4dea4ba418905263d9cb60f8958655b818e2d6a2ae28a8051005cb9e3dd819208684260a0842a00593790a0c2e20bf84fa5614017109821a3e7814e565a4de55e8f7e55483ba06487aa10794de37a801627d904e62398f60f8956e561818e2d68051086cf9e37a81923df82ee0868282672841e5d2833e0c898d6937814e66f99d2675a62a40d842a00594450c8c2823df821a672841e5d28192675833e0ed82ee98a903610a94529d994450b2c7c2836428308683660a083ba06487aa0bb8f9e37a8bbe69b8b568b99a560b2949a1739776266a326644903640ea4de457905268ea2f20f88b7687b818e2649bea2169a01014cf9e3dd8bbe2e78c0e3c38052a1b88ea5ea89790b2c36608683ba69b8b5606487aa8b99a560bb8f9e2f18f6e30382ca68e8e3e388991269a899a5dd8322101833a0d8a62a66890361a087c21df44072f18bb68fb89b50c8cb022d7841268081ea042a31e6ff42cb0d9821a0ee9a6e2d581921eaa2e669582820bb836e37a8bc63db899e2499a225dd82ca2c08b5e1049a0207a810aa87a31a0dc42cb3e78dea3dd8bbe2ed8b9e3038f0e014a86e20c897a063a5f20f8832241382ca856915e2ca81ea8f343670db8f9e0648f762e78c0e0d98b5a8ab84fa0148c4aa1b89b210a8406710883227644070ee82ee3e784062f8a2f2415a2922699a4a2d5a3261079765269ca362698baa0cea62a52998866834407686947e35a8a3638f841e68999e663984065d849b32e783662d6836e3dd84fa014a86e31282823e78dea0648f6e303898223a97aa26789da107842a26c49db2d68bbe2ed8b9e85d897a97c832200e82ca91e49b35d8892651f499f0ee8be22fe904e8bc49270cf83ba45aa8664138b768bc48eb3128bb62e7a61689b803a0b2882a91e40532e780524b18f9e3dd8f228a0a61634282ca2ea450f0f9943d0d9c42a06482820d9841e14387b62cf948d143c3ba1ea82ee37a8f6e14388ea85d8a362499a325db988e68749272f78b3e8b998f66929a2a2fe904d23ac3ba1ea99f66838b3e8b9450f0ee87aa2d4850e5dba2e65e2450f0ee87aa0bb833e614988640d903a51490528af98f668c8e3e64143670db832a1ea82ee7df4283064821a2e789ce0a0850e0d9a2ae3098b2e2d9842a1ed89f627a9a090d9c9ce3de8bbe) (ReplayFast.packedGroup 4 0x1989f6913fd5f26948bce887918a2ba8fe648a9f6a13c837113ec0160fd95f208694d25af8f7e59b8f762e78b5e3c3a74613f96ae13e96922ada812294a97913fc41e10aa7b657193ae80f969d13ecf563df966e2f18bbe2f48fbe5ad814e46fa5aa58c969e13e89d648c95c50fdc21a1d742d7a1b83f50a0e9865ab421b005841657181923df87565af966e8549665005c21a105821a00581920b58f7e3dba5aa10982810b5c1923df82d65d292d24b3821a0058f7a2e7978a1d5973e43a976e2d8a5eea1b8fbe5e083f73af832332f8cba89b42d70868016064a5aa2f58f7e2ef8f6e0b5904e414945246c83f630689ce3eb8b1e26e8322278958a27b8bbe3eb8b1e26e870a3de8f7e3db850e014931666d99ba13f99d1143cbbe3eb8b1e26e870a3de930a663999266a84ff584a5ed0fdcad62d1a47e67587c666b42d72f58f763df8f6e2e782d61ea87b24c6931667599824b98b460d28f3e0fd87da63584fe306a68e46b91b246d81ea43ba19e46a863e18ea312123851a670872e12a86ca0c5830e3efa48212d99d2347a2823718ebd13fc9ce3df8bbe3db8fae2c7842226e944627c83210fdcf7e2e78f6e3dd82d61ea99820d299d62d193164c683b6))))) (ReplayFast.packedGroup 3 0x3bf0e586d1086c9e28a5419338fa3ad005c192005821a53483f65af95f213e967e0ef96ae143832a3c996a60bd8f0a13f450f3d592b24ae8bbe2e78fbe5ad814e5bca5aa58c8dea388969e4a991ba5a493ae370883229889690efc0160fd95f25af84fa59f8d2e08694d204481922d58f7e59b841e96a95c60ef850e10aa2ae4eb89cea15987607d969e38f9631143d5f25af967e53481120ca8f265a982f63c29d9610a814913ec01657c819208694d25af8b9e13e832a3c996a60bd8f0a13f96ae8aea2c24eb96b6))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,501494321198510329845285),(2,16934842764441),(3,14524141822477),(4,4581790168299363368),(5,66975412),(7,12804953034383),(15,14179608895631),(20,4296555239849501),(24,1034984972338380950020),(35,55399466),(37,16317849118379),(41,45173397),(44,4132521344844763269),(49,1117832875043014326809),(50,14317711826952),(51,3359310861627470141453),(53,20304695940),(58,4439367835568381575),(63,22183744134),(64,12391802239017),(69,8390129521545244),(73,1201698412472869439962639),(74,26881104521),(76,984109663875323186975876),(79,7191376240384649),(82,26883465353),(83,34290131631),(88,20493046666767),(93,3500503850672786564),(95,2310156276534588028047),(98,66968787),(100,17553719923375),(105,2805926620675386122255),(107,19251257945105),(108,8172128239112743),(109,3500891359399975558),(112,16519549735452),(119,27425579149),(121,2310120247737564354731),(129,2002345645007969798),(130,58550957),(131,27835835019),(133,14321487258247),(134,1750639056302920217),(136,3500961729889246852),(137,1792492405704369972356),(144,14179607584911),(145,5174290599591316502),(146,29975465615),(160,63029276),(174,22280832846357),(175,14315832778760),(176,199475),(178,7260506947887670),(179,2784860963086856),(180,14592735267477),(181,8495819702513877),(182,4457805617201508002),(183,29979664045),(185,1875388849765298486119428),(192,31720032316),(193,23130097804),(194,6597218146260123182),(198,16796192172697),(200,16042431721685),(202,28501422229),(203,20438651524),(204,31854512684),(205,19246962976785),(206,3357093651928333850),(211,7336301135749762094),(213,6836922120737924),(214,6838365632402564),(215,4602480243282624154),(217,3356808320204422682),(220,37587527688),(222,30106501136),(224,16309915047562),(227,16796194523781),(228,20036260486),(231,12389946041485),(235,31329689737),(239,16791486149173),(240,23932512403),(241,3500504125684649092),(247,44648588),(248,19524392069132),(249,1064788298824954388),(252,31856875685),(254,1749582213826227220),(255,1681503402617730513433),(256,3876957338484241),(257,55624281),(259,11978030521990),(260,21381065870),(270,1164148172610763511306),(271,8177296181584425),(276,8385296055950863),(278,8988467321153614),(279,10280715588489253),(280,20075359784997),(281,10280715587439108),(282,10280715588487684),(286,24204364420),(287,30648916133),(288,30646815364),(289,30648912516),(290,15692245060245),(294,4511953607518925965),(295,3212554456896927252),(296,10351220965264902),(297,942587290595264055817),(298,8529764966019732),(301,8139638313653380),(302,24473325190),(303,30917876903),(304,30915776134),(305,30917873286),(306,15829952974470),(309,22452179588),(320,24202294082065),(321,32677140652),(322,10492233332577802),(324,1164056623218857367050),(330,8177296161661481),(333,12805221734031),(334,16105367754923),(335,16103756617354),(336,16105367230090),(337,32259490356),(344,16240656586797),(345,1135576565281500757056654),(348,16240650248237),(357,2038340288987806225),(362,62212749),(367,16454869929609),(388,5590805047367720479),(390,2787442124183145030158),(394,62738063),(409,19364909700),(417,3717304303438541329),(418,32261063226),(419,10774465299375634),(420,27678523982),(421,12875151531693),(426,151333),(428,16654588274322),(429,16655125145234),(430,16655125669522),(436,16791486146613),(438,16317833628297),(439,26881365641),(441,52502665),(447,32931145365),(450,105667),(451,7755433906367141),(456,21311373730854),(457,2217325329199181078543),(460,10915272581729305),(473,32253723166),(474,16241731885115),(476,10316724192172072),(477,16524545479372),(483,49112234),(484,529828845200978394488836),(487,32123213479),(494,4263367760701981),(500,10492439491008010),(515,11405519212284420),(516,11406618723912196),(517,11406619797654020),(518,11406619798702596),(521,15422877698693),(523,10281332988987908),(525,14872049166469),(526,34291180207),(528,31327592585),(529,14595962014340),(530,31326309001),(531,16040144767620),(532,207685),(535,12457590198916),(539,32931145362),(542,15833181032070),(544,8847524773337796),(551,813190783305485917192),(553,5912985871642284561),(554,4439755275991616150),(555,4439755275993715350),(560,16383207117454),(562,15421656855129),(568,15970888681608),(571,8847113526539938),(577,8988604112405666),(579,16108059989642),(581,22280833894933),(588,11686650724760081),(589,7425738431041672204),(591,32808217236),(598,11442632166250540),(604,16245767637132),(607,16448427742887),(609,5282448598629926952),(611,7516304312079519258),(613,3718155685171633805),(622,16383207118022),(623,14321487285390),(624,16383207117966),(625,16383207115918),(626,16383071587470),(639,16315023723145),(648,20217631886863),(649,31998188233),(661,14114511200901),(680,8953355324478126),(682,11969020128410137),(683,23380213643801),(685,32805067465),(686,15147331848340),(687,16796599294612),(688,16796599290004),(689,16797136160916),(694,2290613471667301393),(696,3717098084220822031),(701,15346490701865),(709,16524545202348),(710,30646815369),(712,16383207095950),(734,34279874207),(735,5849485163033),(736,1018473647945519507741355025),(737,1118139119817675520537),(739,7786519121491432474),(740,31317904009),(746,17281662946454),(774,24202299093072),(777,30256771280),(778,12814822678501420),(781,12886153900104750),(785,7011619336587609122),(794,63034019),(795,16731107346604),(799,64317603),(804,11407790846519817),(820,16863704746637),(830,8213862748890262),(844,1996037799182989332521),(848,16524545215688),(852,63034056),(853,16519559434782),(858,34288812751),(861,2217886914535896995994),(867,27291900075),(868,29973616685),(871,2021455025178446340),(875,20493313791503),(879,2236333553466789681826),(886,8460567284127789),(887,32274487468),(889,4241209726855632538),(891,30917873289),(893,2290613473953724945),(896,5119330199421596689),(897,896327513966534466572),(899,1140123200426818990326938),(900,4367980327575576226),(915,17487022103726),(916,16448965138058),(924,8390129546748476),(926,31320526473),(930,8495473414709892),(952,33752991924),(955,17006373193876),(957,17212950832818),(963,8529765377337492),(969,64334004),(970,32939009701),(971,16868813678772),(972,16383207119558),(984,28499324972),(993,1201699009486669683989658),(996,8318658068973723),(998,13449173917031486),(1000,34291182830),(1001,66974966),(1002,66974958),(1003,66972910),(1011,7588219999861902358),(1012,32274470565),(1014,7298155903778819076),(1015,2111208842106776068),(1016,208749),(1018,1118156606040701152273),(1019,203529),(1020,207625),(1023,5497068583478629380),(1028,20081801185813),(1030,146193),(1031,2182526807883129358),(1032,217873),(1033,221969),(1036,28506688165),(1039,9892103855810577),(1041,219929),(1042,33603544211),(1044,213789),(1046,4087232486191633),(1047,24265906470417),(1052,221983),(1054,201509),(1055,4367980190405057186),(1059,16868142848172),(1061,5318195852086902318),(1064,217897),(1065,156453),(1066,10527830424705040),(1069,33212944009),(1071,217903),(1077,5480325432886974504),(1082,4263158111562269),(1083,211767),(1085,215863),(1087,10464725373572),(1090,21043878585877),(1092,31858448013),(1095,199487),(1096,204607),(1097,208751),(1098,19251262140950),(1100,201541),(1101,5858627669931890732),(1102,2111701426682226692),(1103,16524545476653),(1104,208709),(1106,16589230792351),(1107,215881),(1108,217929),(1110,213837),(1111,211791),(1112,3876957330356753),(1117,2003438906652758532),(1119,7047339142091398),(1121,2236207379969595496098),(1123,7444104811786046486),(1124,7516303143849202714),(1126,7083676930625537058),(1128,199535),(1130,215929),(1134,1985002155293291025),(1137,201581),(1138,2111524679241976341),(1139,7155734524663464994),(1140,10492441102145579),(1144,10488935200871949),(1149,14327750677534764),(1150,15965241806889),(1151,188269),(1152,16455825725612),(1153,12530075127439),(1154,12806296000167),(1155,24202299085329),(1157,203637),(1158,32946377446),(1159,8847524773337740),(1160,8495819967505038),(1164,1750639123141246489),(1165,31320530087),(1166,10915890115400217),(1167,1750498381620848652),(1168,16517131427367),(1169,211839),(1171,13479879285156878),(1173,32126883471),(1180,10068165572442649),(1181,7050295154593801),(1182,10281332988987913),(1186,32405557955),(1188,21246320737),(1191,12806027040421),(1192,12425583190874120),(1199,4476813809827357),(1200,32405560003),(1201,14872046561432),(1202,29711231637),(1205,3811435706829984263705),(1209,88108),(1220,34274635423),(1224,2678969353654309),(1225,14385500985993),(1233,24204615307),(1243,7472851217065993),(1249,4265431901956637),(1256,17484849625104),(1261,34279874063),(1271,31317642895),(1277,32944531656),(1278,3418182885061137),(1280,4261094912966173),(1281,187179),(1282,16593392080073),(1283,8811378325157022),(1284,34273320103),(1285,4155541796699665),(1287,15835331120791),(1298,32274501324),(1299,12886153900116526),(1300,211743),(1301,8601302889474189),(1303,147217),(1307,51734693),(1309,4330643164830638093),(1338,7047336048251416),(1340,6132957785691273),(1346,2226677025043123094682),(1349,9857678891561489),(1351,7048852019880457),(1352,3717098623224259087),(1357,4582000870678620181),(1358,30646815373),(1362,8949357888204312),(1372,2346562741221358864920),(1375,9858297366852113),(1376,15421656838740),(1378,24202298039885),(1388,12528158519831),(1409,5780426307414028),(1411,1984368424414622225),(1412,16592184384201),(1424,4087236378506265),(1428,3718015485207669788),(1459,8949358678269480),(1460,32274502374),(1461,15347807691279),(1464,1659510224232135193),(1465,34150096912),(1468,8988606929137314),(1469,2038340495146236433),(1471,22279223282185),(1472,1750498385116020253),(1473,1750498178957590033),(1474,25091881586725),(1475,32928516757),(1476,8596687921635373),(1478,17487018155054),(1480,66699292),(1484,31317904013),(1491,2198663788871534845060),(1493,16311526184591),(1494,849632535856824985617),(1503,32242981481),(1505,2021525594702891529),(1508,27295045803),(1509,1173549647387357883409),(1513,28105070733),(1519,12814822948522028),(1520,8458017387631156),(1527,12805221734029),(1530,8458294949892684),(1533,7046786139042313),(1550,11971014608316953),(1551,1173027688467325008409),(1552,5438644695569),(1554,12425382807745553),(1555,16798885462741),(1556,2784586084132881),(1559,2272956331818542517910),(1561,32405559961),(1563,1206430545263331572288144),(1564,4087445900257821),(1568,1876317633397928465),(1569,9856644067895313),(1572,2996169743511343652),(1573,34136965678),(1574,19670831480345),(1575,17205013863066),(1576,3418389583510041),(1577,11547633910583816),(1578,1389292250501490705),(1579,30254926005),(1580,1660425014953128468),(1586,6561189349643294764),(1590,64309897),(1595,32125836455),(1596,31733925933),(1599,34150116406),(1606,8600337578502716),(1608,34150131796),(1610,61950092),(1616,31320001156),(1630,4583551327031819807),(1631,11496591528580),(1633,32125832838),(1655,7568867561991580686),(1656,11839114910345),(1659,203557),(1681,1749582217047980564),(1684,23380216818196),(1698,14041901505162),(1700,34150112302),(1702,29975201837),(1704,3356741605425482884),(1706,24473325199),(1710,1034856863838970322959),(1712,31855302285),(1715,66699304),(1717,1750498386051349014),(1719,8390192083573901),(1720,7614145051569800),(1721,11842739051140),(1722,52260007),(1724,8493823598600329),(1726,32123213455),(1729,8070096089864844),(1731,30254925972),(1734,1071499418283345197590),(1739,31320526470),(1746,1750392832935080982),(1751,3416945663425049),(1753,10103214249882641),(1755,9998691797842452),(1758,4367733418503521393),(1760,1750392832666121228),(1763,51206309),(1770,34288804035),(1772,34288797329),(1777,8319617180719780),(1780,22276404709925),(1782,29583836825),(1784,7931148401453197),(1786,7508385912398476),(1787,32808217284),(1789,4403830235964938812),(1793,8989227158176930),(1797,15972892756009),(1799,2198916836179791387780),(1801,19254480744980),(1805,27425327757),(1808,30255718093),(1810,32125834919),(1818,62773993),(1821,9999035523676692),(1822,19257708261896),(1823,19661164658193),(1825,16240656545837),(1826,34150123129),(1829,7984500744212),(1832,13237654558633497),(1834,9859944751049745),(1837,9997661133616145),(1852,17551302418065),(1853,17556665624210),(1855,10068167183053329),(1857,16589230805679),(1858,1996074744839839223940),(1863,8317831791017020),(1867,8315216164053037),(1879,51730597),(1882,64313509),(1883,12674429190720552),(1890,14319869312144),(1894,11429480550953),(1898,14311925762056),(1899,4439367835568378503),(1901,16588953962641),(1903,66942647),(1904,8317831791015984),(1907,203589),(1908,8953355323399339),(1913,4261573797884436),(1918,14311925769224),(1926,28642218644),(1928,3419216088935441),(1929,2199276666274933716110),(1930,10104245042033684),(1931,4902736579635454472),(1936,23130361487),(1941,20438914697),(1947,15964967063597),(1948,31718447149),(1954,4256331288622159372),(1963,4402419562538360844),(1966,8318177032639628),(1986,8385307065737775),(1990,3752000702277491721),(2000,4400517396003831310),(2001,1025597568283200200196),(2003,31333124745),(2012,4155541796699677),(2013,8598475693653052),(2021,8598475693652016),(2025,7330053738224170),(2026,15965778661421),(2035,4439649723683007655),(2043,31718407213),(2046,8390120394246725),(2051,61723336),(2065,14521590422153),(2067,11978433175173),(2098,16386971722288),(2100,2697482933075846384132),(2104,16380382240426),(2106,16588959996561),(2107,32946874533),(2113,6133853018201734),(2118,8425373768421417),(2127,10280714513697284),(2128,16654588274325),(2129,8811378329066123),(2130,34291176167),(2131,19670830431773),(2132,8322989976095),(2134,41756302),(2135,12814822677698603),(2136,147225),(2137,1533409364335669777),(2139,11425702501896),(2140,8495681052187332),(2141,59087561),(2142,66968763),(2143,15489718391438),(2144,16589229743775),(2145,27836912270),(2146,30253355662),(2147,27702433451),(2149,2183159165310745113),(2150,16040145817797),(2151,213845),(2152,16245767608389),(2153,17271987721866),(2154,8460704180427947),(2155,15489719176334),(2156,16935246204054),(2157,199467),(2158,27432946341),(2159,34150118458),(2160,19596466991638),(2161,3418735993172502),(2162,19252876425753),(2164,16860746438821),(2165,30255718605),(2166,199463),(2167,13766347526788),(2168,10387092936349736),(2170,2217886738614036568218),(2171,30118296093),(2172,203559),(2173,30915776143),(2174,174873),(2175,187185),(2176,1034984973987246266408),(2178,32275026660),(2179,16524813650120),(2180,6838640511356036),(2181,1750215465683399185),(2182,15696548432516),(2183,4087720769235988),(2184,16524814698668),(2185,6579273772360041506),(2187,33216123572),(2189,1117092803933618056209),(2190,11839114384521),(2191,15695473642133),(2193,13766353039497),(2194,4602202831495201954),(2195,20143009196076),(2196,25146780330),(2197,24202295917081),(2198,4602202692570930850),(2199,19734307548180),(2200,28103220877),(2201,19596870169108),(2202,4902736579503858184),(2204,34273574542),(2205,16797136956052),(2206,8378010180539919),(2207,34289608370),(2208,8989294401258658),(2209,19661164658202),(2210,14539262906885142),(2211,5066204208534424598),(2212,215833),(2213,1750639125022396953),(2215,14252499099281),(2216,26488166565),(2217,32140284588),(2218,32405565645),(2219,59091664),(2220,566865534806481813436712090),(2221,19252869607958),(2224,32405567689),(2225,8989020060222626),(2226,8989225404423842),(2227,7189451020506249),(2228,11407237869474308),(2229,8423450695245967),(2230,58029746),(2231,7982875949593),(2232,34284598967),(2234,8811239547181722),(2235,9997656972077073),(2236,9998691797842457),(2237,25146769038),(2238,16593392079502),(2239,10915271640109599),(2240,4349824848654078636),(2241,5851894030819369),(2242,11548799724179985),(2243,4902701257823887886),(2244,23380884744733),(2245,14041903602308),(2248,15490522110117),(2249,19253272785428),(2251,4155541796699674),(2252,17552509595286),(2253,2181820919266419214),(2255,8172963624935453),(2256,4902736166918562316),(2257,4263157299952153),(2258,8389985924372134),(2259,1894291770786889143430),(2260,37620036104),(2261,14389119885449),(2262,16380380142246),(2263,16248049867460),(2264,1659437721558722568),(2265,4087720777101844),(2266,4439755275991592073),(2267,4185190698962670092),(2269,33212975304),(2270,28104011913),(2271,10464724849286),(2272,8318658069502604),(2273,8493540665006216),(2274,4169151857939541654),(2275,24202299088921),(2276,19662106279450),(2277,17548074113195),(2278,31333126341),(2279,66974903),(2280,1034982964628536172548),(2281,1135576492943257451977882),(2282,8049453185045),(2283,32002907849),(2284,1034820835041950834692),(2285,3970782161138690180),(2286,19657938711054),(2287,14045259307658),(2288,11757088458445326),(2289,739295614647971359761),(2290,7754883076790411),(2292,19257708261908),(2293,12389946037892),(2294,25140472974),(2295,1145039672863351646028962),(2296,558200063828146558086152),(2297,11839786261130),(2298,16245767606917),(2300,66972859),(2301,12389946035844),(2303,21381065743),(2304,8847524772546700),(2305,28642215577),(2306,8988604247662242),(2307,30112824464),(2308,6592008729212053),(2309,15695473642125),(2310,14179603856911),(2311,34288017038),(2312,10104240880494604),(2314,38401764895),(2315,7442766773364734481),(2317,10106235355671569),(2318,24202298038801),(2319,28507736741),(2320,34274632863),(2321,2032968233056112547972),(2322,3970782161124006538),(2323,16864778488461),(2324,14595962014349),(2326,8460704180426383),(2327,32930613892),(2328,13423693340815),(2329,34290130107),(2330,11839114910340),(2331,64343732),(2332,2038411892534553617),(2333,2784864855931409),(2335,19662099986966),(2337,2861375151289443052054),(2338,1750639122602799633),(2339,2309344393912365157508),(2343,17487022115502),(2344,17548613347994),(2345,2236405857767107429538),(2349,28388538203674),(2350,19661701529105),(2351,7472842073741841),(2352,5336527038643188241),(2353,4602343361617167522),(2354,3970782161138698901),(2355,7189454645172868),(2356,8212340430670980),(2357,1182874106877835327127194),(2358,1749511779584326164),(2359,34290114223),(2360,4474264337791513),(2361,17555867409094),(2362,47270111824),(2363,17478938051124),(2364,34288793263),(2366,1750498175462418449),(2367,4758337853920645636),(2368,32946890917),(2370,11496591530633),(2371,16593392081550),(2373,159513),(2374,16447354001037),(2375,30255718603),(2376,16592591494831),(2379,16310720350869),(2380,8388132652801695),(2381,11841933744778),(2382,19327233048093),(2383,4474263800920601),(2384,16311526185131),(2385,8952248132759136),(2389,3377775690885187002919),(2390,14592726067728),(2391,17475984981559),(2392,17479216197695),(2394,4205426945294699656),(2395,32930621093),(2396,3100489518952980),(2397,22860077101),(2398,2355930438593145549965),(2399,16240626391589),(2400,8600952557035562),(2401,17484860682810),(2402,34139075191),(2405,2994939625224729),(2407,19662099986969),(2408,17555875025071),(2409,17486997156368),(2410,66968759),(2411,8527493062551195),(2412,34279874190),(2413,25145466541),(2414,10068163423646225),(2416,14038137640073),(2418,185097),(2419,271296174662301883736263684),(2421,5173551107811849236),(2422,16242941188748),(2423,17555873963721),(2424,8987851014889122),(2425,7259957204163206),(2426,3500961728144154244),(2427,8988401584932002),(2428,15147331820165),(2429,8493750723630730),(2430,5990972314368533),(2431,9629060839957),(2432,16524543891627),(2434,4602165716924056724),(2435,16242941188772),(2436,58029738),(2438,8529282855940756),(2439,15418302214288),(2440,17548478867635),(2441,32946903732),(2445,2309849960703166847620),(2446,19363335300),(2447,8460704186473646),(2448,2309849961116699009165),(2449,15147331832453),(2450,51726893),(2451,16593130200719),(2452,14041762306692),(2453,27417975433),(2454,14045251968653),(2455,8988126170154146),(2456,17555470255266),(2457,20218437193225),(2459,4263158245243418),(2460,27295046827),(2462,3416945937627673),(2463,2254868818256349702290),(2464,16448965138603),(2466,2309849960698873192589),(2468,47802513),(2469,24204364429),(2470,13764335571590),(2471,7329638200145965),(2472,32930613805),(2473,31856872068),(2474,4902736442195976712),(2475,4903897732499644940),(2476,181009),(2477,32528492181),(2478,31854774921),(2479,11704339030061),(2480,31320001161),(2481,11284102795815),(2482,28494080647),(2483,28494080651),(2484,2994457515145753),(2485,34131198488),(2486,4401293109648187437),(2487,2995323188410602021),(2488,31856875173),(2489,7754676515709577),(2490,45434508),(2491,16524537583269),(2492,8319617180718756),(2494,5848379401458214),(2496,8493755161480367),(2497,16860746704530),(2498,14250078461599),(2499,16311525660298),(2500,10488934797694479),(2501,5282166917628467244),(2502,14321487269511),(2503,10280714513697289),(2504,16103487917711),(2506,3418735867608593),(2507,9999031630833676),(2509,7825802244218023),(2510,31318429318),(2511,16522772542064),(2512,10351839440555526),(2515,20218434833935),(2516,6489131755068493864),(2517,6489096157701104168),(2519,10492441772709391),(2520,10351839440555529),(2523,32273441417),(2524,30106267665),(2526,24473325193),(2527,17548610459295),(2528,30915776137),(2529,15346766477353),(2530,59853461),(2531,30112268342),(2533,63034051),(2534,4006810749037784198),(2535,16521175820912),(2537,32930613901),(2538,9857681307480598),(2540,17557068799143),(2541,30254931657),(2543,34291178679),(2544,738988346639628114956),(2545,34288791215),(2546,8354461990884038),(2548,1903173152103175623814),(2549,16248579906218),(2551,11757019469455886),(2552,3753900662279150140),(2555,30256766665),(2557,7895892067936864),(2558,7189385120389764),(2559,8988608400235566),(2560,29711228589),(2561,15970888650821),(2562,16593130197649),(2566,16798347274957),(2567,6133578140294794),(2569,4903334301642531340),(2570,8495679036007052),(2574,7473132537416208),(2575,14595961948700),(2576,15489719147655),(2577,12874075687052),(2578,24467488279),(2581,3098358543817736),(2582,16524543875235),(2583,32274501292),(2584,28642218677),(2586,14588969297037),(2587,16317309628629),(2588,30917873295),(2589,8389710510380199),(2591,181065),(2592,16589229743761),(2593,95907),(2594,27836912143),(2596,12461489592453),(2597,3100492473055769),(2599,24204364437),(2600,188199),(2601,10281334062729737),(2603,8600133716494996),(2604,2356363878522562372770),(2605,8495335842613384),(2606,16593130168973),(2607,8988604112669841),(2608,17555867409097),(2610,4349542133370555588),(2612,7262018776375884),(2614,2510795640828675764753),(2615,12531150966405),(2616,185157),(2618,16524545479213),(2619,4330503946178207785),(2621,1140123200426475392943258),(2623,16383207119502),(2624,16383072362129),(2625,8601227433637933),(2626,4367979984651125922),(2629,14041767813261),(2631,34154279009),(2632,17487013397070),(2633,17486999241240),(2634,17487006581300),(2636,12392770115716),(2637,14664802037832),(2639,17487011824200),(2640,16589230792337),(2642,32944525492),(2643,10915477798539807),(2645,17273598859435),(2648,64309892),(2650,30648912521),(2652,17273598334602),(2654,32244023836),(2655,3898195767496872068),(2658,14179604701327),(2660,62964264),(2662,14044990873741),(2664,7259957204163209),(2665,16593123909295),(2666,24202295128593),(2667,33730407566),(2668,1996002546301737705101),(2669,5378642594998538279),(2671,6907566392113193),(2672,6561154026617987628),(2675,2994939356789273),(2678,14592729737758),(2679,14039614823044),(2680,4403972907420982416),(2682,8318177032639689),(2683,1588048768432087560),(2684,34274628767),(2686,2033040290787992373393),(2687,9579982540249096),(2688,4256187252598905352),(2689,896327513761860304401),(2690,34291162799),(2692,9998206727893516),(2693,14038137638532),(2695,11759150042456590),(2696,595841864647958121852769412),(2697,8050397439509),(2699,27418237485),(2700,14038132087309),(2701,7187513558179853),(2702,11839114382980),(2703,16797136160921),(2704,11840188914313),(2705,4006810751185267846),(2706,16039071025805),(2707,16039741299332),(2711,3100489519739412),(2712,32405564109)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33205,get4 s33205 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33205 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee9741218d6a6561886214d8bf2695916e276919545bda562f08536687886245b8b4a465976e93c833e47a916a6b5516f69591be2184bc34609a552c0c516304a3da18e862e2c08b263879fcd228cbbe2f08795218d6a66709a5622885366878be2561999a45b948e282886145bd182465916a89591ae514841a4a9516b4cf934227e89d667d890668c5027545a51648e48a34939a5514dc91214d88a21099a552d4d9f66109a31228d02685d842a107948e2288b5268c95865db984267d4b538aa8afa296a1762fa88fe3cc8a9b86b8e2a813a44691a8dca21348a32288a1b6969a623ec9a5d228d02610a948e107a1765a99a5a561976e67d916a2d48a1a042990645b9a322a681fa39b88a145be4de2bf9c41409c91214d9a55228ca1a216aa1e459916e45390262288ea20a152f725caa4223852eb0bb98854add16a641501b3cda32d213cece25a884e25d47831e09c052b3d01a0a24a9b5db99f66209a3114dd6a6100c5361009182105875a46580168e78762465976e005883a47a8ace2a6883a9ec81014a9d99a90a976d380c3ba38051c30d09ca914dc536687840247091814a8c7c630e51c3305919620e814e561933e2f18f762c98b1e3d4a40a93989ce2988a521c2a256523883248b91c2885a5a240992e633085c24db818e09fa3fe10b453714d924f465924b3d58fa61d380152a6c7aa656453746084026878536465999a561948e2f5834278899f6a309a3227c8863922981914dcc16218876256191962a6841a5db999a0d092e61eb83ba2f5876247aa42a0fe906241990528a483ee063837e03ea38614da08a155a5f92a6ca62372a0ea07285ba2a68ea5100c402670522f36da4a548ae0ea51b9db5272cf468cb445b2728709100c45a46f8401488cc86373a7d5484c1cea24440310591964608f7e85e883a37a8e225db91ea108948e1009a3147ad99a1f699050baca5258442e70ba82e546fddbe465d196698445b1169a1d46ec1ca97641bb06ea34d469c94e170519f145a9f1116d196467841a52399c24608e5a698958685ea4f237a845a64191ba606519f4658c1610b99c24608a62698a17a3df9bb293c8e16a219c0637096123b3a39a330a82a83aa51a41251973ed9a5d462e77ea7c43e306583e1460da5a3ef9a5d29ed1c24098a79276cf7e276517394e9c79276c3ca304a3f2276a17945aca1a07da8da44bd45e8ee511744b9115302cc0a60b514717085aea1ba60144be1ba1c3511b1d187426175117991a4ca917a8ad443cbea8ba51076c3894e8ab51031ac86d143ce57616b9799386ce1a48850e702799412c8ce2a2c8506f41b90e615d857a7b850e79b6a0a141bdfea7f1858279e505f7e9906e157905d41bd06e7f650e37bc86d67b150df008803607850db02f8cea97350cf776855e77150bb81985ee7c34e6b2008e6942ccd02a1c5083384863141bdfa61549fb9417e05a153a09126ec7fe20089ba1c2504b4b98ffb7218ffa41285521619fad412dfc215b9f993fedc8695f859274b457315c92e52e2d7b22e28ff940fc69a412502f65e97365d187ca5de502b05b8541403c9ba402dafa38a8d8e26f50077b29eaa15d9e613fed8165b795e62df94f53f9ce123b14fd72d5a8953f2cec633d8ecd3f1df8a7e385527e44f9f3e7a002153a0053e7c5761579ffd39ac7fe39a87093dec2ee1f5aa5d384ce2a1c28e113dbc3b60cfa1c2a844f430129a893c7c9fa6b54f1b5c48f1a7b8855681a4f1b16085527a74eff3bf84de1369d553bfdd4213c9e853b5dd4679f84e27ad4ea70ad92563b1457315c8ea63b585567a24ed73a9a0621609e993a9c586162855a7a34e8f011802a0784e83177a00139dccc2333a64d39aca4a26f43e70bb83e538dc08a6b94aa335b8eae2a84e2f33e8d4d352c04600a81d1213c0a22134d3709d825e7c64caf351a20a32b4d2314592e5342ce3a32bcf529194c432df96e930fd52e631971e641a59658c4c3b0cf8b4a6b54c33034824208f84167954c0b60a8d225fe4bfb5ba97b61f998352eccc521214ba760a8fb260b4b9776f875d2e2d6de1f697d52ddc0168e74b13a649825004d6ce004979d2bbe9926074aeb1d681492b9c69e3bd4adf6d9a14d2b5d6da5f4948e5fb9802603834a8f14acf60b97ce5f996ea85497d92b2cf7e7014ab3372a0ea0728a6276d85ba40ca6727ae4a9b3b18ece3859f4d2a4c9ba26f8dea07a924e3e64a870bc903e8ad4a7b065a341293d2a293a47a33df87a1279e64611e49db2c2a4d526ddbee88f893d26cc62603489ae0a7899d269cca201e8811267c17a08f499b32684ee84f49933038c0a3934927257a659242cbee8ba48eb1c28e4a9788e41232cf1a89d486356088ca2cc8b3e56348333dd8f7a896a5ed1efe56a35447b7111844a18c47833dd8f7a892a5ed1dfe46a008a5e51bac7c61f398b51abc0228fd45cf07da335146c2ee5d6450f417850113fc3ba78aa4b913ec0268f543f71ff870a6eca46238889c9) (ReplayFast.packedGroup 6 0x5fbc91a4c857e3999a8a257f41a709781a5397ce5e9d457d70a781415f4ccca90557c726296955eec19e5a257ab4e094b204295d55e7d0ca19c579b024832d588c9ae916561b587962227496195e4ce26402536f2a9936d5dec08a43f576f67399a61f09915506d41a04493cd516c112516576b4dc810e557539f4e094b2577984257542035da939e08093895dac1f607e96215d6cdc696857475d7880a5db57435ad92e636696915cdc196a8d4c6f3148c6d5c5c8a25e457132968ecd5bec1d205b816a1e656ef2d882cd04cc83604c56df78aa3b95b6c7da07d9441195c656193981d12acb6212aa275461c8ee46156cf063a1a15b2cf0a6a156a79e082b5085cf6e0b341bb23f8a3208581b9596c29a18f4f233d38f21593ddda0949f1158fcd6602f8cf217e84a3128a8a237e561734b99f9584c1de2fba6411c8c4921c8560b23f8e55461d1861e65507042810e54144fb2d68be697c81d613e9be1580cbd2a8155ff33ca555129c4d2129541f26e9c1d2c8c2322c8517701b91752c3cb0e50755fb277a42d0c7c7fe0c7499b01a8999269c92a2694ae73e08ae5579c28e67846fb1bea56d2aacbde2aa55e301ba2d120dcb6220d55db028aa4d574ce163828e221c28c854b5cb564b54a3f28fa9f9561cbe62d685c216c816e9124f5b3d6958556ad76224c976512acee612a55872c78f4e8f74e038a8a3210c4ce26982831240241bb06e82b5240d20ea4d41332948132a7a45b72789a0d0c3e5f299185b504cc902786881e294830e04c431f3158c7a38043130c7831208855831ff8802116483320ca2c9443e32e50b43570d5a212443555b1c28a4a26e531f145931d54de26671d48370c588351e8e21201685221e855131e3a5ae1e6550f1888e5553de98a856548b2a3a86e87a547f27ea29550ed8e6664849260253ff26f870920ac82a2b044031009a554f5cdca4b9489f2cd89d222753d30ec83daa7f84114eec70a97a4a932908a9146ecdca46e4e03384880294c8709283ca0e9aa4acf2b38e014d0ca2a23fa71a13088723438f314cfca2a3cc435708ba84106fc1be0738356089533b0f2989d4cdc2fe54d42473d18bfe853834a0914dbf3738dbd4c7e8768d652ff68d89ea67f52b78fca17a3d4a1a94a9cbea28aa381493cbde8ada1fa2aa51eb14f8026120499f034899d46fc9ee871516b03d81b5412df1289ea031114c4527c4500b3eb8faa2c9a9ad3d8e3f22c9a3d924dc9de24d46df02286de0754df716c90e616e4bc316ca7a616e4b5316c90490fdc8020fd4ad73a4a091295e6f20c04a1b38f870a896417f2fc817d0fac33e0ed82f22f7a1c20fa469764499621a599a1280c98e9f7486308ca185179ca5688445371339fd90b3c2ce5a9440799485b10b3c2ce10582ce109992217982ce14d9a1e1d588625db9a5645a999a64184065c0486320e86c31d68015179c2ce1098bc10b3d6a6561886210782cd165c3b6a154533236886a39542cf1658532152886210a8b5228685360b38a421798b668b088662e6a61226f852281394f274245e728688622908536687948e06685961d8936e052900a91499f62809e0677e9daa7878cb202186c289384690b3e88610a9a1e1c285e60b3a2c22998b9e98491826b085267018ec63f28e550b3c42a5239a1e4db8ad66988f6268c82ce37d864e5b64f635c582ce63a4ad7687842a5238f62052936e1c2a8863dfa2e28fca17a9ec87822e58afe2c28dc611c85b28638ad630980ca8b64f632778a0267a4ad730189ce3078eb62f291fa0ec8ad5179c242523819a3d88a6668c89de7b99eb278f85e607e9715460cdc634f8ecd3d8c242523819a4db814a7539d4674e85e6641453314d9a1e218842a28685960778532290948e0668f624db814a402e4be7544f63290a2c28eb8866402a61114ccf6214d886210a81de2d48a1a1659a1e523819a47a8b668b08a66984a5f60099e5614c9d0a2c7886a8fc8e563b2a3023b14b532d48a1a2188a4238a8ec69488cb68eb859614d8d4e8038d028d68de12d4d182523853616588622d48b9e2e88c1e62781de3d88536687819a68c89de46f9eb12d4ca1a2189182523a2c22d4976d47ad48e4db814a75191bf196981945bc6ee16c512f008aa15286c8621078a1924dc19a2f888f690b8935286d58669685366879182523819a283912e14d9a1e460948e2838a1a0668596218976e67d833e91c9a3228da7eea00916d44bd76e64181f644ba6ad465c7da5bd516f14d9a1e37781de3d8916e7bb4a1b14d9a1e460948e0668a02286810a465976a64081f609fa3b9286d182523810a14d9a1e165976e0b39a322868e3e85e51974ad976d460c42a218516f3669a5909fd06a408827d276c7aa60f4597218841e21889da56199c25db85960cf9a5e10a948e45b9a3235a9a6262690668a49caa606516f69781fa8cd9819165da5a5db833e14d9a1e2869a5e2d5842a523a4721659a326418e3e8eba41e67d81ea042a855276c3b6)) (q (ReplayFast.packedGroup 6 0x1dcc54a64a830215f932678346ab64a881a25389126188d8a2069862007811657a445b178a741045c91264a894e22498623af8a525fc812a1c7845a1aa81161dc91e6118a1da9d39f29224de0e780970a045481b007830264a816e2069e12221c08a0aa81d5206d92a0ab9862007830264a816e206854a075805e02280a2769a0d241e90c64359dfd206d2e6933808a1dfdda615f9e0d1d8d126434471f17885ee7c146ab7cda1129d386aa118445b76e80bb23483a28de401f64a80ba0078ec61c7a092826a09e399845a0a487277c4a8fe5f1445b2449fb2826a09e8248e663578762152992a116872691a877e0288a26823888e59d47278268d5e0c0861e425a005116e09a827a0923999f1209884591c7c01e632445b5f5a8fe1c9401f02e891264a894e1c79fb2826a09e8238ca6007a09622596fd007c71e64a80ba24e895282789127eca09a3578e621d8801e7c4894e82387f6329806a10c845a8018cf29d39f4642486be44c919a2068ed23c08a9e3cba0a1116d92a0ab830264a80ba24e89521c789127eca09a8278d5e39887621528d02007845a253a08e05b8d4a8f99f5e221908621489168288cba23b9fee3ea8f9657d4887a2990121af86ce828a07a1cda7051fbe1a63ea9635116c7fe116401f152a09a3988d5e71b9c720c0992a05b8296007a006425a1a65f78bca5be83ca8134763329a71649e471f02e992a254893a25389121d887ee4b9871e41d88867f79fd65e19f01221c57e5f5a12e5e1a1111fbd92a2538912152866e84c9fe684588964c8476361880ba64a895224e894e2448dfe1c787627c0825e4e08a6257a47634b997d664a82ae09793811c7d2e641d98f261889ce0c0992a05b82961c79bba7f8801e3579f924259882260877d1c7d2e641d98f2618830264a816e01a857e7369cde735a11232c801e809a666620909226091322048886224877e999909a44885e207a92e664a816e4259fee35688fa37c85428f0876245987ee1fa834a1c78fcd007c01e9c88fe60f28de537fd86202e992a253891215281ca19ba1367f9927a41e90c661da02a37f90a64e04dff4f7830119bc54a618866e362dfe27f58d5e3288da63f890d24359fd119bc54a618806a834908a41e8fe243190d683f8117329a9c102ed92a0c0866e04592e65e989ba39c8dfe8249fb2826a09e825889a01a8ca639791da47791323fc95e282380a2933824e436811e5b580ba3629f1137fce7226e90766039fe27f79fda3578c8e339889a9d591d6476a1da468913299995e25b59fd60288d8a7c085ee2628dfd362c44a007a72248180e68848d8a1cd8795603c06a15fa12284b82762268c9a9d590da47796d63fca4fe79097d55e9d7a664a5787225980d3f9c61ea07411719b854a0459fb2826a09e8329785045d862045866f0c0992a05b8fe63b198ea19b988e824a09a8278e6663d466f64a854a19ba0927eca09a8278e665e1466f02f986219ba1368499fe609d806a49e90862148ff2578811e845887ea92466f99985e2424a1da41e90c219b82767f6927a84858eb64a8fe63b1830205b988e8249fb2826a09e8018e6663a854a63dc1e25a280a2246a08d63ac06a824927a42188523fc95e2823aa4a21f93de7c480ba098811d632cec661895e962dc2760979f2d623d86264a8fe63b195e9622d5da61e97a541de13615f9fe53f9cfe641d97a5425ccf2171a7624259fed0d3cf960d348ef11288eea5c58834b9988284da666178909e4498c363e59fed620c57e7f997e335797e141dc0be576854a61e9fb2827806a8349076876a742183a08961ec54a61f8e9661e587f84d9fe2999806a1aaa0d161ec54a61e9fe699985e2878587b152806a834907641ea1da431a66661de10261ac5da19a4fe73f9986a826a09e39895e961ad8623f995e95b5d6d67e458570c093de615a0063a5a025618ce9639fa1353f9cfe65e957d77c4857e7cd56d7801857e8094fe7396854a6158fe606950a701aa0d24228fe2429825e823a09a8278cb263250a77ca9f127ce9f3632ca9c1069e0067e4a02680a9f0649e90a60694fe71528e5a5768fe617196d67ec9fe27f59fe63578ca288056d7171806a5b5a0d241e90c65f5825e19b57d7826978682756d77ca9f127ce9f2611890a64354fe73f99fb27f99f0217b95c93f9c54a396806a5b58c8a9c797d64228fe23f997bd5b5d2361d18d0213080ee1528e5a5f596d63538a6e4fb56d709796d671b88ae35357bf82697be827585b9948301615c54a0c093de8019f92809a02a49e907a43190d680557d77ce97867cd4fe7097a3b116fccf616f4f4f32d844a6b080da39e93de02291128849e253a6c0d25f5435303697f23408e7a9e0814204e88b623583522ca8d463d38fe530ace9a09985de6ae866e87f8c29611c39a9a657f303697f160fe2da25b56ff5bfa8e2397581f44d96fd605c8ba86e580f01b8c9693fa5ca9d558031d18b2922cc0d605088b2233aa455fcc08a0aaa4d1) (ReplayFast.packedGroup 6 0x5078ec65a593a65a2962a277863673183510a5d8620a588fb3af96b5230cebe22cd8625ad4763772855a78342971d8801e6189c365ad801e0278ec63a2829601888b2221863657248b33b18a6e0078cc23408d4d1d8c01e02798629fe8762075816618d806258a8ec63af95da22195c9224c4f2136a021038c0e208e48876508cc22219e02a58a78a1bb9e1675fa3aa77d48876508cc2136a026806806e328a9629e286ee80b9f5280488432a98fdd20bda7a9cf9a81206dd7e7859e022a998191fddcee72f8aa66dd47f37729e1276e85ca19a90ca430a1f286da9b51d8c01e027a7fa61881de0758036011804e05980621d88ebe1fbc63a58a47633409b2e5d384c11c9dd6613c9f311aadf2a7bd9f3e8ea9f2117bdf260979dfd05dddca7838162759406342e85d61749f39007c01e05da09a8278e6201885ee1c986aa801a6c682583ae2108ec6824a1d64e996aa28589f259d8a265a547270d180611aac062036992a022a63917bc06264a82a664a8892018c176826a09e3989fb2007830264a816e77684d213ba00682593de8229f123e586161c9806215285ee1fba9020ab8ec65f1a09117bc01e05d9fb2018854a827830277684d280184ee825a08a3e59c723408b0e4f7a09a3989c6e64a816e17b86aa07440631c9891205da09e0c09fb20079dda134a00613ba0968228f964f7806a8268e623578ca664a92e60188da607286be47b85ee773894e823881204393b20058fa91c9c176776817682783027ec801e134a00613ba0968228f964f79f128268e6264a87260ab8ec682496ba262a41e5a5472705da09e0c09fb200784d280184ee825a08a3e59c723408b0e4f7a09a3989c6e64a816e17b81d61aac0226cb874696a88ae4ec810e5a045ef7c4a09e3b1a092098898a528a41e52141f3354921a21f91ca828417705d81f2152992a0c0834638d44d715fa12d0d1c2a664a41f30078176191907615298620c0992a05b877e01f84e67909f027fb8f9607c83461fba9020ab8ec65f19fd90d1c17641d8302007807e1179fee3e58d021528646196986264a816e07493a61fb93b2008a7c613141f305d90760c0801e01f877e139854a7909f027f8992a05baa2e0ab9fda45da3be7f54177618801e64a92e605d81ca07381f20d184d61aa84323af85ed1aad92a00798624b9817607281ce07c84d60d18ec617bd3a6193863e58a44334b9992a07288410d1c1f24b9992a05d81ce072866507cd2e664a81760729862007830201f845e4f781ee7f99da67c0825e4e98ec62949fd24e58f9604493b24d986c23ea41ef4f78d1e244986210c84e67839e126b19d663578ca636986aa17b91e647b91f23f889ce2539dfe44791a277390d27808f966f487f60218c3637e867220481f207b81fa33b8b363f687f20d1a3e105dd2e6618801e0c0992a05b817620b9fe21c99f929b19fde2129fd62218ec62229fd91c9d2e605d882e7f99bba6ef992a022986203687263af87627f6a6567c0898a09982a620647270c093de1c9482f618801e0c0992a05b84ea133882e808a026212a01a2218ec6807888b246968920bd92a007986299584ea02280da1c98ebe84c9f3214a9cd284b8762847898a5a2969624689c627088c28438afa2e6a452611a3b5206c14223094851d8c0da02282aa22c4727036992a022830205b844a21297f239e8d0226e8ec69e0805a145a15a96a968a5ae966a56f87d6747417700781767f984e67844177007807e1178d020c093de61881763b186aa7f89fda7699f0245d9fd632f8d451aad3de1399d6678185ee099898a77f8f9630d84631d88671117c45e76984f27f7445f13a84e67824177007986264a81761179fe27699f0235784f209785ee7f795da7f58ca2118445f11792e605d801e61883021399d6617b9dfe3e5962a5ae8516402a5aa59a95be1f199a9117c176618992a3af95da1179fe27699fd67c08d5e328825e17b846319c881a431445f64a8ebe007807e0c0816e1399dfe3e5845e0ab81d5117cd02008809a6cb84c275fa7c61cd9df61d386ce5924177007807e618830264a829618793de3af93a6193962901fd89213984ce76e401f00786aa826a09e7768e6201f854a05d845e3b1a09223e8725117c54a64a93260c0417764a808a0c082a6933407f1aaa09a8278e627ec8ca6357801e776992a24e89ba3b1a092222891236991ee67b846220b845e823807e1af89422579f5e1c9992a022a09a3989c6e71c830211280d205da08a2f28f9600596b9222e09a8278e627ec992a222a096212a08e2469805222e09a8278e623298ce6222a08e35691da75b8e5e828887e3344d5b826a09e3988ca647197bd24ed92a00786aa776808a826a09e3988d5e7ec830205b82aa0758ca6244894e369970a82348fb15295e664a46ab1aa98c9224c08a616488b22297ed206d1c636846ab618992a206891225386aa84d9fe641da11632984621dcd1f642246ab64a801e0c086aa15287724c99da5))) (q (q (ReplayFast.packedGroup 6 0x5b9dbe56181d69148022022a08e1329dda47e8896575415343484d23b38a5a2908a6629c813e826a0960079126466a1ba823969224a9ea602781de70d81d6152a03205490d617187d29e2a96242b86de7d7a0a27738c9277650d758c809e36990d607551270c0992a03395f21b79d99395cb5a44544d300784d23ad9baa42782ba007813e1348e262959dbe48d9125134c01e04f90d282691de0c0992a7ec8e56188816e57ca006134842610a9dda022814a85d81d5477ceb68248cee85d8b0e823891a5a44e57007813e4348eb68ab8cf60c0992a3618e56477a1762d9842a8628866a6c51df8e6a08ea0f91db2faa1713a1e0963a196b5459caa60b350d3459801e04f90d282696b63a18e5e8255167007830204f9fb264a90d282697225ad8e863a4a09682491661888e3e80182ae2a088d257c91d71349dd9448ce8682550d300790d244851775939ea5448d17604f909e0079722388870a57c963246696f263b9121466ccc2335a0968288f665af517700790d2459c13e0078a565c89dbe63b912757c9632448e0061249665435e0320599f1217fa089434ce265c850bb3d9982d429c2627c443870e983862ca509f110844a0c0509b36186268628e41422c6625ad4a570c08d86295414700d802605150134e795a5341ceb6439a6c224e413f0078d0604f8e5e37f96b504fc13e10a813e341801e5c895f23899632191871e4b949271fd82cd1c7dbb211084221e0847242546ab6ec8442a2e82bb330878104fcd06007908a4048e2a387841e57c93ae04f8572188862620685ba3ad8cc233b98da9b09f4e8aba78a85d86ee37c82ce1c786aa56d81fa5a1413f341801e422901257c93ae1968e1e17184260ae8ece2998a5a3078c2204fa1ba445a83e534810678042bb027a9624228cc233b909a613a78a8b0862a43f89260ae509b0278eb633b8ce685d9e5607550972dd875d404d01257c508b5c895f2389901358c8fdf19393ad24ecd1a24e4fdb3018c1e296a635341c01e0c08fda40495f234186223cb807e9db9089341d92a0c0816e3618a568fc9dbe34198ee86a807e0a98fde3cb807e0758d520e890fe861508b39c96b5404cfda0078302361844a64a8e263888a561c29dbe1e098ee57c8ff33cb807e3f9cd3e0e882a60524fe32fb83213f6c01e0c08d865c88fda5ad8dfe39c8cf65888e428628d513f6d72264a830205b801e57c8fda1888f2e01f842a02283ae8aa81d53f6d72210a801e64a83025c895f205b8d863f68ece3f28e563f781d685d8bea8e6a1713f7c02202284c201f4fdb2968a6629086de033807e57c4fcf112895d3cbcf2e13384de7f74f2f7e484ea8084f03807891a8064ef315285393a0c2667c184ce7c04e733a58eaa8484e6760a991e193949d397ccc28824dff3a58ea284b4df37b382567ca4de7304aa21369c59e946495f388895d367e39625f4d8b8fc9255206c8860958819221ded61379e81206df321379f050aece5a3ad8cee221887e206866a09d90ca8429f7e84a9dce0ae4b6fa5f8b6e1d745d31749f0e1729f05174c5d23a04d5b75985d27724d1b09d826a7b44cef33d8cc23534ce762d9e060999d6522cc78a3bc86b9033cd86343950d007c0ce826a09e398801e5ad4843024997d1fbc92a248a08e605a091007c01e3af8cc23b184422108a5a28b87ed210cebe3b180ce826801e605a08e2109ea624a9691210d5da020e08e330a78a7d78082328809e439a9621bba0a2210a079128ccf212840cf03388b12cdd33e2be9c41033c01e3af8cc20338ec628b8a5a11087ef1c287ed03ac17a038c23a03880e9230cfb65e340cf03388c1260e2829ef48bb346a4c5033d8625ad801e033a6c23b182b22348ae9033c8b2033801e3b1955a29c88b9003c00e6c448bb33084421fbc7825c8471f1c78aa66fd471f7e09e4e24a9f790a5c71e80a85de7ce40cf61880ce0a588ba3b196b50a5c0ce21f829615c9862277834e0078cc20a59862110898235193e634087ed260cec62998a3a4e8895f1c287810d3d86216e826a4f79ede7b69e8235785e29998cf2427834e7b240cf0078cc29e2a1ba0a584423548d4e8dd8ec63188c6633f8d02033895e29d9b0e523a50230d8b361369381257ca421e08cd21fb9d4a7839e0224a947251e8fb652047ef1369e82809a01a24a9399033e1ba61880ce2608a763019b0e940895e7529e0e7849e0275f9e16357892a01e8aa636740cf1fb9d4a7839e1223e9e0276e8d5e32895fe47f80cd334d3ea4fc8fb64f84c3780ba01a2a99f512cde83a7804b0f90f88ba8ab49df7529e0e78488fa78089a6357892a3289135257c26a6c49ece7939ee2002936d250dd4a783892a780493b75282720af47ef09a9ede7b697e27a045bb1fb9d4a0959d6515cc5ba15c48fba809d491fbc25e09a9e390d4c26a784429761888fa0a598620078b9216783520aa828e3b180621fb43530a5801e2e4a6c2082859e330809e6188442075a6561b7804601888d2) (ReplayFast.packedGroup 6 0x4278fca3b19f4ea0a813e100da2a68893323eda8b268b43c300682a6034439b034834600642c70ac8ecd006c0d20938e5a35f801a15c82c613784da7839e0a23e92e6108871e85b822619c9a9278590c69768c9e4718ea636c8a6260589410b1cd7e0348e5a006909e8269dda7a984e28258cc20b1803202b8782a0a87ee68a9a223ed9a2d0b1e08a330994212086ee1d3871e81e871a63f4227a5887061be80ae1d7a22ea528f261d28a6e2d79ae1037e09a8288c9e3308436396909e65084821bb854a81ea8b23b6a09e5ef8cf2357a225034c0de809839a0b19dba636a02e02480d6801909e00783c23b3a0223d9935e529864e64980fe0e8842e00e80d205282262068a52a7743c36368cc29b083ae9e28aea23488c63c08c362b084010b1c0de801839a2248143330a78a801a026396909e0509942120a9621bba0120b09e8209a96e649b87810b0e02e327854a7d4859e800a15e47982c2442877a8054143801909e00c809e7a0826a36240df0e681420b1857203784de0f08ece3af89b22069f325b985de389942d0f0c57202480d603e909e0078cc22e4a6c208298da0eba78a2ba86ee1d6874e23488c622d813a43f8ec625c813e2b08042361a1ee0b38bf2a42a8b21fd96e650e8b2a37c8e2a3baa18e2f283b20f08aa68d8956d0f0dee20959f3d037c01e7a980de8258ece636a0a23d994a60669a2a29486e5037e09a3968cc22e480de1528fca8249f4e3538922823887e328895a26942c7050839a0b183c2024909e5cc8cc2439859e6368aea1bb875a234a37e43f8ec601085d2a2c843318b9a910b1c2c60f0cece03f83a26bc912d0b1e09a33090e6636a78a2ba86ee8289f5e23488c681ea092823891aa8941430e68e5a427801a05084de13688fa7839e0a330a78a75fa16e0b19e1632783c202b9e02250895a24543c377f8cc29e299421bb875a1d39df610b871a0f0943e4c398c608885b90b1ccc2396a9621c18ee288ba94a02b8fa621f96e634189dd050ce5a006909e007a09a7769ea6138a096330a08a050803202b878282396e6328819609b810e82489a63ad885247c97bd050c4e282599421bb875a1d3a07a1c6943e0419545006c436027814213784da7839e0a5cc8cc2439a962152859e9e286be1bb9e167729d7e77d8c9e1728d6285782c63b691e686d82c2142868e006849631141430278436007a09a77684e2825973233090e61d6a962152859e9e286be1bba0a280c9f5e81e8c9e358a15e0b18eda47991ee0b092161a38f1212582f24a091cd037dc6e71c809233088d205281428dd80de0e1439b64a830205b839a80196d601f808a0758dae01f84323cb4daf64a839a801807e022909e80783a20cb8ff28df8dae7c1439b64a830205b8d7e02281d215281d69b1a7860e69fde10c9fb264a808a4279fda0e8832e3fca37e7c08daf0108266362c7825b9439b64a830205b808a07580d69b184ce71ba0960eb8cfa7d3a08e3628a520528d4e0e68cba3f89f5e459a0a1362d92a0c0816e02281d603583a20cb842e1048ba23e44d7f01f91d67ec4a3b28e991d326c75676f9e563944c932e7921d2c3cb9e9004a6b809a0225dfa02d20bca6a20b4a733439c4a130803676f8e5129aca6aa479a6d29acfb23ef9a75054e17a0544567343862a63b84c23d580f23e98bbe35f8565291d4a63ef949928ed9263ef9911266d42a3ef9421261c8fe9c6488b222a1327cc861683e4603547941a4da45ff36b9f0117dc6027844083020a112020898517cc5f617f9f0617c9f0d17fc60a17fa00117ddf2680585f6814413f020a12204f9ed9261c91e7b6488b22284ee7849d661859dfd222dfe67c086167f447d385ea9563ea46df32684ee2618999180ddca36b9d6505cc60205ca02a17ca065180e05284085fa80544d30628c0e96a8fae2bfa73507cc12a28ea9a105cc60e180a001054e9723ea413f247a111020e7e2248891a7b3401f04fa09a0548e8607c801e0548cc2434808285da20d020c15204fa09a3a1815204fa09a43481f2427801e3308172020a20e2c38a6a1b7a08d05cc1f204fa09a7a987ee5a440833308cf671b9c7202781d601381728a0a1462f9a43e020417302781d60598172a778cf671b9c721348f862f9a43e8238c1e1b7e0923a48889134ccc285fa20d07cd0d207c815204fa09a3a1a17635441f3054813e8268e860078cf613483023618152434813e826909e07c86de1c28e4a20c8cba32f9bee823a83e5ad8a6a2b546df05490d204fa09a291a0923a496b507cc01e33d815204fa09a5d0854a64a830205b9fb2075809a0289f5e07ca08d134c15204fa09a3a1813e05490d2007830233d9dd2426842a64aaa4a823a09a5d09586a0f44cb5ad96be3ec96c5054c01e0548e2638290d21348ece290870a2968a6629c813e826909e132919a86ea2c682386de7a9857224a8d8a5a1961e4e681fe7c446df3858a421c2a28229c9c6e0278fd9132ce16389a0960c0992a295a51a)) (q (ReplayFast.packedGroup 6 0x19292e61e08c320e8847217c8c9a1d74083389992a295808207c8f620e8842d02ec00242780d202e8eb60309baa0ae8eb66ea909e64a8a563f98ac9034c01a05580bb00080ba3b140c30069acd01bdc7271b8385000c01a000806e60a807337f9122826406f0008ece0069ace96897b601ca80a298808286e806e8069dba80888965fe406f0938ece396806e17785da0a89f2501be09a776a0968238c8e225806e43640830ab992901cc0720069ace388870a000a5a25ed8ece42793ee020a00676ea022097826a7c19e82898a5e6806912e1e0889602fc2ea5fe4083968808202185ca176a05285b8da609a9ec9021d09e825895e33590ba8284083388870a9688ece396909e64a8302295a51a76f854a1e0a16e322808217685ee8988242a628cde21ba441020e0967eca08a33a860a1b784a67c48f661c6a98a828886e81e4073000801a3af8071019c01a2bb40030068002809a0063a5982a006800276ea0268018e960208eb6807827602180664fb4087801a0265b581167e44083006800276e80820198141020e0268018e965b592e661581a501cc06a60a400300680022c4406b61880728264003006909e000808201a8eb602185720ad9afa1c79acd021ccc202790e6a5886ee021406b020806a0068ec60a8829618f97b5020c06a0008cc2006909e02080be3ad893a334925e1e040bf020857201a8e5a00680be0d393ed02fde0e78488fa1788cf2357866a4309dfe4688309020c002330a78a01a801a427809e439a9621bb875a02080874b8a8b26b340830069732167809e3308e5a4278ec6020808657681660758a522548d4e8dd92762b18cfe0b38b721fd8de610b408717486365ed40835cc854a16787f101ac002006a09a01a808602b809ea0a9ea61fb980901addda000801a01a8eb6824808602b809e02089727a9826e4f64087a5892e24b780de6b3406b02fa09a39682c1000ce5a0068122030824e00080be0218eb633d80d28489fe201aa0fe17686764328fee047887e223a39a84440d339681b27f485da0a7408764a8ec62989889000c24e0c08e5a7839da61df8ca619ea3b24328002021a1f2780845a32f9e123f39acd030c01a048992a0c0816e03480c20b18eb60d1a1210b1dfe201a801e3b1a136576a666844987e4248cb2152907a44c81de8f984662449f820bf9bd1030ce5a0b180c23ad839a06cc57e0b940c302f8e5a03092e641d81b27fb42c764a830205b8e5a07581d215282c63ad82e60e6dfda0d1c2764fb42e701a8ca69c7a3b241e8276431986a83d42c7152891264a8e5a3b195da19b9fe68459ffa9c7907a4319875034c01a048992a0c0816e3969e0e769877e32980d2075805e84f907a431986a77f40d300681221df9e0e0c089120348eb67818c2a759862685b97b5048ce5a8269dda02f81220b0e09e06ca089048d92a048a08a0a49f12182829f5ed81573899acd048e09a7ec8ca601a80be64a8e5a0078156028809a8239f5e82281b28278eb682495e2223885245090863fd84660bb812106ccd5e3e5860e12841578269fb2329992a0c0816e39681d6074891215287729c7411701aa3a1034dda63b1811678440c364a80a261e401b00681b2030a0060348f2e6368a69034c0c280981b20068d529db88c63c0a01a0348cc29b098da9e286ee80b9f52a89a011034e0263288d5221fa0063a596d67e480862568811030c1b2006801e034829e1378dfe84b84de3cb9a6a2f59352024843603e82c2221858a0b1824e10697820ed83a20cb959683e9f328d885da03081560b9979d0b1cf2e024949e19988190b0c2c20a9949d0b0cf2e024865a19392e6647859e0e8832e18b429f826a0969b198da5dfa0a1034c01a03481b2006992a0c0a78605b829e1339fe23a582a69db9fda35488d66ee808a07580d633e921a5279fea2ad82669e79f021d6832d0a7d92a0c0816e7eca09a329808a354a76e21f88c6824a08e3a48086246881221491f236c82a6089c54a07441b300681b28019dba01f88920898572805a0267a0858a3308e9676e8e5e351a02a3388d5e0d38f9617a846237e4227330a78a8098e960279732439a9621bb82c280441b30068d7e034813f06c84de1369e09034ccc24278e5e9e5a66220b4073398a09d006c0d208982c6089801a801a0260348e5a0d180923308b929b0854a1af98da04fa78a1bba02e7a09f52804829e01c8eda3f29f4e0e6429f0938e5a0a78eb63a29f060a5a01a055867201e892a3ff4227006a0060349dba01f8892019ccc29e29f520078e5a809813e7a0a00616292e61088226019946e48aa01a24a99520bb956d019e02680ba0067a0858a4b9857276e9f520198cc242786be11b86ee8048eda0e68e8a3b1a01e3a98922228a2da25d84010e6e02e8068c3624a913904fccc29e2809e5cc90e616781caa58854a1af86ee800a02e8048d623278eda36891ee4858f122a7a21a30d401b034801a0b1839a006a6c21bb8cc263680d20f082b2) (ReplayFast.packedGroup 6 0x5c9a91081c13e8db9dba09aa00505dc93a7769ea609ba091054dede7a09e8e58f9d49030c0c280140f333384423728dba8b180f23e889aa8a0886a29d412b17c8a39046c99a50940f38b188b9030e032827963e776407f01f863205c97b502ec5f25ed407f0f7800a0a983de002808a01f80020358632007800a9e18c6a5b4a76e02e8cfe01aa0466cd9c6e73989c62b840bb5b48d522358cf901fc3de00282a60f7800a18c808a01f816604aa9a228981d501fc0020f7800a0078eba18c807e02280d601a89ba32d85f250b8e82062801e002a7868279f1226283ae38ba2fa4bb878101fd6e66a4864e01ce00680c85fa827406b8248536807401f3cba0069b1a095002cd7e01fa005000c00200780c2002806a01c8d0e3308d45002c0c2000811a0028c0e111811603ca5aa187817606295823eb80169988afe2c984729e68036054400b0308572046800a093801e00084462bb84220a982920ab959607c8d0e1598e5e38c8e3e23a8cda2389a0a04480ba0b141f318e84d106cd8ee01841a7827a0327c4a0922628205030d92a0c0800a0078002030811905dc6223ea40c3111811603ca5aa1878b123eb8faa6ba95820a982ae2bf8d128a087be020400b000800a15c811a030811703ca17a96a9209030c002002857264a811a045801e030411701a80f31888a71030d49e187812203680fd018c062412400b00780020458d0e18a817663b899213080f203b80c289c8f568cc842e2bc8009030c0020458d0e05d84c244b801e06c894e244815615282c29e0862a069807239980c105dc002045862a343801e11186220c080ce0468e3238f8e5e23a807252781761d5a27210b41773368e5e027862a6ba9986055912e15284722448b6e0308a82339411700780020458143134882d045c1160478002046a5aa3eb863a344a871046c01e20b411701a801e000811a0508116058c0da07ca37d050c11a00780020a59235046c3020078002187803a20b41170209829033c3a294240831179fb277684ee825403b402834e3ea401f000803a34380820078572188a782188862a29c82b629280cd007c082093803a396801e000844618a8142027a962a2e82a60ab86aa3309732439a78a152859e07286be1d386ee6ba98ee6618cee1718e1202d8ed2045a43e2a7811a19c90ca430921686d81627cd9f0e7c99f221de91d1058c162818876a9c44163058a06a3278f11046c78e80ca07a822877a86f411721f82c623781162d786720b390ca4309f763fba1b604681767bd411b0be82f204641777d6a75e7e041177708115050cd0e0c086227128a7229584c20338a4a9c6873622840c30309dd9020c00200e8d0e18a808215c862271284c200d80ee394a3da9034083000803a18a80823b381763438e5a047830a9e084c212f815644b854a244894e1d5814210b80c289c825d0c2c176027800200e862a1118e2a1c2830a12b87421d583c610b430b000803a05d811e389862a0208ece3969986036815644b854a244894e05080c2097dace5b9825e1c9408305d800200e862a020862204785be29c8385020c176000803a18a8eb639685725cc90e6152874e63b998639e8e2644b96e62448ce6020814105dc00200e992a0c081763b3862234384c229c912e28b80cd05dceb6188a73a29c912e26180cd00ec0023af8ec6340803a330830a05d8a6e353430b4f790b215c874e43941770008ebe3b1803a0c28cc205d82e6047838704896e505dcebe00e8cc20008d023b18572439874e6cb8d4e294912d050ddda7838176501814100ecec664a82ae0c08ebe00093de00ea17a96a920a5e4883a0d3c6c210b403b3af80020c093de00e81ef6b396e66a4864e8279f12185a08900ecebe00083024f7958264a8d023b1801e111803a34f8a52077912e1479b2e32187560b687422a5842e30488ad00ec3024f7958264a816e5fc95da27384468039ace5b9834e943803a12b87561d0842e0f1a2f6073854100ed92a0c0816e4f79ace5b9834e3408d4e32e8c520639b2e3d7803a03b815615285161ae81ee04381060e1842e1d683be65243873048416104875e0ec8bba1c4985e0b88b2e48f976907bc30264a9dda07b9da50d3cd023538cba063912e075a1ee6cb809a1d387561cd87421b4842e1048ba20ec8ac60fb82ce4159b82453995e65388a664f43473398082776430b234809287742e74f7958211187810b1ddda3569dda42a81750b0cd0e0aeca72774429f6aa829796a882d07cc7569de41b334384c2159898639341a79278e4e861a20d055c022a8e414336a8c2e36c412316e9175047c16e167a535045e09a824a08e80c8ca25788d6244d40df2d08f1d034c2ce2fc991a2f240c3826a032825a08e3238d6260740bb1d89dd9020d0a68244067177a1e2288401b0eb80d633e4003020800200680ba01c806502ee76e2bb8e722b5a099021c296114408300080ba3b382b200080ba3b38ebe030909e00680823898e221c297b64fb8086)))) (q (q (q (ReplayFast.packedGroup 6 0x1f806228e407f030800200f85aa0028d0e9e0807e0208b11030c00200f882e030a17a6b740c300085aa04a80962c440bb24980d1025c2a6020407f34396d101ccc5e378406b0c084f203c9d49019c072823403f01a800a00f84d201f806a000800a00f80663b2807602e9a926b382b222240770189a91019cd023ae96a500fc0764b9807e01a800a00080963b28a6203083de79b8d7a3788cca0ac803e020806660281a257c40c333383f21208de21d3802231784c5025cd0232d8eba0ad863a2e48e7a42d809636487428da8d4d01dc07e01a958200284460008dc61e0807e01a800a00080763b29ace03082b202040c3168863901dcdca36e8dc6396958209384463408eba32182b618e8a962128e7a42d86da1d08d4e21f88d622d8b2a6ef9cea6ce9b167329cc201d898a2478cb21e4407f01a800a01f814102ecd7a1688cce47a407f01a95820028446000882e96a88323128cce32d8b1213180da020407384384ea7f5406b0028002343806a3ac82b6036a78213186220f78cce024874e121406b00280720f78d0e000806a0b0a1861088a3289182b501ccd0e18882b901ac0020c983dd019dea678e9d4a5e19edd00fc1827b3401f7f985fe7e7401b7699d7e1b39df5002c002002807e0068e2638880ba01a801e00f8dc6370899500fc07e002801a3888e2600780023ac80ba00f9baa3858d6e997401f00280020068eae097801e01f8e2601a9ac202e8e223ac8e5a17c93ce5ec97ae27ca0927cba11e4178066807406b02e807e002801a3888e2601c825e0f7899e000800a006825e3ab801e3ac806a0b1407300680020028eb23ab80c201c82c74fb80bb01f800a0068e260008eae0be82c616a9ac20a3801e02e42c70be801a01f80020028eb26ea8e2635b842209783de112830a0b1853a051a3f22bf8b1e9f2a2c50c2c3de1128eb26ea8dc61e0425f000800a0068eb201f9baa09742fb0be829201f800a0068e2600082fa6b08eae01c80b90bec002002801a01f8eb26ea82b609783de1129afa4958dc62b2425f11082073338781072c06a234812104acd6e1dd81ca8a9411b38f870a1128831021c5a6097401b00280020c2801a71a80860be401b04a830a006800a0008cce16a8fd271a811a05c80860308aee024885e081412b04a800a0008b1271a801d04ac30a00680020029c6a021812a2bb829a01c434f35283d5046c5f201a81190c2c01a000800a0c28b12007807204a83a25e6412b3f481290c9cd6e3338dd10c2cd6e33d8d4239289ae8618775006c07e000800a38f8e3a00682c335b844233388e9021c0863aa8e9e82540878248ea2847407f021882d01ac07e01a82c1081c01ea5a8071021c30a000800a3ab9ace01c829a081800200280863ab9ace00785a201c8092a4c885e0c24087000800a3ab85aa021430b00082060c285a217c8431081c002081a6ba0c2c0020028eae021430381785567b542db3db96e9081c0020028eae081418b83d9eca247a0f104fc7fe20093fd01fc13e78e401b2c496d2007400b006800a0008d7a85ea34a0b685a2062807e0bec01e2bb418b0b6801a000800a1128cb606242db006800235e800a85ea34a1688dc60b689ba3ae801e4b842db112a6610b1c38293ca70d0b0df12096a09104fdea60999ed1002c00a006800204f85a23338482024820701c9acd061c03645f4183823857a7f5413f00280870079acd002c002006800a0218fd200086da1688eba16a80c25b9a38605ea70e9b89d5e1bb971660f4087006800200285a232d82c5002c00a20b406b09c82567cb400b002806a0a6863e0219a9101ac00a000813e372884a00685a63ae9ace5b982c201aa9be2478272827a08a3e59a2d04fc30210883020008eba006813e002830a10681820618046009803611289ba0be92e60818d9232d8d7a05188b623588c6a429bea9b983262e7834e2ca82da3bb875d0d3c36a8d2873a1e5430b59683810c0d2e6002801a38d9ace5b9972206582c10bec00232d801a0b1cd7a37842c37a99e821339e5d097c16e8b342076ee9c6e15e9b11030c0c2081a0923469e05081c26e09c9dd904fdac20a4863d002c00a6b340c37a98d1a752407f081825d01cc13e030a005006c07e01c86320068a3a0a685f101cc6320068a3a05c8072195864ea64425f8278e6e825407f097807e3e382c2030801a2c442c3801a0328279dda825813e39b963d081ce7e3a8a131030c13e030407f006807e09780023338442062e7969984173291949d054c3527b740f31559dc9030c89276e401b097807e1108002333801a5568781006c00201f825e030801a3b28092333844212081523a680f29778709054d5821e0401b024818a3038cce1108eba2e489ba36ea2c63e8801a8a040c30b0825e18c8f8e39682c60818152030817209a9dca15587f105cc63205c942d081c13e081a02a800a006175942d0b1c25e000807e33384423ae89ba1e042c300085aa01f42977939ece2a99ee1097c632) (ReplayFast.packedGroup 6 0x45299bd097d23a60b42573ed959d092cb569ea420b27898a6a1fa38d081df6682f8aa683541f327c8e0507bc83a0738b9e6f641e3a5e96ad073ce261ed80c1072c21e96c40c3389883a05388322e780c1069e40a38987b5067cb5e20a418b3708a522088d3e4bd41833ef959d05dc41e57140f330096a2533969a59e8a8a2f68b3e0cf880a03c41639a087d1056c10e22741535a793ae59f9842534414320e8b9e8b0412b8ab82cd045c3b65b740ff06793ad03cc8f621689d2463915624b40db3e59df1034c36e04197a9033c2ee62c40bb0ed8add02dc85a2d38c020d28f3e2e099dd02cc686652409756795a23ec9595024da423ec9a4d021cfb25e340830d08f3e3fa407f73f945e27d9e2d01dc1962b3406f07380b101ad5521f594dd019cf3e1cc4063099827274e401f09b9e35006c1963db400f00381060439561003d4620449375002d7f653f400754197fd000c00a0078002001801a87d8c4a6aa862a039829a0e4840e00381621d587360f78c32052824a5d58a261e5a2da2288bb6502a1e9003cd123458c4a16a80922c688429a9a1de03583a601b820a003a389006c006002801e18780e60a680fe03383dd001c00a007862a0398062001a1f66aaa73a96a8eca0a887561d39a925b99ace91b864e0214007018800a007862a1118002187806616a829201a84b29f1a0e21d187561cd87425b99ace0208af632d8d4e0019dda80ca08a827a07a0418f961de9555001ceba26e82925b98716059865a4b98dca41f8a9622a81d6026800609d84e67f640077699e127729dfe0069e0277d8cb2359800501ac01e002806600085aa0398446a1c9b2e3128c6602088326b34067002801e18785c6018862a00083de01a871612ca7c61d187561d387366b383f2152807601f96e605d8eba019407f002801e18a85c618780760f780029a9803233384460fc8dba321805e152946e9e28e5a09382a23b29722353887e01f407780ca08a7a9a09e81e815a359807501fc67243290c2773a1b644791a20258f262a780b602e807e7b740bb3e587ea5138816815877a83740b783c818a20340973bd8b9e2b182ce7dd829601f8f964cd849e1fa407f819a0e61de91e101ac002007800a18783de33385c6018862a0398446a1c9b2e3198eca20c82a26b396e601f875a1c1808601a8065021ddda825a0a20418f665674067054806609a84f27b5407f0a8a8723449aea333a78a039a46e1d783f29a9946e4d1a8de0ea838a1058dca00a878e0f58baa2b0823a26880b9019de0a7529dca77f815a3e58439018c00a007862a0398002019806216a882e2c4a5aa6cb8081019c00a007862a0a74063002801e18a8446000861e0f78cce20ba5aa20c8c66a1c403f2f4947d00ec02a0269101007c00a00f803a9e08d0e9de801e96a81ed00fc06600e8002018807e000801e00e806600f8086002403f6a4803e5b94063019803a0028a3a20b811601840733128071021c116018942d01fc1220d19ac23ae806201f97b5019c03a007800a111800234398ee130804271a80660218eb20d193ee0208cce5bc408705c807e2c4406735b8e465b98eb20d1403f0489ac2018403b00f801e002800202d8142036803a8df80f23b28956021863900ec00a05080da02d803e00780020348eca06083de35e83a20529e5604ea35621fa2fa29488ce22f890e00a805e00e83de35e9ace5b9809604a8066069a0967ec8c9607884c69e68c4a0da8de22c0854a07241e31d09801072c4c61d7a79a31886be0da8f8a11a840a2f290862fc88522a78815069c1a613a9e5e0959f01069ded60959f31060c842024875a9a9414302d803e002800205085aa0209ace389a4f244481f1050c0b600f801e002844600081225b993ee3898082560820502dc01e002882e02d80ce034803904ac52a71b40f31d59985034c0da18899860f7875621040c32bf82d502dc01e000817220b8346048895696c8a7d025dcd271c84ea6ef407f04885aa020403f000803e3ab95823ae8cb60028d020078d4e01f96e607283463d3863901fc2e607c40773e5851100fc0020028d025b4401f000803e16a807e025801e6b0806201d8eca0aa80825ed4077007809601f8e6a00284460008d0232d9236260809600f80020079ac201d401f025807e00f80c2025807e39a803e00284460008d0232d801e9f1a2826cb8fa200880363d2907e48b81e1007c00232d800a3408d4e025807e39a803e111801e12b863a35e91121698de21799e25007c07e6b3800232d800a3408d4e3ae8d1e171809639a8e5a00f85aa063824e1119aea6cb8e7a02d8af600784225c890de36d8962259894648b88de2bf8b2e2d782ce2f7863a444a2b21d783b22b983ee3be905659091aa567954a3da40c30ab8ec9007c54a16981a619c90c286d85f6139801d025c07e39a800200f85aa00284463438eae02598ee9e084c20209ace5bc8dc637090dd025c07e0008eae00f85aa38980966b3407f000803e0309ac2)) (q (ReplayFast.packedGroup 6 0x8e7993662fa42a41990f6184440365c992666b82fe1ea87c269143ff305830207c43ef01e82ce06083ee005a39e0ff972e43a973d0ffc1825e243ef06081b3230978901ec75a0ff83760b38182305807a10b82ce2cc81823059bb21d3829e4b9a84a06c83ee90a87c63cf90666b58b7e43d89ce49f95028bf8c3e38988323718ec50fbe84a551a1c63db924e201891e0fb41b30ee959e66b82f290a87c6418a5d630e81b268a407b305829e9b5807a6a1a2de3c180c61d3826d0ffc3760b3875a06093c60ee8182305874e0a792e6537973e8728342493903a8718806414a0eaa84891e5d843ef83a99910f8d98e03799910ddc3761a243d706097490ddc3460dd80168e782ce06a85460ae82fe1eaa4d90f1cfbe0f185460ae83e656743c7060972a536a67a5ce43bf551a2f264d43af060972e0ff94dd0ddc68a1d682ce1d381aa0aea42a1f190668a4837687295950ddcfbe2df959d06ac1821d9415f1d399a901ec7d63dc83ba2cc8a8a2f58bf60bc989a0cf8c3a4189066975905286791928a4aa122aa815e0dd807a22381aa4009dce2ab8caa204406f373a3ea01b43a7612a43907fc9f207f864e381439b10185c1060c41606042bb0ae99a90dacbd62858a7a483430f305a1bd0a1c0024b987b21eb9939060c0be425818109ccafe3d28f0d060c0be060875d09bc26e66c41830d181820c382ee0ef841a30583ae0a198969c2827246da2920cd9acd09ccbd68e3850227c82720d4cfb669242878bd81ea0d88c166b382ee0f28c160418336193903a4108352414a19e40883a60a192e627389f2a2180024f4836a7228fb660e9a4e0e69a2d0dad35e68a9a4a372950a0da82cd0efc182106830e0eb83b32f58c160ef83b296143bf2f58c1667583b30ee87aa1469acd0ebcc165b9430f02f81f10b2d07e0c3418302f81820b2a6d6005883a56543a71ec83e10b2c1820b2841a02fa6d6005a39e3e98faa5658f4a38894f61aca4410d3ca8e24242cb55482ca30583031ea80010b2c0be54c427b0ac88d9095c7b200041f393b997106cc9ce3728369069e0ea2078ab1062c1b217c40bf0d3818a02f841a0c08bd607c82561d3827a0b2834278881a660d92da5fe883234f9759069e48a4fe89ce27c82722de81a6a34427309c9a110b2c41a0c097da66c83c604181ce2de979211c8dc60b382ca07a85c20638a4d09ed4aa0eb943e38981ce37183420b38ec6273a1c5095c41a1d38bd609e41f30d3818a02f841a0c095024de825656883a638981ce11c8dc65e482ce170a5a23b181ea0638d3e27395660438a4d02fc3b20d3818a3048bd630583be0f2874ea2181f210683d64fb98364b897da3df838a8fc8f6285e87820d08b0a05f9e2202f43d72f5874e10683ee3058402041864e0f5a4420e28f6285e86f20b38e220bc8c3275e43d7041864e0d48bd666c9a2e0d083d60ba9e22684440352a94a650fa4420e28f3e0d0849219f82ce8ada5161cb43ef50b97b6631992e922a17a27ca7fd07cd5a254b95020e9959e10684723718b463d8a17a4de85c207a8e22193818e07c95790efc3b20d3818a0a883a60a8841a1d383ae0ef83c60f598364b892da1e043d72f581061938352124957e922904227390a213d8d1e3b38dca68b932e4cc87810f1d30a4c3878266c43bf4be92f21e0992d0ebd4aa49b926a1e043a7568927e4a187810a8cc4e11c8dc66f1426b63b92363af418b4b983a60d3818a1068bd609a874e46295a260d94aa66ca48a27389f22c89a4d09ac34e062841a2f58c161d3826a0a843a7062874e0d3841a2f5825609ecfb666b982e529a48a27389f22c89a4909ac3a651197e609a9981062d2e60ec874e0d3818a46282790eadeae58183be41b427b2f595a260d992e66c8b4a191841a52a81960ea8106545a48a4fe9a1241089f268b9022693a88a09e418b30583c610683ae0e993164c698d65f99982511878219181960ea81890f1cc160a799d90f0d6060efc5762a99e650ecc74e0958b4a3ed841a66b9926529902660b418b66d818a4fe99b90ebd2e60a8c2a20004353a6aa6b20d443ab140a6b2a0943a7305829d0e6d50a0b3438ba21a4428fca17a1bd86f22bf895e2af8ac2371819e61b438763497a247098c10dae19e414aa125b38aa90d4ca0a9aa434f0d1834e565836aa7c835269e83ca92899aa3cf8342910867e647982a490872e43e904655f841a527436b0d395962f599d21d39a7a60a99aa0d08386106949e4fe83690e1d9aa60a991e490841a1f0949e019a51655f436b9229e2268989f268288626904353467a77d0d3c34e287874e060a25646da2920ae957ea64434f305841a05c4347305882d034c24e034432705a834d0c7cbe639543131888d9d0a3c28e5de430b25897d10c0cc820c742fb0c783110b9c4e243642d73bf8ed50b1cf9e3f142c332e8d4d0aecfbe66b422308c870a08842ab0638dbe17042a31eb95510a7c7ae00042738609a4d09bcfb666b426b4fea48a66e89f2) (ReplayFast.packedGroup 6 0x69081a673c924228e436768a9a7a5678a06895430f0608766305830e2dd882d0c3c7520c383021d3833b3ef959686585450c3da7a3ee9a860c387522dd430f0c09a7a0149a2a281959e628874e65c4303014807a060974a4c6931666e99d62d1868a0c099823ed834a67680c263587da5c080de27599b624199bd0c0c3022dd830d0c0d9d6060974a0ed93164c6807a1a2874e6608fb63cf99da03083650a1cb7606c413365483e655b40530f183fe0ed805204c8016675868a8e7883a0ce4133014830d031c33e4ba40530ff83c6031807a2fb81820fe80523e38c0e005883a503a39e04c837665c99361438b466529702a3089f2655413301e8bd610d82e278683028548409014c3fa0ff83c6031807a305828607c8dca0eca6d604c80521004133901813231f8ab50fec3fe0f180c601e8bd60d18016151a39e1ea82ba1f1a15290a834a51483fa46b82e224040532f5a42a01494523dc91ae4839a11102d98e14398c5100c75609b43ff060974a0f180c601e81822f5972e4b481b25e2876600581ce8e78b465c7973e10287c21a08c1a46b90ee1c896e90f1c75a07280c50c0c07a6839a8614381ce64941aba53959d069da0a3ef9a0d031c18206980c64f1944650d81aa005a39e50fa15252941ab30596e6031c42203141a71d680c72f580c6069830206a94464de943627683e652a8b7650f41ab3058286372807a29881a90c0cc1606980c605c868a0c080168e785460f182ba0f995950c0cbd6305a92aa4987aa27698a25b89a8227b8a121f3a922a4fa29e5c641a703183b601e8c16069830249b874e4fb943e52996e63cf81ce44343030ed807a30583024b9829e4c6830e67581ce1d383390c0ca6237281ab83a8ece3f2881e8e641a70318c161a2817201e874ea1282ba90a87c6419a2920698fbe565a3d20b89e1a682824aa6441a72fb9a7a5678c3a27b8a12692830268340c706092ce4f192d201e818203181aa06980c206c43774c1997607398bd0c0cb5e2078a3d01ec07a0b38b3206083fe1af82fe0dd830210083b693e844693c845209b834a10e9c966c68a1627c87e20d49a2e7419a1110ec34a2cc82fe0eda4fa2a281823c296ca68aa55e091a72a6d2885610e8351111c1820b3807a0ff86be0bf83760c084023c9824e114844685e8dea3889162090a41a69298fa6658f0a7d044472cc82fe0eda4fa305826e6a4834a5c087da07d9c7e28589f26c6906a0d48f0a42f8445114c18201e824e305a40d100e9da72581b227ca17a38897650c0c3760b383fe0bf86be01e8b320608bd60c0801620ea39e114843610044531afa9da61c97490c0c3fe30583020c3443b273a70110ddb6e1ea904e13f945290a98c50ddc3fe1af807a0b38c1606a837620b801676fa17a0ae8dea458843628eaa0a11444370d286be2cc97021f68a1e9e79b190ffc07a0b38b32060843a0ff84365cb845a64d843262fa4f207c443307d9c7e5c087da5c1906a28589f265490be652995628984325f3445b76f81f1114c692690444768a9a0e2898dea1869acd10ec07a0b38b3206083fe64e972e10d81f2005a39e20e99361ba98be5c1a72a1439952655a8c2652443715183ff1d683fd0d4c352693443337a8619104da0e3ed9a11102d2ce4b48a1627c975e24197650ffc07a072c24e0609291031c18230592e60a7974901ec1ca031807a0b38c1695683fe0ed840a0bf9a525b9817245e9dbe93c945250fa28650b440b03181ca50d43ff06093c5072c4220b3807a072840a0ff84120318b966a1a3469b544130bf8b323e384329b5875609ba14e1f88f460d290666c684120fe44333ed8f8e305833ea7387e66a484321ec92e646e8f6e871924e2479a2910cc2fe2cc95350ffc422060807a0ff81b1104d0f6921440b031807a0d1840776fa691072c1ca108807a0ffddbe031875d072c1ca0319975072c0c63e381f1031c07a0608c1607280c64f183b65b99dbe93ca3f250f942e40693ed031c1ca01e82ce1d6840676fa4f26eca17a8fca8863858e0a3888afe2c78f363d2a2c632283fe0ed840aa12840e3db924e031a1c6063891e201999248ba829103d52e551a32e540440b0ed840a0bc9c2640d992692d99ad102d52a53fa32e55043ff0608bd60ff94de5ba97660d0924e086a1c6201975e273a8c9101c1829b581b20cfa2de1d3826e2df924e9578caa03141cb30581ca05c43ef510a28650c41cb01e82ce0fb875a0608bd607297821019dbe66a95960d282f28d9924e32a80c669e440706081ca5e08bd669f959a0bc833e1d399aa0318f0688741cb0608fbe1d984061d38346072959ea1291be692440706087663ef834676f99ae567a6d264943ff060973d0fbcc163e3882d0f5d7465d8420f693820e684407b0b3837601e83d60fb83fe005883a8e784032cc993a67599826358f0a0d287da6c643ff0b3807a0f5874e1d699d655499822e1a2dd0fbc30e01ec3ee01e83760b38b320ff801620ea39e10087ba005883a))) (q (q (ReplayFast.packedGroup 6 0x4ce835e3d8841a02a812e8fca9f23d48b1e2c28afe3ea92b6588822a8ba806e0c091f9037e3f23d28f523cd8b1e2bf8f7e3ea9dbe01180aaa2180de1458e3e38c8a1a544870a6c184721d6819e488818e0c2a60e0b382ae365a7ca04c95c203c968d04cc07a5dc8f6e56340df8fc8f4a3d48b1e2bf8f7e3ea9dbea21a7b20378132108875e06980c204d83220a682a60ac85ae170813e86a8dbe26f8b9a45141371c087061bba2da89d4133037a3f23d28f5276fa88604d83f641f842e0e5875a04c41372c480aa76f9a6e8fc8f3628e813605c40df3df9dbe9eca3f23cd80aa0ae875a06980de082807a5dc999e7dc990d082c20a57042bb76f875e1089dbe8fc8f3602a9a6e01e95ee09cd6624ea95c2505962d04dc2ba505876504bd82206095ed016cb5e4b1813604b835a01686a21d2420b59896b20a1962d07fd9260a19a79037d82201e95ed011c04e00d802601180dd02ae8863df8c0e02a827210583ca910933a4c4875e1bd86ee3eaa3f21068f6237a8b0a07a817e0cb895e3888dca0ba85c2063820a34781fe6098366526991268e834e6804367549937255d901e557434f193960d07fc18207f420b3b3894e33741ff0b38bce07f94b257595de5ea820907fc2ce2f38b3a4eb963207f969d0cbc2720f2a3f22c28f7e3ea80aa3038f6205f8f522c78afe106a4424c484161d786ee1bc903e4ce835ea7c92b6588822a8ba806e0c0832347e8b110c0caea0c0832d01bcf7e9e58cae01b80dd0c5c4921cb430320988d909cc0aa0b3a8863df827293c8516342989e1e383ce3eaa3f2a828e3273d88ea1d69b06063832207883020c3cf6e564430b44b99869f4427302a830a02a830e09c98250c3ddbe3dfa3f23d295123cd8b1e2bfa7b202a875e0c582cea21830e0fd87820e880020cea7f60d38d1e34b9d9a11d859ea5f82d65d4967266298de0f6a32d0d3cb3a3da922643b834e4e1972662ea2fe64c434f59795baa5396250cec07a59993ae571941658c430f76f830d0c8c07aa5e431702a84060c2c75a1d381a60c2830f8fc8f3607882de28e9f720c0430b2e2827301e95f102ac0aa105a4424c4875e1bd86f21bb841a8fc8afe2b0838aa7c85223df933a0f292b60d38051084d1fa2ba8b5ea1880522b040ab76f80a906dc21297a81b611da84502ac30a1d6827293c842202a42730c2875aa21830e0fd87828fc8c5237184220e5813398682728b69cf600a81320e6430f2c481e20b783025008a3904ce96204c430b1d781a62c481e28fc8f360b783027dc819e28e43031d997750b7c2ba66841a793c81a5030c0c235442871f684929be40875e080865e2425f1f996d907bcb4aa9741cf9129145014c1ce20f80a201441cf075839a332805104ccb6251baa3e2b0a2da0c58bb285040ab2d882de145a6121e380aa1bf8ee69c1a0ee2f08aba0f385ae258948902ae6122d8aa3e89d946e02aa41216b813216c41cb5f097ca65a8d2a65141a73df83f69eca3f285ea88640f8b262c78f523d295d210b907e11c85c20a482a645a419f145a5b6a0086f61bc86ee89d8ac616c85ae2d7830904cc962a7740dfa21a48d030cb5e32b8c4a0c892ca32b921a067405316b85c21498dd100fc03e06080de0c080c25cb87aa5e28b4601497620ee84220e993c5037c0c200f830206082860eb40c31d6818200f874e5cf978a4b492ce0149762069830201e8bd65378fb65e380c25c787c22d192d24b380de5628c1a5d989fa241975d037d1ae43b806612496e900fc1a60c0805201e803e04c81ca0d98b463ed81ce07b825e0c380de854837610c94350c3c42200f425f654a15266441cf66ca15265d41cb1d5803d04cc75a00f40df50f9602631403f069830201481822f5803e0378f8e2dd801620e83f607281ce2d18c1a04c825e56289fa85499566529302241413304c9991073d59e65ca67a66b41cb2f591ae46c9452414a42a0ef40df07c9b5e9b5403f0608c1610b874ea1283020378fb62d181a60ee805201e8c160a792e6072803e6ec81ce09787c690a8f3e6b5906610389ce27591aa8a490f68f4872a0ce82e219f8e223b18eca3479ca23be871289f8442a2b907e2e7a149097e84a2f5954663187ce48c89d6097403fa128fb62d183ba305826e96295a26b387c600fa32e6b584126a489d60c3433b63ea94e604430fa208351097d30a4c399b20f8890666541cb0c081a61d380de3ed805201e99924cb933268ba42a030906663990f6a539809037c1a60c080524d7935a68a959e2d2833e1d399ae1f1a42a0379ad641981ca68389d643d94a6692a88224199260979a85069c1821d9830e0c08052069833a0d9854685482b90d9c3020ee805268a99ae65ca42a1ea90624149cb610894a50cec33a0d941a71d6830e0c08052305a84a06983662d181720ae8fbe1f19a262829ad50d9da2a69e99ae5678a064a841a70c3a84a0c08052305882e0ae87c690a906651490f646b83662d18fbe6b59a2656589d627e8066) (ReplayFast.packedGroup 6 0x32805a109875e2a780ee0308b3e02a87021bba43e8b6878e8b085a2167814a09a810e04180be0bc9d8e75d9d8674f892a50e40ab0308b3e01680ca0148a9e03b84261d78126043810602a91fa03d80be0bc837240d903a514a19e2aa83d60cf83b68ee8a8607d98e502ac4be63b923612e8d123b2815a0088c2202a410f4eb93c60cf810e4938a6603da805043ca9e0cfa83a49340c301680ca0148a9e03b84261d7937a534952e19380c21c087061bba43e1e3859e04340c3016842603294de2a7937a54b81f619380521d7812603092366aa9f1e75884ee7bf410f7ab819a55b40c32a7805a109875e032805204991fa03d94d24de80ee0ed80c2193952d030d1fa866a3060439de20309571043d51e04387da54f412703b84262ba9e5653ca5c22998b6603da18a16b85c23b2852627f853103de8868b0928a34e8d3e2e8a2da1a7918503be1762968dca2fa884e3b18fca3609609014c0ca01684261d780520b380ee004817d03bc05a109875e01482ce032813204f81a604182f20dc903651480ee021833e0ed8b7e8ee825e2a198e503bc75e85d8bea0528d5203d91fa63b9aaa03b93427649d5a75e9d8239f8125069c05a1098095056c43e6ad41334de81324eb40530168c062d68be68ab98ae04d813a01495860f4948904ec94a46941330bc8b3e04c83b68c9903651483ee853943d04cc13a4ef40f71bb903222881321e340cb01684261d7a8863dfa3f29ec804640f8afe3cd8f523d280ca03d83f68aa878241f84721709586063a86a97082ce05682da540415b05681a60bc810675c9d7a1339d75069d4de0ed840d056d37a3db93c503dc0ca8fc8f522bf8f7e0118faa01684261d7820e71080f64fb815a06982ce2f981ce9ed831d069d6ea0cf83b62a19809056d4fa53594e2539919653b40f78fc8afe1d78f7e3ea8f520839c423d28b1e2c9903e011a7b2a2181ee8b58a360528d5203d91fa1c086ee11b87a207592fa0b5815a193819a8cf97ea4ca415b498925a0a19265032e3f23d28f523cd8b1e2bf805a109875e3df903e011a7b23eaa88606983f635aa2aa1e08e0a41f847256185c20e682cea1aa5c202880ca4048a6623740cb47ea90a4fd8eb61c4867e4eb815a56c8b3e041837e032903658690ee0c5965259541a757c805a109875e3df8faa8fc8f52083a7b206d81a63d28b1e2bf8046082810607b8c1e9fb8201083e1aa392878e35b916d080c14a35481c24229de907be8863099d8a2e68ba28b6a61246186ee86a89be53c81bf1ef91f906dd4b253294ba52b828652d41a74e0937e4e4938a0a193a5056d4ae53094be5318202056417f57c80862df809504fc0962cf80bd03bc4be12e9aea344a6ca03ba1b104ed3ca3ec93c104cc5a2167897903cd34608d40df31486b1035c64e194949102ac0aa47e9c160359dae04e406f145a35a18b8e2a08e405b01b805a3048416a2180de03c813217185164ce841a984878e2ed8f8204f87168bd83629c2a0e21a881ea088870a37a959252698261a59a3a69b82ee0cd903640e915e867aa1e8c49a0220b9a562d7a38a0b2413f01b80de69d99a23d1805a10595920d083ca04c841a5269826041934e145878e4ce8f829ad867e03ca8861d79a6e06786ee1a69c7a0b385ae06f90360bc912e43ba37e1cb9d7a1339d7104cc0f2037805aa2183ca105806e04c841a8bd83621d393460009592526982669b99124d3996219381060bb833640e9042414a19e408a3124f49a568bb9a2220b950a08f8c321ab9d7904cc132037805a105982669b991256499a248e834243e904672a837904cc0de01b9a75037c05a06080f1016c05a145813e5ab878e037813206786ee0b385ae063830e5dd41331e3875e1cd862e07a959269b97766588b5604c40df01b805a145813e5ab878e19f875a1d580de0b39a7669b977665899a23cea3120d287e28a2917904fc06e01680f201e80de06785161e3875e83886a21cd86a618b81ea04fa88620b8fb6384935e06d842d04fd78e56899762d281330cfa3ba0bba25d037c19e145878e984839612a405b01b80de01681326099a9269b977669d95922d58f3a0ed87e6a25a32e9e3996104cc05a5ab40c35518f46103405b01b9ace03c806e016874e030405b03c807a037806e1d7a88607c882e9b59a9206c82ee07b9c261f9903640ea29210b9362514905246d922a49ca3ba9cba25668b835207a818e27389fa38682b6684820e9e0805a4608f5903cc06e5c840df01b875603796ae6b39a9269b99a29519f725dd40df1d5806e5c89ace030da9206c826e0eda32e9628f466a140bf59993ae5b1963240994d102ae77a34c406f3df80aa0119dbe03784160f2a4424ce812e106835e1d786f61bc86ee01b838a030821101be3f20379dbe105875e91086ee0f28f7e4ce835e3d8841a02a812e3d28b0a3eaa886303817e01b8e2257482ea30c800e47e8eb603296be02f92fe525406f3df9dbe03784161d7903e91086ee1bc83ca)) (q (ReplayFast.packedGroup 6 0xa3ba176283976104cc01202f8046107924a043842604c9096035813604f810605099aa66b866201fa3364ed9995050c10601187c690aa16641982ce8a4a352049413fa12854a567959649f92865518d2619888321f1a0aa3128472354921a5b48cbe7ed887e85da0b682ba0a655b91ca62a41370ee8426492943e529937a1f18b562dfa5720b382e2049413351195525d299d604183b62d5a856a7b81ea96c99bd049c0d62d68be68ab98ae24f88ca1fe870620c813a01281cd043c04610780be00480e61d6810e04c83f60a881261e0413310781325e0973e5c794de4f1978a0d0849272aa4c2428904104cc132a1283ba107a47e41990f604d813e63199ae173954504fe84a91f906643da292301813e0b38a8e2d6a7360509caa07f41435678f3e103413f2a78b7e06a8c3d04dd42e50fa94e52941331f387c6631410f511974a66098d60ed87da0434127012802e110844a9ba81d637285b1043e392419a29243d810e0e195162b4a32d043d54ea539519039c0e201140bf02f8046004841e10996be4eb966e5b194d257180cb626833e90d40bf011801210780be10990961d3966e03580ca59892ae4aa93aa53395c25ac8832041866201f87c63128472777969a37b8192a3b40d71d38d6a050883a389814e1c28f761eda6622bf8f5241f84728aa8ebe17085b20e682c2026802a22c8711032d3ae534966603595c502fc04600480e61d380f2032966258b93aa12487c219380bd032c0f201180e61d6841e03240f3004966d039cb76038c4261d740d70d2a235032d6324eb94d217395c5011c01203280d603880d6032804600480f202a875a5b980e60ee9a766689a6e564a58a2ff87ca3dc8b56041951645c903640e90425dd90ee457924645480663e6848e37a863e07a823268ea30a68080f60b3a86287b8a0268840f72a28bde26392d503cc0d6032804603c875a10b8b7a1c2949a4d299a269b959268e88322d581063128c4e3148472545904245490228c29a0203d9a6a41fa90a96840f74d2866227da6aa0a282aa68840f301180d60328012005883a0b78172988aa0a3ea8e3a6729a6a6589a6e68e90ea1988d261a089f60b3a08281f921aa7840d75ab80cb004803e016801200f97220048046032875a00f842e2de96664eb96be4ac94d25a781e20be89f20b38bce92240cb032803e5c840cb00f801620e8281011c01201180ca03540e796199c5032c0ca038c74e02a40d700480465ab80cb00f805b4929721011c01201696ae01180aa0a880ca5b99a9219399a212480c202f40cb4d2934e1e040c31f7976d02fe00a48298ee6aaa03682c86067c5405b004803e011972203082a201680be504849259b87c23f7a009030c75e00583961058fa63cd8f4a09c833a9868b465a4963259993ae5c195c502fd2fa4a38781016d29a4a58781011c01202f804620b8a3a0b78492016941280240bf00f828102ac00201bd9ca1ea9961016d9ca64487c2668404703594221989909004c05a10a8012145878ea21805a01180c21d3869e1bb85ae16c80be0328012145878e03086ee16b805aa2180461d3869e16c80be059869a0388d6e01b822208c92125128e4101bc01203085161e386ee16b8046063819e0b380aa01b950257c8f6e02140c302a806e00485161e3805a1d7841e838873e1cd862e4d180c203982cd03bcba660c40e757c96ea60b95028d197cd01bc05a10a8012145878ea21805a01180aa01b874e1a6869e1bb85ae16c80be059828e03980e2032c41e03240e718aa119038c5164c7a35a512921212d406f02a804600485161e3805a1d7841e838873e1a9873618b81ea4d180c20b3806e0258b3e038808603b94a603996bd03bcfb296996b69e79059039c10616540e301496c501bc51618b9346a218e1201b8dc6008a5da37d971207540cb0598dca371912e420823a6cba52102fc63a02f8dc638440c33018a8e2d6a2ae26b80e102fc63a18b8d0e35b9aea6618e4286b912d02ac42601640470048516a21805a1078f7e342aa0a8b884268fc8faa011875e1c28f4a38c8a1a488830a6c14013004841e0164013016842a00440536a199768d1978d004c05a004874e1d5a2e2014950257c96ea5f3982e2fe8fd5014c0121d3805a01480aa02f8106030978a5cb971e0bb864e0cd903a410a19e408a3120b3a2ae273a26a9aa976628a9761030c1061d3805a0ed80ca65c80c262f40cb0ed82ee0cd903640e9452414a3ba8bb81f69069926639a34628a8129030c1f62d5a85502fc0aa01480124f1805a8b8874e0ed943652a942e52982ee1f99de502ac052004805a8b893ae571833e58c96c65e596bd014c05a004874e1d5a2e24de94de54b95a219381f61f99f16813824203c90fe02580e68c18e7612140130168426032805202a801202f82ce2f9a2ae8b08a4254093ee5ba981261097f902fd5f2310950102ac05201684261d78c0602a82ce2a38b5a2f9a2ae04da7368aaa2c2561814a3ae91f902ac052) (ReplayFast.packedGroup 6 0x8448aa684e422b5c999661f89931088e1227f6857e82441d79b59591074c01285ea4f2382853d033c1d207580cd00cc032998421b00c88ed06ec03206e421300c8355083c03248b420b00c8781080c032a3d41ff00c8e0d07dc0328ac41f300c950907bc03288441e300ca2c5076c03232140cf108842a56496ae07680ce10697760cf81e29678b7e4199a568a4874e668a3d20b89e1a680912a6b341e31f8a78d076c42a00492e65ab825665841d70748fb6033c42a69d8b4610895a200492e65b18bd6060978e07581f21ec80cd075c42a5b19a76060978e0ed805a66ca58a2f5807a10a882e10895a269da86260d9a12086a32e0d4a9426a441d368b842a3ed9a21030c0c269e8d2e68240c334980c1073cc5aa1641b700492e6000882e0a0a3f21eb817106ac1aa01e81b634a8d2667f404700c804506dd61669941af06b9fde135a09506bc1ae15d859283141af7fd85867ef41ab07096b234a9679069c55276740ab02a9649067c0321e081623128c4e389a34a1508036131419b0048de1064cbee9898ac505fc1f265841731a299c9059d7823669761056c012377404f51d81965ee404b11284429ba830500bc02e00492e64c0844a113878e00087a64c5402f00492e6112844200b804a013a575050c1fa09fa5b904fcc4a98f40572e78881010c3f211e809e15c4033010842a00492e6010870a00c880231c87fe315813e29092c24038de2a668482158404f10a81d1010c01231e8c561c280322008c720158c821ff804e31980426de934e4d793567228fb6050a8be57481da378a17a6a88571050c70a1ffa4e64d8413f0048c723158142375813d050c0126e3413f00c804e0749e724b9413b169a31504dc95687541331549e462a99e95049c58215a9f562a9a039016c0124b9805a00f9dbe1d3875604987b207c41272f5818206c81f29b58b4a033405b3058059048e0ba7d88aa683340d70358639043de726b98ff9040c27a23940fb757870d03dcbeea1b400700193f103ccf0a60b40eb2fbaa3d039c3b6908a59d035c21e4ee40cb4ea818252540c334a9a0d02fd64601e996102ad63a1f895ad005c01620e407f1f687e264b40675db80c21f298cd011cf7e8848799004c04610a801201f803e609804610680aa1d3875a004807e00f99ca56499a269b97760ee8b560d0a42a3cf87c6419800295ca29243d9c7a019872a03e848e136876e97fa306167a03502ac07e004803e02a407f011841a5c8807e1d395f21d680f201194d24ac92ba59996be57195b20a0a42a419a292092967e1e08a6e460407f5c890961088047032804601f874e5f6407f01180be01f80ca00497e603580e604080f68ab841e2f98b5a2a3836e30193ee1d798362e98a662908a5a052911613e958643c8122a1b80ea3c889b503dc07e02f804600480ca5f98102039836e0b3832a0bc83ea3c99f86107a9d9039d5021d597d9035c046032924a5f640cb01f80be01180ca03980d61d6810e0b38b5a8ab80f60d098364fb8ba68aa8a42107980a6048ada5ba410f5409836938841e5ba41031ea97cd039c0be011841e5ba804660b80be04080ca1f1807e2df82ce03998ae1fea2ae2f98b5a011a42a41990f68a487168f480660b88126232893e1c1813a4b693ee60297b61e096f6490410301180e603dc75a54040e702f80d71c580e1032c04600497e502fc046004806901fc04657c406b57c803e609405396994a5011c0be0118012035807e1d38756039841e03d805265c959e6a1978a0bb989a8588335014c74e1d5841e03d83ba01a8b560148102032972e1ea851a99b8be20b3aa625d841030218b561f5a8963ec996d014c1060ee99765e380521eaa9ee0b3851a6938b5a2f89c4268b406b1d3875610780f60ee8c06568953201a87aa99b80960b38a8e2d68be68aba2c2290911a04040f7554993a675974a0418b560bb83b68d1a9ee8c982ce66f903a2d69c42414a2ee66e40e752a94a64de94365118b561078f7a4f1407f03580be0118012039875a043813204d80f666b959e1f2834201f9a7a107978a8538b7e41982ce8a48be606ba2c2683407f1d6959e04187ca3dc86621079dde5e28aea4af807e37aa3ae69240f71d68136962813e05080f6107973ea12a43662640f72d581063dc8bfe0ee87ca545917240d903a491915a3e6841e03d82ce2d6a2ae62ba2aa290880656a40f737a83422a180f65d88b365d941439628f720ee875a55187ca10794dea12a14e418915a05082ce2d6a2ae62ba2aa290880655b893255e4143853907241892be2ff8a8a2f78b3a0918b8e215898e23c8a9255e413f3ec809666a810645c841e5e041376a199b2568834272a9036514a42a107978d04cd55266099d6676810645c841e5d2410f52a943e529937a5118342969841e4f1a14e93890660b3a2922f9824a8b09465035c0be011841e492810e109909603581325e0973e53793c64b3978a4b486620d0810672a883241084724289022930848e))))) (q (q (q (ReplayFast.packedGroup 6 0x591818265840b302c805a107996102cc75603e964602c8a6604a80f2004824e01840b303c824e042a2ae29080b1042c0f2004824e01882cd03ec05a65840f350d80f2005842a05f40f3106842a108909603c406f01b803e59140f362f964665899765cb805a0ed993627297cd039c17a0c740b354c943602c972d019c716019403b0278039030c0c230240bb03e836102dc34e00440af0b0801100ec6be00e4077a2d88e234f81f5009c02610a94a610a807602b802629693ae04a841e4f180b68d1943e1d3943502de53e04a4077009807610a94a902bc02610a84264de40934339da1023c08e024855215b9c81024dc6e1569cd9009c41e85d80260938a5a23f8bea8ab8c262cd8afa2a6402701d80926939766692969e109802602b957a665810a45c409302480af01d8bea29684268b0812a0099a125d7967e559a53e663409301d8a5a21680ae5e2978e2d38426537812a00995c62a2973e0bc809102bd866610959e07e89ea02d9546009c74e00940778aa8afe296a2ae2faa2c235a80ae0b38bde02e82f203c80128fc841e053807663898fa614971d01dc196192811601d976666f87ce039411766d975e1eb84fd01dd85204289ea01d974903cc01202ea2aa296a2ae02b82ce10a8afe0bc8bde35aa3f2107814e4f1944690687ae04540bb10aa2aa2da937a00480ae8aa8b6a10794de8aa8afe053a3f20658b6a2faa2c235a83b6548952e554956655e87ce19289ea9f040af05d842a8aa8b6a2faa2c235a8151009c026591842a296812a0098bea2a7832a3c9a2c21b996be57c94d24eb8f0a04182f676540270048026296842a8ab841e0ca8f260b380621ec82fe7d29f8611580f1018d72e54c801a50d4027296946e00993d625c90e63b3402751b836609e8971007c01e02b8a4200482aa8ab83060b38876219a10610989c236180ba009a6ce211aa2e3b380c63338cc679b906e3d9aa327ab83c20a5401f02b8a4200482aaa8ba2ae0c182ce2be8876219a106866842607c89c202ea6ce0618062097801e3be93c64eba2de4de41f32908d6a2a88265018c1f2084401f00782be018825a75840af2908e2a02b8265086c21a830401f098801d07fc21e08b81fe768422f15f8586769421f77b9db215d9e0d086c5927ee41ff1649dd902bc21e02b80120848d7a38a81fe32da521084de72043aa2e02891d907fca422cd80c63b141f335e81ef32d80c502bc17a38a8a4202b8ec60b7833102bca4238a81f2087822e05e8d2214b81ee02b80c6290a9a507cccce0e540af1128f322fa92a623f8b0621c8cce25b821a02b821107bc44a027a91607b8bea07c81fe40c8201099c9c62708afa94740630188d360af406334d8061096c2660969d45098c2620e6401f7c68276007439b34d9f1a0949eb108dc39a08da0ae154a06d08dc58608d439b83fa052156a08901bc06e5ab40bb36180b90e5ccc23b0438b33381664f543878229eca155a0510e0c7ae6724273a6982710dfc2b6a7c43470d1804d09ac54a09a400f152800d0dec54a75a43771529029067c54a0674373152a2210dbc54a14141cf15281cd010c54a0104367152a69503ec54a03e436315289e5043c54a043401300492e501cc54a01c416315281610d7c54aa17435b152a2390d5c54a1e7415715281550d4c54a54e432715283250d3c54a5c5431315283110d2c54a48043431528c6d0cfc54aa27433b15284890cdc54a8f9421b15282190cbc54a58443231528e010c7c54a0e043171528e8d0c3c54a3d0430b15290dd0c1c54a4034303152a6890bec54a8c842ef1528d49079c54a07942e315297dd0b7c54a9c342db152929d029c54a02942d71528d750b2c54a8a942c3152908d0aec54a8a842b7152a77d0acc54aa5c42ab1528d8d0a8c54a94b429b152a5410a3c54a95e428b15297310a1c54a946427f152a46909ec54a0fc4273152a5f509bc54a5c34217152897d07ac54a87441df152847d059c54a120415f1528479050c54a37740c71528de102ec54a14f40932ff8f460d0a28e621404f69a842a004814207796b6109959609f92e601380921078dde7b681660ed9a8268980ba91d9cb666a9a424139056514a2928ee81ea862874e68280c665b409309e80124b996b6050842a0138426565827e1ec996e6a09a7a689827202482162f9a7ee09b9172057427f10a949d09cd5fa24da47607e9016161a30d050c42602596b600492e609c819609e83b6085a1762d6a2ae71089ce09f9a0668f810a050427f0249842682427b107808509cc42a014426f565810a682426b8d28631097c0124b98ac2081424b023824a154854e6ee424b71b855e6eb424706b895679b424308ca5823d9856e835400f354a1762c5400b003800908dc56e80d423308c82368314233154858681c42070b3813308c813216085867ba9ef22a99e51049cf1a0499f960a585567d68aa68154133081859a7ab412704981327ab423f10a9acd08dc56e81042337e582961629f82) (ReplayFast.packedGroup 6 0x28810d010cc52312802e33180ca0078cb6332a81a007842600c842a85d8bea305804e0048c0610780423098186027832a0b38af20b780621b487361e180aea3b80f203b40630728062048865e4e340cb083801d031cdc208240c3031a906030a0d5031e906161855281d40c315ba04902dd5f2060982502cd76a041945902bd1121e2849902acbc62eb8bba2e88786079409f05ba3c9026e0d67d986d6821408f35c8f89022e1768d78a2a8aba44d01cc222086858615d9ff101ac1767ac405f85e8fa635b81e1001c006017946a0419569017c00654181124de40574389e5100cc01201780b2029805690f806e00c820601580fd017c05600c80fe64a405700c841e0178056019800a10a805e015806600c810e004400b063a176009842600481c6022809a07f91060b38d5200281ae0708d563db94ea56540670278069017e1762fa8032004992a15c80b240c897a2c380b68e786ee00a40570158c4a00c8c0e01c8012027815e1d38a5e109a176052828a01b894e28a8bea0098c220558226047827e21e84c605a805e08d808e18b8066180a3a60629f0a090407385d802600c801235480c206b40572fa8032004a1d62bc8afe8fc8fa62f180563248cda0a38b5100cc01200784260098bea85d80720d0842a00c924a3328ccea06875e010a1d62bfa3f23e98bbe25b82ee1aea86a1c44043004804200780c209140730078026331803300481ce0dc8031019c8e6002805f0308125012c32612640473e3804601480de52940473e396e5008c44a004a7c6067401f0198046007802201783de333811610a804a00c9721019c046007802200483de045842a068829e04e99b9017c04600783de33380660044023004805e008806735b80c5008c15a02b805e0078046004827a0598072008813a1d380ca03e80aa13198fe5c8863200f806503ec38604a9ea9032c03231d80c502bc04600783dd017c01e0118cce0f7401f011801235e801e01780ae05080c600480fa32d8cce03c80c903ec2b60a682de05e9791032c0123339006106841e00080ca03e812e1968f9679680e23ab8356054e6de79b40af35e80ad03ed6c20609a71017c012007841a03e401f017801e10a811700480fb03e97365a4401f017801e04580de9bb401f0178d7a01180120318cce3318cca6fb82ce00783aa0a5401f0178d7a00480c63318cca6fb842a050801e109a6ce9b2823a004842635e80c63318cca6fba6ce0c7a6ca0ca8cb6333814201c842a1d384c618f8eb2054839223841531b991fa60b405f0548d7a0174153056815210b8d7a01180120318cb63318cca03c96be69b825601e831a00d415335e80460668cce32d8cc605480f303c801105de0921639fb9054ccc63338c8a10880460048142396906e5af9a2a69b959e5e28256068805a3db8f1640199ae48587e24948fc104ec78e02ec0121bb827901ac166004405f02e8011011c01201182a6a8b4047004830e0c2aa2e05680720db804633180c635ea62610a874e1bd84c601780120db8046a8b8cc60318d7a989874e0764047056801201caa2e108830e0c5830a011839e02686f210a874e04e84c6017878e00480025c887ae86f405f16a878e01a91fa32d8209011c15a004836e01caa2e39685aa093830e0c5830a054842a07c874e13181760b181fa85e804608280020b28eb20178c8a0249faa417889a0b941fb004aa2e076c42a004aa2e16a80720c284c60b198fe08f849247e82926a4834a1904177004815a01c830a1d384c6a8b842a0db85aa0c38d7a05b81d20768cb605d41f310a84221d78b7600d81ef00481a700087b25c841874178e9e7ea4153054874e99f415300d86b61b440930248576054417747e9acd054c1a6768412b16085527a4412778c9e0a15b9dd5045c0de00480fe64a83de35e8dda32d8cc603c40ff004842aa8b40fb5cd80fd03cd06e3d99e6d037c026004842aa8b80aa037806e64a8d7a0b040e37b79e7615d9ebd037c42a0098012a8b80aa037992a41b8d7a3d981ee79b40df00480b20b3a43e029813235e80bb33380c502cc0122d68be602e40ab00983de15c8cce01b80aa2f9a2c226d40ab0f780120b3a43e029812501bc37a00440430d78d4100dc03602c80e100dc03601b804202a83de984878e03e80b200480f2093842e0bbaa2e9c18962a8f80bd010c036010801100ac15e077802a037406f01b8001042c5767e840430108b5102ac036010801100dc01200d81160b6992a00480b204582da00d810a03e816e0b882b220e9fee02a902d045c036042801204582ba0de83660cf8129045c01200d810a03e80b264a9fee05b81d208a80ab02c801203c824ea8b822602a883601e40375f3801209e810a00d83563ab83a247e403703c801209e8d7a04280b205483763bc82de00d817a09a80026cb83a2045415385e817d045c11679b414f0ce8c52850412b00481325bb825d045c65a0459e5a13b9d45045c58e7bf8252768410b03ea77203c40fb)) (q (ReplayFast.packedGroup 5 0x3cc1600c841e0108022013842600a801264a801e0039e6e3a7806a25298ae00682cd008c02a0048026007aa2e64a400700a805e007801200183420f7824a6a6804600f8022023841e0124047004802a0f7805e00182ee007896606380ae0d0878e03e80461e6810e98783ca4418089011da9a0928bc63df82d60618345001c05e007802600f8dc236d802a00480020f780ae6a6a8869848946258805601b842e037a61e02d809201d80b2001818201180d2534406f0078026004875a014405f00a8b51014c02e031810900ac012992802a0be842601782ce00c841e006c0521328086006809500ac03e017802a1d686ee98787963df882d00ac012010836600a405f017803e004a64a11080ba0078cce09e85aa0e2805a1d3806e0e3875a1e3834e8b6820a987896e0808a520b38a8a5c896e663f81d6026807a68e808268040bb004837a017803e00480ba047805a029c01299280a68b681322b182cd02ec57203083520a2aa2e00082ea08c8f66529982e5af9a6e0da9a0d026c1125c8405f01b8012009aa2e007a64a0be82ce0298131016c6ee00a40573df805d00ac01200a809a02e800203b805a045805502ec2ce00482ba3ca82d202e8131045c27a004409b02f802b004800203b802a0268036151402b004800203b805a00a409b004811600080ee016805704881260cf80561608099049e6a2004412316685860489ea21b186ca792826e7b04123161859a07a814e7b086e279240ef03b9961045c0120ae803e00782a20648bee2b18ede0d080368fc81ed00fc002045803e59b4117008800200487ae5c840af0f789562d440ab02a80ad01ac06a9a7411301e9a6d01ac06a15d858279a410f6a6824a0c0410b069803503fe6be1548109008c032000801203f803e59b96ae4ac805a08296663128c52032810e96880223308b51043c16258c87c208d403f004803e0e040ff00081721eb828103ec75a1d586b103bc7b25ab40df7958359028c1b25dd409f3318061010c04200481de107842a004809e043992a002aa2d027c042004801e009809e25580620f7409f00c8c1600780260138012027800e061409f004806335e913d010c012010833e01080120d9801201083220b38cd633382ba04c40430188426010875d018c42a004806232f8cba6fb841e109992a063aa2e009808b0b3803202180963db84c9018cc4e00c801210a992aa8b802631280620228e42305804e06b8ea28324063337992a10a8012) (ReplayFast.packedGroup 4 0xc01e00fa886003800a00180120f780ae984878e894800225881c60a982921bc86f61a7869a03f81ba5158016035862e0b28d0e23881867ea80ca06a8aed005e88600580c6015813e85e4017028807e63f400f1068005002c012002800e00d800215180ed003c03e3df802e004a3f285e9dbe09582823d28f520059512032828664a400b00481a605f4007004800a001844a00a801a64a801e00380c6000806e10b80b65b99722014819619681821d390067969a763e580e23ab8216054401b003800a00f8006112801205baa2e0d681d20068d7a6b08dc2259894601ba61e10b8c1202d81f638796e65c881d619681820419dde0369a75006c00a004800605b835a000800e00f81d200a81fe5b997226b387b204180361d681d5003c00600a800e64a8d7a007800a004803e0278062a3a8cca03c882e69b82820df807a03a842d003c00a00a8012003800263c803e20b828206d837e3df87b22bf842e0cb875a02f400f0018012002803e00382b620b400f0018d7a007816e002802a0048156089835a10b80021d6875620d80ee3c983420d7a8ea01e803a13191fa573400b001802a0048c06010841e008800e05baa2e0cd822600281362bc80aa0278711))) (q (ReplayFast.packedGroup 3 0x1bb8cda8b6878e228896a70d400f00083660044003000800b10a8005000c0022d4992a05b803e00581d2003800a00480060ab80727fb82721d380a263f87e26a19a4e69d89d60334017001800264a82ae0a980122d4803e20b8b1206da17a2bf8b1e0c4828606f8119000c016000801a6b08012039831e007891200fa88600280061088dc2082a3860338146a188099006c01e244803e003800a0018422005a4f2a5080ce567874e0289722026a56269b9a4aa1885b630e401700f8006004800235e913e332a8ea007882e2c4a3f285e8afe2c7831203d810247e81aa0a99e6d) (ReplayFast.packedGroup 2 0x16002803e000800e01688a21e3a2da00480063f4a64a25e4007002803e0058002003805a228a2da0018012298a64a25b4017007800a000800e016803e004837a029400f00085aa001800a00f82ae0038066))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z751:=zu 14 1 [15,12,10] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1777:=zu 33 1 [41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2008:=zu 38 0 [36,34,54] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3345:=zb 2 3 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  intro h16 h62 h64 h78 h80 h84 h92 h96 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u95 := (R u96 (R u92 (R u80 (zu 31 1 [30,27,15] (by decide)) 80) 92) 96)
  have u94 := (R u96 (R u92 (R u80 (zu 31 1 [29,27,15] (by decide)) 80) 92) 96)
  have u88 := (R u96 (R u92 (R u80 (zu 31 1 [27,23,15] (by decide)) 80) 92) 96)
  have u128 := (R u96 (R u92 (R u80 (zu 31 1 [27,15,63] (by decide)) 80) 92) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33205 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 5 2 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨(R Z749 u16 16),(zp true [7,21,35] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [18,30] [40] 1 0 (by decide)) u95 95),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z151,(zb 28 1 (by decide)),(R (R (zp false [29,30,54] [] 0 0 (by decide)) u94 94) u95 95),Z151⟩,⟨Z1063,(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1063,Z1063⟩,⟨bk109.1.1.2.1.2,(zp true [22,41,55] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.2.1.1,(R (zp false [30,54] [40] 1 0 (by decide)) u95 95),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z320,(zb 54 2 (by decide)),Z320,Z320⟩,⟨Z1163,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨Z2062,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2062,Z2062⟩,⟨Z2811,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2811,Z2811⟩⟩,⟨⟨Z480,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),Z480,Z480⟩,⟨(R u92 Z1347 92),(zp true [14,21,55] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,57] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2956,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2956,Z2956⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 11 3 (by decide)),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,26,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1778,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1778,Z1778⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 33 5 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1093,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1093,Z1093⟩,⟨Z1976,(zp true [25,35,55] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R Z2675 u124 124),(zp false [3,5,18] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z350,(m.conC 7 (by decide)),Z350,Z350⟩,⟨(R Z1200 u95 95),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2083,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z2083,Z2083⟩,⟨Z2834,(zp false [5,9,17] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u92 Z1394 92),(zp true [14,28,41] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.2.1.2.2.2.1,(zp false [6,33] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [6,30,57] [] 0 0 (by decide)) u95 95),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 17 3 (by decide)),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),bk1.1.2.2.2.1.1⟩,⟨(R Z932 u84 84),(zp true [7,37,62] [] 0 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1838,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1838,Z1838⟩,⟨bk113.1.1.1.1.1,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 41 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1109,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1109,Z1109⟩,⟨Z1996,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1996,Z1996⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [3,9,30] [] 0 0 (by decide)) u95 95),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z377 u16 16),(R (R (zp true [11,61] [32] 0 0 (by decide)) u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1255,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨Z2100,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2100,Z2100⟩,⟨Z2850,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1490,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1490,Z1490⟩,⟨bk45.1.2.2.1.1,(R (zp false [9,30] [46] 0 1 (by decide)) u95 95),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 23 0 (by decide)),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),bk1.2.1.1.2.1.2⟩,⟨(R Z985 u84 84),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1877,(zp true [22,26,28] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z285,(zb 47 5 (by decide)),Z285,Z285⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2046,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z2046,Z2046⟩,⟨Z2772,(zp false [3,18,51] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨Z1312,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),Z1312,Z1312⟩,⟨Z2205,(zp false [3,24] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨(R Z2889 u88 88),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1583,(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),Z1583,Z1583⟩,⟨bk109.1.2.1.1.2,(R (zp false [17,30] [40] 1 0 (by decide)) u95 95),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u64 (R (R Z3286 u32 32) u62 62) 64),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),(R u64 (R (R Z3286 u32 32) u62 62) 64),(R u64 (R (R Z3286 u32 32) u62 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 6 4 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨(R Z776 u95 95),(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1754,(R (R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1754,Z1754⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [18,51] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z161,(zb 29 3 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z161⟩,⟨Z1068,(zp true [11,21,47] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1943,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1943,Z1943⟩,⟨bk113.2.1.1.2.2.2,(zp false [33,53] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z332,(zb 57 0 (by decide)),Z332,Z332⟩,⟨Z1167,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1167,Z1167⟩,⟨Z2066,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2066,Z2066⟩,⟨Z2817,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2817,Z2817⟩⟩,⟨⟨Z495,(zp true [26,62] [32] 0 1 (by decide)),Z495,Z495⟩,⟨(R Z1358 u94 94),(zp true [14,22,28] [] 0 0 (by decide)),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z2971 u62 62),(R (R (zp false [6,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 13 1 (by decide)),(R (R (zp false [20,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk65.1.1.2.2.2.2⟩,⟨Z883,(zp true [7,35,38] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1782,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1782,Z1782⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z194,(zb 35 3 (by decide)),Z194,Z194⟩,⟨Z1097,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1097,Z1097⟩,⟨Z1984,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1984,Z1984⟩,⟨(R (R Z2679 u84 84) u124 124),(zp false [3,5,39] [] 0 0 (by decide)),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z354,(zb 63 2 (by decide)),Z354,Z354⟩,⟨Z1208,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1208,Z1208⟩,⟨Z2087,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),Z2087,Z2087⟩,⟨Z2838,(zp false [5,9,53] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [55,61] [32] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 Z1442 92),(zp true [14,35,47] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk43.2.1.1.2.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 1 (by decide)),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.2.1.1.2.2⟩,⟨Z941,(zp true [7,47,55] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1852,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1852,Z1852⟩,⟨bk49.1.2.2.1.1,(R (zp false [24,30] [40] 1 0 (by decide)) u95 95),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z258,(zb 42 2 (by decide)),Z258,Z258⟩,⟨Z1113,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1113,Z1113⟩,⟨Z2017,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z2017,Z2017⟩,⟨Z2731,(zp false [3,9,54] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u80 Z381 80),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1279,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1279,Z1279⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,6] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u64 Z2854 64),(R (zp false [5,20,30] [] 0 0 (by decide)) u95 95),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 Z602 80),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R Z1514 u94 94) u95 95),(R (zp true [19,21,37] [] 0 0 (by decide)) u84 84),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨bk109.1.2.2.2.2.2,(zp false [9,53] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u64 Z3213 64),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 23 5 (by decide)),(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.2.2⟩,⟨Z992,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z992,Z992⟩,⟨Z1882,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1882,Z1882⟩,⟨bk113.2.1.1.1.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 48 4 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1151,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),Z1151,Z1151⟩,⟨Z2050,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z2050,Z2050⟩,⟨(R Z2781 u126 126),(zp false [3,20,39] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1316,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1316,Z1316⟩,⟨bk43.2.1.1.1.1,(R (zp false [3,30] [40] 1 0 (by decide)) u95 95),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2893,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1587,(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),Z1587,Z1587⟩,⟨bk45.2.2.1.1.1,(zp false [17,51] [46] 0 1 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3322,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 7 3 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨(R u96 (R u80 Z820 80) 96),(zp true [7,22,47] [] 0 0 (by decide)),(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨Z1769,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u124 124),Z1769,Z1769⟩,⟨(R u80 Z2479 80),(zp false [18,54] [40] 1 0 (by decide)),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z165,(zb 30 3 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z165⟩,⟨Z1076,(zp true [11,22,38] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1959,(zp true [22,55,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2645,(zp false [51,53] [40] 1 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z340,(m.conC 2 (by decide)),Z340,Z340⟩,⟨Z1187,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z2072,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2072,Z2072⟩,⟨Z2821,(zp false [3,39,51] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R Z506 u78 78),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1381 u28 28),(zp true [14,22,62] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk107.1.2.1.2.2.1,(zp false [6,17] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R (R Z2994 u124 124) u126 126),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 14 1 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.2⟩,⟨Z906,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z906,Z906⟩,⟨bk43.1.1.2.2.2.2,(zp true [21,28,41] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.1.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 38 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1101,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1101,Z1101⟩,⟨Z1988,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1988,Z1988⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z360,(zp true [7,26] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1220,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),Z1220,Z1220⟩,⟨Z2091,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2091,Z2091⟩,⟨(R u64 Z2842 64),(R (zp false [5,17,30] [] 0 0 (by decide)) u95 95),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1466,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1466,Z1466⟩,⟨bk107.2.1.2.1.1,(zp false [9,18] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 Z3053 64),(R (zp false [9,23,51] [] 0 0 (by decide)) u88 88),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 19 3 (by decide)),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.2.2.1.1⟩,⟨Z959,(zp true [7,55,62] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1862,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1862,Z1862⟩,⟨bk49.1.2.2.1.2.2,(zp false [24,51] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z267,(zb 44 1 (by decide)),Z267,Z267⟩,⟨Z1128,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1128,Z1128⟩,⟨Z2026,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2026,Z2026⟩,⟨(R Z2756 u62 62),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u80 Z388 80),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1292,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z1292,Z1292⟩,⟨Z2174,(zp false [3,17] [46] 0 1 (by decide)),Z2174,Z2174⟩,⟨(R u64 Z2858 64),(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u92 (R u80 Z608 80) 92),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R u92 (R u80 Z608 80) 92),(R u92 (R u80 Z608 80) 92)⟩,⟨(R Z1518 u95 95),(R (zp true [19,22,28] [] 0 0 (by decide)) u84 84),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk109.1.2.2.1.2,(zp false [17,18] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3258 u128 128),(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 24 3 (by decide)),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.1⟩,⟨Z999,(R (zp true [11,19,22] [] 0 0 (by decide)) u84 84),Z999,Z999⟩,⟨Z1886,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1886,Z1886⟩,⟨Z2575,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2575,Z2575⟩⟩,⟨⟨(R Z298 u78 78),(zb 51 5 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1155,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z1155,Z1155⟩,⟨Z2054,(zp true [35,37,55] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R Z2785 u126 126),(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z459,(R (R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u84 84) u126 126),Z459,Z459⟩,⟨Z1326,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1326,Z1326⟩,⟨bk43.2.1.1.1.2.2,(zp false [3,39] [40] 1 0 (by decide)),bk43.2.1.1.1.2.2,bk43.2.1.1.1.2.2⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z692 u16 16),(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1591,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1591,Z1591⟩,⟨bk45.2.1.2.1.1,(zp false [17,54] [46] 0 1 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3328,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 9 4 (by decide)),(R (R (zp false [20,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,22,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1774,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u84 84) u124 124),Z1774,Z1774⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z176,(zb 33 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z176⟩,⟨Z1088,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1088,Z1088⟩,⟨Z1965,(zp true [25,26,47] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2650,(zp false [53,57] [40] 1 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z346,(m.conC 8 (by decide)),Z346,Z346⟩,⟨(R (R Z1196 u88 88) u95 95),(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2079,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z2079,Z2079⟩,⟨Z2828,(zp false [3,51,53] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1385 u28 28),(zp true [14,26,28] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,24] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R (R Z2998 u124 124) u126 126),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 14 5 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z927,(zp true [7,37,47] [] 0 0 (by decide)),Z927,Z927⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [23,29] [46] 0 1 (by decide)) u88 88) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 39 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1105,(zp true [11,37,62] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1992,(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1992,Z1992⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,9,17] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z369,(zp true [11,14] [32] 0 1 (by decide)),Z369,Z369⟩,⟨(R Z1225 u32 32),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨Z2095,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),Z2095,Z2095⟩,⟨Z2846,(zp false [5,17,53] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zp true [7,11,47] [] 0 0 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1474,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1474,Z1474⟩,⟨(R Z2294 u124 124),(zp false [9,24] [40] 1 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨bk45.2.2.2.2.1.2,(zp false [9,24,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨Z87,(zb 20 3 (by decide)),(R (R (zp false [23,30,54] [] 0 0 (by decide)) u88 88) u95 95),Z87⟩,⟨Z980,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z980,Z980⟩,⟨Z1870,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1870,Z1870⟩,⟨bk49.1.2.1.1.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z273,(zb 47 1 (by decide)),Z273,Z273⟩,⟨(R (R Z1143 u88 88) u94 94),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2038,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2038,Z2038⟩,⟨(R Z2760 u62 62),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u80 Z397 80),(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1304,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),Z1304,Z1304⟩,⟨Z2201,(zp false [3,20] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z2869,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),Z2869,Z2869⟩⟩,⟨⟨Z618,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z618,Z618⟩,⟨Z1536,(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),Z1536,Z1536⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u64 Z3269 64),(R (R (zp false [17,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 26 1 (by decide)),(R (R (zp false [29,30,33] [] 0 0 (by decide)) u94 94) u95 95),bk65.2.1.1.1.2.2⟩,⟨Z1008,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z1008,Z1008⟩,⟨Z1890,(zp true [22,38,55] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z307,(zb 53 4 (by decide)),Z307,Z307⟩,⟨Z1159,(R (R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u84 84) u126 126),Z1159,Z1159⟩,⟨Z2058,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z2058,Z2058⟩,⟨Z2801,(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z472,(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),Z472,Z472⟩,⟨(R u92 Z1336 92),(zp true [14,21,26] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [5,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z697 u16 16),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1597 u32 32),(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [18,24] [40] 1 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3357,(zp false [17,39,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 5 3 (by decide)),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u88 88) u94 94),bk1.1.1.1.2.1⟩,⟨Z750,(zp true [7,21,37] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1731,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1731,Z1731⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [18,30] [46] 0 1 (by decide)) u95 95),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z158,(zb 28 4 (by decide)),(R (R (zp false [29,30,57] [] 0 0 (by decide)) u94 94) u95 95),Z158⟩,⟨Z1064,(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),Z1064,Z1064⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [30,54] [46] 0 1 (by decide)) u95 95),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z323,(m.conC 3 (by decide)),Z323,Z323⟩,⟨Z1164,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z2063,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),Z2063,Z2063⟩,⟨Z2812,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2812,Z2812⟩⟩,⟨⟨Z484,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),Z484,Z484⟩,⟨(R u92 Z1348 92),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,17] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2960,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2960,Z2960⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 4 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1779,(zp true [21,26,28] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R u49 Z2505 49),(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z191 u84 84),(zb 35 0 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1094,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1094,Z1094⟩,⟨Z1979,(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),Z1979,Z1979⟩,⟨(R (R Z2676 u84 84) u124 124),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z351,(zb 62 0 (by decide)),Z351,Z351⟩,⟨Z1202,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1202,Z1202⟩,⟨Z2084,(zp true [38,55,62] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨Z2835,(zp false [5,9,20] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [47,55] [32] 0 1 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R u92 Z1395 92),(zp true [14,28,47] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.2.1.2.2.2.2,(zp false [6,51] [40] 1 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 17 4 (by decide)),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),bk1.1.2.1.1.2.1⟩,⟨(R Z933 u84 84),(zp true [7,38,55] [] 0 0 (by decide)),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1841,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1841,Z1841⟩,⟨(R u113 Z2521 113),(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 41 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1110,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1110,Z1110⟩,⟨Z2003,(zp true [26,28,62] [] 0 0 (by decide)),Z2003,Z2003⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,9,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1275,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨Z2102,(R (R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z2102,Z2102⟩,⟨(R u64 Z2851 64),(zp false [5,18,51] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z596 80),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1509,(zp true [14,55,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.1.2.1.2.2.2,(zp false [9,33] [40] 1 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨bk109.2.2.1.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 23 1 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),bk1.2.1.1.2.2.1⟩,⟨(R Z986 u84 84),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1879,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1879,Z1879⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z286,(zb 48 0 (by decide)),Z286,Z286⟩,⟨Z1148,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1148,Z1148⟩,⟨Z2047,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z2047,Z2047⟩,⟨Z2773,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Z2773,Z2773⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,37] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1313,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1313,Z1313⟩,⟨Z2206,(R (zp false [3,29] [40] 0 0 (by decide)) u94 94),Z2206,Z2206⟩,⟨(R (R Z2890 u88 88) u128 128),(zp false [5,24,53] [] 0 0 (by decide)),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1584,(R (zp true [19,25,55] [] 0 0 (by decide)) u84 84),Z1584,Z1584⟩,⟨bk109.2.1.2.1.1,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3317,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 7 0 (by decide)),(R (R (zp false [18,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk1.1.1.2.2.2.1⟩,⟨(R u96 (R u80 Z809 80) 96),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,⟨Z1755,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1755,Z1755⟩,⟨Z2435,(zp false [18,51] [46] 0 1 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z162,(zb 29 4 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z162⟩,⟨Z1070,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1070,Z1070⟩,⟨Z1950,(zp true [22,47,62] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨bk113.2.1.1.1.2.1,(zp false [33,54] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z333,(zb 57 2 (by decide)),Z333,Z333⟩,⟨Z1168,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1168,Z1168⟩,⟨Z2067,(zp true [37,38,55] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2818,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2818,Z2818⟩⟩,⟨⟨Z500,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨Z1360,(zp true [14,22,41] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z2972 u62 62),(R (R (zp false [6,23,30] [] 0 0 (by decide)) u88 88) u95 95),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 13 2 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨Z894,(zp true [7,35,41] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1784,(zp true [21,28,35] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 37 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1098,(zp true [11,28,62] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1985,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1985,Z1985⟩,⟨(R (R Z2680 u84 84) u124 124),(zp false [3,5,51] [] 0 0 (by decide)),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z356,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z356,Z356⟩,⟨Z1211,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1211,Z1211⟩,⟨Z2088,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2088,Z2088⟩,⟨Z2839,(zp false [5,17,20] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [55,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u96 (R u92 Z1445 92) 96),(zp true [14,35,55] [] 0 0 (by decide)),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨bk43.2.2.1.1.1,(zp false [6,57] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 2 (by decide)),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z945,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z945,Z945⟩,⟨Z1853,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1853,Z1853⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [24,30] [46] 0 1 (by decide)) u95 95),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z261,(zb 42 3 (by decide)),Z261,Z261⟩,⟨Z1114,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1114,Z1114⟩,⟨Z2018,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z2018,Z2018⟩,⟨Z2734,(zp false [3,9,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z383,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z383,Z383⟩,⟨Z1281,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1281,Z1281⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,9] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 Z2855 64),(zp false [5,20,33] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u92 (R u80 Z603 80) 92),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u92 (R u80 Z603 80) 92),(R u92 (R u80 Z603 80) 92)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u84 84) u124 124),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨bk109.1.2.2.2.2.1,(zp false [9,54] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u64 Z3220 64),(zp false [17,18,51] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 24 0 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.2.2⟩,⟨Z993,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z993,Z993⟩,⟨Z1883,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1883,Z1883⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 51 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1152,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1152,Z1152⟩,⟨Z2051,(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z2051,Z2051⟩,⟨(R Z2782 u126 126),(zp false [3,20,51] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1317,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1317,Z1317⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,30] [46] 0 1 (by decide)) u95 95),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk49.2.2.2.1.2.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R Z665 u78 78),(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1588,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1588,Z1588⟩,⟨bk45.2.1.2.2.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3324,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 7 5 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨(R u96 (R u80 Z822 80) 96),(zp true [7,22,55] [] 0 0 (by decide)),(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨Z1770,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1770,Z1770⟩,⟨(R Z2482 u128 128),(zp false [18,54] [46] 0 1 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z166,(m.conC 5 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z166⟩,⟨Z1077,(zp true [11,22,47] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1961,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1961,Z1961⟩,⟨Z2646,(zp false [51,54] [40] 1 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z343,(zb 59 0 (by decide)),Z343,Z343⟩,⟨Z1190,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z2076,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z2076,Z2076⟩,⟨Z2822,(zp false [3,39,53] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨(R Z507 u78 78),(zp true [37,41] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1382 u28 28),(zp true [14,25,47] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,18] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (zp false [6,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 14 2 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.1⟩,⟨Z907,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z907,Z907⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.1.2.1.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 38 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1102,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1102,Z1102⟩,⟨Z1989,(zp true [25,47,62] [] 0 0 (by decide)),Z1989,Z1989⟩,⟨bk49.2.2.1.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z363,(zp true [7,55] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R Z1222 u32 32),(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2092,(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),Z2092,Z2092⟩,⟨Z2843,(zp false [5,17,33] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1467,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1467,Z1467⟩,⟨bk107.2.1.2.2.2.1,(zp false [9,18] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u64 Z3063 64),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 20 0 (by decide)),(R (R (zp false [23,30,33] [] 0 0 (by decide)) u88 88) u95 95),bk65.1.2.2.1.2.2⟩,⟨Z960,(R (R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z960,Z960⟩,⟨Z1863,(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),Z1863,Z1863⟩,⟨bk49.1.2.2.1.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z268,(zb 44 5 (by decide)),Z268,Z268⟩,⟨Z1131,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z1131,Z1131⟩,⟨Z2028,(zp true [26,47,62] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2757,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u80 Z390 80),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1293,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1293,Z1293⟩,⟨Z2175,(zp false [3,18] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2859,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u80 Z609 80),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1524,(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),Z1524,Z1524⟩,⟨bk109.2.1.1.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R (R Z3260 u95 95) u128 128),(zp false [17,20,39] [] 0 0 (by decide)),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 25 1 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z1001,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z1001,Z1001⟩,⟨Z1887,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1887,Z1887⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 53 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1156,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),Z1156,Z1156⟩,⟨Z2055,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z2055,Z2055⟩,⟨(R Z2786 u126 126),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z460,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),Z460,Z460⟩,⟨Z1327,(R (R (zp true [14,19,59] [] 0 0 (by decide)) u84 84) u124 124),Z1327,Z1327⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,39] [46] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [5,30,39] [] 0 0 (by decide)) u95 95),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [7,19,55] [] 0 0 (by decide)) u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1592,(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1592,Z1592⟩,⟨bk109.2.2.1.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3339,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 11 0 (by decide)),(R (R (zp false [20,23,30] [] 0 0 (by decide)) u88 88) u95 95),bk65.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1775,(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1775,Z1775⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z180,(zb 33 2 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z180⟩,⟨Z1089,(zp true [11,25,62] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1967,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1967,Z1967⟩,⟨Z2651,(zp false [54,57] [40] 1 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z347,(zb 59 4 (by decide)),Z347,Z347⟩,⟨(R Z1197 u88 88),(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2080,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),Z2080,Z2080⟩,⟨Z2830,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z2830,Z2830⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1388 92),(zp true [14,26,47] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z2999,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 17 0 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z928,(zp true [7,37,55] [] 0 0 (by decide)),Z928,Z928⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [23,30] [46] 0 1 (by decide)) u88 88) u95 95),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 39 2 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1106,(zp true [11,38,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1993,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1993,Z1993⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,9,18] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z372,(R (zp true [11,19] [32] 0 1 (by decide)) u84 84),Z372,Z372⟩,⟨(R Z1226 u32 32),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2097,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2097,Z2097⟩,⟨Z2847,(zp false [5,17,54] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1475,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1475,Z1475⟩,⟨bk45.1.2.2.2.1,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z88,(zb 20 4 (by decide)),(R (R (zp false [23,30,57] [] 0 0 (by decide)) u88 88) u95 95),Z88⟩,⟨Z981,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z981,Z981⟩,⟨Z1873,(zp true [22,25,26] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.1.2.2.1.1,(zp false [24,57] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z276,(zb 47 2 (by decide)),Z276,Z276⟩,⟨(R Z1144 u88 88),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z2041,Z2041⟩,⟨Z2763,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R (zp true [13,61] [32] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1305,(R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1305,Z1305⟩,⟨Z2202,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),Z2202,Z2202⟩,⟨Z2872,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Z2872,Z2872⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,14,21] [] 0 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1540 u32 32),(R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk109.1.2.2.1.1,(zp false [17,24] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u64 Z3270 64),(R (R (zp false [17,23,30] [] 0 0 (by decide)) u88 88) u95 95),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z139,(zb 26 2 (by decide)),(R (R (zp false [29,30,39] [] 0 0 (by decide)) u94 94) u95 95),Z139⟩,⟨(R Z1014 u28 28),(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨bk45.1.1.2.2.1,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [30,33] [46] 0 1 (by decide)) u95 95),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z308,(zb 53 5 (by decide)),Z308,Z308⟩,⟨Z1160,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1160,Z1160⟩,⟨Z2059,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z2059,Z2059⟩,⟨Z2807,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2807,Z2807⟩⟩,⟨⟨Z475,(R (R (zp true [22,61] [32] 0 0 (by decide)) u62 62) u126 126),Z475,Z475⟩,⟨(R u92 Z1337 92),(zp true [14,21,35] [] 0 0 (by decide)),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,53] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2942,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),(zp true [7,21,22] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [19,35,59] [] 0 0 (by decide)) u84 84) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [18,24] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3359,(zp false [17,51,53] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 5 4 (by decide)),(R (R (zp false [18,23,30] [] 0 0 (by decide)) u88 88) u95 95),bk1.1.1.1.2.2.1⟩,⟨(R u80 Z751 80),(zp true [7,21,38] [] 0 0 (by decide)),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1742,(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1742,Z1742⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [18,33] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z159,(zb 29 0 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z159⟩,⟨Z1065,(zp true [11,21,35] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨bk109.1.1.2.2.2.1,(zp true [22,47,55] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.1,(R (zp false [30,57] [46] 0 1 (by decide)) u95 95),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z329,(zb 54 5 (by decide)),Z329,Z329⟩,⟨Z1165,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨Z2064,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z2064,Z2064⟩,⟨Z2815,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2815,Z2815⟩⟩,⟨⟨Z485,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),Z485,Z485⟩,⟨(R u92 Z1349 92),(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,20] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2962,(zp false [6,18,54] [] 0 0 (by decide)),Z2962,Z2962⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 11 5 (by decide)),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),bk65.1.1.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,28,62] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1780,(zp true [21,26,38] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.1.1.2.1,(R (zp false [20,30] [46] 0 1 (by decide)) u95 95),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 35 1 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1095,(zp true [11,26,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1981,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1981,Z1981⟩,⟨(R Z2677 u84 84),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z352,(m.conC 6 (by decide)),Z352,Z352⟩,⟨Z1204,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨Z2085,(R (R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z2085,Z2085⟩,⟨Z2836,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),Z2836,Z2836⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1412 u95 95),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,51] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk107.2.2.2.1.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 17 5 (by decide)),(R (R (R (zp false [23,29,30] [] 0 0 (by decide)) u88 88) u94 94) u95 95),bk65.1.2.1.2.1.2⟩,⟨Z934,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z934,Z934⟩,⟨Z1849,(zp true [21,37,62] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2522,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z244,(zb 41 5 (by decide)),Z244,Z244⟩,⟨Z1111,(zp true [11,41,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z2006,(zp true [26,35,47] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1276,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,5] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2852,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u92 (R u80 Z597 80) 92),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R u92 (R u80 Z597 80) 92),(R u92 (R u80 Z597 80) 92)⟩,⟨Z1510,(R (R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1510,Z1510⟩,⟨bk45.1.2.1.2.1,(zp false [9,51] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R Z3153 u126 126),(zp false [17,18,20] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 23 2 (by decide)),(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),bk1.2.1.1.1.2.1⟩,⟨Z988,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z988,Z988⟩,⟨Z1880,(zp true [22,26,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.1.2.2.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z289,(zb 48 1 (by decide)),Z289,Z289⟩,⟨Z1149,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),Z1149,Z1149⟩,⟨Z2048,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2048,Z2048⟩,⟨Z2776,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2776,Z2776⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1314,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1314,Z1314⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u94 94) u95 95),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,14,62] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1585,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u84 84) u124 124),Z1585,Z1585⟩,⟨(R u109 Z2328 109),(zp false [17,33] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 7 1 (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.1.2⟩,⟨(R u96 (R u80 Z811 80) 96),(zp true [7,22,35] [] 0 0 (by decide)),(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨Z1756,(R (R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1756,Z1756⟩,⟨(R Z2457 u16 16),(zp false [18,53] [40] 1 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z163,(zb 29 5 (by decide)),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z163⟩,⟨Z1071,(zp true [11,22,28] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1955,(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),Z1955,Z1955⟩,⟨Z2626,(zp false [33,57] [40] 1 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z335,(zb 57 3 (by decide)),Z335,Z335⟩,⟨Z1173,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1173,Z1173⟩,⟨Z2068,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z2068,Z2068⟩,⟨Z2819,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),Z2819,Z2819⟩⟩,⟨⟨Z501,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),Z501,Z501⟩,⟨Z1371,(zp true [14,22,55] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,51] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2992,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 13 5 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨Z904,(zp true [7,35,47] [] 0 0 (by decide)),Z904,Z904⟩,⟨bk43.1.1.2.1.2.2,(zp true [21,28,37] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 37 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1099,(zp true [11,35,41] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1986,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1986,Z1986⟩,⟨Z2681,(zp false [3,6,9] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z357,(zp true [7,14] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1213,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1213,Z1213⟩,⟨Z2089,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z2089,Z2089⟩,⟨Z2840,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),Z2840,Z2840⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u124 124) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u96 (R u92 Z1451 92) 96),(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨bk107.2.1.2.1.2.2,(zp false [9,17] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 18 3 (by decide)),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.2.2.1.2.1⟩,⟨Z957,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z957,Z957⟩,⟨Z1856,(zp true [21,41,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk49.1.2.1.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z262,(zb 42 5 (by decide)),Z262,Z262⟩,⟨Z1115,(zp true [11,55,62] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨Z2020,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z2020,Z2020⟩,⟨Z2750,(zp false [3,17,18] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R u80 Z384 80),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1286,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),Z1286,Z1286⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,9] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2856,(zp false [5,20,53] [] 0 0 (by decide)),Z2856,Z2856⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨bk109.1.2.2.2.1,(zp false [9,57] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3237,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 24 1 (by decide)),(R (R (zp false [24,29,30] [] 0 0 (by decide)) u94 94) u95 95),bk65.2.1.2.1.1⟩,⟨Z995,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z995,Z995⟩,⟨Z1884,(zp true [22,28,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.1.2.1.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z296,(zb 51 1 (by decide)),Z296,Z296⟩,⟨Z1153,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z1153,Z1153⟩,⟨Z2052,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2052,Z2052⟩,⟨Z2783,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u88 88) u94 94),Z2783,Z2783⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u84 84) u126 126),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1324,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1324,Z1324⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,33] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk49.2.2.2.1.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z679,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z679,Z679⟩,⟨Z1589,(R (R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1589,Z1589⟩,⟨bk45.2.1.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3325,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 9 2 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨(R u96 (R u80 Z823 80) 96),(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨Z1771,(R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1771,Z1771⟩,⟨bk49.1.1.1.1.2.2,(zp false [18,57] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z167,(m.conC 11 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z167⟩,⟨Z1082,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1082,Z1082⟩,⟨Z1962,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1962,Z1962⟩,⟨Z2647,(zp false [51,57] [40] 1 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z344,(zb 59 1 (by decide)),Z344,Z344⟩,⟨Z1193,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z2077,(R (R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z2077,Z2077⟩,⟨Z2823,(zp false [3,39,54] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1383 u28 28),(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2241 107),(zp false [6,20] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2996 u124 124),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 14 3 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z908,(zp true [7,35,62] [] 0 0 (by decide)),Z908,Z908⟩,⟨bk107.1.1.2.2.1.2,(zp true [21,28,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.1.2.1.1,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 38 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1103,(zp true [11,35,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1990,(R (zp true [25,55,59] [] 0 0 (by decide)) u124 124),Z1990,Z1990⟩,⟨bk49.2.1.2.2.1,(R (zp false [3,6,30] [] 0 0 (by decide)) u95 95),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z365,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z365,Z365⟩,⟨(R Z1223 u32 32),(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2093,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z2093,Z2093⟩,⟨Z2844,(zp false [5,17,39] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z559,(zp true [7,11,22] [] 0 0 (by decide)),Z559,Z559⟩,⟨Z1468,(zp true [14,41,55] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.2.1.2.2.1.2,(zp false [9,20] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R Z3076 u28 28),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 20 1 (by decide)),(R (R (zp false [23,30,51] [] 0 0 (by decide)) u88 88) u95 95),bk65.1.2.2.2.1.1⟩,⟨Z962,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z962,Z962⟩,⟨Z1866,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1866,Z1866⟩,⟨bk49.1.2.2.2.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z270,(m.conC 4 (by decide)),Z270,Z270⟩,⟨Z1140,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1140,Z1140⟩,⟨Z2029,(R (R (zp true [26,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z2029,Z2029⟩,⟨(R Z2758 u62 62),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z392,(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),Z392,Z392⟩,⟨Z1301,(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨Z2177,(zp false [3,18] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨(R u64 Z2860 64),(R (R (zp false [5,23,30] [] 0 0 (by decide)) u88 88) u95 95),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u92 (R u80 Z610 80) 92),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 (R u80 Z610 80) 92),(R u92 (R u80 Z610 80) 92)⟩,⟨Z1525,(R (zp true [19,22,37] [] 0 0 (by decide)) u84 84),Z1525,Z1525⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R (R Z3261 u95 95) u128 128),(zp false [17,20,51] [] 0 0 (by decide)),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 25 4 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.1⟩,⟨Z1002,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),Z1002,Z1002⟩,⟨Z1888,(zp true [22,38,41] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z300,(zb 53 1 (by decide)),Z300,Z300⟩,⟨Z1157,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84),Z1157,Z1157⟩,⟨Z2056,(zp true [35,38,41] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2787,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z470,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),Z470,Z470⟩,⟨(R Z1330 u28 28),(R (R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,39] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk113.2.2.2.2.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R Z694 u16 16),(R (R (zp true [7,19,59] [] 0 0 (by decide)) u84 84) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1594 u32 32),(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨bk109.2.1.2.2.2.2,(zp false [18,20] [46] 0 1 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3345,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 11 1 (by decide)),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),bk65.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,26,28] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1776,(zp true [21,22,38] [] 0 0 (by decide)),Z1776,Z1776⟩,⟨bk49.1.1.2.1.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zb 33 3 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R Z188 u84 84)⟩,⟨Z1090,(zp true [11,26,28] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1973,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1973,Z1973⟩,⟨Z2660,(zp false [3,5,6] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z348,(m.conC 0 (by decide)),Z348,Z348⟩,⟨(R (R Z1198 u88 88) u95 95),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2081,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z2081,Z2081⟩,⟨Z2831,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z2831,Z2831⟩⟩,⟨⟨Z512,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z512,Z512⟩,⟨(R u92 Z1389 92),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 17 1 (by decide)),(R (R (zp false [23,24,29] [] 0 0 (by decide)) u88 88) u94 94),bk1.1.2.2.1.1⟩,⟨(R Z930 u84 84),(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1833,(zp true [21,37,41] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 41 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1107,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1107,Z1107⟩,⟨Z1994,(zp true [26,28,47] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,9,23] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z374 u16 16),(zp true [11,41] [32] 0 1 (by decide)),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1227 u32 32),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2098,(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z2098,Z2098⟩,⟨(R u64 Z2848 64),(zp false [5,17,57] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1477,(zp true [14,47,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk45.2.1.1.1.1,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 20 5 (by decide)),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.2⟩,⟨(R Z983 u84 84),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1875,(zp true [22,25,47] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [29,30] [40] 1 0 (by decide)) u94 94) u95 95),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z277,(zb 47 3 (by decide)),Z277,Z277⟩,⟨(R (R Z1145 u88 88) u94 94),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2043,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z2043,Z2043⟩,⟨Z2764,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),Z2764,Z2764⟩⟩,⟨⟨Z406,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),Z406,Z406⟩,⟨Z1306,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨Z2203,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z2203,Z2203⟩,⟨Z2878,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),Z2878,Z2878⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [7,14,28] [] 0 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R (R Z1541 u32 32) u62 62),(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u64 Z3272 64),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨Z141,(zb 26 4 (by decide)),(R (R (zp false [29,30,51] [] 0 0 (by decide)) u94 94) u95 95),Z141⟩,⟨Z1042,(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),Z1042,Z1042⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk113.2.1.2.2.1,(R (zp false [30,51] [40] 1 0 (by decide)) u95 95),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z309,(zb 54 0 (by decide)),Z309,Z309⟩,⟨Z1161,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z2060,(zp true [35,47,55] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2809,(zp false [3,24,39] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨Z477,(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),Z477,Z477⟩,⟨Z1342,(zp true [14,21,37] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,53] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2946,(R (zp false [6,9,30] [] 0 0 (by decide)) u95 95),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(zp true [7,21,26] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3372,(zp false [17,53,54] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 6 1 (by decide)),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),bk1.1.1.2.1.2.1⟩,⟨(R u80 Z752 80),(zp true [7,21,55] [] 0 0 (by decide)),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1753,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z1753,Z1753⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [18,39] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z160,(zb 29 2 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z160⟩,⟨Z1067,(zp true [11,21,41] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1939,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1939,Z1939⟩,⟨bk113.2.1.1.1.2.2,(zp false [33,51] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z330,(m.conC 9 (by decide)),Z330,Z330⟩,⟨Z1166,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u124 124),Z1166,Z1166⟩,⟨Z2065,(R (R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z2065,Z2065⟩,⟨Z2816,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2816,Z2816⟩⟩,⟨⟨Z489,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z489,Z489⟩,⟨Z1353,(zp true [14,22,26] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z2968 u62 62),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 13 0 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,35,37] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1781,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1781,Z1781⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 35 2 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1096,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1096,Z1096⟩,⟨Z1982,(zp true [25,37,47] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨(R (R Z2678 u84 84) u124 124),(R (zp false [3,5,30] [] 0 0 (by decide)) u95 95),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z353,(zb 62 4 (by decide)),Z353,Z353⟩,⟨Z1207,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z2086,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2086,Z2086⟩,⟨Z2837,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z2837,Z2837⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u96 (R u92 Z1440 92) 96),(zp true [14,28,62] [] 0 0 (by decide)),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨bk43.2.1.1.2.2.2,(zp false [6,54] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 0 (by decide)),(R (R (zp false [23,29,33] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.2.1.2.2.1⟩,⟨Z936,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨Z1850,(zp true [21,38,55] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z247,(zb 42 0 (by decide)),Z247,Z247⟩,⟨Z1112,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1112,Z1112⟩,⟨Z2008,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z2008,Z2008⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z380,(R (zp true [13,22] [16] 1 0 (by decide)) u78 78),Z380,Z380⟩,⟨Z1278,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),Z1278,Z1278⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,6] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2853,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u45 Z2312 45),(zp false [9,51] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z113,(zb 23 4 (by decide)),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),Z113⟩,⟨Z990,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z990,Z990⟩,⟨Z1881,(zp true [22,28,47] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z292,(zb 48 2 (by decide)),Z292,Z292⟩,⟨Z1150,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),Z1150,Z1150⟩,⟨Z2049,(zp true [28,47,62] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2779,(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),Z2779,Z2779⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1315,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1315,Z1315⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z2892 u88 88) u128 128),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1586,(R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1586,Z1586⟩,⟨bk45.2.2.1.1.2.1,(zp false [17,51] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3321,(zp false [17,24,57] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 7 2 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨(R u96 (R u80 Z813 80) 96),(zp true [7,22,38] [] 0 0 (by decide)),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1768,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1768,Z1768⟩,⟨(R u80 Z2476 80),(zp false [18,53] [46] 0 1 (by decide)),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z164,(zb 30 0 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z164⟩,⟨Z1072,(zp true [11,22,35] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1956,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1956,Z1956⟩,⟨Z2628,(zp false [39,54] [46] 0 1 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z336,(zb 57 4 (by decide)),Z336,Z336⟩,⟨Z1186,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z2069,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z2069,Z2069⟩,⟨Z2820,(zp false [3,33,39] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z505,(zp true [35,41] [32] 0 1 (by decide)),Z505,Z505⟩,⟨Z1378,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1378,Z1378⟩,⟨bk107.1.2.1.2.2.2,(zp false [6,9] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,(zb 14 0 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z905,(zp true [7,35,55] [] 0 0 (by decide)),Z905,Z905⟩,⟨bk43.1.1.2.2.1.1,(zp true [21,28,38] [] 0 0 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.1.1.2.1.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 38 0 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1100,(zp true [11,35,47] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1987,(R (zp true [25,47,59] [] 0 0 (by decide)) u124 124),Z1987,Z1987⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,6,20] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z359,(R (zp true [7,19] [32] 0 1 (by decide)) u84 84),Z359,Z359⟩,⟨Z1217,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1217,Z1217⟩,⟨Z2090,(R (R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z2090,Z2090⟩,⟨Z2841,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u124 124) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨bk107.2.1.2.1.2.1,(zp false [9,17] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3047 u124 124),(R (R (zp false [9,23,29] [] 0 0 (by decide)) u88 88) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 18 5 (by decide)),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u88 88) u94 94),bk65.1.2.1.2.2.2⟩,⟨Z958,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z958,Z958⟩,⟨Z1859,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1859,Z1859⟩,⟨bk49.1.2.2.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z263,(zb 44 0 (by decide)),Z263,Z263⟩,⟨Z1127,(R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1127,Z1127⟩,⟨Z2021,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z2021,Z2021⟩,⟨(R Z2755 u62 62),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z386,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z386,Z386⟩,⟨Z1287,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1287,Z1287⟩,⟨Z2155,(zp false [3,17] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨(R u64 Z2857 64),(zp false [5,20,57] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1517 u94 94),(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.2.1.1.1.1,(zp false [17,18] [40] 1 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3248,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3248,Z3248⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 24 2 (by decide)),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.1⟩,⟨Z996,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z996,Z996⟩,⟨Z1885,(zp true [22,35,47] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2574,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),Z2574,Z2574⟩⟩,⟨⟨(R Z297 u78 78),(zb 51 4 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1154,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1154,Z1154⟩,⟨Z2053,(zp true [35,37,38] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨(R Z2784 u126 126),(R (R (zp false [3,23,30] [] 0 0 (by decide)) u88 88) u95 95),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z455,(R (R (R (zp true [19,61] [32] 0 0 (by decide)) u62 62) u84 84) u126 126),Z455,Z455⟩,⟨Z1325,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1325,Z1325⟩,⟨bk43.1.2.2.1.1,(zp false [3,39] [40] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z688,(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),Z688,Z688⟩,⟨Z1590,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1590,Z1590⟩,⟨bk45.2.1.2.1.2.2,(zp false [17,54] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3326,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 9 3 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨(R u80 (R Z825 u78 78) 80),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1772,(R (R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u84 84) u124 124) u126 126),Z1772,Z1772⟩,⟨bk49.1.1.1.2.1,(zp false [18,57] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z174,(zb 33 0 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z174⟩,⟨Z1083,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1083,Z1083⟩,⟨Z1964,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1964,Z1964⟩,⟨Z2648,(zp false [53,54] [40] 1 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z345,(zb 59 2 (by decide)),Z345,Z345⟩,⟨(R (R Z1195 u88 88) u95 95),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2078,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2078,Z2078⟩,⟨Z2827,(zp false [3,39,57] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨Z509,(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),Z509,Z509⟩,⟨(R Z1384 u28 28),(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2242,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z2242,Z2242⟩,⟨(R Z2997 u126 126),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 14 4 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),bk1.1.2.1.2.1.1⟩,⟨Z926,(zp true [7,37,38] [] 0 0 (by decide)),Z926,Z926⟩,⟨bk107.1.1.2.2.1.1,(zp true [21,35,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.1.1.1,(R (R (zp false [23,29] [40] 1 0 (by decide)) u88 88) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 38 5 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1104,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1104,Z1104⟩,⟨Z1991,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1991,Z1991⟩,⟨bk113.2.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z366,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z366,Z366⟩,⟨Z1224,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1224,Z1224⟩,⟨Z2094,(R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z2094,Z2094⟩,⟨(R u64 Z2845 64),(zp false [5,17,51] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z565,(zp true [7,11,41] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1471,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1471,Z1471⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3105,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 20 2 (by decide)),(R (R (zp false [23,30,53] [] 0 0 (by decide)) u88 88) u95 95),bk65.1.2.1.1.2.1⟩,⟨Z979,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨Z1869,(R (R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z1869,Z1869⟩,⟨bk49.1.2.2.2.2.1,(zp false [24,54] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z272,(zb 47 0 (by decide)),Z272,Z272⟩,⟨(R (R Z1142 u88 88) u94 94),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2032,(R (R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u124 124) u126 126),Z2032,Z2032⟩,⟨(R Z2759 u62 62),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u80 Z394 80),(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1302,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1302,Z1302⟩,⟨Z2178,(zp false [3,20] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2867,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u92 Z611 92),(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1527,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1527,Z1527⟩,⟨bk109.2.1.1.1.2,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R (R Z3262 u95 95) u128 128),(zp false [17,20,53] [] 0 0 (by decide)),(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 26 0 (by decide)),(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),bk65.2.1.1.1.2.1⟩,⟨Z1005,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z1005,Z1005⟩,⟨Z1889,(zp true [22,38,47] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk49.2.1.1.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨Z304,(zb 53 2 (by decide)),Z304,Z304⟩,⟨Z1158,(R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84) u124 124),Z1158,Z1158⟩,⟨Z2057,(zp true [35,38,55] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2795,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),Z2795,Z2795⟩⟩,⟨⟨Z471,(zp true [22,38] [16] 1 0 (by decide)),Z471,Z471⟩,⟨(R u92 Z1335 92),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2225 43),(zp false [3,51] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk113.2.2.2.2.1.2,(zp false [5,39,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1596 u32 32),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨bk109.2.1.2.2.1,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3353,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 11 2 (by decide)),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1777,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1777,Z1777⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z189,(zb 33 4 (by decide)),Z189,Z189⟩,⟨Z1091,(zp true [11,26,35] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1975,(zp true [25,35,47] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2666,(zp false [3,5,9] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z349,(m.conC 1 (by decide)),Z349,Z349⟩,⟨(R (R Z1199 u88 88) u95 95),(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2082,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),Z2082,Z2082⟩,⟨Z2833,(zp false [5,6,39] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u92 Z1390 92),(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk43.2.1.2.1.1,(R (zp false [6,30] [40] 1 0 (by decide)) u95 95),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 17 2 (by decide)),(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),bk1.1.2.2.1.2.2⟩,⟨(R Z931 u84 84),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1837,(zp true [21,37,55] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 41 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1108,(zp true [11,41,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1995,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1995,Z1995⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z375 u16 16),(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1254,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1254,Z1254⟩,⟨Z2099,(R (zp true [55,59,62] [] 0 0 (by decide)) u124 124),Z2099,Z2099⟩,⟨(R u64 Z2849 64),(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1489,(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),Z1489,Z1489⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [9,30] [40] 1 0 (by decide)) u95 95),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 22 3 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.1⟩,⟨(R Z984 u84 84),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1876,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1876,Z1876⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z283,(m.conC 10 (by decide)),Z283,Z283⟩,⟨(R Z1146 u94 94),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2044,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z2044,Z2044⟩,⟨Z2770,(zp false [3,18,39] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1307,(R (R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u124 124) u126 126),Z1307,Z1307⟩,⟨Z2204,(zp false [3,24] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R (R Z2888 u88 88) u128 128),(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,14,55] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1545 u32 32) u62 62),(R (zp true [19,25,28] [] 0 0 (by decide)) u84 84),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨bk109.1.2.1.2.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u64 Z3281 64),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨Z148,(zb 28 0 (by decide)),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u95 95),Z148⟩,⟨Z1044,(R (R (zp true [11,19,59] [] 0 0 (by decide)) u84 84) u124 124),Z1044,Z1044⟩,⟨bk109.1.1.2.1.1,(zp true [22,38,62] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [30,51] [46] 0 1 (by decide)) u95 95),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z310,(zb 54 1 (by decide)),Z310,Z310⟩,⟨Z1162,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z2061,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),Z2061,Z2061⟩,⟨Z2810,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u94 94) u95 95),Z2810,Z2810⟩⟩,⟨⟨Z478,(R (R (zp true [25,61] [16] 0 0 (by decide)) u62 62) u126 126),Z478,Z478⟩,⟨Z1343,(zp true [14,21,38] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨bk107.2.1.1.1.1,(zp false [3,54] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2949,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z2949,Z2949⟩⟩,⟨⟨(R Z748 u16 16),(zp true [7,21,28] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3373,(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
