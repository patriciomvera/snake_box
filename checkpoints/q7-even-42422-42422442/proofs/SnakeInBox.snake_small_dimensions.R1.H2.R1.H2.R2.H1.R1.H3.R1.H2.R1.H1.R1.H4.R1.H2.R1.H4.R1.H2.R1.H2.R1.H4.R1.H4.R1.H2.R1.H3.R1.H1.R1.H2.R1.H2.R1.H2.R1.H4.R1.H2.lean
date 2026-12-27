import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s34716 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506557) (lf 1062946280223637542) (lf 57349)) (node (lf 59927477723149) (lf 1080958476085477420) (lf 59927477723149) (lf 59927477723149)) (node (lf 130305886871693) (lf 8855392028460266979400) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 9002812823478508863496) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1006739467) (lf 113260637044800) (lf 882808892869345340) (lf 1006739467)) (node (lf 4094107685) (lf 1116992771199516718) (lf 4094107685) (lf 4094107685)) (node (lf 778263) (lf 1144050653250683000) (lf 778263) (lf 778263)) (node (lf 134706416615636) (lf 882802293383659532) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1220745) (lf 94562295316510) (lf 1153052359107919932) (lf 1220745)) (node (lf 138001394393267) (lf 927841584031465526) (lf 138001394393267) (lf 138001394393267)) (node (lf 778319) (lf 950360687853895722) (lf 778319) (lf 778319)) (node (lf 141304358985919) (lf 1044931880103510030) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 819747502366670982) (lf 1080977167783411742) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1614019) (lf 9371873833230728282170) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 140753327775852) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359035) (lf 7010510435711887654948) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 10939269150) (lf 828759099868381226) (lf 1335443)) (node (lf 130304007577741) (lf 7822257251347178405932) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405532717199) (lf 9150512914241415659596) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 8781713103371979554824) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 11610988683) (lf 1144024267454660680) (lf 1071984266475061352) (lf 11610988683)) (node (lf 34638307680295) (lf 116553870213166) (lf 34638307680295) (lf 34638307680295)) (node (lf 1630359) (lf 1062972117002059788) (lf 1630359) (lf 1630359)) (node (lf 66528306077753) (lf 1153022669072302092) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269909) (lf 131948911902750) (lf 1269909) (lf 1269909)) (node (lf 1548349) (lf 9150503894947532996662) (lf 1548349) (lf 1548349)) (node (lf 1876131) (lf 116011094638652) (lf 1876131) (lf 1876131)) (node (lf 141304291852528) (lf 6272631656766815633428) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 101716168335525) (lf 139646433460254) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 954873077803057216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789388457) (lf 6124958618387998687240) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342661) (lf 882802294994272292) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 107213926957100) (lf 8560136020396645777450) (lf 11074084997)) (node (lf 61026049810447) (lf 900814489917128748) (lf 61026049810447) (lf 61026049810447)) (node (lf 925775) (lf 954876377143345230) (lf 925775) (lf 925775)) (node (lf 141303419363561) (lf 9002677717688710758412) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 113259295359110) (lf 116561319788628) (lf 9002857882564526833714) (lf 113259295359110)) (node (lf 9076653869361651925158) (lf 1117004865827602478) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 950352989795991572) (lf 1007709) (lf 1007709)) (node (lf 141303956185273) (lf 9003074034455920082956) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990895282450497676) (lf 927843783054671902) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 35738356244511) (lf 1144014369366736950) (lf 35738356244511) (lf 35738356244511)) (node (lf 7315693637) (lf 950367285460631602) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 828759098391986196) (lf 3359007) (lf 3359007))) (node (node (lf 128104984289417) (lf 92365419561000) (lf 128104984289417) (lf 128104984289417)) (node (lf 7047028745) (lf 1117005965339246656) (lf 7047028745) (lf 7047028745)) (node (lf 7449960491) (lf 792723703497785352) (lf 7449960491) (lf 7449960491)) (node (lf 3514795) (lf 8781478931584518651940) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 954863187500105782) (lf 828760199782662194) (lf 13355835527)) (node (lf 133603213631667) (lf 8855392013067104190508) (lf 133603213631667) (lf 133603213631667)) (node (lf 1744981) (lf 1117009263874277460) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 1153012773467504652) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295408787) (lf 1144050657881211000) (lf 1153051259327840312) (lf 14295408787)) (node (lf 16711622839) (lf 1117024657037197358) (lf 16711622839) (lf 16711622839)) (node (lf 1728667) (lf 950362886474530852) (lf 1728667) (lf 1728667)) (node (lf 16846250171) (lf 1153011674090078222) (lf 16846250171) (lf 16846250171))) (node (node (lf 125905692598437) (lf 918844280247222302) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216672799) (lf 900822186498523194) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892455) (lf 1062965523153518652) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 9002839851673342902292) (lf 3162411) (lf 3162411))) (node (node (lf 129204227498123) (lf 8855355982071061905448) (lf 129204227498123) (lf 129204227498123)) (node (lf 99740291179273090748661770) (lf 1144050653250650176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727060930605) (lf 792727002032717832) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162479) (lf 1153029267752779812) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 1153019372282200102) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 819749694476828716) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629901) (lf 1080973869248675912) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826572574767) (lf 8560136001704948105224) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9597722763) (lf 10939531328) (lf 1098981674983522364) (lf 9597722763)) (node (lf 7852204069) (lf 900822184887795758) (lf 7852204069) (lf 7852204069)) (node (lf 1777875) (lf 950362884595482632) (lf 1777875) (lf 1777875)) (node (lf 8121147447) (lf 1098975075497836556) (lf 8121147447) (lf 8121147447))) (node (node (lf 1515657) (lf 94564442800158) (lf 8707908145663846449220) (lf 1515657)) (node (lf 105015911276699) (lf 1116992771199598646) (lf 105015911276699) (lf 105015911276699)) (node (lf 2089183) (lf 950367284923760682) (lf 2089183) (lf 2089183)) (node (lf 140204578889919) (lf 140749300678670) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1035927981061849222) (lf 1080980466318344222) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 954865383906115642) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807456308923179341512744) (lf 5239505895649074839560) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522875) (lf 6789167521225479897124) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 10939531294) (lf 1044931881982558250) (lf 872488965)) (node (lf 130304812884109) (lf 900814488306450476) (lf 130304812884109) (lf 130304812884109)) (node (lf 1071978770998050958) (lf 8855392030659290234956) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1080995317913796814) (lf 6051171644292049518604) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13758734477) (lf 954876383787122766) (lf 1099008063262589036) (lf 13758734477)) (node (lf 101717107957927) (lf 8322023470) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288981) (lf 1004392886386851854) (lf 6510288981) (lf 6510288981)) (node (lf 13872496543862660726840) (lf 8707709956493916209164) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12684845205) (lf 837769590141796382) (lf 12684845205) (lf 12684845205)) (node (lf 4094124077) (lf 927841585239539766) (lf 4094124077) (lf 4094124077)) (node (lf 1892515) (lf 127557510234216) (lf 1892515) (lf 1892515)) (node (lf 3252619) (lf 6936714443421567451156) (lf 3252619) (lf 3252619))) (node (node (lf 97318121824393) (lf 774711499179786280) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 109959484866624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803241) (lf 6936615357632695353352) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375445) (lf 1098975077108449316) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 102265520603182) (lf 1153024870108856362) (lf 13221601413)) (node (lf 11142328850567594852390) (lf 7600977387255553949740) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7584096333) (lf 9371900865823608832078) (lf 7584096333) (lf 7584096333)) (node (lf 132507057856689) (lf 6567779557548658819084) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 106505) (lf 136350381572192) (lf 1153025970157371442) (lf 106505)) (node (lf 9076653868811560468630) (lf 113256140750894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007643) (lf 1004406080929234964) (lf 1007643) (lf 1007643)) (node (lf 9445854497302812229816) (lf 6124985643284297842702) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572064459407374) (lf 1116994970222805022) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956087) (lf 9372062982216054931510) (lf 69823350956087) (lf 69823350956087)) (node (lf 6778560549) (lf 1099000916571226162) (lf 6778560549) (lf 6778560549)) (node (lf 3490079) (lf 1044931880506163220) (lf 3490079) (lf 3490079))) (node (node (lf 8560118009301034123400) (lf 837761896110571560) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906181) (lf 1080980466318344256) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726091) (lf 7231862342004387381256) (lf 15906726091) (lf 15906726091)) (node (lf 3260771) (lf 7231970443788607258660) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1122313) (lf 100066497888310) (lf 1071954579661111346) (lf 1122313)) (node (lf 1089973376418857106) (lf 1080958476085887020) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762974726248130400632852) (lf 1080980467123880020) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566579) (lf 6936741460621285212172) (lf 8389566579) (lf 8389566579))) (node (node (lf 14295408773) (lf 92362064068638) (lf 9002866895261339729980) (lf 14295408773)) (node (lf 34638710399027) (lf 139646433460270) (lf 34638710399027) (lf 34638710399027)) (node (lf 9224371956932425629850) (lf 1062972118612672548) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347516) (lf 8560036925811680657422) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1026913085091496068) (lf 1080973869248479262) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 139650796044470) (lf 9371846811632964010042) (lf 139650796044470) (lf 139650796044470)) (node (lf 16040927463) (lf 1098994320172548156) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 8781496937186935144468) (lf 3326251) (lf 3326251))) (node (node (lf 8633913990596238000266) (lf 927833890537193512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772278987) (lf 918844281589432392) (lf 15772278987) (lf 15772278987)) (node (lf 110016382146554406048989228) (lf 8707628889501600137224) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3252619) (lf 8781713118765142343716) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3539327) (lf 8781496947082539794470) (lf 1335429)) (node (lf 103915460059277) (lf 7822239236948668891180) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062970472097464460) (lf 9150666034429723279432) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110620845065368920025317422) (lf 1153024867827154952) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403045515) (lf 10939760704) (lf 1098982774495150142) (lf 10403045515)) (node (lf 7852236821) (lf 102261024309294) (lf 7852236821) (lf 7852236821)) (node (lf 1777815) (lf 950352989259120652) (lf 1777815) (lf 1777815)) (node (lf 16712130791) (lf 8707664920497642422284) (lf 16712130791) (lf 16712130791))) (node (node (lf 972878684649324680) (lf 1144008871808172062) (lf 1153055658179723332) (lf 972878684649324680)) (node (lf 102816351084699) (lf 900819987475267638) (lf 102816351084699) (lf 102816351084699)) (node (lf 876647) (lf 1071972721200316458) (lf 876647) (lf 876647)) (node (lf 9445881521099733975230) (lf 8560136005003482988558) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727112241189) (lf 131948912312350) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111747322053) (lf 102262903668794) (lf 117111747322053) (lf 117111747322053)) (node (lf 136905372803303) (lf 6789032397843495747592) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440961) (lf 8707628904894762926116) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 10939760670) (lf 140749300908074) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 94564442964012) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510207053) (lf 1080976068271931468) (lf 6510207053) (lf 6510207053)) (node (lf 1974385) (lf 6936615359831718608908) (lf 1974385) (lf 1974385))) (node (node (lf 5301854223) (lf 113262784905294) (lf 140753864360052) (lf 5301854223)) (node (lf 101717107859607) (lf 1080973869248479278) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120967257) (lf 122607358820366) (lf 8120967257) (lf 8120967257)) (node (lf 141303956300009) (lf 8560145011103226118156) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1810581) (lf 100062001020958) (lf 1810581) (lf 1810581)) (node (lf 8389140541) (lf 9371873831031705026614) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 130856045117550) (lf 1990819) (lf 1990819)) (node (lf 3178761) (lf 1153011674492731412) (lf 3178761) (lf 3178761))) (node (node (lf 101716705222821) (lf 7822194198753371848744) (lf 101716705222821) (lf 101716705222821)) (node (lf 15503843527) (lf 112156629106752) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052579048063144) (lf 1152999579059339272) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359067) (lf 7010564478907416199204) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 13087014958) (lf 8707746001783609655338) (lf 1105927)) (node (lf 131953275011240) (lf 918828890305691692) (lf 131953275011240) (lf 131953275011240)) (node (lf 794697) (lf 1144027563506270286) (lf 794697) (lf 794697)) (node (lf 1085498367919587504) (lf 8560027917512914272268) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12013723795) (lf 13087244384) (lf 7010609525898806263864) (lf 12013723795)) (node (lf 35737953558569) (lf 1144027563506122798) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810635) (lf 140752454844436) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 6125057700878335901710) (lf 2056315) (lf 2056315))) (node (node (lf 417827) (lf 112155286831134) (lf 417827) (lf 417827)) (node (lf 34638576148527) (lf 927843783054721082) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638241445) (lf 1004406083345154104) (lf 15638241445) (lf 15638241445)) (node (lf 3227941) (lf 140749300727828) (lf 3227941) (lf 3227941))) (node (node (lf 25841543503883) (lf 1116985074618204200) (lf 25841543503883) (lf 25841543503883)) (node (lf 1044953874296258756) (lf 131948912312384) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040943787) (lf 9002749773083725561864) (lf 16040943787) (lf 16040943787)) (node (lf 3228009) (lf 9002857874867945439268) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11342520455) (lf 927843788759089210) (lf 855785096081817656) (lf 11342520455)) (node (lf 3825623061) (lf 1144008871808827436) (lf 3825623061) (lf 3825623061)) (node (lf 134704470204565) (lf 131949717749856) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131093) (lf 8707628891700623392780) (lf 8121131093) (lf 8121131093))) (node (node (lf 1237127) (lf 92365419511838) (lf 9002893916859104002108) (lf 1237127)) (node (lf 94905178124558541550665754) (lf 7822257256844736544822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402717) (lf 140752454975524) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 6936741461720796839950) (lf 2089087) (lf 2089087))) (node (node (lf 88858040197222780681601030) (lf 927853678659469342) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047702584) (lf 9150503897146556252218) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 1062972120357503038) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 1153025968144105492) (lf 3162419) (lf 3162419))) (node (node (lf 24741897609229) (lf 1116985074618466344) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996997) (lf 9371864833728054919240) (lf 5167996997) (lf 5167996997)) (node (lf 132507057823949) (lf 846773496096194568) (lf 132507057823949) (lf 132507057823949)) (node (lf 3449251) (lf 792727004045983782) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 10939121694) (lf 1153049059096592422) (lf 1597575)) (node (lf 97318390243469) (lf 9371765739143089799212) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731087) (lf 9372062992111659581512) (lf 7449731087) (lf 7449731087)) (node (lf 132507192090831) (lf 1153029265873731592) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 13624500363) (lf 954873083104755784) (lf 1071964475265761348) (lf 13624500363)) (node (lf 11363716799950965997588) (lf 1144016568389681198) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1827015) (lf 950362884863918092) (lf 1827015) (lf 1827015)) (node (lf 17114783975) (lf 8560117989505461846028) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269899) (lf 109955994992670) (lf 1153055660864077932) (lf 1269899)) (node (lf 9224227824150620029082) (lf 9371846809433940754486) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 140752455024682) (lf 1892581) (lf 1892581)) (node (lf 141304358969585) (lf 8781695092272004923406) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 57728185999397) (lf 1117024657037197342) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111478853765) (lf 1116994970491748410) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915945) (lf 8781280757807751200776) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178821) (lf 801737501701455908) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630683653) (lf 92369915854888) (lf 8707691958588081111082) (lf 4630683653)) (node (lf 25841409253391) (lf 1144008871808335916) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583948873) (lf 1080976069077368908) (lf 7583948873) (lf 7583948873)) (node (lf 7584194665) (lf 792714907673067532) (lf 7584194665) (lf 7584194665))) (node (node (lf 113259295359110) (lf 1080980469741125716) (lf 9002839868166017318962) (lf 113259295359110)) (node (lf 135802505322675) (lf 927853678659469358) (lf 135802505322675) (lf 135802505322675)) (node (lf 1777877) (lf 1071979316391034894) (lf 1777877) (lf 1777877)) (node (lf 141303956283577) (lf 1153029266142167052) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12684796045) (lf 1144014369366392862) (lf 12684796045) (lf 12684796045)) (node (lf 12685099180) (lf 9371900852629469298742) (lf 12685099180) (lf 12685099180)) (node (lf 7852597349) (lf 17181696176) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 6936741465019331723284) (lf 3244301) (lf 3244301))) (node (node (lf 128105521160357) (lf 774711503206318120) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 1144026463994478656) (lf 1646665) (lf 1646665)) (node (lf 9150666052578913616040) (lf 6567707497755597504520) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375457) (lf 1153019372147982372) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208302727) (lf 837769597188259894) (lf 8781713122063677227050) (lf 11208302727)) (node (lf 1466419) (lf 9150512896649229615148) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 1117005965608026190) (lf 1745107) (lf 1745107)) (node (lf 1990771) (lf 1153011673955860492) (lf 1990771) (lf 1990771))) (node (node (lf 5704425491) (lf 1144046257687216240) (lf 1153024871048380472) (lf 5704425491)) (node (lf 8120639529) (lf 131948912312366) (lf 8120639529) (lf 8120639529)) (node (lf 2056415) (lf 950357388916310052) (lf 2056415) (lf 2056415)) (node (lf 17114816755) (lf 8560027918612425900046) (lf 17114816755) (lf 17114816755))) (node (node (lf 1466531) (lf 131948912050206) (lf 1466531) (lf 1466531)) (node (lf 69823216705583) (lf 1116994970222854202) (lf 69823216705583) (lf 69823216705583)) (node (lf 16443547845) (lf 1099000916973879352) (lf 16443547845) (lf 16443547845)) (node (lf 3211559) (lf 9002812830075578630164) (lf 3211559) (lf 3211559))) (node (node (lf 90068884532266470469812234) (lf 900812290893873192) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1044953874296258696) (lf 1117024657037197376) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1941613) (lf 6567788562548890320904) (lf 1941613) (lf 1941613)) (node (lf 3195245) (lf 9002866882067200196644) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13490004101) (lf 1080966176089964602) (lf 1071957878195994680) (lf 13490004101)) (node (lf 7852236851) (lf 927841584031383598) (lf 7852236851) (lf 7852236851)) (node (lf 9003002017000365523092) (lf 139646433460320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1117027414004498644) (lf 801737500090843148) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1237141) (lf 1144006672784883742) (lf 1153049060572987452) (lf 1237141)) (node (lf 105016045559963) (lf 837769594571014198) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832804045) (lf 1004406082137194534) (lf 14832804045) (lf 14832804045)) (node (lf 14093884494345342271550) (lf 828759097989333006) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 88859811120685952352403462) (lf 1117004865827602462) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 175926223028280) (lf 927843784262795322) (lf 175926223028280) (lf 175926223028280)) (node (lf 9076870068535266164902) (lf 1098994320709419076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359031) (lf 1153055654958497812) (lf 3359031) (lf 3359031))) (node (node (lf 59926403964941) (lf 819749693805674540) (lf 59926403964941) (lf 59926403964941)) (node (lf 7315496973) (lf 9150512912042392404040) (lf 7315496973) (lf 7315496973)) (node (lf 1080994218402152652) (lf 1071953477465128968) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3219847) (lf 828759099599945766) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3539325) (lf 1071953479478394918) (lf 90117)) (node (lf 97318390292645) (lf 94566321864748) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 9150539933640156676168) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994217999302828) (lf 8781478916191355863048) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 2885787659) (lf 113262784528448) (lf 1044938479454978108) (lf 2885787659)) (node (lf 4094107669) (lf 100063880069166) (lf 4094107669) (lf 4094107669)) (node (lf 974919) (lf 950352988990685192) (lf 974919) (lf 974919)) (node (lf 136355885383892) (lf 1044931879969292300) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 1515669) (lf 900814488306286622) (lf 1153055657642852412) (lf 1515669)) (node (lf 103916399583387) (lf 954863182198341686) (lf 103916399583387) (lf 103916399583387)) (node (lf 1040479) (lf 950362886877184042) (lf 1040479) (lf 1040479)) (node (lf 141304358953199) (lf 1062946278613024782) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1035927981128999074) (lf 1117005965339246622) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630403) (lf 954865382027067450) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 140753327874156) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391803) (lf 1153012775078117412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 109962102112286) (lf 846773498377895978) (lf 1597587)) (node (lf 103915460010125) (lf 9150422824656682041388) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405532684431) (lf 927853681746493516) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773452495) (lf 1153051256106614792) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13758472331) (lf 112161125564492) (lf 1099005864239333480) (lf 13758472331)) (node (lf 93696104730989123407855638) (lf 6442975278) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023575) (lf 1098994316951322636) (lf 2023575) (lf 2023575)) (node (lf 13872496543863466164312) (lf 7010609501709550452748) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269901) (lf 136347495284766) (lf 1269901) (lf 1269901)) (node (lf 4362575931) (lf 918834387863830582) (lf 4362575931) (lf 4362575931)) (node (lf 1925351) (lf 122608164405308) (lf 1925351) (lf 1925351)) (node (lf 17249009904) (lf 792723704303091732) (lf 17249009904) (lf 17249009904))) (node (node (lf 92919941079177) (lf 774711497971826728) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 109957605818432) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835899561) (lf 6272532570977943535624) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342667) (lf 1044931881579905060) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 954857689941966892) (lf 8707709972986590625834) (lf 13221568645)) (node (lf 61027123585063) (lf 8855337969871575646252) (lf 61027123585063) (lf 61027123585063)) (node (lf 6510190665) (lf 8855392031758801862734) (lf 6510190665) (lf 6510190665)) (node (lf 132507192074417) (lf 1153002877862707212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1006739465) (lf 1144030864524427348) (lf 1153024870645727282) (lf 1006739465)) (node (lf 9076653869361651925142) (lf 112158508154926) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 116010289102868) (lf 761883) (lf 761883)) (node (lf 141303956054201) (lf 1153051256375050252) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10551960982613777399830) (lf 954865381221548062) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956091) (lf 1080963974449463350) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315693605) (lf 1062965522482430002) (lf 7315693605) (lf 7315693605)) (node (lf 3408159) (lf 846773496901500948) (lf 3408159) (lf 3408159))) (node (node (lf 8560118009301034123428) (lf 1080956277062221864) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147973) (lf 113258019799104) (lf 128106595147973) (lf 128106595147973)) (node (lf 7181262891) (lf 6567779555349635563528) (lf 7181262891) (lf 7181262891)) (node (lf 3539297) (lf 9002839860469435924516) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208417415) (lf 954870335600754742) (lf 882803395311206450) (lf 11208417415)) (node (lf 837769598262853778) (lf 9150539918246993887276) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135043605) (lf 116556554829908) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 792727002301153292) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220741) (lf 139648916504700) (lf 1153055657374416952) (lf 1220741)) (node (lf 16711622825) (lf 131949717749806) (lf 16711622825) (lf 16711622825)) (node (lf 2056395) (lf 1004406082002976804) (lf 2056395) (lf 2056395)) (node (lf 1144052310303654074) (lf 792724803412082702) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 774711505958748292) (lf 927851479636181022) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 69823216607263) (lf 8855337977568157040698) (lf 69823216607263) (lf 69823216607263)) (node (lf 7449944167) (lf 1062972120223285308) (lf 7449944167) (lf 7449944167)) (node (lf 3195179) (lf 1153022669609173012) (lf 3195179) (lf 3195179))) (node (node (lf 837764100167843978) (lf 918826691282436136) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13893214411) (lf 139646433460288) (lf 13893214411) (lf 13893214411)) (node (lf 62129722466349) (lf 6936741458422261956616) (lf 62129722466349) (lf 62129722466349)) (node (lf 3244399) (lf 8707908128071660404772) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 7010609516003201613862) (lf 1106053)) (node (lf 103915460059301) (lf 7379517379178834346028) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472097464516) (lf 1117002666804510792) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856700463) (lf 8707709954294892953608) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10403029131) (lf 13087014976) (lf 140750106263612) (lf 10403029131)) (node (lf 7852204053) (lf 918836583665713198) (lf 7852204053) (lf 7852204053)) (node (lf 1827033) (lf 140751649439752) (lf 1827033) (lf 1827033)) (node (lf 8523800631) (lf 140749300662284) (lf 8523800631) (lf 8523800631))) (node (node (lf 1777801) (lf 1080958476085461022) (lf 1153049061109858372) (lf 1777801)) (node (lf 138001528610995) (lf 100063880151094) (lf 138001528610995) (lf 138001528610995)) (node (lf 1585320401457348696) (lf 1044951123436044330) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204578824383) (lf 1153019370671587342) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1384489) (lf 1117009263874179102) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 9371900854828492554298) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751456828358694338600) (lf 6051162634893771505672) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 6936741473815424745508) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 13087014942) (lf 1062946280492073002) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 918828887084367916) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071978770998018190) (lf 9150539935839179931724) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1144046262788374734) (lf 6272532573176966791180) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 918828891447050372) (lf 113262784675918) (lf 140753327489132) (lf 918828891447050372)) (node (lf 105015777091751) (lf 139646432968750) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973385289) (lf 950352989393338382) (lf 5973385289) (lf 5973385289)) (node (lf 13872496542763149099064) (lf 8781496932788888633356) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12684845197) (lf 100059853537310) (lf 12684845197) (lf 12684845197)) (node (lf 8389107771) (lf 8855364996966898057270) (lf 8389107771) (lf 8389107771)) (node (lf 1990891) (lf 127558315540584) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 7010501419716539875348) (lf 3285391) (lf 3285391))) (node (node (lf 128104984289447) (lf 7379472340983537303592) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893181639) (lf 1144024264971190336) (lf 13893181639) (lf 13893181639)) (node (lf 132506789159081) (lf 8559928836122088685576) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391829) (lf 140749300858916) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 102259078152238) (lf 8707718980185845383210) (lf 11074183301)) (node (lf 11142328850567594819598) (lf 918828888426643500) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 794701) (lf 1080977167783559246) (lf 794701) (lf 794701)) (node (lf 141303419347121) (lf 6789140486433576091660) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1204243) (lf 136352529055840) (lf 9002893911361545863218) (lf 1204243)) (node (lf 1515577) (lf 1080977167783411758) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 950367283447365652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9187586568371679461560) (lf 8781316789903305113614) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 303139) (lf 102262903357470) (lf 303139) (lf 303139)) (node (lf 35738356146207) (lf 1144014369366966326) (lf 35738356146207) (lf 35738356146207)) (node (lf 15906709733) (lf 140751649783858) (lf 15906709733) (lf 15906709733)) (node (lf 3522847) (lf 1062946279015677972) (lf 3522847) (lf 3522847))) (node (node (lf 8560118009301034107016) (lf 918826688061112360) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502109321) (lf 1117009263874179136) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726059) (lf 8560027915313891016712) (lf 15906726059) (lf 15906726059)) (node (lf 3309923) (lf 8560136017098110894116) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2751537159) (lf 1144014371850010678) (lf 1098976177425383474) (lf 2751537159)) (node (lf 8929061901273685835922) (lf 94566322274348) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974708232082422267924) (lf 9372026969911710318676) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852679253) (lf 7010528436916257636364) (lf 7852679253) (lf 7852679253))) (node (node (lf 1237015) (lf 819747494782369822) (lf 1153025970828460092) (lf 1237015)) (node (lf 34638710399019) (lf 837769590544482358) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810525) (lf 1098994318561935396) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675216444) (lf 8707610878401625505806) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1026915284114751620) (lf 1117002666804314142) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 139650796044470) (lf 7600977394952135344186) (lf 139650796044470) (lf 139650796044470)) (node (lf 16577798375) (lf 140750105501756) (lf 16577798375) (lf 16577798375)) (node (lf 3359023) (lf 9002857866071852417044) (lf 3359023) (lf 3359023))) (node (node (lf 1053944578863022218) (lf 954855486422417448) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893197963) (lf 8855355999663247949896) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873101) (lf 1153014972222357512) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375481) (lf 9003074047650059616292) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138823) (lf 92369915805726) (lf 1153024869840420902) (lf 1138823)) (node (lf 130304812884139) (lf 8855256905078282829868) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854107422429315212) (lf 1080973870054113352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110621361578709332567638062) (lf 8560145008904202862600) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 11476787339) (lf 13087244352) (lf 140750240481342) (lf 11476787339)) (node (lf 7852040213) (lf 1080966172666970158) (lf 7852040213) (lf 7852040213)) (node (lf 1728711) (lf 116010289037324) (lf 1728711) (lf 1728711)) (node (lf 16712130743) (lf 9002812825677532119052) (lf 16712130743) (lf 16712130743))) (node (node (lf 1269787) (lf 100059182383134) (lf 1153052362060709992) (lf 1269787)) (node (lf 138001260109995) (lf 8855337975369133785142) (lf 138001260109995) (lf 138001260109995)) (node (lf 843843) (lf 1071979318270083114) (lf 843843) (lf 843843)) (node (lf 9445881521099197104318) (lf 8707709957593427836942) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 57728185999399) (lf 136347495694366) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840344261) (lf 1144016568389992506) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404873) (lf 6936606350433440595976) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506497) (lf 8781415881189735350308) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2483134469) (lf 139648916504606) (lf 8707664936990316838954) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 1080958476085624876) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583948877) (lf 1117004865827766348) (lf 7583948877) (lf 7583948877)) (node (lf 62129856946281) (lf 8559928838321111941132) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301985295) (lf 1144027568137027662) (lf 6936804531906789441586) (lf 5301985295)) (node (lf 135802102669479) (lf 1117002666804314158) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 1004406080526581774) (lf 8120901705) (lf 8120901705)) (node (lf 136905775456441) (lf 8707718963693170966540) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1548429) (lf 1080963973643681822) (lf 1548429) (lf 1548429)) (node (lf 68723839311917) (lf 954863183003811894) (lf 68723839311917) (lf 68723839311917)) (node (lf 8929278100447367282850) (lf 130856850423918) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 8560036929110215540756) (lf 3293449) (lf 3293449))) (node (node (lf 97318121808009) (lf 774711501327269928) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893165191) (lf 1080976068271767616) (lf 13893165191) (lf 13893165191)) (node (lf 8855486620552901755048) (lf 6051198663690790535176) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3391835) (lf 8707664933691781955620) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 131952334995502) (lf 1153029268155433002) (lf 2617319431)) (node (lf 131953275011240) (lf 9371864818334892130348) (lf 131953275011240) (lf 131953275011240)) (node (lf 925769) (lf 9150666037728258162766) (lf 925769) (lf 925769)) (node (lf 1153054011731837104) (lf 8707601870102859120652) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013756563) (lf 139648916504672) (lf 8707709980683172020280) (lf 12013756563)) (node (lf 66524816023607) (lf 116554675683374) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056413) (lf 950352990869733412) (lf 2056413) (lf 2056413)) (node (lf 8523849851) (lf 6272631653468280750094) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351843) (lf 113254932676638) (lf 1351843) (lf 1351843)) (node (lf 34638576148511) (lf 954865381221597242) (lf 34638576148511) (lf 34638576148511)) (node (lf 16443613413) (lf 950363987328352312) (lf 16443613413) (lf 16443613413)) (node (lf 3309861) (lf 6789203541226405904404) (lf 3309861) (lf 3309861))) (node (node (lf 90067113590792198824411146) (lf 92367298756648) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972888033719779464) (lf 136347495694400) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846250155) (lf 1153011673687425032) (lf 16846250155) (lf 16846250155)) (node (lf 3309929) (lf 1153024869706203172) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13490004103) (lf 954865386523361338) (lf 882806693846089784) (lf 13490004103)) (node (lf 7852204083) (lf 837769590141796398) (lf 7852204083) (lf 7852204083)) (node (lf 9003002018649834406084) (lf 1144046255204073568) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566549) (lf 8781415867995595816972) (lf 8389566549) (lf 8389566549))) (node (node (lf 1499287) (lf 1080956277062172702) (lf 1153029269363392572) (lf 1499287)) (node (lf 94905178124558541550600218) (lf 837769592691966006) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820749) (lf 950352991003951142) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529118) (lf 8560054940210190172174) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88859811120685952419553314) (lf 954875276826345502) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047702584) (lf 918836586887086138) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 1071979319612260414) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 1153029266679037972) (lf 3277107) (lf 3277107))) (node (node (lf 59926403964965) (lf 92367299018792) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710789) (lf 7822347338732888768584) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 882802293115224072) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506553) (lf 6936741474914936373286) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204363) (lf 100066497314846) (lf 1153051258119880742) (lf 1204363)) (node (lf 130304007577765) (lf 7379535393577343860780) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 1144024264971616328) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735783) (lf 8707908112678497615880) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1155085) (lf 109964249792584) (lf 1098986073030033476) (lf 1155085)) (node (lf 1499191) (lf 109955995140142) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 1004406080392364044) (lf 2023647) (lf 2023647)) (node (lf 17114783927) (lf 8707691942095406694412) (lf 17114783927) (lf 17114783927))) (node (node (lf 1532059) (lf 112155286683678) (lf 1153055660998295662) (lf 1532059)) (node (lf 9224227824150619963546) (lf 7822338321638029361206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 122607493316658) (lf 1925349) (lf 1925349)) (node (lf 141304291852528) (lf 8781713106670514438158) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 57727112224777) (lf 131949717749790) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907571875973) (lf 1144016568390221882) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608430249) (lf 1152998479547695112) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195205) (lf 828759099465728036) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630814725) (lf 92369916002344) (lf 1153022671085568042) (lf 4630814725)) (node (lf 61026049810471) (lf 7527172396562072010796) (lf 61026049810471) (lf 61026049810471)) (node (lf 647241) (lf 1117004866096398412) (lf 647241) (lf 647241)) (node (lf 132507192107241) (lf 6936642381429482881036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 113259295359110) (lf 1117009266760155220) (lf 1153022671622438962) (lf 113259295359110)) (node (lf 105015642742935) (lf 954875276826345518) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 1098994317085540366) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238745) (lf 8707908114877520871436) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14832279693) (lf 102258876825630) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 1080963973644025910) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 950360688390766642) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 8707628896098669903892) (lf 3293453) (lf 3293453))) (node (node (lf 128104447385737) (lf 9371720700947792756776) (lf 128104447385737) (lf 128104447385737)) (node (lf 7047028805) (lf 954876376337989696) (lf 7047028805) (lf 7047028805)) (node (lf 1925227) (lf 6936642379230459625480) (lf 1925227) (lf 1925227)) (node (lf 3408225) (lf 6936804524210208047140) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13355786375) (lf 100066497396790) (lf 9003074050948594499626) (lf 13355786375)) (node (lf 3959873587) (lf 927836089560449068) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 9372062995410194464846) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 792724803277864972) (lf 16577896691) (lf 16577896691))) (node (node (lf 1243039678052057092) (lf 136350381604984) (lf 1153025970560024632) (lf 1243039678052057092)) (node (lf 66524816023593) (lf 136347495694382) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826971) (lf 1004400584444756004) (lf 1826971) (lf 1826971)) (node (lf 17114816747) (lf 8707601871202370748430) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351717) (lf 136347495432222) (lf 1351717) (lf 1351717)) (node (lf 69823216705567) (lf 102262903406650) (lf 69823216705567) (lf 69823216705567)) (node (lf 16443547813) (lf 140752455139384) (lf 16443547813) (lf 16443547813)) (node (lf 3227943) (lf 1153019371074240532) (lf 3227943) (lf 3227943))) (node (node (lf 90068884532267569981440010) (lf 7600977385056530694184) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1044953874296242312) (lf 131949717749824) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930667) (lf 6936723444023752441864) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244397) (lf 1153025969217847332) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13490266249) (lf 1116994973108994106) (lf 1098979475960266808) (lf 13490266249)) (node (lf 3422855189) (lf 954863182198259758) (lf 3422855189) (lf 3422855189)) (node (lf 729171) (lf 1117024657305698416) (lf 729171) (lf 729171)) (node (lf 136355885498596) (lf 828759097855115276) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1237129) (lf 94561087356958) (lf 8781713131959281877052) (lf 1237129)) (node (lf 138001528627387) (lf 9371783759039157452854) (lf 138001528627387) (lf 138001528627387)) (node (lf 1810645) (lf 116010289283114) (lf 1810645) (lf 1810645)) (node (lf 115457101795695841518534718) (lf 846773496498847758) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100616656707719) (lf 112158508154910) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926223011896) (lf 8855364999165921312826) (lf 175926223011896) (lf 175926223011896)) (node (lf 1908841) (lf 140751649931332) (lf 1908841) (lf 1908841)) (node (lf 3408183) (lf 6272640672762163413028) (lf 3408183) (lf 3408183))) (node (node (lf 33538124849165) (lf 837764092583591980) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551661581) (lf 927851482723237960) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218402152620) (lf 1098975075229401096) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3375485) (lf 846773498109460518) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 140749300875302) (lf 548869)) (node (lf 103915728511147) (lf 1144008871808188460) (lf 103915728511147) (lf 103915728511147)) (node (lf 121509793800333) (lf 954873080487510088) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1153022668803866632) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 116559171977280) (lf 1062952877964492860) (lf 2885804043)) (node (lf 7852236857) (lf 1144014369366392878) (lf 7852236857) (lf 7852236857)) (node (lf 581655) (lf 116010289004552) (lf 581655) (lf 581655)) (node (lf 2023543) (lf 1062946278478807052) (lf 2023543) (lf 2023543))) (node (node (lf 1777813) (lf 918828887084204062) (lf 1153051259730493502) (lf 1777813)) (node (lf 138001394393259) (lf 100062001102902) (lf 138001394393259) (lf 138001394393259)) (node (lf 778271) (lf 1004406082405629994) (lf 778271) (lf 778271)) (node (lf 141304358953151) (lf 1071953477867782158) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1035920284480454790) (lf 113258019799070) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 8855392020763685584954) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 140753864646772) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440955) (lf 792727003911766052) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7158066364012550996100) (lf 113262784528414) (lf 855780697632653354) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 837764097012875308) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978770998051014) (lf 9371873843126332932172) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9372026984762366017742) (lf 1153052355618258952) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 11610988677) (lf 112163273048140) (lf 140753059053672) (lf 11610988677)) (node (lf 93696104730989123407757334) (lf 131948912050222) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002143725928598) (lf 140751649472524) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13872496543863466164280) (lf 7231970430594467725324) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1548443) (lf 8321875998) (lf 1548443) (lf 1548443)) (node (lf 35738222026797) (lf 9371864823832450269238) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990887) (lf 122608298623038) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 6567779561946705330196) (lf 3195139) (lf 3195139))) (node (node (lf 128104447402149) (lf 6715389554328785485864) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 1080973869248479296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474212521) (lf 792711608869699592) (lf 128108474212521) (lf 128108474212521)) (node (lf 3359055) (lf 1062946280089419812) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10000375941) (lf 954870334929666092) (lf 8781496949281563050026) (lf 10000375941)) (node (lf 61026049777679) (lf 900814491796176940) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583932489) (lf 9150539936938691559502) (lf 7583932489) (lf 7583932489)) (node (lf 141303419363505) (lf 6272631652368769122316) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 122893) (lf 1144030866671910996) (lf 8707718984583891894322) (lf 122893)) (node (lf 9076626847213796245654) (lf 1144026463994478638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007691) (lf 1004403881905946644) (lf 1007691) (lf 1007691)) (node (lf 9445854497302812360920) (lf 1153055654421626892) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10551960982613777399822) (lf 102261024309278) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356211759) (lf 9372026953419035902006) (lf 35738356211759) (lf 35738356211759)) (node (lf 7852564549) (lf 1062972119552196658) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 855780696156258324) (lf 3440927) (lf 3440927))) (node (node (lf 8560081976655523119240) (lf 837761893963087912) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 110514274869385) (lf 1144027563506122816) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 6936714436824497684488) (lf 16040960235) (lf 16040960235)) (node (lf 3162467) (lf 1153022670682914852) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13356032135) (lf 100066497658934) (lf 1044932981896839218) (lf 13356032135)) (node (lf 1089973376620322978) (lf 954857687324721196) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 102762974726248130400632900) (lf 1144030862041153620) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 6567806579146423091212) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1745045) (lf 139651063988348) (lf 7231979464182001549372) (lf 1745045)) (node (lf 136351858475176) (lf 136347764326446) (lf 136351858475176) (lf 136351858475176)) (node (lf 1663131) (lf 1004407181514620964) (lf 1663131) (lf 1663131)) (node (lf 68727329366077) (lf 6567788565847425204238) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1026915284316102818) (lf 954873077803057182) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 140200551866551) (lf 9150485882748046737466) (lf 140200551866551) (lf 140200551866551)) (node (lf 7047274535) (lf 1071972722408276028) (lf 7047274535) (lf 7047274535)) (node (lf 3244331) (lf 8560136008302017871892) (lf 3244331) (lf 3244331))) (node (node (lf 1053944578930204834) (lf 9371864816135868874792) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15772262603) (lf 7600977402648716738632) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 7231889363602151653384) (lf 68726792233005) (lf 68726792233005)) (node (lf 3342703) (lf 8781695104366632828964) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 8560136018197622521894) (lf 1138821)) (node (lf 95119232770189) (lf 7527091331768779194412) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 109959485063240) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438094895) (lf 8781496930589865377800) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11476770955) (lf 131952334995520) (lf 1044939578966605886) (lf 11476770955)) (node (lf 4093943829) (lf 927843783054671918) (lf 4093943829) (lf 4093943829)) (node (lf 1777863) (lf 950340894631034892) (lf 1777863) (lf 1777863)) (node (lf 16712130803) (lf 6936777489418304241676) (lf 16712130803) (lf 16712130803))) (node (node (lf 1777849) (lf 1116987273641295902) (lf 9003074065242245660740) (lf 1777849)) (node (lf 105015911211163) (lf 1144014369366474806) (lf 105015911211163) (lf 105015911211163)) (node (lf 843877) (lf 1062965521945559082) (lf 843877) (lf 843877)) (node (lf 140204310388927) (lf 8781478919489890746382) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31338833174565) (lf 116556554731550) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681115941660810297348) (lf 1080966172667281466) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487591464) (lf 6272523563778688778248) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3375425) (lf 7010528450110397169700) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 131952334995486) (lf 1071953479746830378) (lf 2483101701)) (node (lf 8707709976289488486564) (lf 927836086473326636) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8781650092016033906830) (lf 954875279510765644) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1144046262788341966) (lf 792711609138135052) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1171471) (lf 1117005970372755534) (lf 1099009162774216814) (lf 1171471)) (node (lf 105015777091735) (lf 918844280247222318) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901717) (lf 1004396184921784334) (lf 8120901717) (lf 8120901717)) (node (lf 141303956300021) (lf 9002857861673805905932) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1220749) (lf 918834384642424862) (lf 1220749) (lf 1220749)) (node (lf 68723570860077) (lf 9150512902146787754038) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925283) (lf 129756533489772) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 8707601874500905631764) (lf 3293443) (lf 3293443))) (node (node (lf 128105521160359) (lf 7527046293573482151976) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503794375) (lf 927853678659469376) (lf 15503794375) (lf 15503794375)) (node (lf 136904835670185) (lf 8707502788712033533960) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490133) (lf 6789203550022498926628) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 10939269166) (lf 1153025969620500522) (lf 13221666949)) (node (lf 132503030833321) (lf 8855355984270085161004) (lf 132503030833321) (lf 132503030833321)) (node (lf 925773) (lf 1117005965339394126) (lf 925773) (lf 925773)) (node (lf 141303419314353) (lf 6936714439023520940044) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3422724115) (lf 10939760736) (lf 1153051258925187122) (lf 3422724115)) (node (lf 4362543159) (lf 1117005965339246638) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 1062965520469164052) (lf 1827037) (lf 1827037)) (node (lf 9445854497302006923448) (lf 9002677718788222386190) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 319523) (lf 1144016568389681182) (lf 319523) (lf 319523)) (node (lf 69823350956079) (lf 900822184887844922) (lf 69823350956079) (lf 69823350956079)) (node (lf 16443580645) (lf 140752455090226) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 1071953478270435348) (lf 3178789) (lf 3178789))) (node (node (lf 1400875) (lf 927833887450071080) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 116556554731584) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 8707601867903835865096) (lf 16846282987) (lf 16846282987)) (node (lf 3178857) (lf 8707709969688055742500) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4899282953) (lf 900822190994817082) (lf 140749435174962) (lf 4899282953)) (node (lf 4094107699) (lf 1144008871808598060) (lf 4094107699) (lf 4094107699)) (node (lf 102762974726246480931749908) (lf 1117009264142909524) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727597867093) (lf 7231889365801174908940) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691241495) (lf 900812289282998302) (lf 8560172059089269456956) (lf 3691241495)) (node (lf 33539064487979) (lf 7527109351664846848054) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 1099000915631702052) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050138345532) (lf 1153012773601722382) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368103) (lf 109959484866590) (lf 1368103) (lf 1368103)) (node (lf 17047216314) (lf 7822338323837052616762) (lf 17047216314) (lf 17047216314)) (node (lf 15638257863) (lf 140751649865788) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 1153024868632461332) (lf 3457327) (lf 3457327))) (node (node (lf 1417261) (lf 9150539916047970631720) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 9150503904843137646664) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507057873069) (lf 801737499822407688) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408249) (lf 1153051257985663012) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204359) (lf 94568939094046) (lf 8560145025396877279270) (lf 1204359)) (node (lf 130303739125901) (lf 9150404810258172526636) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097415308) (lf 9372026963314640552008) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 110621361578709332299202606) (lf 1153025967338799112) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 13624270987) (lf 139648916504640) (lf 1044942877501489220) (lf 13624270987)) (node (lf 11363716799950966112292) (lf 1116994970222805038) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 2023635) (lf 122607358803980) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 1153019370537369612) (lf 17114783987) (lf 17114783987))) (node (node (lf 3959676955) (lf 102258474074142) (lf 1153055660595642472) (lf 3959676955)) (node (lf 7010609527555859234970) (lf 9150485880549023481910) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876611) (lf 1098994318964588586) (lf 876611) (lf 876611)) (node (lf 9445881518900173848766) (lf 1153024868229808142) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 57727112241161) (lf 8322285598) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713432342661) (lf 1080966173472718906) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404841) (lf 8559919828922833928200) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522881) (lf 9002776810074652622884) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 774711505823563816) (lf 1153019372550635562) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1116987273641459756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 647245) (lf 112158508318796) (lf 647245) (lf 647245)) (node (lf 7584211053) (lf 8707502790911056789516) (lf 7584211053) (lf 7584211053))) (node (node (lf 43433863667727) (lf 116554675683395) (lf 7010591508201761865778) (lf 43433863667727)) (node (lf 105015642841255) (lf 109959484866606) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368585) (lf 1004407180038225934) (lf 14564368585) (lf 14564368585)) (node (lf 141303956283625) (lf 8560172032700990390284) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1810573) (lf 1116992771199516702) (lf 1810573) (lf 1810573)) (node (lf 8389107757) (lf 8855392018564662329398) (lf 8389107757) (lf 8389107757)) (node (lf 1876069) (lf 134154580000884) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 1153012774004375572) (lf 3326217) (lf 3326217))) (node (node (lf 128104984289445) (lf 8855211866882985787432) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503777927) (lf 1117004865827602496) (lf 15503777927) (lf 15503777927)) (node (lf 9150634525732254580904) (lf 6124985639985762959368) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490139) (lf 8781451909986754379812) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617368583) (lf 136350381572142) (lf 8707908131370195288106) (lf 2617368583)) (node (lf 16107577516) (lf 7822347323339725979692) (lf 16107577516) (lf 16107577516)) (node (lf 925793) (lf 1080977168588996686) (lf 925793) (lf 925793)) (node (lf 1153054011731804336) (lf 8781388846397831544844) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7748434236364146507923) (lf 139651063988320) (lf 8781496956978144444472) (lf 7748434236364146507923)) (node (lf 4362543145) (lf 1080980466318344238) (lf 4362543145) (lf 4362543145)) (node (lf 1810587) (lf 116010289233956) (lf 1810587) (lf 1810587)) (node (lf 8389615675) (lf 792723703900438542) (lf 8389615675) (lf 8389615675))) (node (node (lf 1368227) (lf 116553870213150) (lf 1368227) (lf 1368227)) (node (lf 69823216705591) (lf 102261024358458) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676933) (lf 1004407182856798264) (lf 15906676933) (lf 15906676933)) (node (lf 3326245) (lf 6936777493816350752788) (lf 3326245) (lf 3326245))) (node (node (lf 90068884532267570048622626) (lf 7527172394363048755240) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1044945627757707400) (lf 8322285632) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15772246187) (lf 6272640657369000624136) (lf 15772246187) (lf 15772246187)) (node (lf 3342697) (lf 8560145024297365651492) (lf 3342697) (lf 3342697)))) (node (node (node (lf 110512261111943) (lf 102265520914490) (lf 1044936280431722552) (lf 110512261111943)) (node (lf 4094058533) (lf 100059853537326) (lf 4094058533) (lf 4094058533)) (node (lf 8117540287063797563540) (lf 136347764326496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905641320661) (lf 9002776796880513089548) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 1116985074618007582) (lf 8707908141265799938108) (lf 12282159251)) (node (lf 105016045559987) (lf 8855274924974350483510) (lf 105016045559987) (lf 105016045559987)) (node (lf 8389369941) (lf 122607359016998) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902398014) (lf 8707628892800135020558) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811084653856798556166) (lf 112156629106718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 9371864826031473524794) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577781927) (lf 1099000917376532542) (lf 16577781927) (lf 16577781927)) (node (lf 3391797) (lf 1153049057888632852) (lf 3391797) (lf 3391797))) (node (node (lf 33538124898317) (lf 1144006672785342504) (lf 33538124898317) (lf 33538124898317)) (node (lf 7315497029) (lf 927851480844189768) (lf 7315497029) (lf 7315497029)) (node (lf 132507057627309) (lf 1044931879700856840) (lf 132507057627309) (lf 132507057627309)) (node (lf 3539321) (lf 8707628905994274553894) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335435) (lf 107214597963806) (lf 1153055656166457382) (lf 1335435)) (node (lf 103915728511117) (lf 7527109346167288709164) (lf 103915728511117) (lf 103915728511117)) (node (lf 131405532717255) (lf 7822347340931912024140) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192058063) (lf 8781695088973470040072) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5167751181) (lf 109962102538312) (lf 140750643134532) (lf 5167751181)) (node (lf 31339772796967) (lf 112155286831150) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826967) (lf 950363984375562252) (lf 1826967) (lf 1826967)) (node (lf 16577781943) (lf 8781478918390379118604) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 116553870065694) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 918834385984782390) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1990885) (lf 116010826203192) (lf 1990885) (lf 1990885)) (node (lf 17249059064) (lf 1153051256509267982) (lf 17249059064) (lf 17249059064))) (node (node (lf 57728185999369) (lf 1144046255204073502) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377247941) (lf 918844280247222336) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803301) (lf 5460875831733246869512) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227973) (lf 846773497975242788) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9463472261) (lf 819749701120606252) (lf 7010609518202224869418) (lf 9463472261)) (node (lf 34637770743823) (lf 7600959372857044434988) (lf 34637770743823) (lf 34637770743823)) (node (lf 7584096335) (lf 9372062994310682837068) (lf 7584096335) (lf 7584096335)) (node (lf 141303419363565) (lf 8559955859918876213260) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 13825597578) (lf 1117009268907638868) (lf 8707709977384637136946) (lf 13825597578)) (node (lf 135802505322663) (lf 112156629106734) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777865) (lf 950349691261059092) (lf 1777865) (lf 1777865)) (node (lf 136905641238713) (lf 9003056020057410568204) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14832607381) (lf 900822184887795742) (lf 14832607381) (lf 14832607381)) (node (lf 35738356244535) (lf 1116992771199860790) (lf 35738356244535) (lf 35738356244535)) (node (lf 7047258149) (lf 1004403883919212594) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 1153014973027663892) (lf 3326221) (lf 3326221))) (node (node (lf 101716705222793) (lf 837761893560336424) (lf 101716705222793) (lf 101716705222793)) (node (lf 4899512329) (lf 113256140750912) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 9002677715489687502856) (lf 7449976939) (lf 7449976939)) (node (lf 3440993) (lf 7010591500505180471332) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10134610055) (lf 927841589735833654) (lf 1153051258388316202) (lf 10134610055)) (node (lf 92487031319406406267060242) (lf 9371873825534146887724) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1990867) (lf 1144027563506499662) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 6936723446222775697420) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220755) (lf 136352529088632) (lf 8781695115361749106744) (lf 1220755)) (node (lf 12416639145) (lf 8322285614) (lf 12416639145) (lf 12416639145)) (node (lf 1728715) (lf 950360687451242532) (lf 1728715) (lf 1728715)) (node (lf 17114816699) (lf 8781388847497343172622) (lf 17114816699) (lf 17114816699))) (node (node (lf 3020234789) (lf 8322023454) (lf 3020234789) (lf 3020234789)) (node (lf 34638307647519) (lf 1144016568389730362) (lf 34638307647519) (lf 34638307647519)) (node (lf 15369543845) (lf 950363987596787772) (lf 15369543845) (lf 15369543845)) (node (lf 3309863) (lf 6936804515414115024916) (lf 3309863) (lf 3309863))) (node (node (lf 102815948431499) (lf 7822338313941447966760) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663051) (lf 1144046255204073536) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 7010510420318724866056) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309933) (lf 8560172045895129923620) (lf 3309933) (lf 3309933)))) (node (node (node (lf 900812293645844612) (lf 102265521143866) (lf 140749837828152) (lf 900812293645844612)) (node (lf 7852154917) (lf 100062001020974) (lf 7852154917) (lf 7852154917)) (node (lf 974937) (lf 9372063014101892137072) (lf 974937) (lf 974937)) (node (lf 136355885498580) (lf 846773496364630028) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1515671) (lf 819749693805658142) (lf 9003074060844199149628) (lf 1515671)) (node (lf 103916399648939) (lf 900819985864589366) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810637) (lf 122607359049770) (lf 1810637) (lf 1810637)) (node (lf 141304358985975) (lf 855780695753605134) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 127005875314855) (lf 1144026463994478622) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 9150512904345811009594) (lf 565315) (lf 565315)) (node (lf 66527500754985) (lf 140753059340392) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424567) (lf 792724804888477732) (lf 3424567) (lf 3424567))) (node (node (lf 59927477723173) (lf 954857684640055340) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886871749) (lf 9371873840927309676616) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 140749300629512) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3391869) (lf 855780697364217894) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90119) (lf 3383707) (lf 8560090982201348735014) (lf 90119)) (node (lf 97318390292621) (lf 6863008545114027376684) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 9371900862525073948744) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574799) (lf 7231970428395444469768) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5033517067) (lf 116561319460928) (lf 1071960077219250236) (lf 5033517067)) (node (lf 3825508373) (lf 102258876825646) (lf 3825508373) (lf 3825508373)) (node (lf 974871) (lf 122607358771208) (lf 974871) (lf 974871)) (node (lf 8523817079) (lf 1071953477733564428) (lf 8523817079) (lf 8523817079))) (node (node (lf 12416360585) (lf 954857684640038942) (lf 1153055657777070142) (lf 12416360585)) (node (lf 105015911276715) (lf 1080963973643763766) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827023) (lf 1004407181917274154) (lf 1827023) (lf 1827023)) (node (lf 141304358887615) (lf 1098975075632054286) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8486322021408760414342) (lf 116554675683358) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 9150539925943575281722) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 140753864745076) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506491) (lf 6567806592340562624548) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 116559171977246) (lf 882802295396925482) (lf 1089541)) (node (lf 130303739076749) (lf 9371783753541599313964) (lf 130303739076749) (lf 130303739076749)) (node (lf 999912930287337614) (lf 954875277631717452) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1144046262788374758) (lf 1153055654153191432) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 13758472325) (lf 112161125793868) (lf 1071986465498316908) (lf 13758472325)) (node (lf 105015777091763) (lf 136347495432238) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 140752454778892) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466033208) (lf 8560136003903971360780) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10403094669) (lf 139646432821278) (lf 10403094669) (lf 10403094669)) (node (lf 68723839311931) (lf 7822347328837284118582) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 116011631509572) (lf 1892547) (lf 1892547)) (node (lf 3227907) (lf 6789140490831622602772) (lf 3227907) (lf 3227907))) (node (node (lf 101716705222823) (lf 6862963506918730334248) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670170696942895236) (lf 1117002666804314176) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136905372803273) (lf 6567680476157833232392) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457359) (lf 1071953479344177188) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074117765) (lf 1116987276527599660) (lf 9002857878166480322602) (lf 11074117765)) (node (lf 61027123585039) (lf 9371846803936382615596) (lf 61027123585039) (lf 61027123585039)) (node (lf 630857) (lf 954876379022393422) (lf 630857) (lf 630857)) (node (lf 141303419347177) (lf 792723703766220812) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 122889) (lf 131954482479200) (lf 9002866889763781591090) (lf 122889)) (node (lf 9076653869361651826838) (lf 954876376337989678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 614427) (lf 950362885400789012) (lf 614427) (lf 614427)) (node (lf 9445854497302812360888) (lf 6051198666989325418510) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10551960982613777367054) (lf 1080966172666970142) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211743) (lf 1116992771468492854) (lf 35738356211743) (lf 35738356211743)) (node (lf 7852564517) (lf 1098994319501459506) (lf 7852564517) (lf 7852564517)) (node (lf 3473695) (lf 882802293920530452) (lf 3473695) (lf 3473695))) (node (node (lf 8560118005452542083208) (lf 7527109343968265453608) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 116554675683392) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 7010501413119470108680) (lf 16846266603) (lf 16846266603)) (node (lf 3195235) (lf 7010609514903689986084) (lf 3195235) (lf 3195235)))) (node (node (node (lf 7305658333200028598407) (lf 1080963977066709046) (lf 1062947380406353970) (lf 7305658333200028598407)) (node (lf 1089971177395601554) (lf 9371900847131911159852) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762089264516544363790356) (lf 9150666041026793046100) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 6789167508031340363788) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 774711497837576222) (lf 8707718990081450033212) (lf 14295408773)) (node (lf 1531963) (lf 1144050653250650158) (lf 1531963) (lf 1531963)) (node (lf 2056347) (lf 1062965521542905892) (lf 2056347) (lf 2056347)) (node (lf 14020088513050675347548) (lf 6936723447322287325198) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412490009117514285188) (lf 109957605818398) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819316918) (lf 900822188377571386) (lf 12819316918) (lf 12819316918)) (node (lf 7449927719) (lf 1071979319478042684) (lf 7449927719) (lf 7449927719)) (node (lf 3309867) (lf 8707709960891962720276) (lf 3309867) (lf 3309867))) (node (node (lf 1053936882281627786) (lf 927833888658145320) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13758980235) (lf 7822338331533634011208) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630630956) (lf 8560054936911655288840) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3482023) (lf 1153049058962374692) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 8707709970787567370278) (lf 1204357)) (node (lf 130303739125925) (lf 7600878308063751618604) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 1144024264971386952) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 110621361578709332567834702) (lf 9002857859474782650376) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 13624254603) (lf 136350381572160) (lf 1062953977476120638) (lf 13624254603)) (node (lf 7852236837) (lf 954865381221548078) (lf 7852236837) (lf 7852236837)) (node (lf 2023641) (lf 1004392886252634124) (lf 2023641) (lf 2023641)) (node (lf 17114800375) (lf 8560090967907697573900) (lf 17114800375) (lf 17114800375))) (node (node (lf 14564139145) (lf 94566321848350) (lf 1153052359644790852) (lf 14564139145)) (node (lf 138001528610987) (lf 7822320307239519846454) (lf 138001528610987) (lf 138001528610987)) (node (lf 876645) (lf 1062972119015325738) (lf 876645) (lf 876645)) (node (lf 9445881521099734106334) (lf 9002839848374808018958) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 22542605918217) (lf 1144030862041055262) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 1116994970223116346) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751488355205353373736) (lf 792710509358055432) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408193) (lf 8560054952304818077732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 136350381572126) (lf 1098975077511102506) (lf 4630585349)) (node (lf 8707655931444491223180) (lf 954857684640202796) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5302231113) (lf 9371900864724097204300) (lf 5302231113) (lf 5302231113)) (node (lf 1144045712696983758) (lf 6789041407241773760524) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 3154370575) (lf 113260637421646) (lf 140753461706862) (lf 3154370575)) (node (lf 135802505339063) (lf 109957605818414) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288969) (lf 116010289053710) (lf 6510288969) (lf 6510288969)) (node (lf 136905775554793) (lf 1153024868095590412) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1548437) (lf 954863182198259742) (lf 1548437) (lf 1548437)) (node (lf 4362575917) (lf 927841587118587958) (lf 4362575917) (lf 4362575917)) (node (lf 1990851) (lf 129757338796140) (lf 1990851) (lf 1990851)) (node (lf 3350935) (lf 9002749779680795328532) (lf 3350935) (lf 3350935))) (node (node (lf 128104447402121) (lf 7600833269868454576168) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512007) (lf 954875276826345536) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052579048063176) (lf 8781289765007005958152) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3539285) (lf 6936777502612443775012) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 10939531310) (lf 8560172049193664806954) (lf 13221798021)) (node (lf 11879678120) (lf 9150503889449974857772) (lf 11879678120) (lf 11879678120)) (node (lf 7584096329) (lf 113258019946574) (lf 7584096329) (lf 7584096329)) (node (lf 1153054011731837160) (lf 7010501415318493364236) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013707411) (lf 8322285635) (lf 1153055656971763762) (lf 12013707411)) (node (lf 8120639543) (lf 113258019799086) (lf 8120639543) (lf 8120639543)) (node (lf 1810643) (lf 140751649538068) (lf 1810643) (lf 1810643)) (node (lf 9445854496202495295672) (lf 1153002877996924942) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 352291) (lf 109955995140126) (lf 352291) (lf 352291)) (node (lf 69823350956063) (lf 918836583665762362) (lf 69823350956063) (lf 69823350956063)) (node (lf 15638241477) (lf 950362887816708152) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 1098975076034707476) (lf 3195173) (lf 3195173))) (node (node (lf 32438747504683) (lf 92365419708456) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906121) (lf 1144030862041055296) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 8781388844198808289288) (lf 16040943819) (lf 16040943819)) (node (lf 3211625) (lf 8781496945983028166692) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9740205152082650513412) (lf 918836589504331834) (lf 846777896827060280) (lf 9740205152082650513412)) (node (lf 3825623077) (lf 9372062976718496792620) (lf 3825623077) (lf 3825623077)) (node (lf 134704738771141) (lf 1144030862041382996) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389599349) (lf 8560054939110678544396) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237139) (lf 927833887449874462) (lf 8707746011679214305340) (lf 1237139)) (node (lf 34638576115755) (lf 7600896327959819272246) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321741) (lf 140751649669156) (lf 6510321741) (lf 6510321741)) (node (lf 14020088509751603462204) (lf 792727002435371022) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 30239724216359) (lf 1144024264971190302) (lf 30239724216359) (lf 30239724216359)) (node (lf 17047216310) (lf 918836585008037946) (lf 17047216310) (lf 17047216310)) (node (lf 15638257831) (lf 140752455172156) (lf 15638257831) (lf 15638257831)) (node (lf 3522863) (lf 9002866873271107174420) (lf 3522863) (lf 3522863))) (node (node (lf 33538124898341) (lf 1080956277062631464) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 918844283468480584) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 828759097586679816) (lf 130307900154029) (lf 130307900154029)) (node (lf 3424633) (lf 1153055656032239652) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335431) (lf 107213926793246) (lf 1153029267886997542) (lf 1335431)) (node (lf 103915728511141) (lf 819749698503360556) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 1117002667073142856) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 8707745983091911983112) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11476885643) (lf 139651063988288) (lf 1062957276011003972) (lf 11476885643)) (node (lf 11363716799950966112276) (lf 102262903357486) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1728663) (lf 950357387305697292) (lf 1728663) (lf 1728663)) (node (lf 16577880247) (lf 6936804511016068513804) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269907) (lf 4295344158) (lf 1153052362329145452) (lf 1269907)) (node (lf 9224227824150620029098) (lf 900819989354315830) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 140751649718314) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9408965512754617893054) (lf 8707908115977032499214) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31338833158153) (lf 139646433230878) (lf 31338833158153) (lf 31338833158153)) (node (lf 125908377215173) (lf 9372026955618059157562) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 8707493781512778776584) (lf 136904835915977) (lf 136904835915977)) (node (lf 3547567) (lf 1153014974101405732) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 878296496611885096) (lf 6936804527508742930474) (lf 2483200005)) (node (lf 34637770743847) (lf 94566322012204) (lf 34637770743847) (lf 34637770743847)) (node (lf 6510207049) (lf 1144026463994642508) (lf 6510207049) (lf 6510207049)) (node (lf 7584211049) (lf 8781289767206029213708) (lf 7584211049) (lf 7584211049))) (node (node (lf 9597698182) (lf 116561319559252) (lf 8781478939281100046386) (lf 9597698182)) (node (lf 105015642841239) (lf 1144024264971190318) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711885013) (lf 1062972117136277518) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283609) (lf 9002893890470824935436) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1810621) (lf 100063880069150) (lf 1810621) (lf 1810621)) (node (lf 12685107373) (lf 954863184882860086) (lf 12685107373) (lf 12685107373)) (node (lf 7315726437) (lf 17181597872) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 792727002838024212) (lf 3178765) (lf 3178765))) (node (node (lf 101716168319113) (lf 9150359772062875484200) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486430125394151096454) (lf 112158508154944) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579047833768) (lf 792714907404632072) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3318163) (lf 9002812838871671652388) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 139648916504622) (lf 1153049059365027882) (lf 9597689991)) (node (lf 16107577512) (lf 927836087681400876) (lf 16107577512) (lf 16107577512)) (node (lf 696403) (lf 9372026966613175435342) (lf 696403) (lf 696403)) (node (lf 1153054011597586608) (lf 9002749775282748817420) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1220629) (lf 131952335093872) (lf 9002857885863061717048) (lf 1220629)) (node (lf 8120705081) (lf 116556554731566) (lf 8120705081) (lf 8120705081)) (node (lf 1827019) (lf 122607359000612) (lf 1827019) (lf 1827019)) (node (lf 8523833403) (lf 6936714440123032567822) (lf 8523833403) (lf 8523833403))) (node (node (lf 1400995) (lf 6442975262) (lf 1400995) (lf 1400995)) (node (lf 34638576082975) (lf 1080966172667019322) (lf 34638576082975) (lf 34638576082975)) (node (lf 15906676901) (lf 1098994319904112696) (lf 15906676901) (lf 15906676901)) (node (lf 3162407) (lf 7010564470111323176980) (lf 3162407) (lf 3162407))) (node (node (lf 90068884478223274941366282) (lf 7822320299542938452008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8560262138234951729288) (lf 139646433230912) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 792724803009429512) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178861) (lf 8707718976887310499876) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11342520453) (lf 107214866743354) (lf 1062950678941237304) (lf 11342520453)) (node (lf 4094058517) (lf 918834384642424878) (lf 4094058517) (lf 4094058517)) (node (lf 9003002018649834406036) (lf 1144050653250650208) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641205973) (lf 1153014972490792972) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282159239) (lf 92367298560030) (lf 8781695117560772362300) (lf 12282159239)) (node (lf 105016045559979) (lf 9150422830154240180278) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389369933) (lf 950362886608748582) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544365527102) (lf 8781415869095107444750) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120682653817520134) (lf 1080976068271767582) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028284) (lf 7822347331036307374138) (lf 175926223028284) (lf 175926223028284)) (node (lf 15503777959) (lf 140752455188542) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 1153051256911921172) (lf 3424565) (lf 3424565))) (node (node (lf 59927477723179) (lf 1144006672785571880) (lf 59927477723179) (lf 59927477723179)) (node (lf 5167947789) (lf 8855365006862502707272) (lf 5167947789) (lf 5167947789)) (node (lf 130307497500845) (lf 1062946278210371592) (lf 130307497500845) (lf 130307497500845)) (node (lf 3187075) (lf 1153014974235623462) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597579) (lf 102265520603166) (lf 801737502104109098) (lf 1597579)) (node (lf 130304812916909) (lf 7600896322462261133356) (lf 130304812916909) (lf 130304812916909)) (node (lf 113813078204559) (lf 927853679867445324) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735759) (lf 1153049057083326472) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9887797121270128132100) (lf 109964250021960) (lf 1062977067220303976) (lf 9887797121270128132100)) (node (lf 34638441930791) (lf 113254932676654) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023623) (lf 1004407179904008204) (lf 2023623) (lf 2023623)) (node (lf 2039929) (lf 9002839847275296391180) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 6442827806) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 8855355989767643299894) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876163) (lf 122607895969848) (lf 1876163) (lf 1876163)) (node (lf 17249059056) (lf 1153055654555844622) (lf 17249059056) (lf 17249059056))) (node (node (lf 97318121824421) (lf 136347764326430) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747289221) (lf 927851479636181056) (lf 117111747289221) (lf 117111747289221)) (node (lf 132506789388489) (lf 6051171642093026263048) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293509) (lf 855780697230000164) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 94568939257900) (lf 7231970447087142141994) (lf 10000343173)) (node (lf 61027123585067) (lf 7822320301741961707564) (lf 61027123585067) (lf 61027123585067)) (node (lf 794703) (lf 1144026463994871884) (lf 794703) (lf 794703)) (node (lf 132507192107185) (lf 8707529812508821061644) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 13825597574) (lf 116559172304980) (lf 8781496953679609561138) (lf 13825597574)) (node (lf 7010591510958326464662) (lf 1080976068271767598) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040025) (lf 1004392886789505044) (lf 2040025) (lf 2040025)) (node (lf 141303956185305) (lf 1153049057351761932) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14832607373) (lf 918836583665713182) (lf 14832607373) (lf 14832607373)) (node (lf 35738356244527) (lf 100063880413238) (lf 35738356244527) (lf 35738356244527)) (node (lf 7852630117) (lf 950362887414054962) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 801737500627714068) (lf 3178773) (lf 3178773))) (node (node (lf 128105521225897) (lf 927833887449923624) (lf 128105521225897) (lf 128105521225897)) (node (lf 57729259970569) (lf 1080977167783411776) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 6272631650169745866760) (lf 7315742763) (lf 7315742763)) (node (lf 3490145) (lf 8707691955289546227748) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208351879) (lf 927848737836482614) (lf 1153055656434892842) (lf 11208351879)) (node (lf 102816619585683) (lf 954857685445673004) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728659) (lf 1080980466318442580) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 8560036924712169029644) (lf 16443662515) (lf 16443662515))) (node (node (lf 14295408787) (lf 1144050655733727352) (lf 8781713129760258621496) (lf 14295408787)) (node (lf 136901614297257) (lf 139646433230894) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056403) (lf 1004403882979688484) (lf 2056403) (lf 2056403)) (node (lf 16846315707) (lf 9002749776382260445198) (lf 16846315707) (lf 16846315707))) (node (node (lf 88255274378863047984037892) (lf 139646432968734) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 7600959380553625829434) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074085041038983332) (lf 1004407183125233724) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326247) (lf 7010591491709087449108) (lf 3326247) (lf 3326247))) (node (node (lf 129205167038635) (lf 918826689403387944) (lf 129205167038635) (lf 129205167038635)) (node (lf 5302231115) (lf 136347764326464) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 1153012773199069192) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342701) (lf 9002893903664964468772) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1138699) (lf 1144016570873266234) (lf 855787295105073212) (lf 1138699)) (node (lf 7852154901) (lf 1080963973643681838) (lf 7852154901) (lf 7852154901)) (node (lf 729111) (lf 1144046255204171888) (lf 729111) (lf 729111)) (node (lf 1117027414004498644) (lf 855780695619387404) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12416376969) (lf 837764092583575582) (lf 1153051259596275772) (lf 12416376969)) (node (lf 103916399648923) (lf 918834384642506806) (lf 103916399648923) (lf 103916399648923)) (node (lf 794719) (lf 950357389318963242) (lf 794719) (lf 794719)) (node (lf 141304358985967) (lf 882802293517877262) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 127004935774343) (lf 113256140750878) (lf 127004935774343) (lf 127004935774343)) (node (lf 614467) (lf 927843786141843514) (lf 614467) (lf 614467)) (node (lf 66527500738601) (lf 1099008065611399276) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506487) (lf 6936723459416915230756) (lf 3506487) (lf 3506487))) (node (node (lf 59926403915789) (lf 94564442816556) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 954873078608461896) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218401956012) (lf 8560090965708674318344) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3416479) (lf 1044931881714122790) (lf 3416479) (lf 3416479)))))))
set_option maxRecDepth 524288 in
private def p34716 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x493e92787aaa4ff1b4c891927524fb1ee493dc807100949e6281868b06921bd293bc7b9224549d6281868b06c21bd2939c4c30dd549c637a926f900a201c3c68374a4db0d3c282926b89e248bc92887fd08fa1ffc3dd850aa4d3045436a850501da096c1a982f10f061ffc3a18142a4cf1a2c1a49250a4cb038c06e8024a4c713d44dc526187560f6292fd1490dd549763ff87fc935726cc4d589b8a4b714141a08115028549663d687c110021baa92bc6eb2292448a92ac457095211a4929d14b2245494628186d3245e1bd43fe924f8ffe2022925c143090e1bd2924c7ab0ffe1d0a920c6eb0a1645268a487fc935b1a3c28485910a661b6c30b870e93570c8427888e7097e199c41a88371352490492489a501e61a4c92589ab0ffe1ff491786ef0dd626ec2ec86d10daa14244d3836505860b1c38b871105fe197c2b98719136a177c4d684fd249a1a042ac8133081d493622c86770b9a14ca4d5c9a92482141425f87430f76448c28589b108fe12bc22c814313560d3c07289bb022248ac28483c50949492e278850509921bac3fe87ff0f76448c28589b1095e116407289ab2452112c4d6524989e2199c922c347248a491e1668374a48b14143c6878f100e1ffc3a087fd224e490e26486eaa4830c8428284bf05960b844d2834706ea1e343c78793100e1ffc3e087410ffa1efc8939123098613244d8845901ca13ec23b89b9247f199c375523d8f821d2291dc6a724731efc3e087f2a46f0dd491ac7412467201c3c6523181e61a6c161522f8da61baa916c4b70d91057e01d815ea45712d427d8474a45313e41c88474a44f02348b545758aee15d425252258ba2189a911c6dd0d361c428e5c1550aee472a8a8c15522a20acc252857723f145460aa818305ca1a448a852218a5614b40698268a43f14b4291805903090c5e0ab831722be079a8e7c559239d48762a585b0a437153c8ab85b4a433154c3005217812e13a290ac4bb0949484e2e391e8a423172c0f2520f8a5617ea906c4bf0d1e1b2a3efc1590fbd482e2e28232a4131704120808503ad481e2b781ab2359481604a841f240702dc900c05d094947fe2b48626a3fb021411c81d6a3f7191412b51f980ca06128fbc09303cd47d60df8256a3e70df41fd838ea3e31d843a651ef82b2197c133479f8f6e1e7a8f6c7570e9947ae0ac851d04cd47a6200840909d1479e1d683d8a3cb0ffc2744179846e0bac0ea81d30a22001c0bc51e3880a13a28f0c56b0a65477e1d78024a3bb020c04f51db86fa118c1c651d982b2005413351d7896a12928eac54d0b65474e8ab85b2a3a318ec2d951cf88e21a0a8e6c63104ad472e0328186a2a315dc25246cf809a4542363c6c7091e1b3a3e8c7e90fa147262e285faa38f047c08e8024a38b1c2c31351c38eca1ca48b447258e4a00228e0c5570bf546fe2e984e8a37b1fa43ed43a98702101c1d451bb86fa1514231838ea243054c89051b988060ff427447718fee1dc28dbc4e3082105a60a9855102d146d60a98168a367018425251b187020ea28d7c0650949058e0a980470446058a8d6c05f030946ae2ad816582a605928d4c03501060fec8c085e88fbf033c8ba472f8e5e1f7a3abc7f70ead1d6e0a9804f0aba05a2394c7290eb5469e2df81d4a34b17e48d1c5c70b9213a28d0c13d09d1467e07b82c6a33b006c0ee826882d7054c2ad865f02d6003c133519b8cbe19ea8ccc6b50cf5465e3ac87638ff21d8a20ac19f02a6465c0b385190a3610528cbc00b001a061429181e68ee7172c0f3472b8e561dca8cac11b0631464e0a9816aa3231d8439b518f8702013c2ae83a4a31b0e04027855d074d462e0a9855102c91d863fb8760882b061400981e6881f1054268840ea3130e041d4802509fa0f9c2085187875e461625e83d8a30745340a05181813e1f7439dc7b70e7545fe25a917d89f611da8bdc73922f31fa43ce5177802a006c05b51758cbe09a28b9c15302c545c60a9804f0aba059a8b7c7db0ea31fa43a8516d8baa02640f4516b8ba2079a301c7610fee1f5a2ffc5ff0a36180a8b4c14f00aa08e40ba40bf900e1d0205ec0bd002602fa8b3c159022e046c134516580a615940ba51638b5e06d42a58232a2c304648afc09909d14576245848901220254274515b8126172c0f551598d0e1aa46e8c3791b7b1fbc3f887908b7300640058559074d16de2dc85190b6d36ce6d98dbd04f637426d9c27f04fa36ca8a1c50722853dee0a6814b029e3dea8abc3c90786129264fc5d10c51327664e8c9f094945562e981e6a2a70c741edc6e10dbe14ca1eac3db091a0f528a8c38108e215641d445cf82a615740b545cd8b9e1734274514f897a04428a6c117023200928a5c7bb0b1f1ffc3d5458d8b1e14342c651498ffe1eea8a3c509094a1bf42744481890e120437a51458a0e0eac1f18426a2870eac21551418dba1c4a89fc3e3081544f636e866304d118b62e881ea8c5718b4291862aa2771a6c1b651398dea44de3a487c1101d44d634e8532a267078c0f3811b0ba644c62ea84e8862f0c0c04b81e8862b0c5c27383148bcf16fc2f3512f8ac61704308512d8a9a16ba895c2d706460dd2894c25b0545449e1a3808ea24b18dc31a90f4a24713fc25484ed0a15023e07681428117022c04784e8a243012c0b5511f819e099a88ec14b02bd) (ReplayFast.packedGroup 6 0x1e2e40387a28f03201c3c0476b900e1daa1f0c78b07c11f1e3c587e48f6f1e2c3ea47a18f161e82399c7b70e651ed63fb87b48f8b1fdc3f045178f92145a3dac7c50a2d1ece3e585168f631f1c28b44cb8f6a132a3d1c7b109951c9e3d984ca87c31e8c1f040098e4e0022963c6d7022a4b1a989c56502ef05340bb51998a9a4662988c0ed028714140a1530f860e079429581e3261b006c13446f98a061be2893c505224d4bc625f92f0936b05644da522b88b248aa8ddc039237548260a79208a3ef055c8fb51ad82aa46b2913c157244d456e0ab915aa2eb05648ba530b8ae6327a8aac15722a945062849140a27b056489e462d82ae18b21d0c38107410e9e1c083a68ccb117433240d588be03520b3c15302cd061e0aa8186831305540c441e382ae078a0c2c1550309060e0aa8182830305540c0447988b211e223ac45908e90fb61c283ec87470e041d143a587020e92213c507084d0ede1c183b683d7055c0f541e582ae07920f4c15703d1079e0ab81e68853141c21444258a0e1092215c507085510b6283842c8e2f142438b470f8a121c3a389c5090e2509a60ac826884d70564135426782b2099a131c15904c509960ac8264a23f056488f47118a121c4238ac5090e29481e0aa9206a2db055c8b6441584061052984c04308194c1e00680b8a60b0eb4252530387c6104295dd2bb0d4d4c0628383ab09494bfe21f8a2ca5fb0a2c1498fbaa5f70f1c25252f988c634d28dec3870bb2103a3ced1bd0f394bde3d68800a5eb03cc088450b89fe142a6decdbd06e548ce9198378900b201c28188050de94bce16586c8a497492c23f847d22714bc634992ef85c21b32931c5d924c5119e22b8466a597141496547e785b60de23b6c74702de02bc3f3876d04954bb61688378a5d71b342b684a48e5b00243db872ca2d7055c8b552e9869627e2973c34b1409023e2828361011d488e2849222a5b71a1434484a501e6282294fc3ab253d1eb63e087ac8f4b201c3d2477382ae1dca1afc35f25b54a163629285135548a622c9228a5cb124425186c8a5c71a442c886c4a5c3129436285a7076d4b7e7f88ee30482400a3bcc2a50ef2201c96ec78d06f11dbe3cb876ea5b705bc15252a78a0a4a9a3fec6a705830b043fe52d986ea48d492d52938a0a02bc9498376a5af44ac96892d5a4ba1e3a969c33120dd4b1e1ad91398a0644e2938d2c70d4d26e62819270936f0b5c1bd49b387c613a24d4c6d30cde49023a0c741136e26cc4d484b109fe0b5c4dc84f10662142c3dfc7bf0f821e4c1bd5129896244a2473c4ff09e21b4c47346f389ea1bca160c7ff0fd90afe15f84a305811bce369868708ae12b433686f2a5a31b54337928ca27344e40a152cf89a6135418c52cd88ae19b4234522386ca488a965c143259348d41bc47aba4660dda379c4690f561eb43ff87c10fda202440086a30de618cc37352c78b1e1fb2962c1152585490627f84b109e249028bfc45922fd4b0e151877b85e21dec3c1c7ff0f054b0622b838908c94afe01e80aaa57b201c3bc52bba4f61faa95cc6950d3214ca95bd28706f145f622c917ca56b132493a527d89da19c492a47958f2e1e52894d1230f7e1f043f989bb8ce21a9a406c80d0f4f1f9c3d349b18cde1a9a4d2c689059e44a2473c6f524fa142a3a0c741136520de22e84e8906b15bc2d94741935220d44dd89a511ce0d3c28189b90da613c44d887b9100e1d044028481106d4ace0458024a5631a4c957c4bf0d914ab63699274934f1e343c988070f821d043df89a702851d2e3cb874aa5570a3c7dc477d8fe21df2954c6910d1a14ca94bc6d7252e44dc93a52a7a46e050a952c7ff0ffa1bb2951c25906314a863c68793100e1f043a087bf0286130c285526f869249bc93c5233a466201241ac83513514a7e30f8424a53b1b6c36c8532a50b117436c86648e931d249428376a5370904843447788b213e423b529988b211da4d8c4ff2246142c4d884a723a3116427d91d0a52f03b492d52958f1a0dda949c793247a0512945c54b0bf5498e1ee841288e7116423951f98f821efa8e8c0e508ed26d60678262906b20d447349af875e12924d6c6dd067126ae2ce89ac934715a42a591d0906b20d44dc4837a3f2051a41ac9b5097e1a3c28489a5106a20dc38c86c50d92167417089ad08ba1b6433283310e221c3c30f864313460d9c05e80af05ea3bea4d3c47f0a152696473928b137626ac4dc89a90dba269c19386d109be12fc3478509106a14141a0811524c61e3440387410f02496c04782f101d6269412c84a505c226ba931d28b137626ac4dc89a90dba269c193837693574a2c4dd89ab0e3226d64da8455136547e605789a2935f47e416249aba51626ec34785090e1e26ac4d892631366448c3dc87bb100e1ffc3a087fd135e11544da49ab93524a2c4dd89ab106a20dc33a8677251e26e41988251211526be27f89a9251626ec34785090cce1c644dc92930e221c3c19d861f134626bc94889a706ca269447380ed016a051a949c6d10dba1bac19389a6a5231b5419386eaa51f185c30d8532a4af0cc492b524b8a06492a946c32b0dd5492e28587b9100e1d04402924aa4d7140c93551f98aea47e2945c9a911ce199c4dc833124da26ca944d12306ea4a1e3df92858f821e4a941c331245d4a0625d85a70d99)) (q (ReplayFast.packedGroup 6 0xa4c7d654178aae059251cc57314715056258850aa8271c4c38a8699253950462d59260a81f012c0278474a81b146c314540b81da1a24258836122724e7e9cf850aa81312d493054078cbe50162a9867aa807099433186610e21500633d855908e94ffe2d583d8a45312d491453fd8b920fb29fdc4b507b14fe606a8024a7ef01140248474a7eb4ae438a53bf808e4efa9f9c6d50dd54fc604480baa7df147413253ed8b124fae3db8754a4d30cac93453e98ce61fa297ec4ed25f94f9e34582a2a6e74dcc1c5477b822a0cac36a877aa7bb1a9c16086eea47748ec28549a5934a4f749a6477b84b60d4c3bd89a4a7cb19b493853e38bbe1b543765271a4e211924d2c0ed13494f861f684e8a7bf045c13153dda47a1dfa9edc66f0daa0cac92053d989e21ff2265c4cb1001496692c8468a7af3a240f8902ea7ab078c9e853d38ea21ce23fec66f0ff94f469e893d3204607ec73153d383de07c473e53d19f3a391c0fa8f84a79f07bc0f99084a79b012c9e5c55b23254f263388c64a78f19c459953c5809a46c29e1c4c10a154f0627984688ad715b42b584a4a76707bc81852aba7664f0495590c2a78309e413e8fd2a7673fbc9d99102a77f155c1139192a77b13b49a453bb895a19c42799348a5ef4bdc91752bb8cde1b4c95d8502a7730c648aa8314a76f00340f353b5842a1dca89cc4c3098244e29d9c275219d4ec60ef85328ffb1ff496853af868e03b427f8374a6f3046c9bc522b873203a491553ad8cda1a9a9d5c4bb0b4e0f429d4c2610d014e9e92e86eaa74b024c01251c18b9647029d1c08d03cd4e86891939fa56a1ee251dc44b08a228ea524c43f14914e761c284e8a71f0d8c9c74a439486187c51e539b8c3e10929ccd1370df14e5e339928ca72b15a494e53938ad21534299539186ba4e3e0578146a71b4a74387538b8baa02640f3538986ae05129c3c77f0efa48f49c2c80b011d4e0e08a835b0dae492a9c0c04723254dfe34386a6a6fb146c0f3537b8b8a14ca946c6d525194dde0069376a6f31b7418c537789fa028c8c1537589fa13a2909c3e509fa1034205812324254dce3d08754a6e3188c3108532a6df15541d2536d876e1292908c0ed24214dae36a878aa6d3015c05d532da65a1d0a9b3c0bf02894d963379102a6c7153489693618a4a19ea3c4c2f10f12200a9afc0af1e114d761f38412a6b747e428553598cba19ea9abc7a30d4d4d5636e871694634d1c0a04a2b859e1a9a514c49f07b11a8e5188a290d4612e407292291456112c51853538756109241fc581107d4d4603880f112014d3e2728410a63b01242ac83a6a5ff12fc2d482e30d994bf697e8468a5b70e9c2aa84109473017c0c446a394621a8c514c451145128de1b28716946b1c6434786cc94671a3c387466584c21992517c48d09420442516c68b24a928262d18532920312fc1718110908315748d846a3946228cc5168a2f0d464d3a41fc2d90d551a8e51b84fd00e601e425e84ed095220fc42089010af6169c1e683c7146a4c6c33680250a16117c3de87a30d461a1c96d8509147124064808109097a12a45048a3525fe452a504c4bd09da12a450486cb0cce142c3dd858f08ca4bfe1c392ff07a12826349868f263a28241b08a38a5ff0eac97f4a2d945e28b451b534f889628aa516c4bd095210fc51683ab07a60f641c385a7229628d29a6c353022a4c429a5c68d04c928ce5188455146526961a989a4a69349c4234534780920e929a2c08901554d0e34986cca68316b42d183a4a4230454908533f8dba1c424d7c05d135d4cf624386a6a677127c366533987ca14ca99bc4c90a054cd604580aaa56b02fc93d808fa56a023a999c53326630fa430c8424a65f16f429b85890f9317a43e487cea65b163c232531b81464c6a98ac09322d549d61b0931524e94cae36b93298d0e140a993c387081d4c962e6842107d94c8e16582c6a6430eac213531f8712452a98ec6850d1e239c51c531b87ce103298cc68711cd1ec62c387b10f9d4c5e2a985fa934f0f9427440f781ee269a98ac80f247a051a8a5c4ed0cda448c8a58464a5fb163c3dd850aa5434af44d252578d0e49563698502a49b15641d2468387c6109233ec6830a3a19f2908c6d706a644e28fec5cd0c51467e35c92988f671cb43d9417b82f6467a2e7c04f0b9d47ce3388468a34f153c1d0519d8d261b2a8c4c3ab07a1459601f804308e9458e07b913380b612924d5c39d08e5269e07a8024900f01348c447ff8cea49322dbd1630b6d1fe6278925689ff13fc95047f789fe269a0bcc14d02f11fc60ab913286bf1a2c1af47ef8e3226aa3f4c4ed24a91f9602385ce8fc30a4497e415f8a92057a3ecc15724211f560a691fc8f9715048f947c1803a46723cbc19522c91bd60a791a6828b14140a24171829a05c212ec15104b905d60a6817482e705340b941d7829e075a0e9c14f03a507660a781d883ab053c0ea41db829e076a1c5c37d07150e361be838c871f0df41c7446b88ae11aa234c45708d1119622b846488db115c23645038a061bd20a4c5050291051e28281468def140c37b46fb8a061bea20dc50108351e263cb878889971f0426540098fd200223d8c7f90f611c963fc87248f371fe43cd474f8ff21d3a3e4c7f90fb11e8e3f887ee8eef1fc43bb47278ffe1c9a3bac7ff0ee9) (q (ReplayFast.packedGroup 6 0x11fc8ac550da5aa0deaa85c32f06f54b2e1a792a7099226e2074c11506824b2a070c0e101d20092402c687069e0de4965878d09922012919c3432466534aa84c0bf24f605142649328aa0f16542d0929caa0b3e949e7902aaa0719bc3388bcca18b3c4c76d81ef1de90bb6a81904b218a0bb48735503aa06410c1749032aa070bbc17590bcaa030e0c22d84a4a9ff50cc25c924d23a153f67d490a903e640baa7dce8908c638e2a7cd09703f2409aa7bc0ef01a9019e0788066a9eb05640aa82c4a9e7125422e8269058953c61d78066a9170d04a4554ef87b20f4c2a791b09377015c01e807c8d5712b44dd46a58d4a11f435554ed8d0e13dc337833124a14dae08a936a903b206c40e8024a4e312cc27983890ce249c2a4ac69b0d2a099aa45c33d068624e28b7c1ff22dd4f8e27b93e2a63f12bc98f532589a24c9293ac0ed24e91fe633987f8a5270d2c949435586920d52a3dc36329155156a4a947aa7230a2ca2a514b81da4e421f0c4a922950dfe1bf83e09413156450452798da649e2a15c5692855511603194449ccb0104732531b89fa4c6a94fc509253d057e0a5815ea9d708243ec47cb806a1f2aa74c6610a56149431486630e2d534e36b83432651492e369834f24951e1e17887870f0648f440494d2a9cf1d240a247138d321a5494e928f0e25475e22c91d6a9cb107431454e389d24c9604a9324a9c3016c1e283b6a9bf0c9c9f154dd891e0b1292cc67324b1536e404925d0dcd50ce27d9432a9b34974917452f870214bc28f84b90cf611caa6bd4191ec209bc79754d58366059aa69c11529a30d6ca67c503299b121c0a154cb82b650840fe8e70861b0c3427454c983e641daa63c50908b60e0c664c69b199150ce25c9432a7370e141c1939a9baf375c6fa8fa3031e3ffa9d5c38107064eaaa62c1b52961530e25b90bf89f611d285bc4b708e93f0625f845b07061a4c664c0f30949331665f8cc9050233127dacfb5216e3f0413a90d4a16f09bc1368fce9f6b3ed485b8281217d530638c8a3294af51042fc85c70e1d282623883a68ddf166450446e98dd213043774a3d8a0e28f452b843b148128f621f8451147952fe6918cd703de33f2a5ec00b002602aa697cd2319ae07f469743a9809215541d454bb976252e62238ba29a3334640f78d6ea60f002c9834d7381622b22674c2411ae532866748c9b191e07f46504d839b0635bc0fe8cf0a76b05640ab831c9a1f02349da4c518a0e1424628845117f91e5e3cb8d0503e6358a3cbc1ef03fa343a0a6c14d0f2d52de9f58586a96b13bc9c15425808e5092a59c08d03c552c62a894af808e059aa4fc7bf22453276672849909361274245949f193952b668c81f1194d52ae2b78182a953325466b81fb1a45529e2b782ab030552960ff8d82a94716a438f54a18aa206ec0208166a93306bca4c4ce999d207fc0fd8d6299d3338c1008ce8a93f07fc6b8549d8a12192c38f521d8ade191c90e5477a8ee257aa4dc35b15d552662b78059030d525e2df81d6a92b51c4a4a836306b224eaa4ac50912be0d5c5ae46038c064822a49c5730305522602f8180a8e351c4a44549186c62d72a47c0b1153d52362de85e8a9170d3c1b08a74a9131424a448a99069e2452a44c50906820d0c4934d13883244ba67ac059030932e602c8180995b0164477c56f030923a666b8d2b032233d2123c8e90a0e02cc05788ee847b08f465682471a2508f611f823d197148463459210a90f1ad433c5485895e2e82a41c34f06920d0c49454818a121c7aa3fc50906dd51f6257939e86ab0d841aa893aa8f71424543891706b62aaaa3cc05328cd51de1a98b5ca8eb06a402c8573030905ce14f8172a8e714241b654718a120d341a5833f129951be02981768c57141c284862aa8db158c2c4546b80aa0914a3354698476519e2b38174a8cb141c284892701622b42a31c5ef0a6551868b49197241126fe049862c91d3141c47480b1137d517e2c4945d8f6e1d7aa2dc57323595166049805f0181515e25f86cca8ab0a0c1438fd0a8a74244817823f21595146016911ca89f172c10491f6a2df150ca25916f0bd151362b1853d27da512e019911c9ea7512c7a9828d1f59512e13b82751e4d512630686f6a88f12c42578c10a88b128c38787110ae60aec0c45443850e09c47cc54418b8a17e230ec61d07621092a1fc4f907c617c41ce840aa87b0f342a78043074d50ee2a585530d8950e627e80a9028150de73e8f9d03fe4212a1ac0430a9e0f341d2543381ca11d2748c1eb0455375e748819b0322375aa18d43121153a467488dc0a8633eac0fd8e8aa00f420c7d181ef205137fe747911f1c7937666ff819b032237626ffd007031e37faa17d42f1f2e39dc0fd9048a85f508c0fa81ef1cb1508ea118fd2a84350bca108e6903e63932a10c1f9284150be7548fcd03e2410a738ce7103ea07ec7c84e719ce207bc729542d83223e72a15c63b243950a604880b6a84f005c00c92b8a84b155c0b3504d85da4132a11ceaf03e24122a10c1ff1f15507e0239172a83b41b483e827304e209bc8588f51279a3eaa7d9c27d1ef13e1e2e881e49d2306547be4e65836645ca724ce651c9207cc0f88e909c933ecc0fc8e489ccb40cc7c381ff1cc9506e2ab9120a8335064a0d8fb705163c92a0dc289050e3d62a0cd0b91ea6) (ReplayFast.packedGroup 6 0x4aec33391d12bfd4aee079869f0e3a046c25e814905ae4aec63c83312aa629b419b91031ade43646b6867d05ba040c084922b286627d47b68e112aa20e5c7e9952b04f6063c8a882a720114aee0a482d7069e490eaf894ed15b9394e34e93049c7f4b2456f46f3841a555a355c0af06c654220a4c6f3160a03b434494b917aa13dc44588890d3e19bc167877b16aa4aec71f8bc70d564eec3f587ed017e4af492e8aa3015e0d740a49243054538fe36e8509023612f422c943309f603948e8922b0ab255c433d92b90cbe53dc71f8337028202848ef802501e2475a71fc3ef0d46464c99a860122be02742f28e491c7e09ec72952bb8de62c145ea877b16aa046c167866f01da1a24a5c84bd09ee1a7c5eb871d06c24ab495d94db1012202c25685e524ba1df45e386a3245e0a8c27d80e523a20cdc12c827704ea0504ab98f308de703cca5c84bd0d3e54c45aa86f30d36488c1b2872326aa187cb0d46f3ac3a2f1c256869f0cfa52e45ea84f70a0a2f5c38e86f3139e0b64adb954e8de71b4c256866f2c0a035c92c86f3066a2f44351824d21615876a5c84bd01e61a7c22c943323a2156433d865b2c3954c65ea866f09ee1a7ca98928d17ae1fec34d961f178e19f422b936b07ba0f7c5de9301253e1c8c6c2561f88b25876980961b886a2ef2b0cd1650221585e19b8140ac2b1a6c1b29354ac2713ec25c80e529fe4594b0556118fd61fd495e8795054609dc1ba560f8aaa0e82b06c68905a649c2b05c0f305ba0442b04d2270635581e1b38710a7bb1a249ee5357869e1a1c965837508fe4d5c3c8560581e601ec16e914eac0713dc9485601a1923dc413d8fdaabff19bc3388c62abfb12e48e886672bf70b5cafcc11506820c8cafc847f254d57e61a0811505ae0c8c89592a72bca1e42afbc2d7246557d608a83410646539aaf9d13726514b1e34394d3258e202c23f9356abe30d3c05783792a121e32af7c5810d4937466e886a6abdb4a4496a8374abd70f6c27455e985a6579e07692c8abcb1e8c99e55e38f46578616b86a6a3bf0e0c8ef55dfa4ba1ba2aeec34b06f14a8e368833b2545576e2ec86e89557452c55555d9a5922a5aa8dd51b0fd9575e34d870eabab0d5c55555d38da61b545ae515fa2be1fc2ae8c68905a61a9aae7c54b0b5d57361a78347168156c61a095b0ab974b2453e55ad89a656b23bccb3f15ba27cc344816f0ef1572633686eaab8f13dc19985e506ea4a9c952c78f09924a92adfc34f2b7d57162728140ab870d2c1a38a7cab8331e45a083472b79490e13b9242876b0ed42bc55bf86962b7aadec4f72a39554eaa988030f2a542aaddc7a5083556e65eb95b786c62a8aadac62d2b0e56ce08c84e8ab630d1c57955af8a4214c433d55ad89ce0502ad4d5a92b570d2c1a08a90ab532d54ad3c3571545569628d85f303d608baad1c0472aa14d8628c936081ef03dcac24f539ea63eec859827b1eb91e263c4928cab4319bc3388c68ab3f15d40c345278a4214a42d7451f8a3e149c2d7559d895a4d22acdc00b015555f60449594a70b55f49c28b40a18f09ec863559981e60b1aacbc2191cc9565602b80b6a9b3553c404828329b10afe16382bf0d2e09a26a6ccf119a209ec6a64841809e2102ac9c04b236956460248140ab1f033c1344a3189f611e48bf955f146156369ac84e8ab1706040c180630ae9049e09384e8ab13178c04e8e84ab0f02640f55585875e475aac1c5cb03d156060a98157045555fe13a8fc2aafb0d8c1b08a7caaf715748905579895a4b32abbc11b0dba0c6aabac5550b9217e2ab9c55b041a4d6418e478ba6f21e2c0ac8024aae3146c295867aaadf5574a02556d8cba1b8c28d9358a9b71b4ca6d556ba1ae0a347e15569857e0b1c07a8268aa5b070ca9681caaacf081caab55658ab201248d842b785720adc25254dba9b6495aab1c2210bfd122e24584e8aac3197ca99555f8aa6155423c555d8a3a14ac2fc536b8a0a4daa5ffc4ad09662ffaaadc3af07b1504625a9410aab3155c8c95557811a02aa0eec1dd06355556242841aaaa7179419a86e8aaa3156c8da5541aa820d6c1b18a90aa8355045c9554f8d0e4aea9c2c35d15bd1d163a29384aa9b13ec274554b9cca3f4aaa4c5070756475aaa3c4fb280350048be5545815e2b7aaa1c0c71e2955061ab8adeaa7f110c4b64a2b8d1212c4515553d8ff649ec9565149a2924a32a98c66f2a624a32a97d52f0ff554e62f68532a477138c38743f397b62f444ac869f0e4648ec583953d07e62f7434384b12a72239a1f9c4bd01e61a6c1f98459260210c45df43f3a4462d5c1f98bc8a4772f4491d953d88862e92a9dc7a32a6d48ee25e923b0cce19b48e88bc8a4771a245e884b109de0b3c91d553986c62a92a9bc689145554d602c807caa67156c33d55318ff60d6ca97d27b24ad1e2e28486dd22be0c6a1f9c4f70962142c22b83e10cda1eec92e87b90a0a13dc08a86d50f160fcc373552d80b20622a95d3590cf6098418c55299312549e333952589724742a91c0af028954860e782f2a91713240a242c185821a9257dc34706822beaa41d48329162532a8fc115064e4a4aa8ec33106ea4a9c3c784c92a374974a8cc3310cde1baaa8bc37325aa1ba2a8ac3eb135e02daa89d2d506ed5446005800d016d4b26057834b2592051aa87c34f100a)))) (q (q (ReplayFast.packedGroup 6 0x1a6c51b55df809a28223f9c7eb2bbe1fcab21c7c70ebd5906079836aac7f11d49269298ac7b019c4ef535ba6b61e4ab1dc04b22e558e61a5834f150958d62589634ac6f03b41a38146ac6b1e343c995dfa4f647e4aef5633883a13a2b18c15902aa0b22ad8c3472b612bee1a78afa8b0316049ab52bb817e496a3f6c7c30f2a1fb23bfc2d709620d1c9d792bb04f21dfab17c0ad228958b60ac8157062958ae0259550ac530e4cb0f553b8cde54eab13c5550aa611cab12c66f2a6d588e2aa85faac432eac1b18a9aac3f1a6c1b2928f26a9587629185fa8b070b642c15613a5a22baaa6dd2b90949493e92b924f29b5584627a9258a61313f42729309229957e629685faabe339ec0fc9020aa570cd4a95520180c24802af2c64d0e454eb625693acabbf4f0c99452dba5b61032ae5d29315ad57060578a82ab7b02c456755b7896237443e187950ef20dd4ad8c34b14e556a61ce8478ab23577c3dd55858aea0612ab9c5e50bbe284aaa9c33306ed553e0568144aa8b022c1f6552b8bc21ba2a8ec05f016d1d263a48142aa1b12c46e854db89ea55e22c1c5830d49526e1c89432a79312ccaa753c786462e429ddc49309d14d9e3949466a6af36f435240f7872248a498d80f6a69313d4948533d8fee0dda963c3270daa544c37551d1a50e374207bd22b01ee03823bfc68901da0a8c3bf91f9247a474295dd5d10fd61fcc05f91f923a3449c261850a9c7f19f427184d326b20e7471f517f867244ae2fa80a9082138fe2a9840a9ba313c42854d53a6ce1e325ffc34b068e2a0a5bcc4e90b9a0fb2579c3310cde0b5c1ba87910f462b4ca8e84c3254d2b4e23f933c94db0d3c47349ef88fe57924e4c2d706624b441ba834b151d1fb61a0912a8f5f0b5ca85477989620b4c9d747458c3e5852354c361293502661c48098854b0b3c5834149859e2c2a033d35700ce05241f782a50d120b4c1a380ed25921aa43a2877909661a9c3f587f5139202fc3ca931106ea044c19095308ef357ec5b0474587de046c3a283372a622b4a3a2c745096637423a2cc0d2aa62902354c34705a61de2152c2a502920b5c5bc42a582920b5c1528067029257e42238b60854b052416b874506ca1a6c033814907de0a9435487ed2c262ffc3d78ad28fdb27644e084b30f5d1aa63a286a90e8a1a6c1b282a505ba27ba354c4610d360d949aa92230d3e1c8c33e864520f50a963a29355029229b43f6406782920b5c0334099895a13cc23240678132052403386a9054a03b496489a515211aa60a4809900ce56c435480ed029257ecade8b90939357ec5c1477981da1a2425684f32692584435346a9abf62bca033c0990292019c3339525054a03b4964867115a50a963339525278d019e3a286dd02361aa404c850902922724ae1877916f203b496489c115a601ec22c922b09f6039427480ed2592214442783790f1a02fc95e8435028e0a941518ac9015a05b412c83ab07d6019ca7b802496f31de4ae193bb2b95272604c8149095a570c6e88779890e1a24ae546a98292026425e87450ef20d2c964844d06f211fc24380ed16761e443d184350d522ca42bd861f253e0fac930959522851e2e07895848ef305240c580992b8629f407695bd0ef102660a482d7013205243c586672a4a19c45c1811515a60c8c949478b829257e43c580990e8a1a6c25e80f317061164980843516f11e2e04c87450f1605223d7c34b29b64b223c5c4f3095a57ec3c589c92c0a035c9638a908f1757ec27984610d361e2c3d7871706762a448e892ba8f5f1b445c883312a1a1baa3c5d5a90fd902663a2869b01e612f4284814907de1a7c08d86dd06ca4d5416b878b08b250cc27d80e522fe4c0427485cd072e0fb404c867b0cbe0c7a3c5d5ff0e8a0d9434d9355023612f4a6381490f5e38fc4f5960505ba05ec07180dd025e04c4569878b0696354a71fc7ed06962b4a3f6c3791c7e1e4423f87eca58f4d248e8c487259138fe1bc8dd10f22121c3f6c7a3259210d4352858110091ebe27984ad0e8a0d9434d935502921fb41c384650f5e1e54536837893df1d149aa8435089a279c30f89ee8fdb1d140a487ed14db0d2c21a844d100b2b6430f8ac88fdb052427984ad06f237443c884870f46547421a86a50af612f41e883ab189d1d163a287ed17260524afe91d10fda303c3a28b932a82319427983890ce2045425984650f5202fcaa281448fdb052416b874502921fb433395252a551fb63a29541100a05223a2c745029229b416b87ec94db199ca9293c88fdb47443a28c0f023605241f787ed18ca54c463c83372aa629b23f6c4b309e60e24232858f0fda1a9c2438e3e8e8b052416b92c7023647443a293578cce5494aff474582920d3c34383ef26ae0c84a988bff0d4e1fac3f687a324f6163c3a2850316662c4426092c0aa6350cca7f84fb01ca5642963c14905ae4b1aa87ce8b1bfa030c78452c7a58e0524af891d107de19c43378c0d2a1e27ccb098ad2aa1f160ca8752c78292490e1a78804a3a312f4963866723a24f2492182d70291490e25e92c70cce474492181492a5719c49198b82a58f490c0a492c72bf62e4aa6dc4871ba14b1e0a4924305ae57c49638a90900b1a1c40293bb88fe374295dcb83095a3742921c1492576573416b92432b8203b45a0524382920b5c92152bb897a) (ReplayFast.packedGroup 6 0x315c30395e10f7a1f0c3d187950cfa56346378c7f05ae19c48718aab05ba27da555c2db2bdd181e27e84b10d0e0d3c47395370f7249eca84932929a61be405686d10c0a2aacad0860716d2141c1f1842d092613a408d867117112aae1a784b10d0e239c5559537a24611546344c578fd60f8462b95fb2a9e12c43f583e10d3e1c7462b95e10f861e543de87a30f76163c33e958d18de56dc16b9536aa9f12c43f583e118ae5784aa795fb8cde19c463755e19ba2448c637554f87c21fac34f871d18ae1f0c3ca954f2b1a57ec5cd554f8d3e19f427e811b2a9e563447288e3087e597c62e558d85ae0cc41bd554f98360b5c198968122060cdc5234c5788a212c4343834f11ce315c285912309861304602843f0a06311c40783e32a9e4c8262bc34f09621a1c47387b90f7a49eca8487a30df202b430296772bc202c45b4c671188d1fae1f087eb2cf6526ca92943316d2156422c84fd0d3e10dc2278c7f18ae4f6c28383e3172e046cac6567ba9362da422a8c1496d312c4343834f11ce2286228845518251fae1f0949b28660e043f5845109fa306c45093db16d2046ca1f843f17f91fae22884b10d0e0d3c47395250cce526c3f5889d069e1a1c27e927b2a12534c37c80b116ce18145fd811b2cf5553e91e954ead0b19c4adb567f85ae0dd21f0c4b107c2448c6e89658acfb10fc5cf5659979a1144a1983911751594e22a8bc8ac53114422a8ba4ac4b11545ed5617887e2eeaaedc48908be490401255799f2e3fb40fc8e58aa6f1a9487183bf0212389aa05c32916b54906038960a87c311441f04d6989e248ba4d2c559082520fe12f94f687c31ef43d187bb24ba163c0a484b12816540c1f08ba9179a12f427695b708d20e1c06b960513a60b64352857b231210fc5e143e182921eec92e940b2a061a7c33e87bd0f46163c27e84b109e226943918d872a6e488c6b492412af20f8406b8b4d16ae581441f89c4a4834a345a949a589e205243dd925d2816540c34f867d01e654dc28489a52bb635a627e8123026602a43518335248235a436886d509d20f8c21f8b50934b1a6c36e922306ca28dc33296310c7a58244d2840f110e58a45d05609823604cc0549608aa6f13c40a487bb24ba502ca8195372ba6490419a86a30152576e94689a516a554de27881490f764974a05950309fa046ca9b86d109c61b9c2ec84110da2490408d812d225154de34f81490f764974a05867d2a061c746c28d8709fa13a41f195371d8a576c89481010192389aaedc4f1245e10fc5e25537825a04cc8949102a8171a7ca92943301ca199c2ac839126b22ea4278928d169a046c894922f175610fc9118a37173e498e30f8722a2530c8419a94390d452bd691186dd06ca58b451b863d0632186c30b840f04c20e7429943e18daa13c43dd925d0f72115c33683e126d61b9c1c39262934b13b492e858f096219b41f09659070e0c84aed840e82932bd43bf845502910a96338953682932bd4a058689029213f45ee82a50a1226948948b571792046c36e845909d20f8c21f8bbea3e713b48f956138236585a57ad6250d3e052439196132cfa594ca1c811b15e959f619b8af588aa2bd45a1834115e558960a4961308aa5892b29c69f01ca040c33e965305ae438ab29c66f0ce22cdab12c4b114262d0c1978dd105ae1efab09c1492bc7115458355b789da1192ad8c3412b612cae22a843f16552aaeaf187bc8fd71facaf049f9864a0dda353d1230f7202fc55541498d4e05243bf814905ae27e424392c9150527e68948b3701ca48a42288b16829313f458581492cfe224c344912902362f3407292292cf91a9e353877f0d4e12c46e887bb24ba13c44fc833105ae4b44adb49f98962374435387c30f2a1a7c08d9613090e27e419b943901ca040c33e866f05ae0cc486b49f985ae27e2b09c6a7096237443de87a313630b5c4d846a7896237443de87a30f7649742c784f109fa584c08d86a70d1219bcb4296870642050406b9688ac275894b0946a7896237443de87a302361a9cb4596532a495a2ea8195368d4f12c46e887bd0f461eec2c784f109fa19bc35396852d0e0c8414181412d1355e40728b02ad0f12c46e887bb24ba1ba421f85d926062c02b42c66f096237443dd925d09e213f434f813301521a8c19a922f24822c34368843f0a125a0c580867d07c635a427449f9a5925a044fc568389fa11648f29432ad030ccc1bd567f961626945ad567d91222ea4a1f8437178559eea1f83830d0559e6056967787c610a2a1fc4590a0e0f8c30e943e9367141c4d95675873e11d2b39c50707c6187489f85f10bd620dab2ec3e32cb959c68a58ae8acdf13f42728123082559b62c4838b2cd71e6c3e7566998d2448c3dc80bf22962b8aa9dc4b11ba254ec3de5309a6120502b33c4f125a14e2608a9388accb0f8c9a9566387c6188c41b56618a0e187441b55eb97fa48a4624543fa87e57aab2fc3e30c3a141c1d59331106e17c41c9913e906f14cc1ed8836acbb13f41c89229025a10329c4c0af2711596e1f1929eacb313f42328469070e035cae2d5c508195936227964cac9f593c4045657887a2e7a959c49701e24acab2ac3b10949594e3339536aca305747e247138e261c42b27c78305e5593621b8bbeac97110c54d56498aaa46c2b23c11b276959161a58a7e946f)) (q (ReplayFast.packedGroup 6 0x2e82b46cb0322465a163dc969d14e95a0e08d8337287159fe3fc8b3888ef13c408d84fd2a4a50cc0728667070210fc23b95a92d4a21aca1f8b30ab530cc49364477823613f4ad4968d09e2046c27e92b50ff6357c23b55a990b650fc5804a3d8e3a28f41b79129087e51f45988c49151a49daa3ec6d328fa448c93f87b92d3a29e2a3ecb27158e02bc93a4a85868e0d2c5425129823613f41f187f30c7a58242084c5198a22eea6b8c4af09522fca628d27f16012e86581947d174128f6278811b09fa052422c952528660394a4d8667070226cc6af843f147a0cdcb3f87fb100202fc8fc8dd108fe12bcb428b9f24ce2ff251ec36f2936039427e8141147a5a0ca3d8c509abf0cc48944a3da8660e7ca4d80e509fa0504a1c9683080e56a46b88ce5147a357ab3fc46108ee5a94b3f4a3d83fa28f244fc89d113e50fa58cc4511631314621f8c50ad4f0b349d756a586624912b51d2a706ea4e9e26493a70f1d4bce05f927b0dee1be426494cc91cf49b4333834f11ce4f0c34292f306e95a869e18376ad3f156c34053c3869e1e343c984ff24f647e49e18480a4df1b4c19882cd24dd5a7693d80bf06c612049c7569b8d221b32b4cc6732a555a5e1d3840ead2b1544890569385ea0b1ab48c5530d0156a69e595a923255a3e1c283810825314e22a8c5288ef11dc333922f2d1b2254a1f8bc4ad17223c5e5943f17815a26b1693baad0f2b1c9c78c48ad0b29e49c78b30acff2cc45938b2d141e11dc19a8667245d59ee22f845d04cd595e3ff8476ac9b142436e8c57082210342aa8836ac6b1c6491152b7816a4adaafec6670fd157ee8fc8dd0abeb13f40a08477064257be333926cabc34c6c0704c1588a23052ac6d58d2c9a2e92ac6c44f2cad54de27884ed18d911de25b8476a7832c245f08bdf24fe2f2a9ddc50707c618748f98ad7106e16742f886c7276b156420552cd86c65122951d65f287e300a8f9c6e10c321fca56bc019003e0e0c05b8426951b49ec05f808f22962b424e4d27b017e023c8a58ae68fe7141c1f193bb0d051fb625887f28eff04545ae46ab8b3e2b5a14bc0470de505260a484b10d56035c14b877f139203949da87bb0b1e1fb48f98b8893930a5c35580d7029227223bfc2970d56035c0a484b10d3e2a3407281030efe4ed43dd858f25461b749118a370e46187c8f98c2d0862311a951c4b1276a1a7c38e92a306764b329dac50b224613bc61652cd8f861e5416b8378a5471a7c33e82d721c6436c338834f18dd2a3606b89c989622a345db87bb0b1e03949da93c117990a5e35580d7096213c46e887bb0f86163c92e8795259a0a5ca9b80e513910a5e27884b10d56035c6e887bb24ba1dd4090812f2a6e2bcca8c92a305ae19bc1988296aa6f1aac27884b101ae37443dd858f259a0524072844b175d4ade1a581469dfb0d5c57547e78dba046c284831b22be489c24a93548d57052435584b10d3e54dc3bf958d069602bc3f38efd256e57d45b947e7869612c495b87e69dfb1b749118365146e1c8c322861f017a3bf2ac6d53708962b0aaa7d27718591f9e1a58c3f2c6a1f9c4f1960508a22fba3bfcbff09621dfcaf48b23256f13bc16b92b70a151dfe3bf8a82aa6f2bd435555238696473e0578efc95eb12c46e887c30f2a5632355c4b1151a1ee405f86ab08962bd2355c69f239e1aac36e9223146e1c8c30f950988965422a47c0af291d542621f8baca76b199ca9295028d5712c454687b908962ee43558a9ca39f12c454687b9017e112c54e914b15fd2bd654e9389169d2b5e2c98532951b374428584ef176d27ee07881108f5f1b749da8a8d15ea19f456b460786962bca1f0c4590a1213f49118365146e584c31e915f081e0c7c1ce815904c2587a0a4c3e102924f6c08a87ed22460c8cafe95ca8293181c0a484b10d3e1ebc6e89123239e488c4fd8722a39f2e24228949b16cd27ee079869b09fa046c911836529a64d54b18863d0822103c1c289fb025e473c56b8a8c93f713f4911869b06ca4d5431e8411070a1374207861701e658c436e811b2246374428481412c260c5c18f82612c3e4e741c989b788a230123d7c1490c0e1a6c1f084fd09621a7c3dc87bb0f8602fc2c787950f5e1c8c911950913f626dc190814101ae0394a91834b23e6553a4fdc11309ce1c4419d8145015e2bcc54b47af8f861e540a480f30c0e1a6c1f084fd0d3e1ebc09680e5025e040c09081050cfa53d4a6389fb15ae54daaa7caf3171154de2fa8411081e0f94ac38233046209343ad552389622a5c54784f125992b5e2fa869b24460d9436e866526aa103cb0f86450aba08d24fdc9fb151b1a6c28484fd24460d9436e9355063618f48af84dd08211ebe3e187950c0e0f840a484fd2a121ebc0a0832115ae0cdca9b9523151954de1f1917e95af13f40a083210f861e543dd858f01e61a6c284869f0672488c1b286dd26aa58c431e86450822103c26e838507ce0e1c3f8831f04c2587c9ce85590aba2b5ca91c34b2cfd2b5e258968513fa2b5c33794fc8f5f13f408984e502361ebc2fa8410951b10fc54647af8f861e543dc80bf0f5e0d2ca9155098152534c4fdc7af05ae57723d7c7af13f5534e34d83650dba58249aa539d8972551a62bc45b27392da69c48a02955707d481847eb89e21bb2303c7eb07c20524258869f0e3a) (q (ReplayFast.packedGroup 6 0x526c33396a5163122ee22a8bdc913f120422a8c7c8d4f0cc41bb44818e3e046c27e843f113e12fc24096250d4e03cc34982e125e25404364854d10c24ea434082c50a4a117429586df0a06189c4d990af18aa1824567486181e653d408d84fd08b250cc07296830222095469c84a50ad653841ed89b28d4f1a9c1a78861110f4ad43c682cd06f121861a78b3709524f0c1bb88bb06f11a9ea4d88a0890312fc38f86a70d260b8436486672b5212fc38f86a70d260b8436492f10a9a03cc43093a9058a15bc28184bf0d260b84364866725e2153407994f509e2046c27e88870952448c24092fc910f2eec44383db1a6e26ca430c0f329ea046c27e84592866526c1c088610a0e26cc2b583da8d4f237435386d30ff21b4c470845508a22cd4600962f24e9238622a8c4291bb23743699653224649fcb4248dda93658a244fc89f1183115463d48bd895222ee141828525f9227e29786a70da61fe444bc45518cd224e3fc8c448d4f549433395a88a5f11545ec45038356095a23bc1490d4e11dc29788e311ca32042818863887e3172297c43f0a5e11dc08d84fd0292237446d8c592cbe114460b452f897e11dc353811b09fa227c46080f30d260b8497892ff0d9253d494085910b3a4ea416281850026006402c80650b720f6c088812d025e0c74340845d0a5612940f384d70bea104a281c11b09fa0f8c8f996732cc216742f885590822195c36380a905c6093a23bc6a7023613f40a4847701e6140c21f852f097e1a4c1708a3d25021b24a7a8667264e12a489192fd0f86035c3ca93bb227e2182297c11b09fa238446f8c5b2cbe114460c450388ee03cc353811b09fa10fc28184bf0d260b849788a3d25fe4a04a7a86c90b22167433393a9058a06149dd80591ae221840888dd12cf2035c3f44503829210fc369811b09fa14bc42387bb24ba224c2788bcb2d565a32240c7bb01ae4974b4644778d4e046c27e8149090210fc281847710c622ec3dc8897066e5a0c1b781032c5a4eec5468b309177046c27e91231ba22ce4624847f068e0f8c8f98a6c912f1ee43e180bf0f2a2a14aa98a1922962812431cbc5112e2254b2f84511755140e47088df1692316ca1f884713921ee2240c6a7023613f40a4843f117612fc23b88bd09020cdcb41836f28fa040cb444481869e1b4c24091231ba211fc23e84af0a06203c408923d0f2a051c056886289030d3c36987b92cf202fc93d92b509521bdc24088e70c0a051c19980ad2cee283a45ec6d3174122ee21f86d3023613f429793c1108e224e3fc9678908f448c6e888bd1176311425792a28a5f046c27e84612a4a039429786672d065a2c936833314b2211ca1f46a7823613f438e84bf0d4e227c079869305c253d444988e5087e4ed462e489385c21a4c07994f5097e046c27e88c1087e224c1a795011412044452d87c32246311cb2f95c12ce5282627e811b097e035c09680e318a228242d3965f0d9657f46234c51ace6311c3f4866718a1282650483a72ce316743654a5b8f2a12fc07986932a020b84a7a811b09fa5a0c08896712cbe296c1978376ace31a4ca8095c12ce15406a808507116159c6a7a811b09fa59ccb3f55c1a87a010c1d385590d95224e44993b5178544e623f847d22712306170869301e653d408d84fd28660394a4d83812d0650fc21f8bfb14b62f0c257832f069e5a8244fc11b09fa227c4608c6f169626de89187b9017e59c2460c43f2b821ee489188bf1182311cb2f89b6ab8302fc93d92b5161657041a78145028e1324240489f823613f4a4d843f2cfe114444f567f88a22fea52ac2cd065e12bc9d746a78e3a12fc08d84fd0d4e03cc34982e129ea28f421f967f14aa4c9c89187c30f2a5aac89fc2e10d2603cca7a84bf023613f4b41968707c647cc56b913ead0f2974568834b2aa54c9e46293b5189144feb30859d0be21b2c2ac913e94ab59fc38e86a7087e28f4170869309e212fcb5480d7025a4c9c1a786d309fa59e46e8847f08fa12bc281880f102248f43ca8147015a218c2fa841107c65a1a431c86307c62952b3cc34f0da61ee405f927b09021bdcb3c9686ad531b4cb4187f9069e1b4cb548dd108fe11f42578503101e204491e87952d0e051c1f180ad14a95aa61a786d30f721f0c05f927b0f2a120437b88632cf3051c3029678acff1c74353843f147a0b8434980f329ea13c425f811b09fa59fc25491230f76163c92e96ab2d522f143398d5f08ca1ba41c385d9227d5aae06b93e8ad53046cb46c6731abe48bab3fc88717764ed628383e323e6187441b859d0be24ed436553278952448c97e87bb0cce163c36584670c8e4c9aaf5c2d506f531463658c078c8e103a51ec2e10d2603cca7a811b09fa1184a92943301ca526c3338381287e10fc430833124da1144af5486188a22e7a353c71d023613f451e86d109c61b8423b843f0d4e2184b3f80ed068e1fe4536c11b09fa230c4628c492cbe301cb3084af0be213fc20895530152299a430c4f109fa0d3c430927f273e4ad493a84af0f1a02b48958a5590c64c84aa98a3e90c7554c52a4861869e2184254912314da1ee424380bf24f6051c37b80ad0c0a59dca3e4861869e046c27e886310c22c9cb2f8b0f2cc212bc2f893c30822554c0548a108d4f2e8458686a7179d2e862788c512d1a49fc44288872cbe) (ReplayFast.packedGroup 6 0x174c0f24aa79ef2438c1438fee9543116422e8680901b1a6c38b46fba4461a6c0f585d30e1d12160a38145090a121c26384c90836203437d4a8d8dba1c3a2dac6bd0a9a4d842da4a85801e002c1338525030d287e1558a1e94ff003c00682fd041607a4295826894db0efc1c54a5b860e18b252ac20f2ab1287e0d081808313098c13280150a4a0622472d6291746114c5e848939eba3d841478f2690c70d243d5927890b71a3c38c92fe8e4f496423e92508b8712c49ec452f859e2392282c11b014602a49dc447b822a0d040a241138226038c228912308f614149c184f122465962282cbab29362f3a23dcb4d29362d4a089c7b9017e044c9c487bb24ba2aa4278928d0cce54949cb8aa086ff216c179c0f30d2629b2089c0e3010e044c179845516ad0bce1f1929f08a22d32089c0e316ba29543dc408781c6224c21f845108aa287c089886307de448c2978341022a141427886d5064e547c6e887f708fe11ec4fc925b0e861e0c39382f3010e170c1bf4897a9363122431c43f10c6526c8918b768227224c21f845108aa287c08983410f861e5452d41138f861e54071843f10c6526c5bb84a9112e224c2d3845108aa287c25f81130e3228d497882cb16fe2bbc19893ae8227038c21f8112943f038c5a88b9f177e526c2d3961724ee12fc05f934d16020b8451a8a1e94db0b84a7a4a5b86460dda1bfc37f0ed2075a50fc85d1789044e52d8b8116fe038c5a888932aa61b4c4738a1f022602a453687f916ed29b607295f494b7296c1ad83411789296e5a8834f1701295618b8a86912729540a4843f08a22f0462c8bf90daa526c4494a5581c6052421f8b7c935719dc25b89aa947b2beca41483f89ca4c9208ec11d107d28de25495b68ccb1a5c3324a1387fa55d2504d47128a927262ea9586936f4b8c97048e789e2492a472c4ad2779238627b94de918311542288bf69177588c20648b989e245246e8489f8cbe1a0244bc455087e2dea18bc363062d219e246933a90c710fc2288b5e90bb045493d80bf0dae5342423c673170d1db6284966288ef02c40578acc862f02fc18b969c87c3024ca8e4317815e522a071c3e101c6211c23b8149062e1db4311862109fa046c36e89b3092e0f8c347885d06ca534cb18964c90bb13f408d86dd1366116422a96691685211e07183e108aa1ebe21f8c548a5f59fca4d8c468a072b8c27fc0ed09010f8623b814901c60c5c34784fd02361b7427f80f306ca28dc1709631058e15cc28183e084970d2c057824a87c311dc36e84ff146e052407183170d1e0d9407982e1058e15ccb1883e1087e13f408d850918ae4c2c18d8321025e595c22a8c4315961fe4264929289ff115423b852f09fa046c36e83e1108e0d1c3f986230c4226cc22c83e301c613fc8a580bf0f1a1ee4aa9912311721ebc53044ff8a5e11dc27e811b0a121b741f0884701da0d1c3f989b308ba11641f180e318ae214c56a9371095213fcaa98a01015217dc208484789fa046c23b86dd0a5e26cc22c83e307c2038c3b686210c46115408d84fd14fe219c59a834b22461f0c3ca955314261ebe054964c8edb13f408d86dd0fe514be07183e11656115421f80ed1596120616692c887c311dc0a480e3062e1a3c27e811b0dba10fc1f080f306ca28dc1709631058e15cc240850387c61884a69964c890315cc36e850902362a7c98580af063602f431483370b9a095465743e188ee038c36e811b09fa140c4d9845907c202fc3dc91232ca50f8607183e122961202281c43f08aa2efa240c45515490f8607195e2862f2304278872324461b7408d84fd087e14bc2818c53136619f444b86731b09038e23b86dd023613f40a4886101c60f84347871914664bfc91186050e220cec21f8b2f159e0c5c4f443e189fa046c36e8861087e316218bc76d2295038e23b8481062e13f408d85090dba315c34787190e220cec519861b24464bfc25f84f110c210fc1f087af01da211c05485f52d06038c0818a3525021674b4b4847887e02f4127833106ee3c2427f80af09522b1a3d7c43f14f22c9c05783310ff21324a7343e1aa4a199c3ff96a510b90c5e24084fd023611dc36e88610a12315c0a488470d3603cc1b29223146e58c431e86450c36185cb04964d0f5e103c26e812f066e0c5c1f0831f0cfa0984b0f855d087e2964622867329f9211e27884fd02361b74430843f0a062cb442387b9017e452c56648618c3e1fca281c6dd023613f422c95251366199cb528b2c890311dc36e84810d1e1c6451992ff2446186c30f8183017a10fc54f89cd160202bc0b78eec890311dc36e814909022c241b29223225210fc5e04481829213f408d84770a121b7462b84811796448c3dc80bf22962a9a240c11b09fa118421f968a88ef046c27e814908ee1c7c240889f097e140c4728be311762d2c34982e125e21b242a688610d02117436f89b310c522ee45d89b718dd22ee072949b2d06306c52a8a708a07052423b889f097e120438f811b09fa22ec079869305c24bc4364854d11c24ea434082c508ba1b7c4d98503017a10fc9af8ad091c3526c22a8c1491bb448c3dc80bf224e13243fc48bb9176237447087bb0f8649743ca88e72d06035c4e483470d4d27269f48b3891cf0cc44738347248d239e5a28b392d322862470d12308aa31aa46ec4f12a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee405f8a17148a28943388a6b22461f0c3dc876f01d6280a522c67114d6448c53887b88ce329ac338844b14a119c6532867129362912538c0bf16d119c62288a6a8a5f19c4344852e942f5b0450b476f94e20c5c501424b896e45f2075c76f0f2a1d2c351869b06ca5854302890f015e0d2c125814706f205b40759322ad83452c50144cb89964f8a9eec4ad0cda4f7237bc7ab0ded47b68f69450ad7f503c9e556bd859a3202b5dc49f0d1a4ccaa22d44515a346bc56856b98d261292898d131063d5ade04483b2ad6b06bc65656b3812a5652b58c6910b221b329a1c4b726855abe292869d04d20b0ab56c69504c929b60178a6ca72b1a3c38a93950e215aae347929f28ad5aa67fd8efb0472408ab52c1151aa550fe27c943e9aa7354c1b856a1817a3beab4ec3f922dd4b1612d92c4ad2f0bd413245fd8b8a18fc2fe568d81225a2e1d980bcad13153c9a35687805601baa2ec56528b95a162b185890f9a1d5c11d814ca8bb1624a2e9168a3cb01248f29334acc707b4b31567f897211caa2fc1950aca0efc017854116f605342f1945eacf3011c8edc1ed22e500e601c91daacef07b42e7566980a615940ca8176acc715449c0566183da01048b9565983da399241ac1ab1069595e3e9873300dd535602094d4aca7010c9b756458a56154c19c868109f6046c8d156318a561a02b17c55b03da12dc8c984fb281d5896ab88600ac4706c4363458dacd61632890c52b0c0111be89093cb0d022cac237940eac3b30dc0a4897ca52b53fc1d1485d869e21741939294ac2f039425c8110a50b1a3c942533f897e1a3c38c929f0d89474619391d106ed49661a3835316ad2d0e347933e967716b4afe4b35815e2c4e1b18144960f095c10181c692670cec1bb46a796862c1c59d8b130f861e5449986a6963f13d4255925892672c1cb2289329627448c2258451166a2c7ca4d8b12a51b4a343fd8801017e47e492d960988fe3742afec4bb07b129b629d8a6c9ae3159c2e0823b1ae157ee3ab876122d214443ea55f58932123425084930ad607041e385b2a22706fc2d94e259c4a444c1df910eabc7052403345f98a9617e2adbc4f90722102aad8d29f0c9d56a688090490476404aad0c32724fd567616b86870ce25672ac3c69305c212fc97886c90a9a227aabfd67b223e198c2745575815246daab5c33f13f154861a3834115ed546638084e8908f211c5cc5501802e007405d54df86460cc44a554d3865e0cc448752c38b7e020c8c8c09f2322075a950c15902ae0c7a4f7c0ed01d11ff622e82688f130d4c3c447858daa19bc19882d704b61a243c284c32a321ff43fd847f25411e1634482f1258627bc3c254d18c6634b2a45c6731855520ea41899f0ce6262aa41c66f0ce22632a3ec52b04d551c6ad8947112520cfc4895471867a0d1448a5455853a4d6a8bdd17b013d33262848cc8a26703c4899543783f23e12a10c5192c394f66a818bdf0ce62f2a9e7d5a118f619cc6334a75950e245c1a98a74a56703cc1b3521581de4aca2d8c5b30b621a4c90a5125a24a43dc31c90faa7873e749e79022a78343647e9818d2025224e321929e8fc3224c3f0956a9f5b0a3c7d653bd84f22302859d0b304e60a247d750b39f7609f485953bba7221f8486b51c7836a462a0eec025238e07729dcc61926a54ed6b35858aa6bf043407e84a4a6b700b4a3791ed22394d3608d830522bd3ede0d88fb6a677085c73250b9a172562a99bc54303fe512a993c5e50bbe2982992c0f305854c6628c856f0d021b2a988d5fb10011e1e36b811506b61e1a985c6d5065a548297ec4b126314b869ad8376a5bb0c9c19f8374a5b30d1c57949a7934e14ca951c065030932061a28371246a320294fc7ef0db253022e1c6890b8549fe19f8376a4ef1174252525188ba4dc23c4c6d504b60cac3c4524b86464b6291bc331248d47ce3c693c30fee49ec23e9336a39743fc7e981f32091470e1a792f325294596166923726214546a8988e0a29317c4299513fa2ca58fa895c54b0d8d44a68e187d48e2b1a3c38a51278ade46b2860c54f074d0ac61fa83bd0715061e24882b1030d42e61589150a15f148c2d94fd181e612f47294fb7842e05927b0c5bf03b1061e8e5818700c612927aecba308762ef27acc013001a01f2738cf5d1ce23c9c14782751eb13d767ae8f611fa209fc7d74f6184ee0a447db4f5d9e4a3ca413c8f2e9e4f39c47aa827d1ed539c6149828d04f64302722d4211ce208040fb8e449ddb18d4a464d7182ea001c0eb4c81816a03b40a34c6b8c3e4ae49c64c5b897a477c012807307a5315602b93f098a70d3c18b92dc98a30a9c1314c4998920a1c13d90ba98933d8c1378f5a988f311c6248f3104ee3ee2624c28d04ea3d6a623cfd31eda09ec8614c459c220efc8794c19803a00440554c158a9a1abc33d4c01802a006c05d4ba18eb646d42a883d69703197c1324b7f89fa0f8c8954b7d8a6e15941e086390b112dee29d814d16ef0e2c5a4c79b0eb12bee04981ea95df2bec5774b458ba607a2460c8c11f6e430414090b8918323047e8826f21ad2306136957e885310fc46043b3884a10a41d980b6965b45ac009818496571a0485b867a963301040b44b019e4e09fc7e14afb95f63a140fd943695f707f40ff8e7c95df3e947238201286d2b462ba936c958f) (ReplayFast.packedGroup 6 0x14042d7450d897e33220ecd04905360764287851126b6232a0ecc69b0536076428685490a8e16e4793875928de232e0648e5c8b732b5c2b4850700fe020c05b8c991d4a3ab400b805d22ae16e4896867526e10766a28874d0ec207640418eae8edb411470690111d56020c793875928de1434288945123e20762367c135238915b6028883f04ae06d40df8255017a141c0ea82330a96046c2b68d6509fa17bc367862711961b74b23876c9acb20fc0ea80bd00a2095c12a81bf036a08cc2a581c12882046c28386cf084a331e0988a2e8adb15a42b684248d9f3594274830b1f690756096809104ae022409a8051037e02f409191c51a9e0a1c6634051907e024412b81b5037e07040c5825503da481c05e850709a2137427184e507c60fac20f8421016e002c028805d0d9e1764119812d1cd20b9c0ea90d5050e3da20eac5bd207e376c6f181d504764d9c3b2503f8a8600b4a2887530eaa1ccc3978eed088e01ba734c36706da1a6caeb84a50d7e5792367c257037e07040c5825503da1b3c173836706da0a6c34d84a52c2e04148a790c1028208848078e0b21f643bc2b3854926b51b3e0f686cf0442410c8078e0b21f634fe2e0823b03aa465ca3c46cf83da1b3c69f8e691bb651a46f14e6981923974734823b28f13c9e3a7876328a2143c0ec46cf8eb21b3c69fce0d01923aaa367c7630d9e376c6f185c103a91b3e3a7815f0ec6514428785470d9e07640ea80831cb91b3e823903f0d9e40dc1438f3883ab08ec0ea483f8122095c0da81bf0382062c12a81ed240e02f410482071e4e20fc4e48421060e34fc8698e8d84de42f269fc5431d1a0fe469f4e8d9cba364c7558e971d1a159ca2a4d3f8a864cdc3aa872f1dda3ed241fc0930766296c41f8d3f04de353a7e4d13b06cd3c9e04980bd09a20ecc2678093016e01740308091017a141c2b48a5b244a1c342528131097e12f48968f26907f141c210830d137d1bd60b891970de9024605e850704aa095c0c581b5240e3dfc0e08dc515ae024405b805d001633840df9631019239341038221015204b40918f8b1f9a453c94a91c51f9220fc1fa83bd1f9e08ec55651c58a0e0ecc2b484e90b9a4712b18cdc5026a0324726409199c207b400e807f0112024c04880951f1608cc2a595bd1f9e17142b48627253a13a427e9440ab7b170411d95bcabb71a4c347836eab7b51e48cb81d6861b0c3c18651e18d2e47820c4c2b5031156d61dd88d4a9f753ec740559b9cf63e6c0f89020a9e702bcade40998cda0262a65c3bf071953163249562a3e70d3c8f941878946061a53ad47114e92dee0178b7aa75713d49d548d580762352a53c0932b290ac62a082b08b870b3c2e1539788be4e5a9bbc01f26ed0e3e2a4838ea383083c8e0548b854e5a5a9dcc3e9277106b60d694a6982b196c60a4ad7870a2b5a41fc4dd107d29960208a64a8930864a625425844e50924d5c4f913554e6e9cd8432936f10cc4db476d8c421db29fdc5d12b694f9622d95daa36f134c8db458185b616029d5c4ad27c94e5e24b94f2a6ef00749bb4ad795ae10ca9b9c4f5272d1aa61a786a8871f00ec1c750cd838604240e24fff8d2215bca2b4fb3822a13c4193933c8ccb1b7c3324fa39e6e07c471c4f7d89fa13ec8d848d58a924dcc0af48d1897e1c8a463c0490752101c9fd936e916f150c88e40d385fe034c8ba48b384f609fc7f748b189f259d23b7c8b10ede3e6c0c98fa291633df47fc81991ffd1dbe0c8876e915b146cb1848a99f663cc2452c66f2915226e7bb827b2199222e3a888778a865142428ce5b1d0e0914716482ba002429c1228f02904b261c4ca866d132510ce454888b11522094456843311a2019c45288cb11aa0d3c5794825916622a443b46f98c1a0d3437c44cb89ea22c2219c8a9099622cc41288771056235446588a50866231c21793ab113520ae454888b115220ac41288d1069e0e044289433116d214636984f50ce64a0c3fd927b28922142458c33111615066347871915194dd605a8b12a16f13e485b48cb8dba14241c2845b02364dd2459c8a91165140625e8cc88997209421f88ca87bf1b5428083df09953f0e7f68ec303e24172459c8b310a220aca8f88d096033f0ca0c827304fa2c02722d4cb1c89496eacd8f9e9f5b23048d08fad2165468646082852165237609491a09167209421f888a916319cc93342d185a20dca456c8a9105522ae1669288915310fc41247838fee1e0c1ba847f1ba21ee43dd878111511e0e27883270daa0d0408a92a724b61d0c3c188a9a4ba0bc41399290910713f4205485f84b60cf485a4785867a1e12412c8ab10be22b40a4882490bf0e04a1988a91106116c1c184bf11625b0c4598cc910be237441256c391620e04a1988a91106535e36987f89f875064a6b827104f63f0a58cc1bb16315b0626f84d90949566e73f81f1204918567258e6703e63a6a309c6130a2218525cbc341172d54e610b91aaa7df17cca9c53238a9a16c289ac7c70ed12da6349869b0e4100e629c83bf007129c62ad889e8047197c5c091752ad2008c89a4a6b84065352532c1b72aa1294610d91c6854b12b41524a45aaa21b12512cac515822aec9278ac2942f0224acd93f09407374423e9254921f4fbc8da476f831a41d2075c0eb121d19c634b8261058503ae3388a6b2246)) (q (ReplayFast.packedGroup 6 0x46c08682dd0206093c19b856d099e134c9af831d00c2024c05b456d866e5a0c08d95112c260244ab380b7063a0184b60427586ce575c1b64051817a0144321864904ea0f8c1d980890a1b13f42084275817a0144324864d0c8620fc45282750b3a1644aed850d06ce0b849574275817a014432686430c9220fc452856d049e54440b485950af645dc19d88c1236223b419b836706da575c271913d26a609d2476c0bd00a219343218649107e22942b6824f2a2205a4476812d0466040c049852707660c1c4e448ed9ce2076415382e49183093c324857b067614742cf854f04ea09a41338337060e0a9c11987e1825a07663f081d927223ca41448f6a84eb093c49682751182296c1c4896b11da25b44a782d506624d5a52dc44712c92306af188c0919730341c48c6284eb3f7c865827514b523061278a771196230253bc447174d232e19888cb14b60e242258c0a94b7443487883f9043a3ada496d4832bc6230433988cb888e300a460c447182d22960288ad70a9a19f4340853111260db4452836e907f5444283845929fe549425e9353182a54522cac595017a0144324864d0c8620fc2d385930b3e19f4286483f817a0144324864d0c8615b4127951102d216548bb8337107e50641b28a8d0cfa0b94a4a85278a4e42cc460483f8b2a02f402886490c9a190c2b6824f066e15ec19d883e8b2b02f4028864d0c8654441b3836d0536575c271935329fe0144321864d0c9215eca8880bd067615b40b4824f0b2a0cdc2dc883f86de229441f8bb9176a272c5db8b9d05b24f22452c0510c8619343249207017a16742c895db0a1a4ea435e80f3058920fe33e85f913c630ec61f8bef05aa12cc8ac45f9914a0cc488145b9a8320d945918aff164224b43038a768b2b014456b86430c9a19249039177017a0cec056836706da3f24aeb84e30db244f41d980f3003a022404982c50fde08cc16583210b6e16545a78b7115e62dca2cad6a50b2916de4b0845112e916565da8bb127b62eda2b6cad70b5216542d0867d0a1a0d9c1b695d709c6541c00e83b28a1b2b5c2b680b70766005c1f4850c8adb0074049809507b6175c286cc6b0a6619941b7405184aa014419b805104ae06fc0e09207017a14341b683670a0e04940978137145e4e5c274870b084914367e4836d06ce02f428384dd09c60fac20f84212bae02dc02e88d10949014612b81b5037e095490380bd0a0e14340968131024201441b3856d0466152c2db84dd07c646922dbc54b1f920db41b38507024204c408280f9272e531ca7a84e90ad64a722b6c1210262141c04981eb1392174c28fd39709d1014628681210262014412b81bf04aa481c05e85070b720dbc28f815701260c3c18381df016e315c02e82c50b6e478228fc5b906de147c2868121026204b412b81b5037e095490380bd0a0e08cc2a585f901f220fc27491a5061615b424f82c4907f124c21245f986de048405e850709ba138c20f831d020a0ada2dcc50d024204b412b81b504aa02f41b286dd0b7208cc18e876d07c60fa42fc476d824204c4283957e8d9f137421245b9812602dc02e806104aa077c18386dd2c8e02f4283850d0262048462b851f00a2095c21284dd020a536c2dbc1b5037e1534293d3bd1f59147e2868121026204b40288257036a06fc12a80bd0a0e10842b48ad70a3e149c385862109d2591c41b854b0a9a08cc0498a5b23423eb413a8cdc8a4f189c912920a8a3f2b5c05e84210a1a0484098812d04ae06d40df82550a0e0d9c1b68fc9137e03cc385823329ea13a42a592508a1b095c0df81c10a1a122424b81108a1b014412b81b5037e147c286836f2c0a4d8c0ec451f84ae06fc0e08a2f036a095405e85a326a250a405b94390112024c04a823328821092286c257036a06fc0e082550a1a16948a784a325660174b4180b70112024c11995e514ad143612b81b50a1a4d8c738450d8a1a1b7412a9683023602f428383070a3e15a4a7181350b6d147e12a95110dba149c28f8257037e070451780bd0a0e10942689613242a044424795e5151916be2288bec8a232af45d88975186657a458e450d84ae06fc0e08a2f017a143428884d10849144628695111f9202f404883b309c65794387450d84aa02f42838569137e1c2c2db80a9024604d4a7141d98fc24e4414082851e5d0246009801d003e02248c1405183b2014405e80912d6e1442048c5af03b20244173836d00a202f428385690e16143427445af8b5e076441f8257036a095409a84fd04665104288450d84ae06fc04882e706ce0db407981d9107e06d40e082552852048c0908061046614348a795ce8b5f0764028883f04ae06d412a80bd0a9608cc04481230d9d076604882e706ce095c0df9207272d024641f82570382062c12a81ed240e02440ec8cf71a0634fc64441d9812218140ec8511907e095c0da82550466152c02881bf038202f428885af084a141c66391a48b5f014441f8257036a095411985110a9602f428384fd0bde50e44d9856d07060ec403080b7003a20dc94e836c8adb599412a8507020a03e4252856b2bb616da288c0bd0a0e139ca14811b00c2017473441d98122181402896b7017907562b3935a812307542b6836705360db441f809104ae06d40e0818b04aa07b490380bd0466152c3b684230ad21c1c0ec8c890a1a) (q (ReplayFast.packedGroup 6 0x177c52d871915b22e34a8f8bd089d7017ca8e9429012a23042124445811254720a2c2ad06da1c04383833b015a1a0c0a282af928a4b1c4ab4145abc60514a608a5a81330ab4028833b015a13ac09a813709fa04c427d88ed0132095412b8b690e3e1c8c46896052c1606cc16e83650d96529c11986670bb20abc23d84450d072af43418bb0888b05142238966828b1b9c0a28115171a11145b046e78e86497437386d5089a2e3223dcb9118c626545ea8c35181a12ac23d838926590abe22587090f720abc05f8b7312f64e245614709a24611445f342af8f721eec05f925d0dce13240a285b6813323b427d84fd026e04d426882ad00a2544405e864b0c8a10941d99353091a127c04980990e320b84365836d055e29c41198e45147629042238a4a813313f438e83651472296c04c87088d33578c4b3409994b613f404c84470d31296e5c78adb132631d4a8f8bd29473114427e8a5a91db13f409b84d509a61344156805122ee02f41b783670e0a1c1c21283b326a61234049831d11da506451c845114b7112c5f6814912c128e627e8511088e2e8c5888c0b12ce57a455748ed84ae1c8c17191ef0d95232e228845517d51d2eaf188248e1b1164aa640198032007c05b470992ce578c5f44699957a1a0e4ba8c352a3e2dba2afc683174d0e7625592c0855b0cec02882ad073a0db41b792f10abe1a644af895725fa257234cc33b00a20ab41ce836d06de4bc42af814917ae1a64a9293d917aa2f1c27a9257249e12b4a6c4699873a0ab405e805106da0dbc978855f0cfa0524444811b15ae0394af18bb1287e5a0c12a455f92b62f4c071874a873b0ab402880bd073a187c12b842111c90e7605e839d091a123c91d8424873b014438682ad15ae544405e82b70b72157c15c842507661c3c54683b1003a0224269929d0d060e74a7f809902921a164a88955263e257204ccb5512ae2a8c5ea9389249202621cec40d073a289204cd4ff176202645e3468388a22f4a2afc2ad00a21c3405e82b70b722b5c8bb951109ba138c27283e307d60fa420f8cc904ea1c3ca7f92952b2a547405b94270d0a1a6434a80170cfa157c32793ef0aae093c0e382cb0d061c243a5c44b17691c260a4895124e22552341c447176116e65d18ba70292253a15bc5b926a50ab602880bd056e0ab49a984bd0b7349841f59594855b014415682b70e1a45dca8880bd0e96127c7e4869b0e120ae4341811b07d60fa4a7f9295016e509c33e85b90abf095412b833702c22c4c2af45b9817a0ab43a582b907d602dc00b8fc922ee525402882b72a22127c34194ff07d2509ca8e9595252a134408d87090d2a1a6c34c849515ae141c056864f289e4fbc2ab831d049e4cd4190818b038e0b2c19d83710f1a02fc32785d90c621c342dc88cb1c32443c75c910b20a63f841e081f1289916e619d85b90a2258dc94489729197112c46595170cde19cc630474b80a20ab415b870d15ae45dc05e870f151a138c36c913d06ce4acc21283b30762007494e874b0c9e4fbc2ab8553049e0ce416e85268e97095412b82dd02c20b140d49617145e19f409785268e1b576c54692f106cd0ade1568051017a187c386825708420adc1719456884312f403d9260856f02f4156861f04aa108ca8882b708b253fc07284b92d0633241b342b7817a0ab430f82550842544415b80a914490ade15682b706ca28e405e861f04aa0cdc08d82570e1a188438586230846108456b805122ee5444283929514b6133c09a935f162629dc0d9867d0e962c1c47683bb22292c4ea27955d04ce0c72583c453279d29de12b825500a208cca5381c694b70cdcb23811b09d220dcb3d8161063a19f4a27855e856f02f4156861f04ae1c34385842308420144a88850706ce4acc16e94f5125a289494a82b6944b13f496d492d811204b4091813527ca13a215bc74b125a35f475f8cc902160ada496c3c1077635ec70c810b19911d2e2fc8c09182205244b445f9889a11545f44595826e13a215cc49f0e1a1092048d51106160bec16280912a390ade0648e1e855b0dbc079805125e20ab41b680bd0a0e046c2ca815905ea098418582b90e9617e40968131020a230415b8ca50192322a460c5070926107c27446cf8a0e1b3c15b45f986de03cc15680bd06da0144978859502b20bd413082b90e96585c18582b502365444283833b022228bc8a784890bf202440a089b329c602ac11082190c9e24b22fcc4d1026a13f421292950cfa181447688c1114a16dc2fc92f32a9e30d23a5cad72a22015cabe810b0202460caa384cf0cfa4c0403e81b303b116561b6811b06de03cc1568051017a141c15785950e962894aca957d02020254b0984e9049e12540d482c4944b046c0798507022204bc18e8093289e547416284951366538c3f8864f160d24b60e382568e970db41b782ad0b2a0abc079805125e2544405e833b015a1b4427182fb107e035c09680e50202498496d867d252a23b4460874a91db3ae40648e1891830fdc7508eaf050a3b123a5c67d114a23043a585f910224ca461d48c18cfa28942db8b130bf2130c61d959d18592296b0e8c3c907f544408880912b29165615780f32a22123c08282c52a3a45742b6c2fb01210abe08d80f309a604dc098831d0126529ca8e94dd02210ab61b7836d017a141c15382ad055e) (ReplayFast.packedGroup 6 0x125424494d5294245c428c855b1a16342468a86cb08c61a844f6819319ea33ca275c25119a639941288cd3020e1384267841f8432085c0a04251883e340408482508917010cb2444218a7a06442b2858884a3320c12880c719550946641848b19f6481c679818f005a10843aa872f0ea61e7c20f8d01037e09440f684df09ba117422d84590926095c32486431a1a344421285d70a860ac477695010d5634241f791a68917320c68583c11a16320c016819b08421d543db853d19f6094420f8d010192031c6488cab0442343431c8b7d0b1233cc2b081a72359108612881ed083e340488e85470a7a345433f8d0a856f15a424542519a2e16bc67d841f1a021a64685825109d6108468686390ada157c38e869f056e03ac3728510856f345c20f8d0119f61a6468584eb084215b42af871d0d3e343431c82510b5e0adc288cd030a22066c0848c828a23151c288455f9a1a345c67d86451a2216f431c841f1a0209442d7854709be125437887190e2e16142af82b71a061c143a687550f8a1edc30784370b11157e2d784590abe03aa2c2c41f1a02062c0c8819b19e6320c1558cb88adb1084686841f1a0233ec68b86991a1618e412885af0a8e1c8c34f86e70b0e1f3c3a78705051e340a288d4b70e09108620f8d0119f6345c34c8d0b0c961c8c38f85ff0d3e1b9c1f784211a12107c6808cfb1a2e09442d785470ada1e7c3e982930b1633041df85108adb46ec5368cc10a23041c64144219a2e33ec32585af09be12542aa85fb0b8a1c5c147827d1a06108467f44eb883e340467d8d170d32342c12885af0a8e052c22c84eb0c961c8c34f86e70ada161428885550bf616ec2e287b10c6e3442288c41f1a0233ec68b869909d6192c37387230b5e11642ed85110ce627aa288c5af083e340422e845f0a21176e6848d0b092612244f981bd19060f5c1df8c0c8b0b1164334866b18c515b638488ce89d7107c6808cfb1a2e1a6468582510b5e34342b686e51a0613ac33485db0e961612128c5650ac633cc68881a70c8a09422edc5db0b7a1774688864514d11d2e2d78547029611643da87098ce622d22c2c69f083e340467d8d170d32342c2d785470e9a1f34382818b0322066c6798c8300b251d468886330b0a0ee41dd8d09008601f2382c293266e330409c8c908dcf33ec367c18b04a113ae68685af0ada1b94681841f1a0233ec68b84df08ba1254391871d0c8a1c5ca4584ea8adb343407582b70ad91a6636095e48adb340c2d780eb03fe15b46484685877e2dea33fc45d08b2153435e867e8b5f16bc68a45b789c2133c0a045af883e340468b86b908b219f22b6c293027233022afc6730cde298a288c2df04ce13ae13e8cfe8917117422d854b26f511ee2e28628884706a4656441f85020a1c20f8d028843117422f82f504d1107e0978cc085f7030c655801919f50b6e15b8ce703ee334a15bc1fd03de3432156c489091505162b3946b0133590c30840918122026473181f71cf9026610081f920450246742902b03ea4212030d5f120ed01462b1802d03360f049f6911c803302f400c82ad00a212f421091fb056d006604c82ad00320144a8880bd0a0e0cec048814529fe0b6caed84bf083e144427584df0e025b041b6836f07620184211830d05f60b8417983db016e11ec36585530ab6022406b86671c8a08cc3f480eb14ce1a8c28fc33124d513ae15682db2bb612fc05e841f0a0e0264288851f0926157c27586450e3d157e38384248a3f129427480612851144624b80f325660dbc08d9518883f141c26e920485b70ab438e951101220514a7f8099055a02f4283833b0e0a1c1c380851109d6137427283eb083e02dc02e84a5094e041428f8321028202ac12682db06ca15b40a494df0abd0b6e2b681490abe0b6c1bc879323f25434a9f85b685b70b6c16988ea8adb112c2d7451f8676147c0a4855f06ee1e4c8fc950d224626322afc1490d0a16e228fd5370a161f0c3ca83770abd144639182ac89d71094b4688c08123026415680bd01221c7439187010e0e0f8cb4688608123576c05e83e301320ab40288507097e02441b3836d25660b8438087190d96095412b80a909d6240492081a92852147a275c1212bbe13a420782af8aa62a82048d5db01320ab415782e105e603cc1b284eb01221c7c096864b236d13ae08d80bd07c60ab4a8885070e1a13ac8fd892d144913ae08d80bd01321fca157c11b097e576c05e83e3055a01441b787010e32095412b83372d0602a4171876d0d960c74aef944f081d051604c82ad017a141c0a2836f06ce1c1438387010236230415784eb097e109426e83eb240513ae59e899315b613fc5e942af828a1b9c34f8511055e578c49889872c1a255a23dc11b2a2210941d9856d11810c3e28c851b0c4d05160a2811b06ca026415680512a2253fc079871f0e3a192c32295db097e0b84365847b01ae04b409784eb0da20c3c36f86810ab6391411986a301d6297c52084ab06625842275c0bd118213ac36782c488f703cc04c80bd012220fc27582f505890abe34c8c0a828b0db437382ad0e021c1c7e48051015a05143418c6309e60abc23d46e7aa2253fa0a2c2ad06da1c043838fc900a21a0c15784f702890abe33382af29821d2c52d42af84ae1c8c46882dd0d95051619d82ad0d060db40a282af2bc6)))) (q (q (ReplayFast.packedGroup 6 0x18a22b8c5710ae6129436182c68baf177c37643e987d2175a860c5e301d518be1d6862ea1774c9c2f18c68a16b1a3ca1d8a56a1231b1c3468680a0c354f49174a258c6e420a389ca250e25414e5638a32a08f12fc17086cb02225ad41634c8185c24ac2617c4d309c61032462c8c511860092616c5eb229130ae91c95d0985301ec59d4c278aa2156c3654c1da8622ebe6878fa493bb10b42194973975e25cc4ee9047185d2db6127908a96370c8c55dc1152525277661389dd08aa30a24eecc2713ba052461549dd985a216c4ee82d50e32309c2788331198e2db4a0c92231576187c58d8c811839411e6168abb069a0cc46808c2694070c5c3dc8a031ba2203c23f923d271d40fe81f90471f960804728504783fa07fc753503f9d763f8c0fd90f4857b52cc57742bb85760af45685027808e05a27dece111fa6066c87c4f5f9ebe3ef413d90b499cf09fc830461599ce40e430a81f11f7d3f7e25c8107227d29d653a90bb1f720a248674fc9852641aa3f9cfc904da1fca7e4d0c305063d6a53aca751f8a09f48714fb783f2419c13f90a89f6b07bc8134579891a123c2bc4aaba1162aac7454fada0523a0c0fa90829f4b422c9d98faa9f0b0e0c1c2842508653dae9e18f6b1f4a07dc7c24f6ba78607f4a824f69811a07a2279c425262a4e2c213439d89e60e722afc5730abd3cbe32985690cad1fb63f6937e9dfb3bf4aa0891f06b2265a793cd23192a07d467e4efdaa82251268acd151f353ae602094a127961b1a735cf3f1e9e09cc7a04e1f8082068c8b94d459c7207e47a54d1f8516424253fce1f14fe464a239d6bf08e5346e7358faa9a07171431d91fe991f340c64781ff286d323e72381f31cc514560418515266d31266a28d1b191d23b662488ed1e61346e68f826f1a35351668f8cd704de07fc6a241cb80f616b40e54eb79d6e3ae47a0827b20c13ae6143826f1e7d3ade7cd94431e4539ae81881f11d1539a685581ff1d1533661398cd881a716bc0694aa7954e39a4144828b1e6139a67b182931f89387e28d851d261a07a26bec25b219135ee2ad9380918335ec4608f569af709bc1388f2a9acb06948c54d3f84ca098c295801b03d1345e0f98f4a9a2b532481040d381a613a218dc11b0635344636c865b0e2d278622a844b13c1343634787109a17052448a4d098dba0c7a681cfa5205607c47424d0186ee1e343c98cffa4f647e45014cfb869a33de3d5925699eb548449a833d1291217e166885e94eb09bc1398fee823f079c9c581e5023e13a21a8d47114ea33d41a8835d127533d677e892a99e733cc67a8f8d03f2393a67ac1ff03e639aa679ceb31fae07c48254ce78c2a07e40ff8f8899a7334c673906b04de3ea2673c28904e63e62669d07b1f3609f48304cc7822a0d043fb837486e30b541b84cc18cbe522a655c4950b9a4aa2648c6332919322e2a0803507153226319932e9907024c05d491999060d341a7891899072adc1a5896e98af1c5c3228710987b14f40cd911c9823170411d81d697cf07c40fa8ce0974f020c0c781f12b792dee604838918bd2da655086c4964712dc1d34b2189f226ca589c4b709492c1e27c930294ef1b4c93a4a5b8aa206d42d94a4189760f4a51fc565225128e60ec958f0a4d27b687589ed2185289636c86db251e4fd24f6c2ef209124b6179886491db3f141388fb88e6358ac39845db8bb6376a475c17d058d233e467852691a355bc9b248cf820639c23fec4910ffa4b9233fc67f059121a6179886891830a1c7d848bb896212a463648b5801e01f2376d5130dd920fe36e83668ffb153436647f384e23db22edc5db20191ed62b883b68f631b2c58c81d88edb12e4a00474b8206467a398c75b0ab62caa384c04b02d11c161a5833f12951b9e16a906e8d4322ec2ff467f85ba42e2335c345152d19a617092308bb7066c7bf45af88be1ff22c2c2d525a515b6a66925484d7117422f8307054e09aa2b0c2e722b5116e22e845b2725157e0e1876f0e8114568f894968a23116424984892c92583c02183d889d7068c67a441f8a2a075a17dc45d08b21534a43429d88ba1164b4f4251acd616220bbc1b902d105ae67d825119a6117422f816b042e340c0bb81b11a020a74134826d19fd0a7620f8c8304a2334c0b582191922085c27084df05f60c6a0bbc25119a605ac10b84e109be117422f8177053a09a413382a706350a761288cd302d6085c6818cff04a2334c13b8279198258ac68a417784a2334c0b582171a0634040bb82851a2905de1288cd302d6086410b84e1099e58ac0a0416b84a2334c27591ab083e320c1288cd309d64f34660802b0316067c0d881b519e6340468580530aca144468483bf00de1cc43ab817705360a740b58cfe8a2309442e78cd289d7107c1288cd31a2a13ac288818b033e06c40da8cf31a02342c29c86a12af6342c2b28c8300a6342401783bf2cae162a288c2512c76334a275c25119a6138426784eb1a0206c42888d0b0aa252c47db81408a2333041288cd309d634040d891711a12118c20f8c83092612242bd83bf07ae1444a0f8c908a23116451f84dd099e026c04e840d17cd13ae20f849709120b2c088441f84a2334c0d9841f2c76094466981b3083e58ac68a84eb1a02085c1428d02883f094466984e1099e107c66084eb1a02094466981b308b2) (ReplayFast.packedGroup 6 0x481c78a532f83da5562556c3bb071529a633980ea89a316fc824442da1164544268965321e64544757932f09a229a432490f907e218fc0588035077614ec062843f07163c545f287a1289e10b439e90491fa607c404f44d1a65e45445568eae885b06cc020807d00b6015c21684d109ca04040a04bf18332042486c4aad94d202c49a3864f018a114421f8f1517ca006430f8aad21d62fc41b18960a68f02c40e08a69018a114478a89d500ae481c084807d00824f02997d1511d5e02c453488caa38707b42ff43f1810602041f89048a2a338448a1c0c91d5d442e2aa934699f70f041de90f92d1243ca534c3f907ee43fcb2990f2906b38447e98fbd031e152c41a901294af0a7c9894825ac42253a1f8d44f1e2902c61f88a570162422a402cabd00ce2b6a058ca6900323c5441280af104a29a400c880501e6455c78a811b1ada35bc55e8aa315be019c05891c315b62b2430295db05c212fc9788c8122864bfc8ea859d2a624ea2412ca69003220148ab833b12ea247c4ab899706ee1e3c92e899509ee33ec917910b1325201678a8a6906de20940578631157a019c402941915b52096534836f0676046c4ba932f12ae45448ac837710b654c44b3878f130e20942c7839ca2a323c448f8d6d1ade0dbc498816f2026524cac5848f1519295e1f8908b14d2006452b8f1494d343ac53491512446480cadc5151ab8651ec99c8b4317ad29a648f895724060d14911893094af295c0578ad9089a2af252bca5722a243fc5348994a6e314ec9794fc183da02aa341c2d705aa27c21f8c68307e12346a4789530166245a3bec667059657b2341c6830efa35bc46882f31f824bc4449908a8d071a0c3be5363ac7a27c2990cc3700ce31da341c68326414ce65d8806717a54c864ab894512ea234448f932f067e187c875908b2bae265400c84e309ce13dc990953126714cbe48f897f017a02cc78a5151a11600641108f15216b03147574abba8ea404a468c351265d1a0e34195e317622dbc55d8abc8d072f4c5c78abb15b50fc61f8877d132a29a487f90b511a2264a1f8c77d0d06019c1f88bd1171a31c4a8f8ad887e30fc49b190ff216a31d45c7834122a142d625f90b4a6c7177c5c881151ad74a4c56e43f197aa2d541f88bd294af17fc52590fe87e335ac27b85df27c643fc3fd936b0d1e295c2aa83f121e50b0633682c0972f4dc49b18b9717b94dc64ac899d0686251a9b1c34f06b62d5a8dfc9c9237d430686c8fd32782065ca3a8e1094d326442ef89749497292c63890c11869292e9b18a690bbe292a3bec36d0ef9483e28e920ea6db174c3714d179e46345c79b53679d2e3eec0f89036a6cb07b412a53638bc217946185121ac4e489216cc51d22410a660ae82d905314d6e25c84738b9e11ca9abc36326ea18349cc4e8d9d1a3f3262dcc5b269b17842f18bb698b72f6c2f28bb2974b2e941c48bb291633f3c75581f12089037e45880de857f0afcb578184901712e462d929885f30c5c55142c385f20bfc161477d9dfa43aa1afc80b0efa0d7a4eec9dd2a9123ae58c8e108d3b1a744755203ab7e480c4cb533da0da09ec7d55339932a20949634805815e02c4402533382fa4332997c36721d536f61698dbd2ba14cb6616840aa6534e9c1bb4fb386823eca993c33101d53e1638c8f84a5a717d49695325831e4d6a648c537192114560f985149a2714eca654c8b8c6e344a0c3c497030d2df60ca8b7c987b00b461e4a1f87f6322a3fec4a30ff90ac601782b080bf017c50f531f80264dda458c4b911614c6630d86170c3e10cc29952c586a64b12986c0a10bfd4bf62929318a5ef13d49ee52f3832a5a12973c6912d754b6e38c96aa9f0b3e14ad852d389a655d2942c71925094b0619b934ca42b127490a446f8ab611ba95dc5532c49344e1208d129913158c64452b18d3a27726a9d1df07b1316e32f876c97ff4b9c48849dd893e1a5c999491397fe244c4d04923883209140a245cd89d21734a7246f98d2a581a37bc477124602cc4c14619816618341a687ab0df21bdc3c68483098a56ea1f4c0af1aa5037e06f95b683bf18640ef83e8870b141c34e965481bf0f9c914839101be316a1c1c383070a277233fc67f058547f64d991fca5470e44207491da4e22472382c70512494a6e1a2891ea51f12dc33b9670a2bb45741a48345124d22c607388b0a4eb0d2c99e50bba1764c9c07547778eee1e42938c34d1a01497e333926aa4af0cfc96352518c3e53024d5c459135613e44d3c3db134d493e4d986e107b64aa4b2a524988b2589c8d2523b81be53da91cc04f07a93a462f78e90a44b468c2fd520b85ee0bf41615205a3420b1a901c34d069e247a489c34d122547fe1a283768f570d341bb46f98f561be28fdc24525bd244e1a4947b122547c63499324a08f1a4c0799046a3ab468416251c58bee469e207841107264ce28d0c4a50aea4a8a8cfc54f0b65465e36491d50d9911a697b8468a2cb152c41a515d92720d34489515b8ce631d28acc61f228517de2fb9462a2af1a6c36e836518ad452677d929b204544f61708433097e1c6434785090b4e1af43f7928508ba44ec1315027845a409c118513b802a03bc9b6512da4be3742361c5250d85443e2ba91aca217199c64050f188fe4aea86ad2d506e1432e1a391648ddb4fa44a546c38a56)) (q (ReplayFast.packedGroup 6 0x5d40f680b1056641240f9954a856707b473281ed21fe35b46b78fd303fe10b475740b182ea07b488090ff211602ac1f78e110c06134482481f91d5e011ca2490f90a6e18cc35982b301611acea2490f922e2067c809862987824bca268ce1121fe422c05583ef082a404c31490f90a6e065405891431ada35bc2684629a38e422a301cfd321fe05d40f9904903fe3abc0f680ab1ade35b4268938b1105134604684d08163384405890f289a310143f84175a20243fc2de908b01560fbc0ba90f90ac618cc64887d70fb61d843e2917909a2180c708862920261acc82495a9241230443088f150106105c02b93f11d5d1ace0d98a6b0406156c2ae910321e646ecb1d8f6c8c5301040d98d6d1ade105402c904924123c548d6807d197203cc25e85748c07134488080ab07de32443ee873b0fb645e43e88a6d21e6180c5be90128c07422c05583ef033e10548b8904904323abc0418029013d134688080ab07de32443ee873b0fb61d443eb87610eae422c7e98c3d1c22134482492091e2a17f47578505202606446b845fd80664772282c1a900ae4fc4b3289ba89a302ac1f78c910fb61d447e98c3d1c221f5c3ab86330b7a055c268901303224cdc45b946b02be3abc01b8f1521e602347b6805707024992268cfd3187a384484580ab07de06a490f8cb9035a3abc8b781990f4243620d6c207274505d687f817511d6422ca248eaf220202ac1f780290a0a06d4101918a82eb43fc880908b01560fbc7e981751c2206b4757803309a214168248083013e1cdc3b09209292e3c5490395a889a302ac845910121fe05d470881ad1d5e529c9bf41ad83823f4c2a183ef09a241240d6854313760ee41e690f31dda00ec3ce838a89a335b46b78207085b02340c3c4fd0fe105d67e98543220205d4757842d030e404a216d08b031e51443a6875728f251ac1218f15003243aa0c3d347211505d62a19101211602ac0c39049085a404cad48053031e159c8f68174885b150c1f79207035b3c5490481ad0ed1061e2a180ab07de061c809818f28a21d540d6c72f1dd9061e046908b040e02ac0d5874103c652ac0cb90d905560aa42824167ab6a43ca0a2c20d244d043e8a2862881633114536966b0e7902ae058842d021e059c84580ab1fa606cca1240aba11608840b3803d0156061c87c80892ace41240a2863f2ac5051629e8f15220218dc20c85c1048244bc3f187d117e2158c0a2858920260ee40d48f58830f192498640ff8d6603fc2524167a11608840b394252892155c0c5819f21f217f488086372202404c02386f301564124ad480890b823c5420c814482cf3f4c0b390f90a7a3ef4708908b044235b46b7818707aa01242aa8f7d266a171c300418787821cd488585f90c7e43cc88085630b121f3c3cd844b14d9059ea62908a821f10b405881672116565c87f8d6d1ade3f4c0c3818b035a43e40cc819121b2404c07f8059020e043cacf82a9188d06b67e9818b007a559c82481f30a8650d4879803b07ea06b41dc838b0f3e1f7426841ada86a43cc1fa803d2ace41242df8735137618c43218f150bd2180c8804187a1fe00f4ab3904903e6150c0c390f90c7206b41dc807b13c2193ca3a901328ba55f478a41ada1f243fc01e9567209216fc51d8735049a193c4dd9475035a3c523d0c2a9020e311a39ac44b1195061ea1a90f307ea114446a4167885a061c023908b0432059c159c18b22e5059e70890ff289243e410c80472ace02ac82480890b7e3c541598167202608e4a2f87e521e5059e10c80470156004c0cf81670bab14640c242b38e82067c0d6ca3f2025061e21680b121163f4c70890ff1ada35bc0c381ed03e6412404682b303163ef40c78197202643642b781ad29661fc40c182a9259d0ace87f8fd3030e07cc82481ed1c220acc0f9904903da550c046916b23ee17549a98a16856702348b582b321e601249be83a4856733ec88090ff0c6a0fd415889d517d61e8432787352ace0acc0228f6c8e7b18cca3642b38356404c0299686830f3f4c7088d6d1ade1cf487980492646062c7de818f032e5a241e483c320264364a77856f030e475c159958aa64701242a18e1110ee1d5439784d188961154ab384d10bd11cf67e985431c2235b46b783bd07ea0ac446a879f03163ef40c781970fba404c86c8eed0ade44040c3864329560614154806526464aaa216c73d21e610b42aa915127264dec84553938e7a43cc21685551d5e3f4c9c981ed03e241242e58600a7271cf48799151286a43e421680b1211614f4757803307e24e4c39c875117e244729c9c44b013d10b639e90f3085a0ee475790ff22a20f2ca1a83f92726422c0d9875aa733020c2df8f6d0bd200c48c05393a1f243fc31c8eaf1fa607fc9c99013273208d432b8a4ca73335b46b780c51e2a06a48d6948901e615d29c9c19108424fac99b4a1f8406024c3f8473da1161cf48a88a1f21fe4e462ab937b8436535250fc73d22a210b41dc8eaf07f2287c0f681f929aa412428d91f726fd287e50f879f0fba15049bb8eed0106020488090491e2a080c98a473da1163abc21691510e7a43fc7e9937b03e24124a27937f818a3c529bdceaf085a454439e90ff07e23f4c2a483b907ee4dde01a917b07151cf67e9803507720fe450f81ff0f421cf404f807f0102565478a53478186) (q (ReplayFast.packedGroup 6 0x2d2602080591fa201f2589d1351915079e0f681e694a307cc52847c98a6e2df42df87c88b1b0efc2c68a6c957708dc5354aad90ee4fac5be4a6b8032439a528d5fb0e9a21da35dc0412aa11abe35786bb25f6052a219c4331f3928fe0b291730a364eda51dc4b70976463250bc4d5269d26ee1ff91e28c5f12ecafe92610c5d16c603185b0935f40dc86981f31f7517e622985f8934713f40a0931f09c21fc2492c55d009e46d4126919290cf219c59d48eb9f9e07cc82248cb80161752441d181192120d641a90ed0782381a41ac3bb077a38223f2c44708962762397c72f21e91f7615383688fa7371470581f31bc51f463d08faf04e23ca23d0c26f050e3d52011c159004517f681e8fc703e6439a2c3c5650a7a161c9f5944a8bb717f42ed479f9e2638c40ff8ed68f3b07fc7514755a832414a282c505201d1cbe7e581f3208117f62fe8191032a3712379d4f312491b3e76b81f31de11ace29e819b296e30f2301c9af27e117f67e58e09031e40322e7c459162514167bf81f31fe513461fd93768867063c6f843f1819a00221e7c0c71df50e9608580fb09490e3e33a922c83cb07b40f2430f861a4fea128c13504a10ace30f84330c36185c284931925724a7422e944484a3551401b40b9808e013c209405d817201748d9417581da4b120a5c07d097e44ca07fc5bd1245017602e80b881631d846b840ab8ac6159c806409987720e9203fc567013251e201bc135024613a2000d08b00fe000401b821b0c7e155c8e4403780fe422c000863f015635b46b78fd3006e062c86080b11c2251d4809819121f2152cafa89a328560f3c07f410f83e217f2058cfd30b8a18fc034818f1f7a20d48098569240e043a01bcfd3000201fc84580ab07de00dc70880b12092052c757803303e217f439c8751223a057c29e90f321f207041e689a2829751d48098fd3044255f478a814b21f215941c78b4922d1052e31f83f0816305d4000403780fe422c00091430c7e001e1108254800301fc84580ab07de43fc05890f90a6e000475780070296062c01b8e11081e18e42ae917114d6564c0f693992091052e00380ab211601fc87f80b121f2000429b83ef006e3844a3a81b30082404c2b2840f0c7215748b88a6b03da41242df91290bd23c543ed80570fa201f41dc8588810316fc0fc9128806f02ac845807f21fe02c487c80012285001e05890f900fe422c7e980071f7a064455d40078156422c03f90ff016243e40008eaf006607fc1f793370e9a1d4c3ab873b013e001c0408f1501923844a3a8019202604248759313053e4362000c0011fa6086401b8e651c2100de0008fd304320fbc01b901316fa1f3c3cd8a6d0b9e43ca01bc19f28b6550a000c167209216fc1f781f302963844a3a9013032251d4809856502ce41240f985bf0a6e18e42f487d70fb61d5c3a887d1116e161c000803726263db4167810721b1052e29b83ef187a1d5439786390bd102c6058908b00fe062c3218256816302ac845807f0162404c0a58eaf0ad2190c1288fd314b6032470883cd081d0946055908b00fe02c4809814b1d5e15a432190ff07de07fc99b87530e7617f48248c9f160e103c064943d1c21052e2b4864321fe0fbca248fd302ce41242df81f304a2062c860818f1c2255f478a8055010a1f543b2814b056643ca0a5c03b02950946a248fd302ce41240f985430ad2190c1288f152bf61d3443b815f1c2243cc0e082b3879a467a128c167209251247e9864323ea4364128957d1c210946a28874d0eae014c00c90eb046e0a7c0b841678ba206b2058c07f0ad2422c32180ab1ada35bc0d59493030a004c03280630b62154418792230c5a094c054823280ff422c0559101016201fc9c88e1102ce43e41599013032a450c2b18e1107de101c8798c450c6e14ec1288a6c8567422c058807f272238440cf94252285059e84580b114a201fe0589101211602ac7e9807f02ce43e4159901309a23c54a27904903e23abc203838f21e61e7c31b83bb0fa61082268cfd302ce43e41599013032202c488080ab28d61d643cd90b5071f14f41f7840721e600ec55642b3a202059c87c85631fa614f403f80b1211602ac1f782b3209207c4757840721e618dc01d83bb07161e643cf87c50fa6322c2c48f150a0a3ef2159c0b102eb422ca278f151a1e42d20b3c07f1fa605d40589101211602ac1f7864902ce404c15990492b5207c4757840721e60e3c70883f18382094a1c7c5490076063c02983bd16ee519a0b3c54b0c9235b46b79207035615bc78a80c71c2257d4a4c80f30b6101fe7e980b101560fbc1c790f90a7a01fc82483f1202606440b38eaf085b17f49e9944a82cf0fbc203816687e302c41f88e1102ea422c0d48bf10e810fc605583ef187a1d4c39d879f0bfa29b41f8407f9fa60e3c0ba807f01610fc687984071d5d01fe7e990f90a7a02ac1f78d0f0ee63abc03f8033013e1ce43a8911d17e23ef21c7cfd302ea02c484580ab0c920acc367904922021d040e081ab1c22404cad48ba728f23abc3ac84070e9e057c87942b3a11602c43248fd302ea172c945414ba2f2052c1be838f001203640838f6c82eb02c4880908b01560fbc0f68221041217d4757904907e217042fe87390e6e1d443b081d7241256a478a920721f214f4a25818b04ad02c684580ab21fe) (ReplayFast.packedGroup 6 0x4e245024a238292288a995c4fb0ffe45f2974d2e911f94ca6484953b01d5472e8f9834f06e9298653091cb10862424a9286670d4603aca6986d3225a12bc984c9030896526c4824a6181d61a8c48484f12396210c1a78cff14c14b369ed80eaa4c747cc1ba4a6194c254928e5c6a31212535c07542a5854a23f289bc8bd06f10a96152890c94d3035c53487e8a25747940a04a6786624362531c2cd24951e2608a878894c3199c94149ffa6524a4a484c6a3121229844ff80eb06624a4c1bb84c309921e3c92e86eb0cce19cca92884294c32424351834b13fd0d6e1ad912b2655297e5c79382942313c41938cc6920f130c26082f0908b498c38e4485a59a44dc242484394be241c351884314ce2114508926f01d5288607189fd889625ca422c14914c6210c53380eb09e21a8c8f9834f19fe1a8c07582e1097e1a4c198928306ea199c16a8c810d96528c3a048438d46052453189fd142203ac278834701da21144218331059a4ebc1ba92a7094e11f43c6878f09924af492e82a30dd60964333928514c127f607591cb1442547c4fe51cb8292298cb1a8a6188aa29821e5c3c507961292379d1cb15c6187c37951cb815e266c05993089fbf472c7ef8fed03ee3e5a7efc1ef03fa417233fc69b0a1203cc25c84590cfd23a65aa95a712ad11d625c845911d2375c2528fdf020e0f1423a538d82ae4ec29bfc2112745429e853909f0c6a4282853c6390c6e429a217d2fb085d4df64a8814917694dee291838507d94ddea568cf0a6c752946534ed383ee3b4a76dd3631c52080476d536383fa07ec71a534f87ca10429a3c2012155039e25c80e6a66f07e481842bd857a3daa792d561280a323a073c0e72c313a46369912c9ae719d43324c099d2208d23d0cf530f420a0c1368f248e6b02bc6b944d18a8213422fcc4b90eb6503caa8967e888f1cd42fc8c09088e30c24b0c44b08a2258299ac0a9287217d450b515babfe456c630532383864b3ca9651bfa37e07aa990c2651702198436453198c72420a989c5992d35424684886cca6230a0c7bc530b80ea556a97ed52f2ccd476625d92fc9c774c844cb4b8f89de13b44b94b6f971e25140338b6e921f112c98546d79c76243a0bac6d70d1605d2826d04d21912da627284d5081a089c2054183830652acac585190d222da20c0c183030214948ec52ad932a30d40338c7486bf4d8c47841dd81da0d7c956401f803e004c006801b2c5a0772986c40b1a1e103245ac7df22ea22d40884625895e44b22e2c5c50c4922d600a88b4a61711544bb53098c3e26123d8c66701ae1ec408852fb88a259f2358c6b125f54c164e484e8a5fb1a449824695891e1a54a004b2188b22c825becb7d2d514bd621f89e8a30312e48c049f9868227e22c3c1910b0d18a631b862883970b8c0e54a51831e29423d0c2810f411cf629b873c83bf1b840ef51f185c247c21c7c68d071d442e203910aa49f141c927513d8b2244f22ebc4f70bad469eb4791a68ae31a442b8513b88be44ea898c6e1226132ae24d8caaa5d71a4497552f3855e5912967c69125f91d2e25b874a83ab063c0ea48678b5a219a962c4a325661c42952c34f254947ce1a791f2a57f257c0a48be08cdb19b48ee4e699cd23eaa67fc7fb19fe20021acc34306b139de73b81ff1f2d4a961bb91f38f1a47cc05f927b09861304a67529f9222052453750f1a52243c48ee523586964b82916cf4b212e118c854521f895252128fec133191d47de33391dca25b13c489651dd89e247728f6c459096e46823aac7191f0e1d521abc11506ad478e27e91fca3bb4c449f942d3867a0b4c1ba51b3a526130c9704b9d88a2112c5ce4f0baa1a4a1cb404b83aa4a2e0a770d525178d0d5e1ab930a87bf13dc1ef4ecf9d9e3c2c13d8ee09b4f06f43664d9d9b3e367413d8da6a33f45a48a54e199c32366c1fd8e22a303040489f516f8d2603cc17082c4a2d348d49235149824a26ca1aaca3d06a9414e27a9052a1e343c43fd51438bc217944bb5135992607c466a512f8da20c7a822d4e107490b061609044a2571b5cb27435586aa51dc586512192ba0d84585435986b60d62354c45922410d56354835492571a249d6435586aa24aa3a4c5e12aa61d24894c4c3254943b617092f4a1830cfc49349ddaa164b54a9549b183da0ce248bc39713b90d661ac89168d0f1b4c343951b136142d627b9266a0a713dc4b9446989ea11a2824c0c91c59411627a95c8a07b0c5c3c687aa9bab40f46d54245848209146ea503d9b4206446cf4fd1818e032471b4fbd8142453409693f89f7714647dd442f885e2ec27ddc5230c013b5e77881f11dad3ab67568d92885f10bc2218431173d344e0178d129f5f123424f943a9eab10d42258bbc99f72a74b258aa2842b085467d4eed8a121c2c18740d181a2098a756cde303e23712732ce651cf93a9627e95c49ccb031477d4383a89e0e0c2e5815725722a34a754e3b801e098a6b8c4fd261133ee04692be99334e6c94f43b19c763a942318eac8573109415c83b1271910be5d1842f17792f9e0b58be7193132e62a9912a99233f2c75381f1208110ce2198ffa988b112c4e54bf1889a30da5f5c1ff1d5d06960d285510b6316c4a554ba78cb654ca5bed49322912dde7ce8df10336420a1e7c3cf1be116c62b788ef00ca16c2596c5731659)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x215438f88b306960d3c42b48b38662214c07583370001214e278885290ab046c278815702b224146848337067603ac429c74908fe4b8227fc8650236055c0ac885310aa34241b284ff0d4d2156429834b063e213c198871f11b221549314865905a0c7c4278819066214b40ab81550a521484432871f0c4e56a419b80eb0bf6178482e901b0476445a432c11b066213c40ab8021002200740ac8017120a342419b833b06ca03ac970881d0bc212a416688652a2d21d627880210022007400b837525121e3c3fb88c524ba1324a9386ea90cb549c41348558a62054c29081590596240a427c31f08aa235a40dc2f310a90b4618f815302b20b442c0881394220b2c19388170cce42cc337c12f160116061a0831f0292236c427886885a321940aa815905a20cec19e881b0d3603cc16442d1906220b417394df0042004400e8159002e160439182f3103a0b441b3885e85a3005c00e802100220bcc40e86b905c65494409882705a24b549b9458185ce537c18f883102a6056443a95af105e29d42e1866f0b02206c16e881290eb0b9c0108011003a056400b82f3103a096c1b390c890cb0b9c18f8021002200740ac80170e3e219443a883110664bf441782f3103a0dac6be4875863e21d422a88d890eb045494b88e72bee21a446d486586820d0c419485985ae21ec17982cd10b1213e0768a6290530bcc435431f91a6222441488b302ae0564464887502361b7418f8365109e579c43248c9919a0d0457988c924d224b2482c6dd2c8d1f460a981590fa23d4a469c88911a624141a6884e920b2224485890511a5242e19888cc920b24144668cf7125a2322482d26f119922ce166890510c922a645988a89213311c73889078d721c723e8c15302b21e863d087d0920b0b5c17988c8920729d447680e50d0123f619890b491f7055c0a9958127a203aa116c22d1ed603aa455c5192819051e3c68793017e47e4b04814690872b5c0ab93a4907b505c8b9804701211d060fd8f8e8d470cdc075455f869222aa118c1fd1f550246048823101d50e067cc8fa904fe3c8a19cd08b206207dc85542338466391407542a5854a245454c834f150d0a961c0834b292103de07b82a506720e064a6834d12750ce60a4834b06c62f82152cd0b152903de1ac92bf06824302075c6a3121223ec2af884322461ef43d18381054a0e045308909253e24242af884301ee0ce41c091230f76497419080eb0ce61ba42ec858f146e0e1c9119615108a04cc207890907ea2922152c909142a052415243819212157c42184ed070223ec3a080f70642242497492e08e8312fc484855f108603ac3fc86d127d2035c07b83390236448c3e1879509da0e041908a6101e61a4c1708137022220f41638e1f11fa0dec16a82870e8258140d48bff19ae3354b0a84a52c662b4247ec0f71212157c421832109da0e04970483d81ee0c84484833b25c1157ea92866701ca13ec22c838111f603dc1908a61121203ac19c8dd1225a046c3dc87c30da21e542af880b11fa0b5c0a4837506760c7c48885092581157e27d80f726b60c8441e89330abd20f605f943309f629844848a1901e60b8434980e7122210fc5028a5d2a924a521c0c8fb01ee298448484a9096212bc421833911fa0e04523949b0896294a1c0c11b28660e0427d80f726b6039448485090dba1a3c386855f06ca0bd441e8a0b29ee1e2c915802507d610fc507455f8d1e1b74284811b28660e040728d0d26aa4a8438c82550abd23f607b83390236039427d845914c2202c5378a150a120d949608d0891f7242416688fb08fe12a425788432a4a199c07b8321121203ac27888fd11ff0d1cb5148fda612242247dc90901ee0c84b5382cd01d637443e1879506ea0d1447d42d389620cf4169825b0f1a1e4c3c091f9120e142a2afc4b722fa4cac35c86b50abd205e278928c902b12c4615950c81ef23f440a8a27102e0d94abb9615262a488c07b89090d461c8c0a4922722ae534c73248fd902a289c40b9615244603dc484843f108a296240bc8fd01ee242440b881501c6112c52748fd902e0524484481781ee243499488fc902b03dc484881511fe4b34486481581ee242451180eb0d463ecc48440f78d46289c48480f71216216c38c94d316d903de35180f7144e242440a8817108612a44818905140d240e4848a2701ee1a8c40a88171086448c3dd925d09521b7421f890309fa03ac19886732d4e1ba45078a0d24a255ca481ca27121203dc3518815102e210c5348902920b03ac19896a69207289c08d890901ee1a8c40a8817108612a427681410fce0cec99392e0902f142422c84fb2866039440b811b0dba44aa40bc0e52a4a12fc27d8473140e2e0462382cd0e963d4a40ac909102a210ca9280eb264e199c27890f0902b0d0448484ed09520c8c97040f781ee4c9c35140f78d46289c500884301d62424347850908aa112c228843f01ee3ecc40a949b143a58d452648159436290cb0a40f7902a205c48280f71205280648491230f861e5450093931212289c42d890b88aa242a500c90922461f0c3ca8a2727220b543a0890910b60ddc1a5845514014e46a4f8908944f29844888a272722294a9c9d5eb0e814e462258908944f289c3dc80bf140b298448480e31409289e53089092246112c228884314a6526c5234a05944e) (ReplayFast.packedGroup 6 0x20b44c8899b124224544a3890f0f861e5448b8331131226444cd8921122a251c36e811b0d1e14241bb91ff06f60cec35382cb05aa4d540798669058e23cc2b993e901ae0a1c82389012c0a227c2ad947512d2335422191e312ed245e08d868f0a1213eca92874b06620ddc8ff833b0d4e4d5407982c70ae61ffa487c43f08a2448c4c08969131259744874915867e0c9c1bb84f10f1e1e4c92e91f927e6448ca94490d921a2672488c7c325c21e5489b490d8de21c7a373c32f0dcd242e0b58d2103de3352481c1f720490d6e84f81f7205102c63ab80b0824f04ec093431f822a0d6a168c31f05a1239e2e8853291c72b5c99548df95ae4e3246dcad72389236656b891691af2b5c7de42b995ae0ae2469cad71ae1233e56b941281bf2b5c06f48cd95ae269a464cad72561231656b932c91872b5c4d548bf95ae493a459cad7185922be56b92a8914f2b5c655471395ae1c4a44ecad723c1225656b93ee91272b5c973489195ae4e52447cad725b5223656b933e910b2b5c942488195ae224a43fcad7242921f656b8c6a8d572b5c355487b95ae59ca43ccad72cbd20de56b883690eb2b5ca1f487395ae587a438cad72a0d038656b80e08ddf2b5c377486f95ae49923ffcad70ffd1fbe56b87ee90db2b5c95c486b95ae4a72434cad72305219656b914c87b72b5c1ed485995ae454a299cad70a65009656b802490af2b5c008867d08e2578242acfc32af207cc73b484f8a4257e2426c84d1fc607bc82a484d83fa07dc7c7483f930e019c63047d1851e438a2fbd16b046515d61ac95d512bd008e56b84fb2c4e116400894c3142617dc38f9481107e0cdc3e88b8122ea034c07a86db0e024a742ba80228fa313ecb1385f729021f4441fd2f30bf51f4610f8eb68d5356345d18bbd08722f422fbc8ed0cea459ca618a1309f600443548337170245d434980f50d9a17dc41f92488bef2b5c22c85f70ad613643e846a981d617fc20386a890931c7c476483f9ab633c41438cd09077154c44f482f905e356a419d1410d1e1c8a418c83119ba355c13e8d3a906320c466c8cea906309bc1448d46905f33c41448d8690533eac83e828921611b2e25f86ca903b20747354827892a126c8f448259a4e4be46614821825e2a9a40fcfef03e23b12354d6270d5217ec2e59376847b08f46838ce9196920761458ce69037192c7e2481992322092409c6b52bc91f463869439043e34e23becad72d624fba343cf9303f639ca2f1c5e31fa639641008fec8bc7178c5f590fe8bc707f40fd8ec286bb450c1ae40c18bc640bc06084631e6d178e0fc94fa8b03160480f82711e6d16066a281f904e239e2298c52b2ae2530c34044ff9a8a3cea234c4b7298658fc1e285ce87db0a2ca7e437f9f2a3fac0fc8e5686bb266c2f1897a863f07fc854827d20cd0b46744827d1cf10776220844d08aa307a0b7d2f324310306a7c8e6c803b400484b8685213d005e9eb8fa880230044448801d09fe005c168888f06fe0c7c278815302b2208406087d111da0c8438c9061112903060088891003a13fc00b82d1111e0c7c29881530a42056406b80e5110a1a04254852714ea0c8438c84691129007633383ec802f0044168888f06fe0b8c41d8103002e040c27f801105a2223c171883b0596224441082f306fe054c0ac884d03ba0d7444a871924a220fcb004017910220840a9801d02aa056400b884d018205bc05a8ed11dca09ec76444ff863e004422a888c87db19cca92888485a300444108149063d004642a8010804313c42588686802313fc4278321063e0084008801d002e160416883ed106649bc4d4834d103620721f6c31f09fe213c190815302b20fb423e877d0da6147c41889b88efb0b442c0883287db13c419092e085a3160418f84ff09e2213c19082d110260fb436a93db0ff2054c0ac882f104e12dc38c917d0efa23b21f6c31f05a213fc2c088130a1213c442783210a5a0084008801d002e207c08d86dd10b20d9440e82cd2a764b84944882f095e209c92888230e1a526c1f648138676216440f833f1031160627f884f06420c7c29881530a42056440985810d022c04165882910ae0cec1a5884910b3055c0ac811b1a11215e9448a2110e520a60a9815910b2215c414485982ae056419d834f118621fc3fc811b225d160618f885906760d3c1a583470b0221ac0a482f311bd16060ac8153063e13fc40982d10b021c645a188488b0305640a9831f09fe204c0a4858110f521660ac8153063e13fc40984f1109e0c8457988571052160442c887b06ea12dc3c787f722fa4974264923e90af47cc93683751063199c1658b0090532bcc43a88df059a20a22c0c50902361b7438684fb05a20c7c298852d003a1db492880e307d913fe427832105a20c7c298858110fa2154418885709fe13ec3b68869059a5a9c1ba84af23e62274471949b0dba229c9288431115d215e08d815702b20cec1a78d0911c516062c0883089ff213c190831f0a62054c29081590d0222fc27f8b0090ab04bc427c53102a614840ac884f01ca1a04467484f85a214c40a9852102b21f447388c4712121c6433d47ed89620d3c3f644ff85964a22168c31f109e0b4419884ff10f22164424881f09e210f4aee834b24ea48d44388147099212bc05685d710da451443744ff863e213c198886509fe)) (q (ReplayFast.packedGroup 6 0x11445628bfd18ba112c3fc889718492b1655b914508962b123a4cd71135a35946ad80ed068e0c843a4825524a245a439a96369ae3356c190926f121e2b7a3ffc4b70ffe45f26b2cd5b25b235949378c769acb356c96c82cd01da0d1c6b295c7186535961a380ed1ab60c843a48255135a26c408d92d909fa218462696bd15b520ce41993549abf1c646864d5b95ba0c844874d57897e351e09781109a8b1564ae08aa1079534fe008887b136134ee22d836c9a1713d49174d07acee104a675c9b11435035606a802499d3199c4424cdd8c8e19348fe4cd9a6ca323a596c6672a4a520a22dc69b0a1203cc008885b097e0b844478719146a185c640928108b622d48ea42c981e648c416482dd165932ae29b8565032a16220f4c5d103d131ce2a88a4314460242638c5570bf5240e83f8903211d31ae8479001046e40aa633d131023d317e2ab884e9897103c206855707ca17ea618d02f215207e474440c1818248b2616c5510ca130aeb3b840a983341cc83a858d1bdd302629d83bb0ac659b25ffcf5120da09fc8584bbbac4e17fa5cbcbc30ce62eea4ccc3871313494c51b47eda24619ccac84675869602bc0a3837689f3095427c89890cea0524633467598d21bc45e4871f066257bc64044f98de25494333871f09720394a1980f309f22f6c33a8c7b25e20b8408883cd08a2304a33ac2d70fda266a27cc6f10e3e13e433a95250cce2e5c1f9802124da26625cbd5250cce1b4ca4d9447225919d6195833116ae0fcc071895889f3549433384b901ca50cc07992f105c219d40889435163223b48b38d5f0da61bc46b484f919fe038c5cb4bd9897e1b2c8ce934a87e72ecc1f98bd890cf26d43ef8c80905b01ec43341ed83da20b25f5c1ed1ed117de0f685f694ff07b453f484f83da472216cc1ed05b11df60f6884e81d71df4075483d83da20f20b7c1ed02dd0af60f682bc97c307b49ea48db91b603aa5e8cc0901d511ce0f6847296d32da40754bbfa66a03aa00fc01f01d52e960f68fba971b07b49a2475583da1d525bfc1ed2841235e46b80ea965b07b45964a3f83da28fa5bdc1ed29792db60f694ae934707b44d14b4583da483a0c3c1ed030d2d0e0f6935a83bf077c0754b3583da48923b9c1ed0ee52b660f690ba95af409c07544f383da13ca568c1ed2d292b1e0f68d7a823f07b408f4a8783da3592537c1ed1d7129a60f68d3e94c707b49454a6183da52ca350c1ed0d4129760f69582912b22540754a5983da58ea529c1ed231511be0f6846e949f07b49794a4d83da4aea525c1ed243129260f691e4948f4b4c0754a4383da471a513c1ed2355288e0f69380935b07b44d64a2183da2d1250ec1ed158d286e5bf80ea943307b49c54a1583da3062507c1ed279528360f693168fcf07b43f34a0bad0603aa503d61301d52816ad280ea940307b48af49b983da506a3ecc1ed0fb126ae0f69556935307b4a5049a783da52c24c8c1ed1f0d25dea1c80ea928f07b498a493383da45aa496c1ed283924860f69416923307b49e6491783da4c3a48ac1ed244d237e0f691708f831f04075485d83da45b23f8c1ed22a917be2f780ea844b08940754227844e03aa10dc21b01d518060f69192843f087c0754217842e03aa114c22901d5088e11180ea841b08340754211842203aa10cc21901d5087610e80ea8443088407540a9815203aa052c0a501d5084e10980ea841f083c075420b841603aa101c20301d5082610480ea840f081c0754205840a03aa0f0c1e101d5028605080ea82cb07b40b2424f83da093a129c1ed04a5078e0f681e28bdb17b4075424d849a03aa2fac5f501d517fe0f6860083d307b40f44235846a03aa117c22f01d505860b080ea8be717cc075422b845603aa2fdc1ed0bf515c60f687f0883b57cc59a43378aa614ca12acbd104aa1a9c166899101da4b2456c425581e60954075885d171a0cdc2ff8c7306ca31c45e8833115b2488c39189910696357408d86dd06320984abb96150d3614242b888df193e478c61889150e1a10742e749159aba317c33990e90ab21adc872930116f521766388bd115b2547c4c845ff8de21c7c5e885ff18e20cc400045ff97a209540758337171a31c442e899088db0d249f34357865e491a12ac1ed06ae292c2ff8c3117a231c41998255013a42140998e8486af2f44638833315b211b41ab8c73207a26421abcbd118e20ccc1ab8ad924461a9c4c8890f868a467a236c46d03da095427e8bd118e20ccc1ab871f135a243c22c84dd18be19cc69a8aa1055e15640998412921f13f408d8bd11366312c56c8991017a0d2c8e796bd06ca1a9a236c1ed04aa13f45e88c7106660d5c08d8ad90002348438f86dd1366312c05996a086af2e345e88ad92ad62e346388ad90f1a1e041ab899088d711b489c846a921b0f9c01248f397a2189438f8bdb09e21a3c00884bf11e6243435380f305c204442348bc90952448c33988b90f762d5c2c7836501c611941638ba5259e0164b02818488d312fc17080f302221a3c284845909f654940738469226619dc0438865070a21ac590490da4d22d5c08d86dd087e2efc552914b017e1ee4891844b17922c845d948f381ae03949f48bc88e4f13d4339834f0da61c9a416d19302ca099c020960a8c4b20b44ac44f989f24a6491486670c4a25a2416c90d0e46) (q (ReplayFast.packedGroup 6 0xb26b0a869b05923422161c47d0d46052c0a380f305ba07b491196150d361c8c31e864524160b0c16b813300c10b0e0a3847d05ba07b4911814b2c2a2114302823d06422b6c1ba8c4c83db11f4351814b047a0c8438e82c30cfa456c0f682d718ea31dc630834f0e4e441c13882f5219d0b0e09b812f1686202c47641ed8cfa456c871414b88fa051c0a5963503d9052e0a3813308fa1a8c17080f30d26482c25f82c30e3e131c0a58573184e05922b9c2e12b36177c30a414b898e11f4351823d06420b544fa89f302960d3c36982890ada554a263c47d0d46051c07982e10d2619c490584bf047a56fc0978111026619a40d4925b05ea3ada0a5c2d508fa1a8c0a3823d05c21a4c079832113ea27cc263872713d61164072943309f62d0cb0b80e7197e0f2c0a544c78da60d3c190828b0c150b0e23e86a3028e03cc17086930ce2482c25f8c8125e215345438aa10ae60b0c06b8287022223b46788137035e561c07386ae8587051c170847d047a1a8c07986930ce24bc416181ab2b7e24b417a9092858708f423e814705c21a8c07986930ce24bc454384c70586095464084bf064227d44f985e10e4e27ac07280231eed0b0e64092f10a9a2a8417080f30d2619c47ff82c300220c8497f928113ea27cc4ec86d3163e27ac072943309f635cc0738cd1119a49322b9c2e11f8a40ec0f9907d21c2177c9b244c785aa594211ec47d028e03cc19092a50b9a12fc34982e10ae6482cb1a823d025e044499d86710352131a338d6930589177e325864925e1131e35180e30266131c16a815d10361852263c44b13c908f623e85cd028e0c8495286a30d2603cc170920b026612fc09781110cd2323c0718573098e08f42838cdd02de467211ec6a30d2603cc170920b0bbe12fc071812f026602f4088866919ba3adc647919d05ea05bc11e9465196119a60208c270c01177e17084bf01e6190431e919d025e04cc0888c8f0082283a2e6c321254a177c23e81470cd2173438e96150e8a19c40a48675087e2b32338c60502922b9462c837586960dd22e6c47d028e0c8495285cc8cd31c8c911814918f9177e23e8147064218c495285730e46173691180e3089622922b9c1ed0e3e1a8c9b284c7a5e20b8434986a301e624b469c82f52b0e038c09b82c7286647b4073934083db1a4c07982e1241612fc08d86a30a121b741b296150cd219c4163825f0ae64d940f68cc9026e17320f6c4bf098e04bc61381ec898f347466a812f02660a1c7d14147815a051c59f84c71682573436980ad0bbe0c84305c56d06ed177e33386732a4a2cca263c47d015a051c59f86a30bbe0c8436e84c724a229f4ae182550bc2554c8949292898f051cae180ad028e2ca423e85df064229f4263941904aa182c1ba44c7815a051c5948a7d064218141bac0b506ee539c3c684c7017e1e94aaa92b6828f11f408d86a30bbe12fc056801106421e4c28486dd137a1ffc353941910b61c649288d5f0c360cec17a8885144e04bc47188ed05960dd4944814714f602d459347ff937a177c3c9868f08fa1b7435180ad00220c842f088530fda0cec1a58717087a29e4284811b0c4629ec07284fb0ffd26f62ef879308fa02b44de89ef88aa1a9a4dec6dd24a226b621f8b2e8f2702b41908793254a2d2a3c9c0ad2c721e4a44bd123250e0a8a3c9c4f108fa02b408d86a300220c8442986a70f26112c21f92e1164a2cc4254887516711e4e1908d008bbf02b42ef8b3f167a181c53e45df815a0c842ef874982922d1a2efc1490cea2a0223ec0ad0bbe2be43c985df0e9211f422d88968f27177c23e8321173212c454b834b23651de6072876c8bbf11f40a48749015a004419086750bbe039453984691529177e23e83210cea1de40a489b10e9202b4539832101e61a6c16e8a95151e12fc42d87ed27d22a4c2ec85df01ae2a2c08896050152570420747798ef211f4190867513791de623e81490e9202b41908675054611543c991f922461de45c38af108b62e123bcc4f10f1e497400883212a4a039433386eb09921b443fb833b152a11a46af86a68e9311f41908749173619d454c474988fa0c84952456d8f1a1e3c05f927b24ba49cc2b6447d97220c84ad58a9108fa130c949447d86ae0c844ff4477907e25ca151c3212bd505d68d185550bfd02b64d68749064211dc3bc8175015a1a8c16680ed068e0044b539289254e0dd4253847d095e130c3c692bd054609644f78b8715962e224f7c34701da4a9c26195250cce23fc5b3949b08962dca4d6c74908ee02b435182cd01da0d1c1909289254e130c44b88ff0cce26b4a928b84935b115423b489788aa2e523a4c2cd13dd11de16680ed068e492c05686a3059a03b41a3832117224a9c26188ff06af199c3398b8282eb02b435182cd06420d5c0ba91cb24de2e421abc0ad0d460d5c5c9926918f10d5e05686a3059a03b41a3832124964a249538b9b1716130ca9388fe815b0c843a48779068e0d5c3c680bf2c6e225c22a890f08a226b457080ad08ee456455949ad86421d2407682cd068e0d5c3c680bf2c6e225c4d690cb098611544d88011097e2b14a608d5f0de60bd4565cce911fd2b161908749068e0d5c3c680bf2c6e02b422a890f087e11445658ab10896451455f48978e920d1c1ab878d017e58dc0568321219613248f9890f087e) (ReplayFast.packedGroup 6 0xb5c47a415f804617d42f9869d012a0bd495984210b220894114821f02be3e6a210d3c52c1e122c8a7415f8c6241d47fc815f08420eec839469d8bba008c04a952501d7501c38c80ea8bbb025417a836c8b2302542ee85910d3a0bd43ee469d843e008c32385dd21261a8c1524683854a424a2c8c2250046191c04a80110b22225432f88208b2317740118647012a17cc11285250b2219ec351958f04ca2a9c15382a50851177e18086e28bbb008c323863b012a17cc2f68225002221b464c87130bba1c3ca0386632b1e522c55345dd90da2a322e6c6a306cd057e29e87cf0e9e057ca258e808aff039433e4095825e02521acce47018a3b520e5c973089610d462040f7804617d421f844b03962eb204ac3590046089410f86a3012a15b41b3835101ed15d638c87128adb34ec8f840f7ac021ae475b40958d46089404a871d06da03dcb0042ab800a16e41558bd300ce0972155c149095e2d6445c8bde812b0894011845b06b219f42f99359024a1c34a02865b26c20abc114821f002250cca7b82ab24561e2c012809507d64114234c46908eb031c1b4c0c51b1d0aae01186a306b219f4a19822508b617cc9ac81250e1a13eca02865b26c217d42f68229043e0044a7f9653001a54449fe861f085621f468884a1145e191c1b382dd055611d4161846906d202bc4b04469a092367222dc5090e3a35321b4ccfb000a25821acc225043e0e02152c2a50aea0d6419f8005124d008e01186a30ada1c8c1b482e106cd0e061c0845b1e7e09f47a7445b84f63f221b4c56d00460da4170872286d3089409780230ada1c8c35c836908b61a8c1a8445b88d2116a2b6c12f044a0da410f84ee86d304bc112821f0afe0da4a03856c81ef03dc77e4369844a008c09786a30afe0b841b44583941235da1b4c5af05fe2e0413286632aba13f44d986c314660da41a884288aff1a8c01187230e3e049409b82e104ca15fcaae457d855206022b6cfab1ea20a4c858456b8b5e352c677827d1b0910e628483b794120db46bb4023844a15b41db812f096e008c8be43b7825e15f441d86a30ada10e42d7871f0d1e142436584bf0a96049409b91a50afe03cc11e8cc9208e15ac1e38701076d15fe2d7836704ca53a436c89b2876f13f43478509047a33248b19149076d15f6112812f043e3ada2b9c5af106110e62b68225025e10e4476456d844a15b43918225043e19f4414456d8e4613ec0978aa711da557c8cd410f8066043a287c03522f646ea087c083021e1ce439b87510ec2447428781d685ff0bfc9ef45178cbe2caa075c5f30022227c32f919b096e03aa277d33d1ea113ae3608722898f04bc1f4c8a91f720fa4867447d86aa0dac8838fdb04fa4322234c4691fb209fc7d844698526431a22dcf571e5609f47b74439954e32e444f84b7004510a68838fdb05263dc21f4c2931eb5072e2ec832108aa10fc0e585f508521ebc3f6949b1885072e21f8451044a087c2ec832117ca1a8c6118b6b0daa4f6c3f58c211006072c3ca82a313b50dd622594b886e7112c226825486e311545d9435d88aa11444b442c391e200144e742bf8d52001415f825512d210dc4c042bf857e0aec21c8966857f113c21e8962857725fc0028bbc84bb25d40028bb0848f19f43b694330cba29220f6d03504f63cf20a5cdb31b85051e62d800506b902b616682d7126900160a58321000a0d0405684ed09524b82056c25d05ae001412380ad03da052c08a80110642572c0a38ae505330394234425d800a07b40a581150642331c27795cb000a052c0f6811506424a4c561949b08a22ad2123c1ed048e051c5744247800a0b9c1b680ad03da052c19095f723e61e1c12c927f23e22b92056c14b015a27bc00282e706ce07b40a580ad048e1d2438c87150c3e26b2123c1ed015a0c84541903d169507b60a58005022a0d0419086d509e21e0a0d7c3671121052e0a58005015a2cfca8f8a7c830b191c38f414b83da052c11e82e101e61a4c25f800505ce0db4284845b048e0b1402c81af11de47540c2919d0a322a820d7c23d01e61a4c17082c500b2095428484bf002201ec0d481af0346515c8ce8eb70e021c1c437825d1a620abca688d2884bb0aec1f588dc848f001412c811506820c841bb878d0f020bc436a8d6a83db052c11e82e101e61a4c25f800506820b9c8f882c70b5e01640f691a1057e35548bb82d5048e32d20f6c0f302960b8434982c7047a001417391f1097e0d0434e81ec847b0b840798d5683db13ac0d481af1f3e41c48ce82870fbe3d120a5c0050682052c57982d7022a0c841f48adc82972b6c0a3c005022a0c849494005847a052c1618683047a052c23e80db0586046c3518147064200144f8815d03da31dc1b282c915b609641a583710eee0a520f6c14b047a001463a80db06420d3c369856d06e5036e333952522b50016161823d000a27cc30389c0800b11f4351815d047a052c190837b0f221e8c3c7925d0eea04bc09b80ad03da1184a92876d0cce196414a86a505322b4c0a880cd0afe15f4964825d15ba1dc439586e90e7e177406d80050a2d07b623e86a302ba08f40a5814706420dec3c887a30f1e49743ba8133026e019c08d80f3002219f48ad8665052a490c569858304b24b2456e8af30dd20cec2ec82c90e3a07b461b8c0f1b0e36140868e53234d)))) (q (q (ReplayFast.packedGroup 6 0x12241eb81b5174110962498489084a0f4a268c08309a1109614b84e1099e4cec0a042978926122414b9449043259641eb4297892612241e98927052e054c023845f014201cc0124297852e04cc21249818b5a24b249cc16b192607d4690492d8e4634da493c4dd0926133c244840b081a0f4c1e889a9044d21360da86cc8fff1ffc0fa884c903b2074735906b04e241ea477ccfd19ae07c464a48e799de33c427448b1801a1dca343c8b10d0e07d40f78e5491c7372c0f78de691bb4cbc61548d98c6e40b418590868e6b1cd459a430b83de3e9a184c30b061247a239ac409238502ce39a891f016625fa46bcef70c6e3bca3ffc7ff1d2d23067eb8eb303f6439a454d0d303f23a5a44ace1b1c1207dc6f3487d94321ebc683482993c2095422689de8327434c0c9900e8f67288427445fd8f6617f2367d0c50d9e07f441448539b7e07dc6e648299da643120ced0f51c160674869481b9dae20a23a0cc910e8207d440d484d9f12399c0fd90369077416487d81ef1fd120b62f18a611fbd20a67158e2903de38c240dc1ef1ca11cbe426872e900f07dc74d47ff9cce07bc72547eb9432287490b81e28e831d04737479f9db61e7a3eec01b001e3f023dbd1db02ca003c8f547b38f6607dc0f78fd68f673e340fe904a8f5f1dcc0068a548983422c9a38e8a883b0d8c18b87b9282a130c260841c8f4b02340f347938cee54923c8c34f256a1e34976442592164efc37142b9a4a2138c38c861f1f0a10947d782b88f074ee422c84b52a920e1434b88d90d5646223bbc6371811043e0f8810e8cd306dc334442d83e210b2164c36505911a5634786948ee30b8c416476f8326295a0b7c16f00451d7e0db8a6e8bdb293c01145df8cc6177a0e8c15703a1077e2f681de8ea329fc1054749991e08ba39fca0d00451ce6525802284574f44115473782b2197c299472b8022201a315c62b23c51c9e008913c8d4b029446b417d82fa2d2215cc2b9119d0ace0aa82b2890b02d43068484846b2bbc11a452d8d4a08aa290c52102a614b42ff8f6a8e27547c55946e382d634840fb8d2c8dab06446ee46a9a7a21a9632582328d3b046c43a4683815217d4207465987760f046f281ef1b9118ce0ca8ed08be726bc2f98f8903fa40e22f9c1ef03ee3efa2efc31326d9177666a8d2103fa34b216dc2db02d635840f98ce08b23217401b458d9cf6031477c43698b0e0da46d24587818e41222baca5d041d0b66300932f185905460e08256819b24645078a272cee01042ba85870bba5a7c066869f03163d2c0a882d90c6216a41f78590819b246451396770aea161c2ee8a712d3e033413885df0d3e062c833906302a20b6431885a907de163483245df8bba29c450780411bd91776b1785868b233d246db858d1e8d161eb3b94330cf915d62ba80d3941e00340694581800a24bc49894d7126d15de5868005127115d62ec80cd158e24642c089190cbe59dc298d69f298654ca28bc14d0ebe1edc2b2853b077e1a14ac48588803b027400e4501990e3214274446f9a5234ac27440d3acee24642ad853103cd0336066907d2cee289c48c82e3021a42fc33e40cd88de289c0c58a0f00820034b3b8ac71232156c09b94330a2e19f434f82e30d6a018449980d3183241dc237967720e62b1c1fd80cc88df289c0c58a0f008259dc48c81510c6215d42378b430a020b6433e86470d720fbc34f8c1882a305448e18b45216e5a422bac4cd09fa05ba280c46f0cb6289c5a192ff0cf907462b488e682a355c450640cd941e01046c789191c72009c0068a272cee3a041be8e850a8215d429586590cbe39e40a88271019a39ec0dc81a11d06396c28080530aca079c73185bf03a21eca2bac46f09f65a7a0dbc1b72cc1140653296771b1e517c740442196b22d540a4893a856b1a4c365422994321042112c30318cd087e10f828904de352210fcced04e6336a109c66f0a4d070e6ac827d19bd03de4608f5e81eb58ac35d811081d708dc28a40d381a641dc83382711e95034e06980eb04e23d343198f4881d741d4319907881a741a43199064812b43247b8827121b5008e01185ed012a03dc32f80110be603aca0385750bbe225441d84b7055e17d410f86a309f62e048ba82a5003603d49bd8d2501a503de0758591012a008c2f985ed044a087c07b86a3025e08a410981c284530b8c5ec4213802221b4389863d0e2e198c435933304c9070e152871d0851062668f8f4483030b8c36540f78d4603ac2c88095004617cc2f68225043e00440c4863d030221b438b84e30cc621ac30e826503860aa40848dd701ee0b0a0e1c023012a03ac00885f30bda21b438b866304ca21ac271861d2a4a15d42d785f50426087cab485770a0210bc00280f72906514c48f418183121c742c88095038606041548bd883870a940758591043e4234152802303121c7434f80eb0c620894114821f1cfe3e7c2c38ffc8313087c01180eb0be60044389868282bf12fc36240eb812a008c2f985ed00220bd42d785dd0a1221b4075948b054e314432f866301a200540af82e50e32494425f89b682bf025411282f50312164410f90cc81d7025417a81890b22089410f81c3004602542ee80eb0b22089410f82b50ede057c41042b5856a06020afc5dd00461c6404a82f502be10844e289d1139e4f6c4e94421800a) (ReplayFast.packedGroup 6 0x4ab44c9905325ad05a61258189043e1c8caf281330af62c640b4951106d115ee0928137025e04cc01186a30d0a08bc2ca880d104a1632160c133045d092e10f87230c82062400882c105ca21c4351824a85830b2c3429525043e1c8c32086a3031200442bd82a70a2e134c36884e30db21b6c8bf86ab05821ac6596800527b10b0619082ab12c24ab423b82c11325165600885950dfa1b64380887104ca449cab445958b5e142498245578a9e474a125c3670a2d087e0c485090e32087c3518023025e16bc36086bf0d0a092c11e80d10221092e097824b02661afca1e80fb0d62111e207844687db0fb43ad421f83121c6400b41898f6e0614342818905fa1a8c38e871f0d8216742d48165043d06260c486c10e3906262ab81850d0a06244da81390e921c7458c823c83130a941b6818920e1155e38e86b50d8204942ef87510b5e155c2ca482585120a1c7a7480d9cae031476f480785120a1c72080c51d991f2e295801b03d516564e485948f6f193438f471782661d2210fc7490272087a370d22103d5052e0a58db31c020a4c6dc46858cbe46622c5c08b0b1516460f5822e8b174584117421f843e34522abc36d054a33946aa82891ae915162078a4109320eac9f045178e2e2034b5643ed8b5a4632030c21707da3d0410b806087db085c030821720f6085c673421f87da345a0e1c21f038634f2209c4fd082513fe4a8894f0886255a23cc1350ae10c66046885d144200da00ec1230632164200bc01d002e4d940608147003a005c9b28133025e3adc73483598d721c8a0a3c01d002e4d944d88a7923f903068fe82fd13610186030828b04e241aa030cf4f04e63cfa01cc509140100769b28017026604bc06681372cee11e400e803910fa051a01cc9b126ca005c099812f019a04dcb3b8479003a0bf48548f4b04fe419a00ec9b12cee03340ad8c310aae018427f80391f6e0a2c17a9077036e0d646fb8c6b0a760072030d67729f203344d88c31018207e43e58f370f3209fc1458757203e018417a81b706b240946f08ff10a2e294c3db9029053659a228bc1b71bc259dca7c8545031606e481485172cd2162c1a295028aaf0334618967701823a147318e391d022b6413f828b1cf2018417a81b706b239fc6c78e5b046e1a14741853b8372294a1acc2a903421eda00bd3651362005c08d812f026e31c42ab8c5f265e033449096770dc21724020818b06b220740dc8807234624b4493869f08de34c428088250ac614ea403c5090e3e34e21acc9b102360bd4419871f1a6e34e459a4017a3864d944d8811b026604bc09b880714b229fc00b8a65166a15541c0830113664c6c5408e4706b203249b48dc095030a4c7d14a7fa6ca26c408d8133026e201c53cc12f05fa0e0252cc9b10a1223bc38f82fd1a99201e8e189a50aa61cfc59a85cb11dd1e6e2f6873e8b170efc2b2879b0b1500e682d8f9100723cec53f8a59208629e4142880694ff416c01c812f1e7500e6b3b9051051609fc81c9033036e37a453c8a530f6e415414d82a900723fd43cc8565032a1d5ca374a79836240aa0f9ce7503e63b02537c09301121d2229dc3bf0a764ed468949a589ba2a8415789a494db0684b154a65a26a05aa112c2f705fa089252ec4bf05c64c4a032c33b101a0d42031c06500c65ae4ac548eb8bbe13a236ac6d511d5207e40f905e94af5ac4299448586c612124ecc04124711c5638c8714907720ec46081f703fa3e4a4eac31513ea0c6a128c135234647a4128485393b2112c4ea47d38fa6214c0fe81ef1bd129567aa8a4fa6fa2ec2525d12117c528266b68cef03fa3602503c95d17be05245ea4463929605245cc43b188c60ec24d6c3c126e122a619789ac900f22a440390390402399a403c1f5100d22a645490368dab1b5480a818f1c251b560cd86d491d723ac7ea446388c60324703446381920fdc7078dbb08c625ca475cf81032a371a460c8eb10751e76460879d040207f4727479d8f3a3f1a4fac6dd06261c747ef49f18e3a178a4f7c1fb19491ffe3ff93668947128c6a349eb939e10fc4de9303139927965ce94ba93c312a4276850b0f76497419087ed0b6e17944d781131771276e7f38f83032a374a4e8c01106ea271443a8b9d04b9271697d8f5c937b31144e749af92be16dc4aa492f8e960b844c7898d10c7218c497415f802222bc0af495b800a225c4c748cb833e059446591da8f371f3c3cd809d14d914e629d85390a6e44321a9c9af19ea256c1a98b08936f1474aa349af99ea2d624d6c33528151e863d08f52909b06c442649818382369a46dcb1914ca1b323d8c33106462d9a3d3cc931a4207ec66a441b8f4e106a209c0a9082516de3398d0a89a3015c012448981e61e0ca7f44678d260b8407984bf09da12a489187bb0b1e28dc3d88466884b08640d8824e852f124c244842507b201ec3ad8296884b0a5c22c884102a6117426796770eb6166c05488da87af4c2c012429d8142009214bc42507ae26dc0208297141e06dc4d7429787ae0a5c1dc845d08be133c2db829d0046082c0b58a0704d2249c4d684d1130116de1eb82970b6d26de244849307a526be68e8cc3051634d24d6cc8d194609fc64b4981999a35fc13f8d42924f35e4665827f1a810f5e21284930912012c08083d7174216ac4c04425884a0404212804b0926)) (q (ReplayFast.packedGroup 6 0x50e0028321131e24744c3409d800a0c84431898e806300c404e8143052a087c38c824b0286255c04e8295043e1c640ae8bc703022c149348b54830350cc22c868f0a1203cc11e83cb11c9057604e8143052a087c38c803902ba0d6412a868f0a12255c25f832108ae118427a88ad0e7e060409980f3047a351415589b116aa04549b987fb10024dac3d683dd082609741ef839d057646245d142ab8d46482c3348cd8830302740a18295043e1c6427a8957160a1e241258b5482bb0954347829512ae070ca928181160a2f1c16184f50f122d5435182570bc2057485489211f510a5633386731dc1087e0a18bd712ae027409b8133043e0be43fd421f86421b4c37586e90b6e13dc2ec8bc704ba4c0ca4d8f5c8287050c10f87192c51087e0a1809d0e3e087c16095250cce0aac27880110642112c14a8b0d17721e2421f8b5d0d3a2f1214ac6d3052a44b42578afc858313c490f82ab058219cc581939f179d0b066e887bb24ba163c190844b225a35a4ae9843f179e2ee4351811b178a28dc27e83871a7d087e0a1809d097e00e419081c3047a199c10f921f0556112c89686d32ba6038c5dc42ab88a2253a10fc0e509f644fc089894f12be12bc74841438286027425f8039043e0c84155949b056b112c4a842ab92aa26bc33988010f5a28dc21f83872312254a125c0170d45087e0a1871908aa18920a1c09d0286087c155871904950aae19082ab13fa5494333844b052a2ee2155d3a108962ee210fc09d24d2526c1258719043e2d749d08b52843f13f400883210d46046c43c821f052a27845e7429589e248bc1b08cfe843f10fc5cb41438896087c40091f92246050c57f949b1605050e04e8039026603cc0e182e1047a01e403d95510286092e22a88f282871a4c278880123f2142c23f87fb017e1c6412582a519fe1dfc0a1424b8d46482c12791fd11de044c0b7421f88960274278801100720c8410f813301e6070c1708693047a199c039807900f635a437593f30dd22194aa886d10bb2092c38c8b5d0d46482c12791fc8497027447985e10d462d3c21f84fd134a26cc5a8421f813a0c8457f949b160616dc9b98b0d15d61c64351969911e5027601c8bd512ba04bc10f8be304962ea414a8b0b013a044c3518bb7296a2d6a14ad3a1179a112ca4d8bb6813b2f5409981c3047a581435d811313a6093c04e424b88a22f5204ecbb702ba0274723421f8e3223cc22a8bd48063281c38e8723064204cc0a58031043e092c4ab8bd3160a2f1c03382cf0d124bdc52791bd2755092e228844b087e16e4527965b010e254a10fc12508b21c742848137025e1db436c84e9101648ec34a87230022087c4d889d1293648ac3c58a5507d6009210fc12f026e1db4a92871d00461a8c125884506ce34420a5c6672a4a1ac2018c137025e04cc092812b13621c7434d80f30a121c8c01c8031042e093432282950cfa052c08581090ae6481400c880d100e3c3c0628e9e829726c40118137026627ac079812f02960aac8a7821f143627120a5c14b01923a4c720827b1cad0aae2be82a70a2e1b548db88e90896293a14ac9b1004603cc12589b10022286c3c1821e8497004452a80df1389087e1ba8a4e806304dc0978133024a04ac4d880230e3a1c8c01c80310cfa202c33f87070ca100c609b812f0266049409589b100461c742848723007200c411786510dfe187c4df93fb11a232ea018d525026e04bc0998125025626c4011871d0e4600e4105821f2152428c8568e89205e3d3c018808311060fbc1fd88412135087e30f88d1017a3c1a095c71d0e461a8c8ab9615059218f440582fd025619f461841f397962d4c2e18b0283d71dd414a41c385c20ad20c4c1bd049d06164c58005179505a619092468257202c3584061825604fc050806081ef1a8c011803904ca098c29586630cc2006c38781eb0c860b02066c35506d603da030c0a916f100e6099812500c21ad401c867d03121c74391850909f655c4066935905f6061401186a302d213a491d81c3286613ec0088b190bf2013cb0b85ab252a03c448641c38b1616420c4c06100721ad438e91990e4619046888509182a4d8433e82fb0d4650cc07e921b05ba0d9a030c061031254940b481850d821ac40e1812f0701070e0c2803904463a220c4c0610d820614a9286b1021203246fd4061825e00e40b480611601061601c8169042e204c34c866e819b04bc2a685510a3600e40b48b010d821a64391859f0b4204cc011822f0d4607ac57d8f5908d100e60998169007214ec52180cd15a2207201cc169002200e40c2854b0c8e2d145bf850909d626c48e19199106204f608d84fd119900e60b4813d0072062435a854d05f64d6433e957108b613ec08f4189827a00e40b48b01043e0e0209ec1691c921d24326881303e609cc0c48614807304f40b480390c9a087caf286b51062070c4d8871f0dba089210fc64d031306fc129403982d2062410f82d119aa1b0409e812913621c7436e8038843f1b042bf4189827a04a40b48cd318921ad42a682fb26b228020b4c189043e05a412582fd05ea579439186410c8e4d54a4a800f05b21c5a0f9c37f03e607c40ff905a849726c40b4c21f0d0a5494358821f0e4619043518189002205a44388517067616ac12586852a4a57942bd918d0d060aac27f896116de) (q (ReplayFast.packedGroup 6 0x1a3c94082b322de12fc51a8011006201842a68891111e18ec44081330b9a01840608a270e920bdc3aa409581a212fc01884a3047a515c0af8095025e212204ac0c114a61c24351836b0129057e0688061006212fc25194570a9a08f406080111122051c52985cc828f00c407bc12f11d9034603080c10d7612fc018812f01f62124284868f28ae153455092eb0d5e01e48cb40618062030403086a301a209a4490853b028e093c32b40d1825e09fc03086a30062030417e8133049e346a030c031190226c40d782bf04ca198c2d780d10a3a1494295868d04c6006c0af81e105fe008c06084bf0062142407b870f094a16cc2ab83ab078e018409b8544857f04bc0d7827f80620fa20d7c269020606ba134c4bf00624abc3638b19094506be0188c8101821b5c25f801104fe1b142a881af04d109fe0188c8101821b5c347826986aa0dac0189107219209fc7b841e1806232041b5835508fa219c21440c1897e00c4171812f01821b1c972811103762a9a060c12f0062297417184bf0022030448084a30ffa4bfc00b86a303c221ac96241e185c604bc0608031097e128c97f80170d4608f4480964105810306018807b057e00c40f0875f025e4d44008807710ca01ec25f8a5d018226043468495026e04cc0088031136209a4960969110a9030601881e101824bfc00b40c1825e0b8c346803103c21d7c9a8801100ee219403d8a5d136209a4b4880c11d6d09a646194fe83c312fc01886a303c22c6446d92f10d1e0dac16041e180f600c413482c303c20afe24d850725fe0afa161c2e3025e00c432f88ec84d31a8c17184bf025e00c40e0898125e21a3c5c080cc83c3008c0979351002201dc432803114ba0b8c25f826929ee0094050822f03c214cc377867725e24c8a134c6a3004604bc9a8801100ee219403d803114ba12fc1328269026604dc34992f12b0e08bc8c0913b0dde174c59042c185c604bc04ac031097e4c841a8803101290aee08194568557055c29042a3861a1eca14acd2f0bba061a125c1690e3d08061008d8e848f4c6431c835a83d738b477781f51df5061627e930c830317545b6416f8c8e18f41da88b282d31b74510415d8bba34bc23c415b80824cba0a1c5af11d504fe11c851482730014382412b892e1274960411d943213cc641409d9eaa2ec201cd1b902e900c601880390e3a1c8c002814b013a26544c9811d025624c494d82d7000a0c846de9517095a12cc2f2898712ce526c12e412b9362046c0a5850922ae1d1416480bd01660bf41308f07195e3c9409c813f048d0476002899305ae26540a586a3128a04ac6758143130e04749a4414392fe526c21d8966825700144c9899505ae052c4ba9603023b200c3ca92dd123d0276018811d013a00e40a5871d0e4604ac351811b2c2a455c3a282c90c7a02f412c82610182056c0a195330dee3c1a0a1c32105ae54340f587ba8257052c19080df05ae1efca8640df800a0c844a491dd095212bc0c2896b2936037a08ec09d09e200e40a5871d0e46001408e8125126a0d4c4a4816925aa4a42092c4b111722054494411d800a02b4351811d1e1624d208ec6dd023600140a5811d09fa218440a843f13050476002953b01bf112c4bc409d8072052c002899f013a24dc51587f50f2a0b5c002832105a6542c351894a813b00e4002809d131a039427d8133024a04ac4d8844b004625ec981815c813b00144cf82d70642527a01cc0050072027406f8625023a00140a1411d88aa13d4339812f08c2001408e880110061eb43ca816f12ce12ac1ce846504ba0e1c12581811261092e09981c3115a1cfc207416f800a06040b78930830300140c0416fac0a05ba0c0d29b246d0476b4c93730d46251206fc09d00721c640c0812f08c212fc002824b0266070c1708693047a199cae08137023a037c00283210b6e535c4018795043f1eac48f411d88c200140088321132e26844ad821f09521fb447c91dd0bb2490403b894d26ba0474012424b800a092c4cb845112dd092e23080050642092c2658580849726542af8936843f265c4b7844312f9060638c809d025e001419081811342265425484ed112e4b8447b83492c0a24da0c0c461000a06044cb895b11f20b8c03d8a2f18510606002832129ae132c2db8931100658143ca816f85460b0a04ec16f000a0274312818108aa261a0c0c0050c4a03940028455043e0b5416688f1126258140c0421faa4a199c002832113ba0dec351878f128a4974470825d29360606229896682df001404e8625028711544ca409d800a02740a1898c82bb10fc4c240df81be26520a1c005132a112c4bd949b01bf11444b6409d8e3200e40a189b1013a0a940e18667047a0b840798023000a00441908137025e0574369851f130e2514a1980e702de0b0c15192c70f1a130c27b878104ba0bc406f82592a6a45ba0b7c0050642581494a8a1b12fe186448f415d800a265c4a684f1258d02760028a3d06d60274a928667120e2e040ae926f10be25320aec005064224c493585768287001438c84bf00720c843518137025e04cc4978143013a1164a92943308e605bc75b82fd02b905be35180050c9645741b78c9d258233ca0a1c133025e1a8c25f80f303861a4c11e920b0ce219a40a18459286605740d4824e82bb046c3518eb723fa23bc18091b902dd) (ReplayFast.packedGroup 6 0xa402182370ab24b0c1fd8fe08067019c00b8b810552330406f8081043a008c03080050062032c6f58d9b1c4638546ef8043006608dc2ac8e192585032e0028067002e2e041548f7b22ea032c14d8cc101be020410e8023006204947fb901b1cc2150c021854d0ab2406480b819b07f610b2092c02d01be087401180050062014c0c7812520ba3b0c8828083046e05c43ac8763083e1c92092c18f00a600b406f821d00ce005c018854310ee4c943a985130aca1cb42c18125037e04aa092c0050062415c0418ebe810304cc0404067802e26c4033803111da2a9c32f813680cf049410b814301b604940a580670aa2010e021919a80cf085c033414b842e00c485880170062052c538956126862e020a5c217028700c47a8827120d9049601881331d4201840648e0481a7069c15480d281bf26c400bc12f0d46046c00280310086005c33e845909f650cc3bc8b43101619746a68a490072215200bc04302961a8c03080050062417c7138133002e049476286312cee07e488890b12232290c127863f222a067c88d89ad2039018609980610062037c99d8e8a81bf018408480311d42329c0028e5905120a1c1378ec51c863a54067917501be215435140df8bda154c06f879a825300f404484d0810300140188d1b01010186084806081ef00c4767406180c200c407b81290cbe04bc09bc137008604e63b6867c825304240308031104104960028031103d037ea0381af113d034e02182e481372c4c9044081804608ba030c125010602043ad80412aa2026c99d8061006204bc094810901a6037c1fd90b10a1e3d42094c09b26760104030812f01025544011803122323ddc145810901a50496002803100820204aa8905f267604bc0848f3d0516034a040d33b000a00c4818933b0136068c0c5804100c2008c58c80310272429480290ab0aca049404081291e110186997806082734cec0188b19214a008c31c90aa8253008cb59813700f6104494a4125806242740fc85bf0a8246a206fc03122220a2c7b940d3806241f2030c005006242ac99b8e8a800b0184351800501a6036e021814a81a701841028067806242c2002c0db025200c4021867d09f6001434d87110db21de2002c0d300ce036c021867d08c2001406f84f91339037e22a8067000a04a403082050062251448f833f2125036e0338005025200c406d8931128a0cf412d90c928062e04030820b006210a44da847c81b7036c03380050086052c092804301bd036e033812900c2081401881392125019e0218a070286036c0338061004608440af844f08922d349518b4e82bf050c06d804300ce0184011821102be112421e8bb5160e2f020afd3db00cd050e06d804300ce034c030802304220fcc583840f0722563206dc04300c20814018867d27b242c2033c06102862c145aa8129040a073401883210086036c5e9895700ce0c7c12e8bd709fa1a6c38886d90ef219f4858414382862f545aa804317a61dec4ab41438536050c030820b0086057c0f98bcc82870a6c0948061041600c423080430cfa4f64883822506a6500c29780d707d104a60218061041604a433e8143025e00c41348aa6828704a433e8061041600c415f812f07d2098c3e5948a82530db4097804308b213ec01889c91dda09d436c876c81a704a4030802301a61164102850909f6082c02182c10b161b64097939c8253050c08b8129055d050e018806104160db402180d308b213ec1db82a51fb6272438681432ada432413e9106858301841058211040a0044018862d140a1bec1b388ce81a7010c33e82c3026e0b040188061041615ac069882f02850b0604b86e081a700c4030820b0ad62724160814309b2034a0a1c9c9028646fc27486d90f810b0601889b52b1e0a9c33182c0858700c4030820b008619f426342c18b0613a2157c061041600c41b682a5085245d4b00422580620dac1aa910682571af433e8c150b6a0b94a1980f30786475a030c0610b9626c417e830502561ce415784fd044a1dcc3d780130086215c22d40d38062361c473829319a101864d8812b01a6010c4d88303060a286401895710cfa4dfc27d870d26c601820d7c01100620e3c25b8a56825704bc16082fd0062082c5ff81af267628641828303026e04ac1568110858300c417e84c6857f00c453a8aa705fa26d2159c0311d2a396413d8e4282bf13ec01880e51016057a13fc0311a9633bc13d8cce84d30a9c1f442659e863d3c1428f40847b289484341e1891e28a20d7c1b1147d06462e585fa82cb438c1488f62818303040ec416386760d4436e8c56818300c45534095836a588a030c6a3006233c467792c110a9010e04a803102c6561c07982e125e21a4c03080c1097e08f4a1983cd008622d4a9a867082c70184060809517021a8c12791ef001e554417e80310266346a0a3c4d30cba1cc204ac0610182051c04a86bd2aa2156c0b280232a7200c432b816300461d6c4ec8446828f051c351809502060b84018815f86ce0d44b0040cd8062276c6ec80cd04f606447ba4147812a040c060824f006213ba068cdd51d8e063c76440cd9bb209ec799819b1b69025609780c1028e093c351809500c254e4068856d0199051e06884bf0062018406081470ab603d40b280f30d460d541b5909281a312fc018809500c228d42a68011111e))))) (q (q (q (ReplayFast.packedGroup 6 0x1401490fb26ca014632290fe8053014402f802911960482014c005201e0484002806b1c1600a40288d611ac603240638ea91e2604d40968a1f1ece410c015806e80d7017cb2c805080bf001401480511ac2358c02f8ea900d603248428e0b040601fc0d9804100ae042400c904300fa434c87385c1010612f407d823f03ae443c3b2900f0e5205ca035c005024e017e002805104324212014c00500523c4c0c5812100a2033c0924029800a4214002818b0126001404f8e0b00a204a47548029031643d40ce8195201e10548d6805f0afa410c28c90e7217a0c54176814f0b82020cac9823f03b6212c7b3806b07e21d92094c005031604a204fc0050316014404f8129a10a033e1278218813f00140c580511ac2358c06780051d520144090818b049e080c82180830082015c03e900f18221d9c39d8109032643d41e690ef006a0fdc04f4121800a4212067d1ad02fa522201bc03706260c6203fc0050ace158c03f406980922e32028c00500a2382c08480688127048412b407fa1ea481c8074069800a01a40288e0b007f434c00280571f9a3a3414380111ece00fc0678843025208ca028c00500d23f34842807f00a2481c049900f21a6159c09885350a92151c87790fd1d1a0a1c32f8f670fbe447c23893a882630014992829f14d50146002860521ea449429e8050812700148428005024247d203fc005210a04c403f80690c0a024a03fc0051f9a01a4903900f031e00b4821806f847651e43ae87330b82014c037843b08a601fa098c005210a3f34034860521ea14f41278093208608cc314900f034e04ae09890d28127024c50c968a80d300148428005026e3c4c0958207208648243b487c7048217040348e0b0832322c87a813b0c6218442118567201d04ee00280691c1604ac09b820720863c4c90487690f8e322c0a890f4826f00140348e0b03120014869812b02673f34098c287025a3d9a034c069000a3c4c0638e0a825f0ee4aef412b800a049e7898125818a3aa2090c64d21fd0436002943080c7001403189190456172c2a985ff0f4e52a427e8a19010228040c2865d08e25a4207bc0051f49018e00280631232343c8e18a0d297e242c20085c7024d0386002845d1216055c2e5853280c700140318919175d018e00289190aa6343ca5f890b021a17fc07b84070a4a14a409086ad0d6e018c98d80e08243001448c8d0f297e242c08680f70a4a5012031c5290a4a05bc0bf8062821b171c2e4812681ef001448c8d0f121652fc2a985ff0802049c32e80eb802214ca070c0e12d21037e0028cef03de35b2069c7e510a611444ef40cd800a3bea05bc0051fbe24542f1406581e244cc0884033800a0ce200dc005003600cc03280d3049e193402280a3014e13f405b8157035a298450c87f10a36046c98682ad0e3a14243f382a30e1a117c1eb83a6816f0014069824f003600cc09680b703b227542fe82dd06a102de00280d3003604b400c81d90d9e062406387d2808b001400d80d3008a559c5c686cf018e1f4c0c487e0808b001400d8b7b0fba034c127818b00ca193432280330c620124022803d07aa39c40ec82cb034e02dc530883b0e5e1f4c1e085390ac616243e687c518a217f44f280cd018e105c9f886ce819b032c5598a892466184a065c34d048608fc30785bd1fe902de00280d3003601140ec8e71007a00345bd8065006627d438e8509019a02dc06d826b0195036e00287d3018e1b3a066c7dd0199034e00d8135000a00cc00d8067045a34bc2ee80650e3a1f9c065c005023602340b48307140204ec7384067800a0af2032c0050036010c04687f11432282401b80051b05006e00282330066006c3ce80671322287403289f080cf001400d8067046608d450c8ca10066032c189831113e2315c24a813109d10336a4a8c56819700149bc89f08037001403382330036078c18381030425006e0028235049e08cc00d82dd122e084a00dc005003608cc06582130206019a065c30728fa0792033c005046639c40ec8067060e0a9c5344067800a00cc1198235194202044f895ad14321c344d180052b5a315c24f81d90312093c0df8e71143213cc0f081cb085e0014a4a832f001e0e8c1d84033800a032c033822d0066245432840cb800a019c3f080c385c6093a033c005046a018438c864d049e0b8c033408189aa138408d87ea80cf00141198a191942076429385df024204c4abf82ad2339018600285e2808700147ef40338b52093c2d489a7000a08b4046815c80630014260401789724fdc43f4005825e005c06f8005042e01840188023819237f200bc0df000a085c11180311d15001606f802300ce036c03080050062020410e801720be389c7f78ec507d24464069901d14a2063c0758f1f003210a200bc08100ce00c400b827f1a9a00cc02180c31f05010e0198081002e00c46a6827f00ce010c061c1a7021a42e2021c031201209ec79a403381be020410e80170566008c018816d01960334b00801901ee030c019813f0085030e03080310186374a066c02300c2001401880cd1f2e374c7f68fb9046e014c17782a10de9033601980eb0085032e01880171a9a019c030818b02560332021c031113500ce002803103d9005e06f8081043a008c033801700c200140188cc117020aa40198f971cb2374c7f68fdb1f06) (ReplayFast.packedGroup 6 0x1af432a81310d7a1c6434782bb0c2e186c0a381310d7a02e425f87190d1e195ca1d873706dd051e09886bd097e1c643478509148a1d6c2ad814711b6002c5508a3324a24d7c1ea87b4826302e400884bf0e321a3c51a86c90fde326431d865f057204c4ad1955111b64c1c1b4413186c20346096823481871c9c183822d07ee0ed205cc719017212fc347801111024bba05cc011097e142438c868f11021b3417181830c621a7c05c81af035a04242b2824f033604c435982c08173004425f84ff0e321a3c44086cd05c6030c09880d10172058a098c719097e1a3c00888810d9a0b8c36289252c56156c10194c30a62227c29281310a0b046c18644ffa4a2187c36e83670e2902e625f87190d1e004444086c50a1217d45238a331a1a0aec05c416382c6272c4e784311399058e19889e313e610c44f440d1802212fc38c868f11021b3428482e30306030c06883310212040c0b186d506ce1b745059251013b542404e40d1802212fc38c868f11021b3428482e3030618c4084810302c61b5400c8367151a1bcc0688dd5051a18cc76c44f586624f1a279c34f23e60de2277c77303ce22b400d44e581e246ba187c34b069e2b9c0a495be817302a427e841f027e1384272830f0466024405c955114762132275cc9f0465018e0318212846304ec11844d38a3642ba118c129046242aa0a5c03b0eed037e06f814b09d10ca60ab8142847b0a0c140812d026a0ca41b0814d197a177c50041f583ea40b2002c005047913460028834899700147524247800a091a263c00526310a5600282948557001415541eb800a07aa132c00504c90076002801c8983001449c44af800a2302255c0050d0d128e0028a66893700147d64497800a236224ac0050bb5123e00287a688ff00142ee447d800a508a23cc0050ffd119e002846688d300148a84465800a3c9a22ec0052329116e002874085b7001416d4457800a1b8a227c0051129111e00287d2888b00143cf443d800a20ea219c0050be50f3e00283ce885f00147564429800a1cba212c0050d51108e002852c883f00144bb4419800a1b9a20bc005121510560028c728637001418d4413800a240a208c0050bed0fee002890487ef001441e43f3800a24221f8c00511f50fae0028be087d3001451c43e1800a2f421efc0052aed0f760028bbe803f001400f43d7800a2df21e5c00517cd0f1e0028b768787001446940ab800a02aa1dbc00515550ed60028ad68763001481f43a3800a1fca1c7c00513d90e06002858481230014048437f800a39c21bdc00522490dd600293ba86df00146234235800a08d21b6c0052c590d8600287a086b70014a984353800a28c219ec0050d9d0cee00294a886730014a5f4329800a3312190c0050f2d0c7e0028d2e863b00148034319800a4aaa115c00504550c56002931e86230014434430d800a2162182c0051cb90c0e0028f7e8603001467142ff800a33e217ec00519350bee0028ea685f3001480642f7800a3f2a17ac0051d450bc6002900a85df001487942ed800a420216cc0051c190b4e0028eaa85a3001488042cf800a4042164c0051acd0b0e0028f28858300147e942bf800a3e2a15ec0051c990ace0028fc68467001411942af800a3712116c00504590a960028f388547001468242a1800a3d0a144c0051a4109fe0028d2284fb001483f427b800a35ba13ac0051ed909c60028d4e84d700146ae4269800a35b2131c0051aa10506002814084bb0014704425b800a420a11fc005211108de00290d6845f00146c94225800a3d92111c0051dcd08760028dda842f001473e4211800a32ca105c0051e2108160028e308403001418e41f9800a0c520f9c0051de107b60028ff283cb001482041e3800a408a0edc0051bc507660028da883af001486841cb800a3aba0d7c00521f106b60029012833b001486c419b800a38420cac0052205064e00290c2831f001478a417f800a43aa0bec33506522e420b9c005105905be002906e82d708046fb4169800a1e84031852682cf0f9cad9415f8c4a4964353415d800a3ab4063881a829b0a0c1408f2d03ee3c820a5c00509b6346447340df81be05aa0a1c005285d04fe002966f12ed04ee0028c1c826f4bd44f94133a13a0ef46fe41318db21be2095c0051be100060028000825300148454127800a50b48414125800a3f3c87b8aad1c1904860028e0d1b2616f4b4e405180a2187c05e4051800a0484537823500a21bc431880292b2a027c05e8417210e00142de85670c1e37c444587e28243001411683e1019f00147fd409f800a3e72049c00508650206002908680a30014116808d0a12006c48a8a1914c201440f3406b800a141202fc005005216f40c581a918aa1b3c491850480a31fc4040851b0a561c34a0c8678805300140149084807f1bfc38f4029800a00fc0148e0a807f001402f80c91d5100a6002806b1e26024c01481bd007d00a6002802900a243ea049c005005243ec0d9805180a2095a035c005024a017e035805f000a434c10c813280d7001401490fb00d6190c8fa406b800a024c70584251f9a00a487d8167208601ac80790f500be00140ca8c3d0e9a1d5cafd814d15763c4a049c005005243ec028800526ca08647e68257037a04aa03fc117004901ae002802921f651d470580c9018e3aa42228f1280bf)) (q (ReplayFast.packedGroup 6 0x3d841dc800307150a9e10c82031cde086c75d85bf05f6554475e86e50a7e179c3eb87610faa0c34719426d849e08641368e8f05f60a9c75e828505223a6471e82a92b2614746ff42a785f658acaa88e3d150a0a0c1548e9884db0bec136827904ee3a6475e8a6d1c7905e6127821905f60d0c737821b1d7646d4aa8851d0a6a3af437282570c62179c142829104f21f5c74c8dff1d1e1d5c3b082a905360a9c72f81791d610c3617d82eb00323ac217fc4bf25661292177cb190e120442171d18500410b6e10d840e85930cc4000423d80be286a108d49b004107f61d5802083f7017c2fa41a78bc20dfa0c3c0a9234905a61b983711761047e02f811f072a17d41ee8a1b015208d4286824d09ba135c1f380bd01ba21bc25e80f929e2477c8c384a5113a562a08fc05f07ba013407283a680c702e433e405f80be135427084db09ce043403184070bd659dc08f822a80c70434031813bacee08d2086c05f0246043450b805e821b017c20385eb0c9659dc26d84e109ce135408f814280c7048c02fd67700be07f4086864b0422109403182ef0fb1018e086806303fa017c3258211084a1c642ef82e302d10436b3b81fd021a017c0fd410d83fa100c2f5855500c6017cb3b8187027608f41648329115e0f6c0a0804d034e260408642c98fb2050a11ec1fd00be1554b3b813b0c7e08f41c18142847b017cb3b81430bbe38fc18c41878c92061a0fed67700be08f4119406391be017c0318211059201840fdc1fd194e33c40fd827a83fb0ff40fe42c98c96109411eca190a19084619d8235091e46e20fec061080646e447389ef04d1018e46f805f236e018c325814300be46dc031864b0aaa237c0ab87730fb200341ed86df062607f48db864b236e155446f9359063107f60d392e306de11c434041a789762c8a086d2e323ce577a031c05f236e237c11587d906260bbc086830d0206018a0c3d1b700eb191c09d405facee101c00d855900ea0ffc0c3847100bd061e203801b00ea156432e868080eb101c1ff8049080a0ab40c3849308be11640c4847f05b6055c046801b049e009498e807527fd062622c82972319061e20383ff080a26cc2749677017a061c19788d1196e07f46544187acee0c7c127818b00361274318830104f60c84322808d03ce16ec45681870352069cb0b418785fe084449182c880bf0aec26c84fd1542004433d8681017212dc9148187049e017c2d486ad114e193a0c3c2bb09b213f4033822d119a0c4c1868f2e80bf008427e8141062a18c412781870b5210a41e08447031226042198645047a12bc1d9805e86ff0ccc014435b882a08b21a1c24f040509f61ea802080f701ec01042718712008205ac485099202d4242937526ae13143a38483083509ae1f193530041045613e8707025100861a1811500420d6c13880b904d624f44b584b112da0c9c1bf896523ee54921bfc02104d60d0c05c811512d612c41ad893d04e20c9c3364343822a0d0c4b4411586fe0d0c1ad8b6304e2304c1a0826b022a13c43fb95a115610dfe135802101720524138837f0e26305a1bfc26b00420d6c0a480b916c90d6e1a1826b06b62ac44b48c1306ba09c21adc02104e209ac08d83bf017225ac55980e306b62fb4601843122460dfc3dc8745017e452c58a402184e209ac010896f18360cc433a8ab686bb0cc433a434388aa09aa139c32700010086139802104e109ce138826b04e61ec49524273927a0d0c1398964868709c449e834304d65494a6f925f12d909ce138834304d612a48e8896c84e309c413980b90b7109ceb14826a84e32eac4a7826b17522a6c40c8a02811f0cb4014402184d609c4a6b826b04e2448c3dc927b017e00840478c17162e13fc2244271823609ac138835b01c6208c1f9835c84e33014138926f161d09c64b2834f113200846018c050de209ac27f80f305c21c7c13883310a3e561c13981928043008413583f712d90086010826a889309ac4b68c130892143a20ec4ed083913fe008826b09fe25b4225850f81c62fba27fc2e101e61a4c19886d30ff209c416a83f324da199ca9286cb0b52275a1f9c11b12ca0fcc43a835a84e30cc425f811b09fe472c13884fb0f260d6c45f83f289ff1b4c19887f923962592047d279011e25b220ec34d0952244489143bf883a0efc4b6441d829209aa1fbc41d15690a7691187450e4509ae4b3826b174630346058607155d09ae5d1826b053a259a135cc0d155e0fdc5b086dd1746046c05c833104aa259c1a59293121e132458885d706ca2fa4220826b09fa26cc1bf43f7981a2e8c1938967022a4a4c557429d981e0fdc1988c0c814b029414e43f7a07a2aba1f9c37f087e259a1dfcaf512cd0ed6391800086ff2fd44b1837f16be0ed45fd437f877e2ff41bf814917f10efe5fd80e3173e046c1ad94d717e50ed67d98b9e86ff02e45fb80e308922f920b1c64702c5049e09380ce80c7018c186c37f0d720d82177c6dd0e3a08c215dc6630cba0dfa15cc23517d608b2149c3f306c10a3e39b830c851b0a3413a41318262030a146c2930329060e80c83bf202d059627e814082c70bbc1de819a828f0594142931081ab219406a4131851e0a347bc40c39fde0b041488f308173216c09880b9097e1c643478011028e223436288850c3e167431d80c31121051e09880b90e32) (q (ReplayFast.packedGroup 6 0x184322803703fe00b40904037857a032415740278316067c0d881b50006009a016c1cb0c9a191400182fb078200ac010935328b100ae06380c90409006e00c801b021a4d9200dd6770035009e029819c803701245c689ab01b60036013800d08b200dc00d85550032470c5bf8b450bf6100c1c8839f0b8e008401595df005a015c0208a5b037e014401c811b07d10106020802c8057003401b91c3073e1554013801b005600b6300842e8057003401b91c3072200841cf84030aaa284c5bf8027003600640208a5b00aa00ac01682c28083180402040578042237c26980418782116a013c555006e0642006c03700361554020918d074e0e840068027009a100c1fe877300ab008400c842f07822dfc350884f08b6444c26984ab22ca11e40c5805500ae07b40f8830480af01bc14382a480ab0afc037830280a30bf415181f1060101169b280188083155401b8041080601440c8804480a3137c26c84e71669011601b80410002006c00c8051293a0112028c3950232045c3be91df0e462cec1294045acee0f2c8dc4041a38600de00d80450031006e00c84070036470c32488c68037442c2038019075e0eac8e1864b27e2010200cc0190016006c1d484592216101c02491c3055600dc46386470b56269c11840378aaa3df424c83af10ca05d200dc0090032152c00d8019001609fc14481230e69006e00c86470251006600583cf011204d400c847f063e006a00cc00b2cc6006200ec4d711b9006e2b8822c803359dc0044003800600241e7800b0092022400c81530036463c4209409096a30046a9401b8012002c9df80290c620fbc02f820d0256096c06787c903c5006600183cf001602240e280130ca208b40288019126602a200cc1c50016004c11685d101a618bc38e400b8256032410b40038c8a192c005824f0052006c1dc80930016093c0148631018e032400182cf05f20c1411180ab0e7a3224054820700321f342258435137a0bc43e280cb1381000e064800305a6086409240038192007400182f705f600b445b82070e9a02c40f2401d955a322402b844b0486270200dc00b049e0364010400b801218c4126810d001600848c7801b001a012400e864b0ee611f200ec02908220ec41e0801c8037463c9b7924d0035002e004824d021a00dc0059411017901163258468801701a44208045001600341cd80bb07564ee408e85ff0465011642096492362156400d4037801209340868037108201541d4956500890156420815d00aa111406380c5045d01564589648806f015401b864b0083066c063818e806f0024126810d00a600a401b8645033a06c405b4037801218c401b80411fa1015625a83d909324c2c8f3800907320e5c22c824d021a2854ab38fc11efa2194045886b02ea00241268055038e006c483804280ab59dc1264053859600540048053049e59dc0e34053802a015432580290c8a18c4126805301b30ee40698451087602a427e930313cd014e0298093843a097416c873d19121f341fc80b1045e081c0ed405380a60b3c17c873d01921f3c182874f043221dc181405380a6032417d8003025a0bdc143822480a7014c65587cd0f9e1d5c3a7876f10ee015e06380c900ae024c00c8204812714dc10c8207024a18a415f405785ea08641594055835e066c0d680c701920f04029818f039600640bf876f0eba1cccb43812d04e9010606380c90446082c10285370c520124ab381f2806f087416c80ff03b1007609082ae802b19340cd81ad0c9a190c16886310c9200a42de8923031e09ec13480c903960064a24808902fe0b0414f854303aa010c50c87f1006e0072009c123026a004c323854b2902005439a854b0c8e061a00ac0550511004e02a827f0026048c02a80150082015c05480a30512078c12591e880af015410a81e28083005402a80570012101c4144015802a01540498041079e078420388c70a2212341d58602802b015400880152216036200ac1350246042c09391a3025a509408480fb06c203042a980150e6e4c048ec806c824f124c22c83a907a100562a981350246468c128873709c60eb48ec91470e39004e00a810b0025036602580208027004c885802100aa012a009c05504fe005409a812d0246509400983d12312124c1d6825123460aec0848011066e0302009c01500aa50940098127039a04d40968123080e14442458555078a468c1a983a50d5a1c74436869b2afa0f5c41c40158126015413f8289002a024c1e781e124c2180a009c05504fe0a2406c8093029e004c25083d8829f024c00ac4b507520022009c09302aa56140058013002a354a083c86d115e1c8206cd42500aa027c09682a102120a1c0b74093a216002203ec635010101b6436871c80af509404983c7243a1b040b7812b032e027a02ac24f04410106020827c8097096c1dd82ec8083058c268402f82460242007c36706a2104a004c3d509a20082001c24f0406086473780031c66021410d8ebb0eb63ad42a0837d0b7e053c17d826d1cbe08e402a87d50eca1ca48bc80411b2a05e4017800f0096002471e80d9052209dc1c68ebd1d1e01b48f7829b02e1010610c82fb0d763af414282911d32041c71e400384ae18c410c875b04da397c10d8ebb1d6a15041018e6f0b7e0fd42f487d70fb61d848bc82b11b2a010402b82a700fa) (ReplayFast.packedGroup 6 0x1849fb8fc0838b12442508184835b0f7c00141a1824a00820cec0d32bc905de36e871c82d7195c00a414182da0052095d6150005044e03a8a6281fb429c328801481eb07e400140d790221e5497640bb899a02ea05fc16b002901de09581c480cf0f8c05f40038006075202dc64d04ad000e02d811300062be40d081130006079202dc0d701ea1a4c170806700b2016cacc93970339019e06b80f5002201dc07e8101007a21940898067049e112c20f89c7127e0b5427981d716e9019e07a801100ee03f4080803d10ca019c20f82e10226112c4e3838116e5019eb3c88a9039a019a07ec44b01ea05dc34980f3097e06b422880fd0202050426684a503fa10fc5b540fd820203f20d6c01110ca114403c4177802204041e1407788a201ea038c07700e213f406d413f81ca06b207ac17701e604fca9280e509f612e4aa3880b0d2e04241628361034603d209fc1130cfa042409f84630ce60cc411b82d712920d7454a41778226000c0bb40d783c2035a0bbcaf7029224a206bc44b01ad04fe5c381491285035e06b846302ee044c19883b503da052449f8943143650cc4a0843702f1035e225846302ee035c0898673066226241da87ed070e07b42ec8149027e24fa0f6cb711292286c04340d788c2035c3f4927d108d07862258113000607b449480f305c20784b0b80d70dda250a0f6c1d703da05dc0438455143600520f8c0d703c107b6089800316ea2bb45b980f305c2535cb0b897283cb0d745394113927610842258b4f03ae044a0f1c01502d6072a0f0c4bf21d9076e2fa8014834324ec001892882ff049425241779152003207ec4cf09c20502001c0fd0006537c07682cd2bb103f6198800280cb02a404c400383b6039425c952509f60a6c0088b81000601941b0940f0bf20c4403880f12c2d01960ed800302fe0a6ca928b8102120b94006800b036209341ac8118800705fc14d81db059a0044a928b8101ca12e44db943309f6116409193f729ee019408482e501fa003435280a901320494001813982720a4c32d850926bd000e0c58109034205dc1da8ba7000609ec9af406580220d841318601014a2e9c032417f83b613ec0ea95250cce05fc4a584f124ce11544a680b9817200520bfc34702fe075e05c8455002905fe14d836b02fe1d2c16681d683b70b340ed8b8903aa19ac94441db83aa115400a81db128605248e58b8701722e2a0edc29b03aa12a49449123275e0d543de80b90f4624ac4a441d596aa25145488b9109ea56ac9498377098613243c7925d06ae1baa0e6c0130251072e0fe8184838f093400a41c5824206120d7d0b9092906b627d8140821b07f421540e9809a061a070c11d03fa008205fc1fd084d0056070810d01d22a940d687b9017e4e248a5801516ad06b612a810d08a2112c8918bb304222f22086c10d035a2e540748b1b15c506b607081ad002b1a9c00a9222835b043428180e8833b51cc17f419b8ee60a520cbc12304a1064e2ec8246803b133400e416789fa059a0c7c4250845061e1dc83a680430f64010418587a200820c1c3d3004105e61c8802082eb0e540104171879200820b6c5ab004105ae2d3802082d3166c01041638b2600820afc393004105761cd8020829f167c01041318b4a0082095c5970041049e1e6802080e701cc010407980f20082092c3af004104861d68020823b12ec010411986de0b040c9826f0206067208bc3eb07c1043600a82c881d303a4312800081d3266c198895881c70ccc00640e181d2038412a8c7b0292266a070c71f04aa03840748bdb18fe0d3c8f980e308c213b4254939f0d4e3204ac386670fd2035c1d1837881c709545ed84f90d4e48443c88b951142038c3b8882881d3038438f82c917ba0b2412a84f127062d5c071816881c31c7c4ac82c91335036e080831081b318c439140d38b5a008205ac60d0169033e23d84ea802b00544798722802b1c7c12a80150e46189400882cd0d4e0b5414c80cf15c6270c56a84a908ce4fa433988b901ae2a4c071960504e22afa067c34b06ba31a425484ed117a4b8200ac72304aa189400a80d904aa038c067401585e61c7c12a8625002a28441a0832325120a64634401581e60b8434780d3172a1b74b0a83650c0a0b1c18d816d039a2b8c1a5801506f1034e12a8331019e19d407180d281b31894353815f01da03a45ca84f106624a2447f95271709034e5718a111525033e12a837318720cc433a8abe81970c8c66340c3898e00a205dc4db028102de4d482970042138426f8d27077611ba058c3bb07823792055d04f077a379a04dc3d50042026c1dd83c11be5026e1ea80211bea0ef484a409382d60032037c31d0776012c7da8fa080d346148c64061821a28640c2402d801a00b403083bd1fba07bc827406191c60032016c6590019009e0068027089e00b41de81f7209d015e192800c80ab030c098828c80a712f4010405188420cac5034045845a171c2e485230a36038419c84e8808308b4291851b045602a420380e10672484a01cd0211df241d404d9078806f08b43d28234805b386c1de9108804f0f041dd8e1703ee379200cc1831bbd00563c6876b0491003600680090032093c0d581bf03164d9432680150339006e3269364801b006c00680272cee08ca013c01b0032093c0c5800d005201143188a19004e)))) (q (q (ReplayFast.packedGroup 6 0x2a40388069049a1574027805b0112061c0728a0b26a2000c005832300a102260b681a080d715740278f7d00b61d6c0c4815310820264072952500f6582c05d820d01420154091806b10162e9c9ac80d5040200e4001850928fe1c7407740698aba013c7be805b0eb606240a9806910820264072952500f6582c05d820d014201540358723076a202c5d380d5011251fc01c40bb82a602ec188803926a22e9a034c55d009e3df402d875b0312054c054807100d2061c072952501760c44078935103620d645d392012a1d01a60a9875b015201c42ae804f1efa016c0bc8069043606c40da80f101ba068439540f193f60c42034c17902a61d6c05480710aba013c7be805b01f60c440788125022206e403440fb82f2054c3ad80710aba013c02d8189020603fc1f6909101f6072438f86ad2d3e142436c84e502ce21ba07fc723004503ee363920d0e3d01b6457806c81eb0d9400140ab815609f2058c505000502ae05880aa81df02241c740cd831e050a044c08901e9031e0a9877d0465031672c80c91ba5029614087d081130224826408582b2055c1b68003071e0214044c2eb05d240d2042c15902ae0db4001904d071d020e00a837308aa228a011c0231d1501f600d80a880b7014c25c81868083041401c886e8043128407d8020807701f4014403981e205fa003c01508a61104226810d006a010412b9365000e081c10c8083007200ec0d581bf00b63b747868287025a3b2a02dc6351dea08ec7754039802a11042268453021a00d4020936501060864103800704ae031c01c805b010a18d431b824120a9021671086391c39016e0d581bf048a380c16c82811b9d010600a844108a6043401a84550082031c01c8df90c6a37dc6878ac904823782020c0150882114c0868035089a115401d8f05019a32c465786351e06343c2a58eef1592182411d92df02aa15bc0d285b11daa062c06981ef11aa3bfc20388a510d6065a01dc035002a00ec31a86371e02001c78b403b806a005478c86391e0a001c78d4039806a0054229810d089a010401d805b01fa4284687808521320224a128fa7092e23540cc81090071022684c80151a6234cc0c580892386125c9098c708113089c46a8fa6810b005422684550882101c60f405b802a095cacb81bd000e0dec02d86391fca0a0486e405b9fd20a0486f403b82a200542298441089a00ec01e845500b602340428fc11352066a042c127213208347d388d5031632b4801818d021241e202dcd311a6640b411681a5200608e4564403b824e343c0038081213240b4042805b044e3e9c46a85490076062c1c58cad0f32400c3b08239014a074a02dc08113520c2a020c035002a114c2268455088218d431b805b00f6343c0868257284a010418e90290482020e0548ab880835094687810d195a47ec55c80a90082044a02dc10d00f6095c07e8ac9195a20aa01ac01508a61104226845501de022401a80c500b618d431b80831d7605447424083821a020c12b8e83192632542a585b110a22b22041c18b01063a0c093813103763a04115810f1c8d020e0c59365035208240e08e5f1cde159ca30405b818a0b4c7438257036606f472a82811d3900d600a80ef0112113401a8e371e0a095c9b281b30316070476e8f190c7214f478d842d0412235a01ac01501de022431a8637006a3c7478b8f030382016a01ac0150c6e114c0778089089a03fc12b8f01195e32c42a585b11dc600d40c881ea806b38b40938eff006a04d476a91c11dde1704041823b232104d646a818d0212163207fc18b01fe3c0409381bb02623bfc1158ed5021f064446a40ff831600549b281a9036608240e088d71db238cc07f8ee881df005401580c9018e161c7e8825726ca18d431b8e351c66086c0df8e29050238ba044c015012a03bc31a86370112031423a8d971b2a095c9b2821b037e362c1408d908113005431b8635089a36946c48dad1b56095c9b28209043606ac0c580891b3e368407fc23b021d02ce077863708a6043422a8631016636946d88dab033a095a077cd99018a36ba06fcbbd064e313a052ca9f064e2b3a04ac22f018a0762044cd8d018a368a02ac0f100a901ae9a8890100ab03bc052404788a609f200dc1cd025a04d4023805500364d94008864500d60224b3b802704f90226016844700be01240638fc101120cf2035c631049e062cacb81a9037a10f41b080c10866197c0a68095005201ac07f833c812b00f40448c551f820f8c30e805f1189006e00d804680ab011c3259364808f04d4091812d039a02540f08055008e010c2008e3f01bd01561278055036606c40a341e1812a048c09681cd049e011c02194c5149a03041a981bd075200b2023c12d049e06cc0d88047141e051e0a3800c812b04d4091812d039a093c00881e103ca011c507809483cb010c5d2805506de154c39b85c70b92037a0f0c24f039a07940f081cd049e166434881e700862dfc203802d0c7e06a42bc898083cf288c0f2c1e50ab602520f2c5a30086101c65c81bd0059078609a8123025a07340f084df09b2288c0218b35057622ca0f0c0a7026a048c09681cd049e12fc0f095971302209c02141e190fe2402016c02d04f90486090802083af18c49b241d5866a0cbc5e141cd811a079c28d8a23011a4d943f88a1914c2046c09a82ad09de) (q (ReplayFast.packedGroup 6 0x407e8915081d000e002805f0002026c0e2800301fa103c0b5822d00261c74383870300b206b40078109058d004e000811d030a127c3344003800a017c000809b02b600140c48151002213f400e805f00020fbc1188339082e0c740c781670802004c196811b23d2068c03b800280270bb4009809f0102062c0a5401d800a017c000809b021600740e58023087e021c4c24023800a017c000809b003a01ec08581cb026e042420c8bd4803b001402f80010136004408084cb024613f40258451087605f40d48c4e800b114c000802301fa001448a80050002008c07e802b0092115c0c990ab005e08b400e811b007e26ea017c0230002064c81580c3011e0c940e78aa88057000401180c3005e064c22090ab005607f40ea402f8046000407e89150009008e0028d0f000a0004203809b007a10240f581e1004603dc0378339082e0c7424b802b024a07f408786ff011601fc8f4402b8002061408e80d8804700140008407013600f4200840903f2007405b9212800b000405d80230456126c0ff863701e20012011c0bb09fa172c50c81ba800f00ac04a40018066001c8e6803308a6000401980d301b10006019803108aa008c0be8000804700cc22084550062000406f80a9000e029c0388031004600cc22991cd037a08cc100813102d213f41f1826b081a02140ac817502e2004415b886d03ca480443240238066114c22084550062019c5de8273189d001e0038033006200bc054845300f2008a017c12908aa05f2003c043006600bc2a5803b03da001a021c02f0066152c01d81ed017a114c135403b805e152c27e8033015201c41f88107008608ac005810d263603bc617840d099626cc26b803b020201741b44043808a010c0178033006202a410784fd022e158404b85870a0200fc059404589fa02a4021840d0066114c0934043833600c201dc6bf01b100be0448031005e02440cc850c805f00cc01880a3005e07a4105803a805f00c4019808f09fa08b422b89a9134e00bc220845300ae034c5e1812d04d61bfc4d94033806213f40218033028e0284054805f08160f940cc8415042900ce0218033008607ec03a81db2636080c4d483b702660504a12403389fa03fc0aa80a9122a00ca021c14d0302029c0b980a90466066c28640318086011401880a9002900c627e8043008a017c01881470362102c1f29663006d00c608d82310aa2024c1188031006605140aa4043808a05340c080a700fa0184021407d808a01f40a780a700e208140938011023d01f6022807d0a9e02a408d81e7027e03a2053d449036a093c07d407580ea076a049ca231372059203ec14d00fa103a022c093008a15a427e80a900e2046c06a815907c607bc0d2409388a609ac05e8006808b114c220804502ee024c0eb80a7122a00ea053c0a7128e019c0ea40a784d60752049c04502ee114c2078179287a075c04983690192251c74286351d0d011602280c7014e152c0e981e103ae1304232813c814f08cc5218090808b011400d835a808b006c2a581eb03c2065c0df84010812101c229811b014e02c40fb8045055a007410889a90926060a0bbc54b032102260548088821f18c42e2410d8c62043a00ac10d0029033e31880ce81ab18c406a40a18142005201fc631007d041e3188106819b033400a40c78c62031a041c631010500d63188034800f18c4003400382ee000a0a7c14f002907ee0fd801480c3018400a4219847a0052007c2e7001d05f6173817c827b04f4001411f823e005210bc28f0005085617382b880bf017c00a406380c60052108c3090005083614e800282e70b9c0b9407580ea00520c8c6310321082e17388a884131174001420789120052102c6830029080e1738574831f063c00a420185ce10e20ffc63118bd07e63188c7083ef0c6c00141e985ce07a20facd73000507ce31891c283bf00540ef800283df0fec00141ed8c62213a0f5c6310ef9045e173811683cf0f7400a401f803e000a0f2c6310c5507863188b7e83b3249400a41d38c622d120e8c8c90029073600a87450005072694780148383000c8ab8014837f18c453141bd85ce2bea0ddc6310d4106e633280028363301c00a41ab912600520d4c01510f6000a0d2d64d0005068e41b800283434cc400a419d800621cc00a419b85ce27220ccc2e710b9065e1ed8002831b1b7400141898bd600520c0c64d002905fe325801482df191400a416d8c7e00520b3c63d0029058e2d4801482b318c431341558ca600520a9c64f002905462f88014829b192400a41478c8e005208dc11b0005050e183800282770984001413584be000a096c6310e35036e318871e80f313f403980790022036a047c5e1011d01660d180590301044e63c833117ad0446132816f051608fa087c4d518962da2086c5f5011103fe0488229011103ee00582da81ab22ac361856903a211ec06a840e81e307d474340ef899e137420640898112103a06ac00b046502ee09d840e80ef047403b40a18c8e301c02f8089801608d2042cd030ad21bfc385808510d501c627e80a90bde4d3a02dc05b027d01ae0b1801480d3244c525406581ca13ecb0b805501e1016e024806480a31a4c34d871c809f113422a8c3506622ec2005c04f0aba054c7be806900d602a42fa800b10ca0c4409f80dd0e55002e0a9875b00d6) (ReplayFast.packedGroup 6 0xb8416a84a28007001c000800500060cc400740038002003c00280090596000ca4f800113f9000e00080130006001422c94332a4a13ec072880b0212038c00581390896114421f81fd12e100260098003165a00140068011286613ec07284b9101600241b040118cfa262c16b8236801b004c0018b2d000a004423084a927d219f445c800d046e06541ba82d7015a0b5438e81b911ea05840ce40138002000c05c8013089625f2009c00100260054001800524e2112c48d4015800a0cc4009c001001f000c225897a800700040028011001e02e4001833106460cbc08d8015002650cc3c9813f00b6015421f844b003a308a00ac00123e60062009c00500060cc400780b9002601a400a9137166d005619880ed059a4b245748001274227f2009c0010172004c21f89fd00020cc420e8ac3159e110c00a4013866231bc57488bd2bb9000e000800f017200140098003003631bc61f84a922465a9c3e18b4b0f2a005c23395eb0cce0e244fb87e900f607c200dd2a50009000e33a8003069e147c93794d70cce005c53d4003817200042258451087e25cc61280030ce62662009c0010026046c00784bf0172004400294332a4a13ec3c9813f0cce4fdc04c80bf003649b4225843f0042309400ec50703fa06ac2e7401b8002003c05c8005254a00662258c3e8027003c05c80051636004ca19952501ca199c40b801923e61e1c4fc825900160a4a00cc0b915d1004e00080051636003c05c8a5f15d200045c780cb059a297c05c88170ce6199c00b8b38801f003c00281490026000433a844b1581004e2258012801f0004002800f171e0cc445d850b0f861e540a48c6d117a5774572400d865e0034080800d003206dcb2c811080330424060400f8002004400284592866549427d80e5097226dc33393612ae2202c0a4800f0236085c09f923b011a4fdc0128fc1013201cc092800b02720192007cb1b102e2b92003c0070cce5494007915b002f03cc25f8c8103860b840b18181028e0bbc06880c0801f00143339525001e456c05c80170ce631e459f868b270e03b4166846d04f24b2a00bcc63166649bc632400f930e19cc4ca4007800e0004002800f0032264c056893112ea0044956801d06621e14284818d0236247c1a28dbd2a2e129c25984ad0bca20fc22c84fb01ca04fc00b8695101600e435240198046000495683310c0e243c59e400f800a003c0118b1b0032073407a81c1017a548a00cc001001e008c00d8477000a03cc0088e3b061e02d418b903d18a61ea416b828308d630cc6268387073a014c00c40238002201200dc0010972039427d943308b20014956880b0662006c0ec83610526046416e81090d3214240d7835e8037000407284b92a8e1a5c27d880b2a4a55c49b0943308b203cc00d800b06c20a4c16e81090a120d7c90d90b91bad006e0008473177600da007c00112ea003c4cb92ad09ee001448f801b00c613ec072880b0cfe495c07a401b800200144ba800f132e4ab427b833113260b5c11b823f05ba07041af92d1067e4352007c001255a00043788005132625d490194ec800f000400280b9000e26544ba8997066213dc94188030f2a02e44cb821f0009001e000801b017200140118027186a00ac191832f15ba001c18b801503be1ea41ce800f18c500ae002903d15b9009e0028023069e1b4c198860a804702e40028c790226000461b84f7240627fc56f401b800202e4002801d003602e49c28887167e0cc481e8a7c803b00044ca8975132e23f4498401b986e31e40898b4109ee4912002c01b12ae001405c801d270a2c1405c8bd717aa28b4407923d01da02e45eb938f15450076000801b000a222407982e1003a13ec07382070139007600d8957000a2f1c00e8aa310121d0c05c8bd717aa0d8c92a8487271d00760008bd50ce62ec42c7839d002a586a00dc0010036112c54e401b803a006c0578023089600045da8aff01722edc53b8bb88047000400e801b002203cc01184fb08962ed405c82e11772039c05a82071759008e225800112e62ed489180b90f720c5c5dc401d8292006a00cc507039607f40a7806b0342074400c4015897e005200dc0010569006693b8532802b03cc0fe8507017e000c070869305c246742e78d44800b00144ab4013800230ec0a4897a801f0b8407984bf0d2611640fa81c9070a03aa004c4730015001e6278c79016a2b72002c0012671000e08e81e28003003c002800300120054000816f03b603ec207821903ce02f40978103020203140528006801f000c00481db000a005407d8233000217440ab840f02be01e408f4001800600240ed8005002a03ec1198157081e00040a9807103ce143426e84d707ce003c0af806d0081003e001800903b6001400a80fb046614340cd84d709ba103c0f3804d142e00040a981c7025e04fc07c8187020a040c06e851d0426099c0a1805124090026002800908a600d413580bc8013114c004800500f1002600480030002002c02340098002114c0028009019e014c0904009800207f417140058152000e00181d700be093c0008009066a0184002802d015609f40cf802702da05fc00c8e2508a208ec56e40098006075c02f800100120016001824f0366018400d80cc80070074002805f0002000c19a804a8007001402f931b00061dcc001800500be))) (q (ReplayFast.packedGroup 3 0x11540768481176100160008003000a11542268c350002000c22a844d08a6077455e8bb10106002400381fd0d360634095820d01ea082400f86230c42047416f80d3027604d4299817b030a057401240098006000422a844d157a2ec4004834b12e900260018001089a115455e91cd001204ac02781148013000c000844d08aa2ec4003d51f12e90016001800108aa11345f8800500022ec41a68abc800b000c0008455089a2ec45f88c3501b60014619804f19ed0016001800103ba114c00280d300f60382002c0010006113422a8bb113be001458e92790692035a002c0010006113422a89df0002000c22684551762) (q (ReplayFast.packedGroup 1 0x4226800503e6001c9a68bb7066a00a2003c0030002001422a844d186a000400181f3034d00160018001089a11540028b1d12ea2af40018001089a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34716 : (runProg 6 (evenMask 217) (s34716,get4 s34716 0) p34716).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h40 h64 h76 h78 h80 h87 h90 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u104 := (R u40 Z2049 40)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34716 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3878,(R Z7508 u24 24),(R u1 Z3 1)⟩,⟨Z1115,(R Z5427 u87 87),Z1115,Z1115⟩,⟨Z1979,Z5803,Z1979,Z1979⟩,⟨(R Z2785 u126 126),Z6837,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4562 u96 96),(R Z7653 u24 24),(R u1 Z195 1)⟩,⟨(R u26 Z1318 26),(R Z5529 u87 87),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2221 43),(R Z5872 u126 126),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z6975 u24 24),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5212 u79 79) u96 96),(R Z7795 u64 64),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1499,(R Z5665 u96 96),Z1499,Z1499⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6410,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3241,(R Z7113 u24 24),Z3241,Z3241⟩⟩,⟨⟨(R Z983 u87 87),(R Z5294 u79 79),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5737,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2646,(R Z6698 u64 64),Z2646,Z2646⟩,⟨Z3589,Z7403,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4214 u79 79) u96 96),(R Z7568 u24 24),(R u65 Z31 65)⟩,⟨Z1137,Z5458,Z1137,Z1137⟩,⟨Z2038,Z5820,Z2038,Z2038⟩,⟨Z2827,Z6878,Z2827,Z2827⟩⟩,⟨⟨(R u78 Z281 78),Z4618,(R Z7679 u24 24),(R u78 Z281 78)⟩,⟨Z1371,(R (R Z5545 u87 87) u96 96),Z1371,Z1371⟩,⟨(R u107 Z2239 107),Z6088,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3067,(R Z7000 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R (R Z5231 u79 79) u87 87),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1519,Z5684,Z1519,Z1519⟩,⟨(R u113 Z2510 113),(R Z6458 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3315 u96 96) u112 112),Z7189,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z1017,(R (R Z5312 u79 79) u126 126),Z1017,Z1017⟩,⟨Z1778,(R Z5755 u96 96),Z1778,Z1778⟩,⟨Z2667,Z6734,Z2667,Z2667⟩,⟨Z3641,(R Z7427 u24 24),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4332 u96 96),Z7600,(R u65 Z64 65)⟩,⟨Z1164,(R Z5476 u112 112),Z1164,Z1164⟩,⟨(R u40 (R u8 Z2059 8) 40),(R Z5838 u112 112),(R u40 (R u8 Z2059 8) 40),(R u40 (R u8 Z2059 8) 40)⟩,⟨Z2871,Z6915,Z2871,Z2871⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4688 u126 126),Z7703,(R (R Z352 u79 79) u87 87)⟩,⟨Z1408,(R Z5563 u87 87),Z1408,Z1408⟩,⟨(R u45 Z2300 45),Z6182,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3096,Z7032,Z3096,Z3096⟩⟩,⟨⟨(R u78 Z722 78),(R Z5261 u79 79),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1575,(R Z5701 u112 112),Z1575,Z1575⟩,⟨(R u49 Z2528 49),Z6506,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3460,(R Z7228 u24 24),Z3460,Z3460⟩⟩,⟨⟨Z1034,(R (R Z5335 u87 87) u112 112),Z1034,Z1034⟩,⟨(R u40 Z1856 40),(R Z5771 u96 96),(R u40 Z1856 40),(R u40 Z1856 40)⟩,⟨(R u49 Z2694 49),(R Z6781 u24 24),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3763,Z7450,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4490,(R Z7633 u24 24),(R u65 Z127 65)⟩,⟨Z1293,Z5495,Z1293,Z1293⟩,⟨Z2155,(R Z5854 u112 112),Z2155,Z2155⟩,⟨(R u113 Z2934 113),(R Z6958 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z492 78),Z4728,(R Z7765 u64 64),(R u78 Z492 78)⟩,⟨(R u76 Z1449 76),(R Z5581 u87 87),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2324 109),Z6314,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3151 109),(R Z7081 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z922,(R Z5277 u79 79),Z922,Z922⟩,⟨Z1591,(R Z5720 u112 112),Z1591,Z1591⟩,⟨Z2575,Z6586,Z2575,Z2575⟩,⟨Z3517,Z7255,Z3517,Z3517⟩⟩,⟨⟨Z1078,Z5393,Z1078,Z1078⟩,⟨Z1913,(R Z5787 u96 96),Z1913,Z1913⟩,⟨Z2749,(R Z6806 u24 24),Z2749,Z2749⟩,⟨Z3818,(R Z7473 u64 64),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R Z7521 u64 64),(R u1 Z18 1)⟩,⟨Z1125,(R Z5444 u96 96),Z1125,Z1125⟩,⟨Z1989,(R Z5807 u112 112),Z1989,Z1989⟩,⟨Z2796,Z6851,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4570 u96 96) u112 112),(R Z7658 u24 24),(R u65 Z221 65)⟩,⟨(R u26 Z1322 26),(R Z5533 u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2226 107),Z5994,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3009 43),(R Z6980 u24 24),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5217 u79 79) u112 112),Z7823,(R u80 (R u76 Z608 76) 80)⟩,⟨Z1504,(R Z5669 u96 96),Z1504,Z1504⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6422,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3250,(R (R Z7117 u24 24) u64 64),Z3250,Z3250⟩⟩,⟨⟨(R Z988 u87 87),(R Z5299 u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1742,(R Z5741 u126 126),Z1742,Z1742⟩,⟨Z2651,Z6713,Z2651,Z2651⟩,⟨Z3596,Z7413,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4234 u79 79) u112 112),(R Z7573 u24 24),(R u1 Z36 1)⟩,⟨Z1141,(R Z5464 u96 96),Z1141,Z1141⟩,⟨(R Z2046 u104 104),Z5824,(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R Z2836 u87 87),Z6886,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z293 78),Z4652,(R Z7683 u24 24),(R u78 Z293 78)⟩,⟨Z1388,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1388,Z1388⟩,⟨(R u43 Z2243 43),Z6112,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3077 u64 64),Z7005,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),(R Z5247 u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u26 Z1524 26),(R Z5688 u112 112),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u113 Z2514 113),(R Z6474 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3322,Z7193,Z3322,Z3322⟩⟩,⟨⟨Z1021,(R Z5317 u96 96),Z1021,Z1021⟩,⟨Z1782,(R (R Z5759 u96 96) u126 126),Z1782,Z1782⟩,⟨Z2672,Z6739,Z2672,Z2672⟩,⟨Z3707,(R Z7432 u24 24),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4378 u87 87),(R Z7604 u64 64),(R u65 Z68 65)⟩,⟨(R Z1170 u24 24),Z5481,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 Z2063 40),Z5842,(R u40 Z2063 40),(R u40 Z2063 40)⟩,⟨Z2879,Z6935,Z2879,Z2879⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R Z4698 u112 112),(R Z7711 u64 64),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1412,(R (R Z5567 u87 87) u112 112),Z1412,Z1412⟩,⟨(R u45 Z2311 45),Z6200,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3101,Z7039,Z3101,Z3101⟩⟩,⟨⟨Z750,(R Z5265 u79 79),Z750,Z750⟩,⟨Z1579,Z5706,Z1579,Z1579⟩,⟨(R u49 Z2532 49),Z6528,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3465,(R Z7233 u24 24),Z3465,Z3465⟩⟩,⟨⟨Z1040,(R Z5368 u112 112),Z1040,Z1040⟩,⟨Z1877,(R Z5775 u96 96),Z1877,Z1877⟩,⟨(R u113 Z2713 113),Z6786,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3771,Z7454,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z141,(R Z4506 u126 126),(R Z7640 u24 24),Z141⟩,⟨(R Z1305 u90 90),(R Z5499 u112 112),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2178,(R Z5858 u126 126),Z2178,Z2178⟩,⟨(R u26 Z2953 26),Z6962,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z5194 u79 79) u87 87),Z7774,(R u78 Z503 78)⟩,⟨Z1467,(R (R Z5586 u87 87) u126 126),Z1467,Z1467⟩,⟨(R u109 Z2328 109),Z6336,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3180 u64 64),Z7090,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),(R Z5281 u79 79),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1620 u87 87) u96 96),Z5724,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2602 113),Z6594,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3525,Z7262,Z3525,Z3525⟩⟩,⟨⟨Z1093,(R Z5401 u126 126),Z1093,Z1093⟩,⟨(R u109 Z1930 109),(R Z5791 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2757,Z6814,Z2757,Z2757⟩,⟨Z3854,Z7483,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3886,Z7536,(R u65 Z22 65)⟩,⟨Z1129,Z5448,Z1129,Z1129⟩,⟨(R Z1993 u104 104),Z5811,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2810,(R Z6855 u64 64),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4582 u96 96) u126 126),(R Z7665 u24 24),(R u65 Z231 65)⟩,⟨(R u26 Z1326 26),(R (R Z5537 u87 87) u112 112),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2230 107),Z6050,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3033 107),Z6988,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u76 Z615 76),(R Z5221 u79 79),(R Z7832 u64 64),(R u76 Z615 76)⟩,⟨Z1509,(R Z5675 u112 112),Z1509,Z1509⟩,⟨(R u49 Z2495 49),Z6438,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3260,Z7140,Z3260,Z3260⟩⟩,⟨⟨Z993,(R (R Z5303 u79 79) u112 112),Z993,Z993⟩,⟨Z1768,(R (R Z5745 u112 112) u126 126),Z1768,Z1768⟩,⟨Z2659,Z6721,Z2659,Z2659⟩,⟨Z3616,Z7419,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4246 u79 79) u126 126),(R (R Z7577 u24 24) u64 64),(R u1 Z40 1)⟩,⟨Z1145,(R (R Z5468 u96 96) u112 112),Z1145,Z1145⟩,⟨(R u40 Z2051 40),(R Z5828 u112 112),(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2840,Z6892,Z2840,Z2840⟩⟩,⟨⟨(R u8 Z309 8),(R Z4668 u126 126),(R (R Z7687 u24 24) u64 64),(R u8 Z309 8)⟩,⟨Z1394,(R Z5555 u87 87),Z1394,Z1394⟩,⟨(R u43 Z2248 43),(R Z6124 u24 24),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3083,Z7011,Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z5253 u79 79) u112 112),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u26 Z1532 26),Z5692,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u113 Z2519 113),(R Z6482 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3351,(R Z7201 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z1026,Z5321,Z1026,Z1026⟩,⟨(R u107 Z1827 107),(R (R Z5763 u96 96) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2676,(R Z6747 u64 64),Z2676,Z2676⟩,⟨Z3733,Z7436,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4404 u87 87) u112 112),Z7614,Z88⟩,⟨(R (R Z1249 u87 87) u96 96),(R Z5486 u126 126),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,⟨(R u40 (R u8 Z2067 8) 40),(R Z5846 u112 112),(R u40 (R u8 Z2067 8) 40),(R u40 (R u8 Z2067 8) 40)⟩,⟨(R Z2889 u104 104),Z6941,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4704 u112 112) u126 126),Z7733,(R u65 Z446 65)⟩,⟨Z1418,(R Z5571 u87 87),Z1418,Z1418⟩,⟨(R u109 Z2315 109),(R Z6232 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,Z7068,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5269 u79 79) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1583,(R Z5710 u96 96),Z1583,Z1583⟩,⟨(R u113 Z2552 113),Z6536,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3491,(R (R Z7237 u24 24) u64 64),Z3491,Z3491⟩⟩,⟨⟨Z1045,(R Z5379 u96 96),Z1045,Z1045⟩,⟨(R Z1884 u104 104),(R (R Z5779 u96 96) u112 112),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u113 Z2720 113),Z6791,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3795,Z7459,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4526,(R Z7644 u24 24),(R u76 Z175 76)⟩,⟨(R u26 Z1310 26),(R Z5508 u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2201,(R (R Z5864 u112 112) u126 126),Z2201,Z2201⟩,⟨(R u26 Z2962 26),Z6967,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z5203 u79 79) u112 112),Z7780,(R u107 (R u76 Z547 76) 107)⟩,⟨Z1489,Z5657,Z1489,Z1489⟩,⟨(R u45 Z2332 45),(R Z6348 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3211,Z7098,Z3211,Z3211⟩⟩,⟨⟨Z957,(R Z5285 u79 79),Z957,Z957⟩,⟨(R (R Z1646 u16 16) u24 24),Z5729,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2613 113),Z6616,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3553,(R Z7271 u64 64),Z3553,Z3553⟩⟩,⟨⟨Z1101,(R Z5409 u112 112),Z1101,Z1101⟩,⟨(R u40 Z1944 40),Z5795,(R u40 Z1944 40),(R u40 Z1944 40)⟩,⟨Z2772,(R Z6820 u24 24),Z2772,Z2772⟩,⟨Z3861,(R Z7489 u24 24),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4198 u79 79) u87 87),(R Z7560 u64 64),(R u65 Z27 65)⟩,⟨Z1133,Z5453,Z1133,Z1133⟩,⟨(R u40 Z2006 40),Z5815,(R u40 Z2006 40),(R u40 Z2006 40)⟩,⟨Z2816,(R Z6868 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z239 65),Z4598,(R Z7670 u24 24),(R u65 Z239 65)⟩,⟨(R u26 Z1333 26),(R Z5541 u87 87),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨(R u107 Z2235 107),Z6066,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3042 107),Z6996,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5226 u79 79) u87 87),(R Z7851 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1515,Z5679,Z1515,Z1515⟩,⟨(R u113 Z2506 113),(R Z6448 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3295,Z7164,Z3295,Z3295⟩⟩,⟨⟨Z1004,(R Z5307 u79 79),Z1004,Z1004⟩,⟨Z1772,(R Z5750 u126 126),Z1772,Z1772⟩,⟨Z2663,Z6728,Z2663,Z2663⟩,⟨Z3632,(R Z7423 u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4258 u87 87),Z7593,(R u1 Z44 1)⟩,⟨Z1160,(R Z5472 u96 96),Z1160,Z1160⟩,⟨(R u40 Z2055 40),(R Z5833 u126 126),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u40 Z2852 40),(R Z6905 u24 24),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z4678,Z7695,(R (R Z348 u72 72) u79 79)⟩,⟨Z1399,(R Z5559 u87 87),Z1399,Z1399⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6160,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3091,(R Z7021 u64 64),Z3091,Z3091⟩⟩,⟨⟨(R u78 Z714 78),(R Z5257 u79 79),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),Z5697,(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u49 Z2524 49),(R (R Z6492 u24 24) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,Z7218,Z3375,Z3375⟩⟩,⟨⟨Z1030,(R Z5325 u126 126),Z1030,Z1030⟩,⟨Z1837,(R Z5767 u96 96),Z1837,Z1837⟩,⟨Z2680,Z6753,Z2680,Z2680⟩,⟨Z3758,(R Z7443 u64 64),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4470,Z7627,(R u65 Z117 65)⟩,⟨Z1254,Z5491,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5850 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2893,(R Z6945 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u26 Z469 26),Z4718,(R Z7740 u64 64),(R u26 Z469 26)⟩,⟨(R u26 Z1428 26),(R (R Z5577 u87 87) u112 112),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 Z2320 109),Z6306,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3143 109),Z7077,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5273 u79 79) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1587,(R Z5714 u96 96),Z1587,Z1587⟩,⟨(R u113 Z2556 113),Z6564,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3500,Z7246,Z3500,Z3500⟩⟩,⟨⟨Z1067,(R Z5385 u112 112),Z1067,Z1067⟩,⟨(R Z1888 u104 104),(R Z5783 u96 96),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨Z2734,Z6795,Z2734,Z2734⟩,⟨Z3811,Z7466,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4538,(R Z7649 u24 24),(R u76 Z182 76)⟩,⟨(R u26 Z1314 26),(R Z5525 u87 87),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2206,(R (R Z5868 u112 112) u126 126),Z2206,Z2206⟩,⟨(R Z2993 u126 126),(R Z6971 u24 24),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5207 u79 79),(R Z7790 u64 64),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1495,(R Z5661 u126 126),Z1495,Z1495⟩,⟨(R u109 Z2360 109),Z6368,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3236 u64 64),(R Z7108 u24 24),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z962,(R Z5289 u79 79),Z962,Z962⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5733 u112 112),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨Z2626,Z6646,Z2626,Z2626⟩,⟨Z3572,(R Z7292 u64 64),Z3572,Z3572⟩⟩,⟨⟨Z1105,(R Z5419 u87 87),Z1105,Z1105⟩,⟨(R u40 Z1959 40),Z5799,(R u40 Z1959 40),(R u40 Z1959 40)⟩,⟨(R Z2781 u126 126),(R Z6826 u24 24),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3868,(R Z7502 u24 24),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R Z7509 u24 24),(R u1 Z4 1)⟩,⟨Z1122,(R (R Z5429 u87 87) u126 126),Z1122,Z1122⟩,⟨Z1986,Z5804,Z1986,Z1986⟩,⟨(R Z2786 u126 126),Z6845,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4564 u96 96),(R Z7655 u24 24),(R u1 Z200 1)⟩,⟨(R u26 Z1319 26),(R (R Z5530 u87 87) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2222 43),Z5978,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2998 u90 90) u126 126),(R Z6977 u24 24),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z5213 u79 79),(R Z7796 u64 64),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1500,(R Z5666 u96 96),Z1500,Z1500⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6414,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3242,(R Z7114 u24 24),Z3242,Z3242⟩⟩,⟨⟨(R Z984 u87 87),(R Z5295 u79 79),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5738 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2648,(R Z6700 u64 64),Z2648,Z2648⟩,⟨Z3591,(R Z7410 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4218 u79 79),(R Z7569 u24 24),(R u65 Z32 65)⟩,⟨Z1138,Z5461,Z1138,Z1138⟩,⟨Z2041,(R Z5821 u126 126),Z2041,Z2041⟩,⟨Z2830,(R Z6880 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u78 Z282 78),(R Z4630 u112 112),(R Z7680 u24 24),(R u78 Z282 78)⟩,⟨Z1383,(R (R (R Z5546 u87 87) u96 96) u112 112),Z1383,Z1383⟩,⟨(R u107 Z2240 107),Z6094,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3073 u64 64),Z7001,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R (R Z5232 u79 79) u87 87),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u26 Z1520 26),(R Z5685 u126 126),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u113 Z2511 113),(R Z6460 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z7190 u24 24),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z1018,(R Z5313 u87 87),Z1018,Z1018⟩,⟨Z1779,(R (R Z5756 u96 96) u112 112),Z1779,Z1779⟩,⟨Z2669,Z6735,Z2669,Z2669⟩,⟨Z3670,(R Z7429 u24 24),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4346,Z7601,(R u65 Z65 65)⟩,⟨Z1166,Z5477,Z1166,Z1166⟩,⟨(R u40 Z2060 40),Z5839,(R u40 Z2060 40),(R u40 Z2060 40)⟩,⟨Z2873,(R Z6916 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z354 8),Z4690,(R Z7704 u64 64),(R u8 Z354 8)⟩,⟨Z1409,(R (R Z5564 u87 87) u126 126),Z1409,Z1409⟩,⟨(R u45 Z2301 45),(R Z6186 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3097,(R Z7033 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R Z747 u16 16),(R Z5262 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1576,(R Z5703 u126 126),Z1576,Z1576⟩,⟨(R u49 Z2529 49),Z6518,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3462,(R Z7229 u24 24),Z3462,Z3462⟩⟩,⟨⟨Z1037,(R Z5336 u87 87),Z1037,Z1037⟩,⟨Z1866,(R (R Z5772 u96 96) u126 126),Z1866,Z1866⟩,⟨(R u49 Z2700 49),Z6782,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3764,Z7451,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4492,(R Z7636 u24 24),(R u65 Z128 65)⟩,⟨(R Z1301 u90 90),Z5496,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2175,(R (R Z5855 u112 112) u126 126),Z2175,Z2175⟩,⟨(R u113 Z2937 113),(R Z6959 u24 24),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z4730 u126 126),(R Z7768 u64 64),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u76 Z1459 76),(R (R Z5582 u87 87) u126 126),(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2325 109),Z6316,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3153 u126 126),(R Z7083 u24 24),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R Z930 u90 90),(R Z5278 u79 79),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1592,Z5721,Z1592,Z1592⟩,⟨(R u49 Z2576 49),Z6588,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3519,(R Z7256 u64 64),Z3519,Z3519⟩⟩,⟨⟨(R Z1089 u87 87),(R Z5395 u126 126),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1918 109),(R (R Z5788 u96 96) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2750,Z6809,Z2750,Z2750⟩,⟨Z3821,Z7479,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,Z7531,(R u65 Z19 65)⟩,⟨Z1126,Z5445,Z1126,Z1126⟩,⟨(R Z1990 u104 104),(R Z5808 u112 112),(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2797,Z6852,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4572 u96 96) u112 112),(R (R Z7659 u24 24) u64 64),(R u65 Z225 65)⟩,⟨(R u26 Z1323 26),(R Z5534 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2227 107),(R Z6026 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3018 43),(R (R Z6981 u24 24) u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 (R u76 Z609 76) 80),(R Z5218 u79 79),(R Z7826 u64 64),(R u80 (R u76 Z609 76) 80)⟩,⟨Z1505,(R (R Z5670 u96 96) u126 126),Z1505,Z1505⟩,⟨(R (R Z2458 u16 16) u64 64),Z6430,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3252,(R Z7127 u64 64),Z3252,Z3252⟩⟩,⟨⟨Z989,(R Z5300 u79 79),Z989,Z989⟩,⟨Z1754,Z5742,Z1754,Z1754⟩,⟨Z2652,Z6716,Z2652,Z2652⟩,⟨Z3613,Z7414,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4236 u79 79) u112 112),(R Z7574 u24 24),(R u1 Z37 1)⟩,⟨Z1142,(R Z5465 u96 96),Z1142,Z1142⟩,⟨(R Z2047 u104 104),Z5825,(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R Z2837 u87 87),Z6888,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4656 u112 112),(R (R Z7684 u24 24) u64 64),(R Z296 u72 72)⟩,⟨Z1391,(R (R Z5550 u87 87) u96 96),Z1391,Z1391⟩,⟨(R u43 Z2244 43),Z6118,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3078 u64 64),Z7006,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z5248 u79 79) u96 96),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u26 Z1526 26),Z5689,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u113 Z2515 113),(R Z6476 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3324,Z7194,Z3324,Z3324⟩⟩,⟨⟨Z1022,Z5318,Z1022,Z1022⟩,⟨(R u107 Z1815 107),(R Z5760 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2673,Z6743,Z2673,Z2673⟩,⟨Z3708,(R (R Z7433 u24 24) u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4379 u87 87),Z7608,(R u65 Z69 65)⟩,⟨(R Z1173 u24 24),(R Z5483 u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u40 (R u8 Z2064 8) 40),(R Z5843 u112 112),(R u40 (R u8 Z2064 8) 40),(R u40 (R u8 Z2064 8) 40)⟩,⟨Z2881,Z6936,Z2881,Z2881⟩⟩,⟨⟨Z406,(R Z4700 u112 112),Z7716,Z406⟩,⟨Z1413,(R Z5568 u87 87),Z1413,Z1413⟩,⟨(R u45 Z2312 45),Z6206,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3102,Z7050,Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5266 u79 79) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1580,(R Z5707 u126 126),Z1580,Z1580⟩,⟨(R u113 Z2549 113),(R Z6530 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3467,(R Z7234 u24 24),Z3467,Z3467⟩⟩,⟨⟨Z1041,(R Z5374 u96 96),Z1041,Z1041⟩,⟨Z1878,(R Z5776 u96 96),Z1878,Z1878⟩,⟨(R u113 Z2714 113),Z6788,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3773,Z7456,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4510,(R Z7641 u24 24),(R u8 Z147 8)⟩,⟨Z1306,(R (R Z5501 u112 112) u126 126),Z1306,Z1306⟩,⟨Z2179,Z5859,Z2179,Z2179⟩,⟨(R u26 Z2956 26),Z6963,(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z512,(R Z5196 u79 79),(R Z7775 u64 64),Z512⟩,⟨Z1468,(R Z5653 u96 96),Z1468,Z1468⟩,⟨Z2329,Z6342,Z2329,Z2329⟩,⟨(R Z3181 u64 64),Z7091,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),(R Z5282 u79 79),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1621 u79 79) u96 96),Z5725,(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,⟨(R u113 Z2603 113),(R Z6597 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3536,Z7263,Z3536,Z3536⟩⟩,⟨⟨(R Z1094 u87 87),(R Z5403 u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 Z1931 109),Z5792,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2763,(R Z6817 u64 64),Z2763,Z2763⟩,⟨Z3858,Z7484,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4190 u79 79),(R Z7538 u64 64),(R u65 Z24 65)⟩,⟨Z1130,Z5450,Z1130,Z1130⟩,⟨Z1994,(R Z5812 u126 126),Z1994,Z1994⟩,⟨Z2811,Z6858,Z2811,Z2811⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4584 u96 96) u126 126),(R (R Z7666 u24 24) u64 64),(R u65 Z232 65)⟩,⟨(R u26 Z1327 26),(R Z5538 u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2232 107),(R Z6054 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3035 107),Z6990,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z618,(R (R Z5223 u79 79) u87 87),(R Z7847 u64 64),Z618⟩,⟨Z1510,Z5676,Z1510,Z1510⟩,⟨(R u49 Z2497 49),Z6440,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3261,Z7141,Z3261,Z3261⟩⟩,⟨⟨Z998,(R (R Z5304 u79 79) u112 112),Z998,Z998⟩,⟨Z1769,(R Z5746 u112 112),Z1769,Z1769⟩,⟨Z2660,Z6722,Z2660,Z2660⟩,⟨Z3618,Z7420,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4250 u79 79),Z7584,(R u1 Z41 1)⟩,⟨Z1146,(R Z5469 u96 96),Z1146,Z1146⟩,⟨(R u40 Z2052 40),(R Z5829 u112 112),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2841,Z6896,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z310 8),Z4672,Z7688,(R u8 Z310 8)⟩,⟨Z1395,(R Z5556 u87 87),Z1395,Z1395⟩,⟨(R u43 Z2250 43),Z6136,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3087,Z7012,Z3087,Z3087⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5254 u79 79),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1534,(R Z5693 u112 112),Z1534,Z1534⟩,⟨(R u113 Z2521 113),(R Z6484 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,Z7210,Z3357,Z3357⟩⟩,⟨⟨Z1027,(R Z5322 u112 112),Z1027,Z1027⟩,⟨(R u107 Z1828 107),(R Z5764 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2677,Z6749,Z2677,Z2677⟩,⟨Z3735,Z7440,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4406 u87 87),(R Z7617 u64 64),(R u1 Z91 1)⟩,⟨(R (R Z1250 u72 72) u87 87),Z5487,(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u40 (R u8 Z2068 8) 40),Z5847,(R u40 (R u8 Z2068 8) 40),(R u40 (R u8 Z2068 8) 40)⟩,⟨(R Z2890 u104 104),Z6942,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4706 u112 112),Z7737,(R u65 Z449 65)⟩,⟨Z1420,(R (R Z5572 u87 87) u112 112),Z1420,Z1420⟩,⟨(R u109 Z2316 109),Z6298,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 Z3108 45),Z7069,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5270 u79 79) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1584,(R Z5711 u96 96),Z1584,Z1584⟩,⟨(R u113 Z2553 113),Z6538,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3495,Z7238,Z3495,Z3495⟩⟩,⟨⟨Z1063,(R (R Z5380 u96 96) u126 126),Z1063,Z1063⟩,⟨(R Z1885 u104 104),(R (R Z5780 u96 96) u112 112),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u113 Z2725 113),(R Z6792 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3799,(R Z7460 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4530,(R Z7645 u24 24),(R u76 Z176 76)⟩,⟨(R u26 Z1311 26),(R Z5521 u87 87),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2202,(R Z5865 u112 112),Z2202,Z2202⟩,⟨(R u26 Z2965 26),Z6968,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z5204 u79 79),(R Z7781 u64 64),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1490,(R Z5658 u112 112),Z1490,Z1490⟩,⟨(R u45 Z2334 45),Z6350,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3232 u64 64),Z7102,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z958,(R Z5286 u79 79),Z958,Z958⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5730 u126 126),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2614 113),Z6620,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3559,(R Z7277 u64 64),Z3559,Z3559⟩⟩,⟨⟨Z1102,(R (R Z5410 u112 112) u126 126),Z1102,Z1102⟩,⟨Z1949,Z5796,Z1949,Z1949⟩,⟨Z2773,(R Z6822 u24 24),Z2773,Z2773⟩,⟨Z3863,Z7492,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4206 u79 79),(R Z7563 u64 64),(R u65 Z28 65)⟩,⟨Z1134,Z5455,Z1134,Z1134⟩,⟨Z2022,(R Z5816 u126 126),Z2022,Z2022⟩,⟨Z2818,Z6874,Z2818,Z2818⟩⟩,⟨⟨Z247,(R Z4604 u112 112),(R Z7671 u24 24),Z247⟩,⟨Z1360,(R (R Z5542 u87 87) u96 96),Z1360,Z1360⟩,⟨(R u107 Z2236 107),Z6068,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3044 107),Z6997,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5227 u79 79) u87 87),(R Z7852 u64 64),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1516,Z5681,Z1516,Z1516⟩,⟨(R u113 Z2507 113),(R Z6452 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3312 u96 96) u126 126),Z7167,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨Z1005,(R (R Z5308 u79 79) u126 126),Z1005,Z1005⟩,⟨Z1773,(R Z5752 u126 126),Z1773,Z1773⟩,⟨Z2664,(R Z6730 u64 64),Z2664,Z2664⟩,⟨Z3633,(R Z7424 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4274 u96 96),(R Z7596 u64 64),(R u1 Z45 1)⟩,⟨Z1161,Z5473,Z1161,Z1161⟩,⟨(R u40 (R u8 Z2056 8) 40),(R Z5835 u126 126),(R u40 (R u8 Z2056 8) 40),(R u40 (R u8 Z2056 8) 40)⟩,⟨Z2867,Z6908,Z2867,Z2867⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4682,(R Z7696 u64 64),(R (R Z349 u72 72) u87 87)⟩,⟨Z1403,(R Z5560 u87 87),Z1403,Z1403⟩,⟨(R u107 Z2276 107),Z6162,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3092,Z7027,Z3092,Z3092⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z5258 u79 79) u96 96),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1572,(R Z5698 u112 112),Z1572,Z1572⟩,⟨(R u49 Z2525 49),Z6494,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3378,Z7223,Z3378,Z3378⟩⟩,⟨⟨Z1031,Z5326,Z1031,Z1031⟩,⟨(R u40 Z1849 40),(R Z5768 u96 96),(R u40 Z1849 40),(R u40 Z1849 40)⟩,⟨Z2681,Z6755,Z2681,Z2681⟩,⟨Z3759,Z7444,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4474 u96 96),Z7628,(R u65 Z118 65)⟩,⟨(R u26 Z1255 26),(R Z5492 u126 126),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5851,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),(R Z6947 u24 24),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4722 u126 126),(R Z7747 u64 64),(R (R Z481 u12 12) u14 14)⟩,⟨Z1431,(R (R Z5578 u87 87) u112 112),Z1431,Z1431⟩,⟨(R u109 Z2321 109),Z6308,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3145 109),Z7078,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z883,(R (R Z5274 u79 79) u96 96),Z883,Z883⟩,⟨Z1588,(R (R Z5715 u96 96) u126 126),Z1588,Z1588⟩,⟨(R u113 Z2557 113),(R Z6568 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3501,(R Z7247 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z1068,Z5390,Z1068,Z1068⟩,⟨(R Z1889 u104 104),(R (R Z5784 u96 96) u126 126),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨Z2736,Z6797,Z2736,Z2736⟩,⟨Z3813,(R Z7467 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4542,(R Z7650 u24 24),(R u76 Z187 76)⟩,⟨(R u26 Z1315 26),(R Z5526 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2210 43),(R Z5869 u126 126),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z2994 u90 90) u126 126),(R Z6972 u24 24),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z5208 u79 79) u87 87),Z7791,(R u80 (R u76 Z596 76) 80)⟩,⟨Z1496,Z5662,Z1496,Z1496⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6402 u24 24),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3237,(R Z7109 u24 24),Z3237,Z3237⟩⟩,⟨⟨Z970,(R (R Z5290 u79 79) u126 126),Z970,Z970⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5734,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨Z2628,(R Z6650 u64 64),Z2628,Z2628⟩,⟨Z3574,Z7398,Z3574,Z3574⟩⟩,⟨⟨Z1112,(R Z5420 u87 87),Z1112,Z1112⟩,⟨Z1962,(R Z5800 u126 126),Z1962,Z1962⟩,⟨(R Z2782 u126 126),(R Z6827 u24 24),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3873,(R Z7503 u24 24),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R (R Z7511 u24 24) u64 64),(R u1 Z7 1)⟩,⟨Z1123,(R Z5430 u87 87),Z1123,Z1123⟩,⟨Z1987,(R Z5805 u126 126),Z1987,Z1987⟩,⟨Z2787,(R Z6847 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z206 1),(R Z4566 u96 96),(R Z7656 u24 24),(R u1 Z206 1)⟩,⟨(R u26 Z1320 26),(R Z5531 u87 87),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2223 43),(R Z5982 u24 24),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2999,(R Z6978 u24 24),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z604 76) 80),(R Z5214 u79 79),(R Z7814 u64 64),(R u80 (R u76 Z604 76) 80)⟩,⟨Z1501,(R (R Z5667 u96 96) u112 112),Z1501,Z1501⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6416,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3244,(R Z7115 u24 24),Z3244,Z3244⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z5296 u79 79) u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5739,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2649,(R Z6710 u64 64),Z2649,Z2649⟩,⟨Z3593,(R Z7411 u24 24),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4228 u79 79),(R Z7570 u24 24),(R u65 Z34 65)⟩,⟨Z1139,(R Z5462 u126 126),Z1139,Z1139⟩,⟨(R Z2043 u104 104),Z5822,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2834,(R Z6882 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z290 78),(R Z4632 u112 112),(R (R Z7681 u24 24) u64 64),(R u78 Z290 78)⟩,⟨Z1385,(R (R Z5547 u87 87) u96 96),Z1385,Z1385⟩,⟨(R u107 Z2241 107),(R Z6098 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3074 u64 64),Z7002,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R (R (R Z5233 u79 79) u87 87) u126 126),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1521,Z5686,Z1521,Z1521⟩,⟨(R u113 Z2512 113),(R Z6464 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3319,Z7191,Z3319,Z3319⟩⟩,⟨⟨Z1019,Z5315,Z1019,Z1019⟩,⟨Z1780,(R Z5757 u96 96),Z1780,Z1780⟩,⟨Z2670,(R Z6736 u24 24),Z2670,Z2670⟩,⟨Z3680,(R Z7430 u24 24),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4348,Z7602,(R u65 Z66 65)⟩,⟨Z1167,(R Z5479 u126 126),Z1167,Z1167⟩,⟨(R u40 Z2061 40),Z5840,(R u40 Z2061 40),(R u40 Z2061 40)⟩,⟨Z2875,Z6933,Z2875,Z2875⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),Z4692,Z7708,(R u40 (R u8 Z357 8) 40)⟩,⟨Z1410,(R Z5565 u87 87),Z1410,Z1410⟩,⟨(R u45 Z2309 45),Z6196,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3099,(R Z7036 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5263 u79 79) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1577,Z5704,Z1577,Z1577⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3463,(R Z7230 u24 24),Z3463,Z3463⟩⟩,⟨⟨Z1038,(R Z5363 u96 96),Z1038,Z1038⟩,⟨Z1867,(R Z5773 u96 96),Z1867,Z1867⟩,⟨(R u113 Z2708 113),Z6784,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3765,(R Z7452 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4494 u112 112),(R Z7638 u24 24),(R u65 Z130 65)⟩,⟨(R Z1302 u90 90),(R Z5497 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2176,(R Z5856 u112 112),Z2176,Z2176⟩,⟨Z2942,Z6960,Z2942,Z2942⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z4732 u126 126),Z7769,(R u78 (R u76 Z498 76) 78)⟩,⟨(R (R Z1461 u90 90) u96 96),(R (R Z5584 u87 87) u126 126),(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u109 Z2326 109),Z6320,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3176,Z7084,Z3176,Z3176⟩⟩,⟨⟨(R Z931 u90 90),(R Z5279 u79 79),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1611,Z5722,Z1611,Z1611⟩,⟨(R u49 Z2579 49),Z6590,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3521,Z7260,Z3521,Z3521⟩⟩,⟨⟨(R Z1090 u87 87),Z5396,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1924 109),Z5789,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2754,Z6811,Z2754,Z2754⟩,⟨Z3825,Z7480,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,Z7534,(R u65 Z20 65)⟩,⟨Z1127,Z5446,Z1127,Z1127⟩,⟨(R Z1991 u104 104),(R (R Z5809 u112 112) u126 126),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2807,Z6853,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z226 65),(R Z4574 u96 96),(R Z7662 u24 24),(R u65 Z226 65)⟩,⟨(R u26 Z1324 26),(R Z5535 u87 87),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u107 Z2228 107),Z6034,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3028 107),Z6983,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u80 (R u76 Z610 76) 80),(R Z5219 u79 79),Z7828,(R u80 (R u76 Z610 76) 80)⟩,⟨Z1506,(R Z5671 u96 96),Z1506,Z1506⟩,⟨(R u49 Z2490 49),Z6434,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3255,Z7134,Z3255,Z3255⟩⟩,⟨⟨Z991,(R (R Z5301 u79 79) u126 126),Z991,Z991⟩,⟨Z1755,(R Z5743 u112 112),Z1755,Z1755⟩,⟨Z2653,Z6718,Z2653,Z2653⟩,⟨Z3614,Z7415,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4238 u79 79),(R Z7575 u24 24),(R u1 Z38 1)⟩,⟨Z1143,(R Z5466 u96 96),Z1143,Z1143⟩,⟨Z2048,(R Z5826 u126 126),Z2048,Z2048⟩,⟨(R Z2838 u87 87),(R Z6889 u24 24),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z300,Z4664,(R Z7685 u24 24),Z300⟩,⟨Z1392,(R Z5551 u87 87),Z1392,Z1392⟩,⟨(R u43 Z2245 43),Z6120,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3079,Z7007,Z3079,Z3079⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5250 u79 79),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1528,Z5690,Z1528,Z1528⟩,⟨(R u113 Z2517 113),(R Z6478 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3325,Z7198,Z3325,Z3325⟩⟩,⟨⟨Z1024,Z5319,Z1024,Z1024⟩,⟨(R u107 Z1818 107),(R Z5761 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2674,Z6744,Z2674,Z2674⟩,⟨Z3713,Z7434,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4382 u87 87) u96 96),(R Z7611 u64 64),(R u65 Z70 65)⟩,⟨Z1240,Z5484,Z1240,Z1240⟩,⟨(R u40 (R u8 Z2065 8) 40),(R Z5844 u112 112),(R u40 (R u8 Z2065 8) 40),(R u40 (R u8 Z2065 8) 40)⟩,⟨Z2884,Z6937,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4702 u112 112) u126 126),(R Z7729 u64 64),(R u1 Z414 1)⟩,⟨(R u26 Z1414 26),(R Z5569 u87 87),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2313 109),Z6218,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3103,Z7051,Z3103,Z3103⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5267 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1581,(R Z5708 u96 96),Z1581,Z1581⟩,⟨(R u113 Z2550 113),(R Z6532 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3488,(R Z7235 u24 24),Z3488,Z3488⟩⟩,⟨⟨Z1042,(R Z5375 u96 96),Z1042,Z1042⟩,⟨Z1879,(R (R Z5777 u96 96) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2718 113),Z6789,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3793,Z7457,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4518,(R (R Z7642 u24 24) u64 64),(R u8 Z160 8)⟩,⟨(R u26 Z1308 26),(R Z5502 u112 112),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2180,(R Z5860 u126 126),Z2180,Z2180⟩,⟨Z2958,Z6964,Z2958,Z2958⟩⟩,⟨⟨(R u43 Z531 43),(R Z5199 u79 79),Z7777,(R u43 Z531 43)⟩,⟨Z1471,Z5655,Z1471,Z1471⟩,⟨(R u45 Z2330 45),Z6344,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3182 u64 64),(R Z7094 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z936,(R (R Z5283 u79 79) u126 126),Z936,Z936⟩,⟨(R (R (R Z1622 u79 79) u87 87) u96 96),Z5726,(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2604 113),(R Z6598 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3540,(R Z7264 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z1095,Z5405,Z1095,Z1095⟩,⟨Z1939,Z5793,Z1939,Z1939⟩,⟨Z2764,(R Z6818 u24 24),Z2764,Z2764⟩,⟨Z3859,(R Z7485 u64 64),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4194 u79 79),Z7541,(R u65 Z25 65)⟩,⟨Z1131,Z5451,Z1131,Z1131⟩,⟨(R Z1995 u104 104),Z5813,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2812,(R Z6862 u64 64),Z2812,Z2812⟩⟩,⟨⟨(R u65 Z233 65),(R Z4586 u96 96),(R Z7668 u24 24),(R u65 Z233 65)⟩,⟨(R u26 Z1329 26),(R Z5539 u87 87),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨(R u107 Z2233 107),(R Z6056 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),(R Z6991 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z5224 u79 79) u87 87),(R Z7848 u64 64),(R u45 Z634 45)⟩,⟨Z1513,Z5677,Z1513,Z1513⟩,⟨(R u49 Z2500 49),Z6442,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3262,(R Z7144 u64 64),Z3262,Z3262⟩⟩,⟨⟨Z999,(R (R (R Z5305 u79 79) u112 112) u126 126),Z999,Z999⟩,⟨Z1770,(R Z5748 u126 126),Z1770,Z1770⟩,⟨Z2661,Z6726,Z2661,Z2661⟩,⟨Z3619,Z7421,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4254,(R Z7587 u64 64),(R u1 Z42 1)⟩,⟨Z1147,(R Z5470 u96 96),Z1147,Z1147⟩,⟨(R u40 (R u8 Z2053 8) 40),(R (R Z5830 u112 112) u126 126),(R u40 (R u8 Z2053 8) 40),(R u40 (R u8 Z2053 8) 40)⟩,⟨(R u40 Z2843 40),Z6897,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z320,(R Z4675 u112 112),Z7689,Z320⟩,⟨Z1397,(R (R Z5557 u87 87) u126 126),Z1397,Z1397⟩,⟨(R u107 Z2270 107),Z6140,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3089,Z7017,Z3089,Z3089⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5255 u79 79),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u26 Z1537 26),Z5694,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨Z2522,(R Z6486 u24 24),Z2522,Z2522⟩,⟨Z3359,(R Z7214 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z1028,Z5323,Z1028,Z1028⟩,⟨(R u107 Z1830 107),(R Z5765 u96 96),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2678,Z6750,Z2678,Z2678⟩,⟨Z3739,Z7441,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4410 u87 87),Z7623,(R u1 Z100 1)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),Z5488,(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨(R u40 (R u8 Z2069 8) 40),(R Z5848 u126 126),(R u40 (R u8 Z2069 8) 40),(R u40 (R u8 Z2069 8) 40)⟩,⟨(R Z2891 u104 104),Z6943,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z455,(R Z4708 u112 112),Z7738,Z455⟩,⟨(R u26 Z1424 26),(R Z5573 u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2317 109),(R Z6302 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 Z3115 45),(R Z7070 u24 24),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5271 u79 79) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1585,(R (R Z5712 u96 96) u112 112),Z1585,Z1585⟩,⟨(R u113 Z2554 113),Z6540,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3496,Z7239,Z3496,Z3496⟩⟩,⟨⟨Z1064,Z5382,Z1064,Z1064⟩,⟨(R Z1886 u104 104),(R (R (R Z5781 u96 96) u112 112) u126 126),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u113 Z2726 113),Z6793,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3800,Z7463,Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z177,(R Z4534 u112 112),(R Z7647 u24 24),Z177⟩,⟨(R u26 Z1312 26),(R (R Z5522 u87 87) u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2203,(R (R Z5866 u112 112) u126 126),Z2203,Z2203⟩,⟨Z2975,Z6969,Z2975,Z2975⟩⟩,⟨⟨(R u107 Z554 107),(R Z5205 u79 79),Z7787,(R u107 Z554 107)⟩,⟨Z1493,Z5659,Z1493,Z1493⟩,⟨(R u45 Z2335 45),(R Z6356 u24 24),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3234 u64 64),Z7103,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z959,(R (R Z5287 u79 79) u112 112),Z959,Z959⟩,⟨(R (R Z1648 u16 16) u64 64),Z5731,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),Z6624,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3564,(R Z7286 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z1103,(R Z5411 u112 112),Z1103,Z1103⟩,⟨(R u40 Z1955 40),(R Z5797 u112 112),(R u40 Z1955 40),(R u40 Z1955 40)⟩,⟨Z2776,(R Z6824 u24 24),Z2776,Z2776⟩,⟨Z3864,Z7497,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4208 u79 79),(R Z7566 u64 64),(R u65 Z29 65)⟩,⟨Z1135,Z5456,Z1135,Z1135⟩,⟨Z2034,Z5817,Z2034,Z2034⟩,⟨Z2819,Z6875,Z2819,Z2819⟩⟩,⟨⟨(R u8 Z263 8),(R Z4614 u126 126),(R (R Z7672 u24 24) u64 64),(R u8 Z263 8)⟩,⟨Z1362,(R (R Z5543 u87 87) u96 96),Z1362,Z1362⟩,⟨(R u107 Z2237 107),Z6070,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3045 107),Z6998,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z5229 u79 79) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1517,(R Z5682 u112 112),Z1517,Z1517⟩,⟨(R u113 Z2508 113),(R Z6454 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z7169 u64 64),(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z1009,(R Z5309 u79 79),Z1009,Z1009⟩,⟨Z1774,(R Z5753 u96 96),Z1774,Z1774⟩,⟨Z2665,Z6731,Z2665,Z2665⟩,⟨Z3635,(R Z7425 u24 24),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4322,Z7597,(R u65 Z62 65)⟩,⟨Z1162,Z5474,Z1162,Z1162⟩,⟨(R u40 Z2057 40),Z5836,(R u40 Z2057 40),(R u40 Z2057 40)⟩,⟨Z2868,Z6912,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z4684,Z7701,(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1404,(R (R Z5561 u87 87) u112 112),Z1404,Z1404⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6174,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3093,Z7029,Z3093,Z3093⟩⟩,⟨⟨(R u78 Z716 78),(R Z5259 u79 79),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1573,(R Z5699 u112 112),Z1573,Z1573⟩,⟨(R u49 Z2526 49),Z6496,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3380,(R Z7226 u64 64),Z3380,Z3380⟩⟩,⟨⟨Z1032,(R Z5329 u87 87),Z1032,Z1032⟩,⟨(R u40 Z1850 40),(R (R Z5769 u96 96) u112 112),(R u40 Z1850 40),(R u40 Z1850 40)⟩,⟨(R u49 Z2682 49),Z6762,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3760,Z7445,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4486,(R Z7629 u64 64),(R u65 Z125 65)⟩,⟨Z1280,Z5493,Z1280,Z1280⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5852 u126 126),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),Z6950,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4724 u126 126),Z7760,(R u78 (R u76 Z486 76) 78)⟩,⟨(R u76 Z1447 76),(R (R (R Z5579 u87 87) u112 112) u126 126),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2322 109),Z6310,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3147 109),Z7079,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u26 Z894 26),(R (R (R Z5275 u79 79) u96 96) u126 126),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1589,(R Z5716 u96 96),Z1589,Z1589⟩,⟨(R u113 Z2558 113),Z6570,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3505,Z7248,Z3505,Z3505⟩⟩,⟨⟨Z1076,Z5391,Z1076,Z1076⟩,⟨Z1890,(R Z5785 u96 96),Z1890,Z1890⟩,⟨Z2743,Z6798,Z2743,Z2743⟩,⟨Z3816,Z7469,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4546 u126 126),(R (R Z7651 u24 24) u64 64),(R Z190 u72 72)⟩,⟨(R u26 Z1316 26),(R (R Z5527 u87 87) u112 112),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u43 Z2213 43),Z5870,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2995 u90 90) u126 126),(R Z6973 u24 24),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z5210 u79 79),Z7792,(R u80 (R u76 Z597 76) 80)⟩,⟨Z1497,(R Z5663 u96 96),Z1497,Z1497⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6404 u24 24),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3238,(R Z7110 u24 24),Z3238,Z3238⟩⟩,⟨⟨Z971,(R Z5291 u79 79),Z971,Z971⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5735,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2637,(R Z6686 u64 64),Z2637,Z2637⟩,⟨Z3575,(R Z7399 u24 24),Z3575,Z3575⟩⟩,⟨⟨Z1113,(R Z5425 u87 87),Z1113,Z1113⟩,⟨Z1975,Z5801,Z1975,Z1975⟩,⟨Z2783,(R (R Z6828 u24 24) u64 64),Z2783,Z2783⟩,⟨Z3874,(R Z7504 u24 24),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3881,Z7517,(R u1 Z8 1)⟩,⟨Z1124,Z5443,Z1124,Z1124⟩,⟨Z1988,Z5806,Z1988,Z1988⟩,⟨Z2795,Z6849,Z2795,Z2795⟩⟩,⟨⟨(R u1 Z213 1),(R Z4568 u96 96),(R Z7657 u24 24),(R u1 Z213 1)⟩,⟨(R u26 Z1321 26),(R (R Z5532 u87 87) u96 96),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2224 43),(R Z5984 u24 24),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3005 43),(R Z6979 u24 24),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u76 Z605 76),(R Z5216 u79 79),(R Z7817 u64 64),(R u76 Z605 76)⟩,⟨Z1503,(R Z5668 u96 96),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6420,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3246,(R Z7116 u24 24),Z3246,Z3246⟩⟩,⟨⟨Z986,(R (R Z5298 u79 79) u112 112),Z986,Z986⟩,⟨Z1731,Z5740,Z1731,Z1731⟩,⟨Z2650,(R Z6712 u64 64),Z2650,Z2650⟩,⟨Z3595,Z7412,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,(R Z4230 u79 79),(R Z7571 u24 24),Z35⟩,⟨Z1140,Z5463,Z1140,Z1140⟩,⟨(R Z2044 u104 104),(R Z5823 u112 112),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2835 u87 87),(R Z6883 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4642 u126 126),(R Z7682 u24 24),(R u78 Z291 78)⟩,⟨Z1387,(R (R Z5548 u87 87) u96 96),Z1387,Z1387⟩,⟨Z2242,(R Z6100 u64 64),Z2242,Z2242⟩,⟨(R Z3075 u64 64),Z7004,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z5234 u79 79) u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1523,Z5687,Z1523,Z1523⟩,⟨(R u113 Z2513 113),(R Z6466 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3321,Z7192,Z3321,Z3321⟩⟩,⟨⟨Z1020,Z5316,Z1020,Z1020⟩,⟨Z1781,(R Z5758 u96 96),Z1781,Z1781⟩,⟨Z2671,Z6737,Z2671,Z2671⟩,⟨Z3684,(R Z7431 u24 24),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4358,Z7603,(R u65 Z67 65)⟩,⟨Z1168,Z5480,Z1168,Z1168⟩,⟨(R u40 (R u8 Z2062 8) 40),(R Z5841 u126 126),(R u40 (R u8 Z2062 8) 40),(R u40 (R u8 Z2062 8) 40)⟩,⟨Z2877,(R Z6934 u24 24),Z2877,Z2877⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z4696 u112 112),Z7710,(R u40 (R u8 Z360 8) 40)⟩,⟨Z1411,(R Z5566 u87 87),Z1411,Z1411⟩,⟨(R u45 Z2310 45),Z6198,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3100,Z7038,Z3100,Z3100⟩⟩,⟨⟨(R Z749 u16 16),(R Z5264 u79 79),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,(R Z5705 u126 126),Z1578,Z1578⟩,⟨(R u49 Z2531 49),Z6526,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3464,(R Z7231 u24 24),Z3464,Z3464⟩⟩,⟨⟨Z1039,Z5365,Z1039,Z1039⟩,⟨Z1873,(R (R Z5774 u96 96) u112 112),Z1873,Z1873⟩,⟨(R u113 Z2712 113),Z6785,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3767,Z7453,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z139,Z4498,(R Z7639 u24 24),Z139⟩,⟨(R Z1304 u90 90),Z5498,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2177,Z5857,Z2177,Z2177⟩,⟨Z2946,Z6961,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z500 76),(R Z5193 u79 79),Z7772,(R u76 Z500 76)⟩,⟨Z1466,(R Z5585 u87 87),Z1466,Z1466⟩,⟨(R u109 Z2327 109),Z6334,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3179 u64 64),Z7086,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z932,(R (R Z5280 u79 79) u112 112),Z932,Z932⟩,⟨(R (R (R Z1619 u79 79) u87 87) u96 96),(R Z5723 u126 126),(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u49 Z2588 49),Z6592,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3524,Z7261,Z3524,Z3524⟩⟩,⟨⟨(R Z1091 u87 87),(R Z5398 u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1925 109),Z5790,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2756,Z6813,Z2756,Z2756⟩,⟨Z3830,(R Z7482 u64 64),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,Z7535,(R u65 Z21 65)⟩,⟨Z1128,Z5447,Z1128,Z1128⟩,⟨(R Z1992 u104 104),(R Z5810 u112 112),(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2808,Z6854,Z2808,Z2808⟩⟩,⟨⟨(R u65 Z227 65),(R Z4578 u96 96),(R Z7663 u24 24),(R u65 Z227 65)⟩,⟨(R u26 Z1325 26),(R Z5536 u87 87),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2229 107),Z6044,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3031 107),Z6987,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z5220 u79 79) u126 126),(R Z7831 u64 64),(R u76 Z611 76)⟩,⟨Z1507,Z5674,Z1507,Z1507⟩,⟨(R u49 Z2491 49),Z6436,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3258,Z7135,Z3258,Z3258⟩⟩,⟨⟨Z992,(R Z5302 u79 79),Z992,Z992⟩,⟨Z1756,(R Z5744 u112 112),Z1756,Z1756⟩,⟨Z2654,(R Z6719 u24 24),Z2654,Z2654⟩,⟨Z3615,Z7418,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4242 u79 79),(R Z7576 u24 24),(R u1 Z39 1)⟩,⟨Z1144,(R Z5467 u96 96),Z1144,Z1144⟩,⟨(R u40 Z2050 40),Z5827,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z2839 u87 87),Z6891,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4666 u126 126),(R (R Z7686 u24 24) u64 64),(R u8 Z308 8)⟩,⟨Z1393,(R (R Z5554 u87 87) u112 112),Z1393,Z1393⟩,⟨(R u43 Z2247 43),(R Z6122 u24 24),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3080,(R Z7008 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5252 u79 79),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u26 Z1530 26),(R Z5691 u126 126),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u113 Z2518 113),(R Z6480 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3328,Z7200,Z3328,Z3328⟩⟩,⟨⟨Z1025,Z5320,Z1025,Z1025⟩,⟨(R u107 Z1819 107),(R Z5762 u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2675,Z6745,Z2675,Z2675⟩,⟨Z3715,Z7435,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4402 u87 87) u112 112),Z7613,(R u65 Z71 65)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),Z5485,(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨(R u40 Z2066 40),(R (R Z5845 u112 112) u126 126),(R u40 Z2066 40),(R u40 Z2066 40)⟩,⟨(R Z2887 u104 104),Z6938,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4703 u112 112) u126 126),(R Z7732 u64 64),(R u65 Z440 65)⟩,⟨(R u26 Z1417 26),(R (R Z5570 u87 87) u126 126),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u109 Z2314 109),(R Z6230 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3104,(R Z7052 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5268 u79 79) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1582,(R Z5709 u96 96),Z1582,Z1582⟩,⟨(R u113 Z2551 113),Z6534,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3489,(R Z7236 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z1044,(R (R Z5377 u96 96) u112 112),Z1044,Z1044⟩,⟨Z1883,(R Z5778 u96 96),Z1883,Z1883⟩,⟨(R u113 Z2719 113),Z6790,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3794,Z7458,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4522,(R Z7643 u24 24),(R Z165 u12 12)⟩,⟨(R u26 Z1309 26),Z5507,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2195,(R Z5862 u126 126),Z2195,Z2195⟩,⟨(R u26 Z2959 26),Z6966,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z5201 u79 79),Z7778,(R u107 (R u76 Z542 76) 107)⟩,⟨Z1477,Z5656,Z1477,Z1477⟩,⟨(R u45 Z2331 45),(R Z6346 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3184 u64 64),(R Z7095 u24 24),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z941,(R Z5284 u79 79),Z941,Z941⟩,⟨(R (R (R Z1623 u79 79) u87 87) u96 96),(R Z5727 u112 112),(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2605 113),(R Z6600 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3543,Z7270,Z3543,Z3543⟩⟩,⟨⟨Z1100,(R Z5408 u112 112),Z1100,Z1100⟩,⟨Z1943,(R Z5794 u126 126),Z1943,Z1943⟩,⟨Z2770,(R Z6819 u24 24),Z2770,Z2770⟩,⟨Z3860,(R Z7488 u64 64),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4196 u79 79),(R Z7551 u64 64),(R u65 Z26 65)⟩,⟨Z1132,(R Z5452 u126 126),Z1132,Z1132⟩,⟨Z1996,(R Z5814 u126 126),Z1996,Z1996⟩,⟨Z2815,Z6865,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z237 65),(R Z4588 u96 96),(R Z7669 u24 24),(R u65 Z237 65)⟩,⟨(R u26 Z1330 26),(R (R Z5540 u87 87) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨(R u107 Z2234 107),Z6058,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3041 107),Z6992,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (R Z5225 u79 79) u87 87) u96 96),(R Z7850 u64 64),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1514,(R Z5678 u126 126),Z1514,Z1514⟩,⟨(R u49 Z2505 49),(R Z6446 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,Z7163,Z3263,Z3263⟩⟩,⟨⟨Z1003,(R (R Z5306 u79 79) u112 112),Z1003,Z1003⟩,⟨Z1771,Z5749,Z1771,Z1771⟩,⟨Z2662,Z6727,Z2662,Z2662⟩,⟨Z3620,(R Z7422 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4256,Z7588,(R u1 Z43 1)⟩,⟨Z1159,(R (R Z5471 u96 96) u126 126),Z1159,Z1159⟩,⟨(R u40 Z2054 40),(R Z5831 u112 112),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u40 Z2846 40),Z6898,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z4676 u112 112),Z7694,(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1398,(R Z5558 u87 87),Z1398,Z1398⟩,⟨(R u107 Z2271 107),Z6156,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3090,Z7020,Z3090,Z3090⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R (R Z5256 u79 79) u126 126),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u78 Z1553 78),(R Z5696 u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2523 49),(R (R Z6490 u24 24) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3372,(R Z7215 u24 24),Z3372,Z3372⟩⟩,⟨⟨Z1029,Z5324,Z1029,Z1029⟩,⟨Z1833,(R (R Z5766 u96 96) u126 126),Z1833,Z1833⟩,⟨Z2679,(R Z6752 u24 24),Z2679,Z2679⟩,⟨Z3756,Z7442,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4418 u87 87),(R Z7626 u64 64),(R u65 Z115 65)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R Z5489 u112 112),(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5849,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2892 u104 104),Z6944,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z459,(R Z4714 u126 126),Z7739,Z459⟩,⟨(R u26 Z1426 26),(R (R Z5575 u87 87) u126 126),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 Z2319 109),(R Z6304 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3121 45),Z7073,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5272 u79 79) u96 96) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1586,(R Z5713 u96 96),Z1586,Z1586⟩,⟨(R u113 Z2555 113),Z6562,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3498,Z7240,Z3498,Z3498⟩⟩,⟨⟨Z1065,Z5384,Z1065,Z1065⟩,⟨Z1887,(R (R Z5782 u96 96) u112 112),Z1887,Z1887⟩,⟨Z2731,(R Z6794 u24 24),Z2731,Z2731⟩,⟨Z3810,Z7464,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4536 u112 112),(R Z7648 u24 24),(R u76 Z181 76)⟩,⟨(R u26 Z1313 26),(R Z5524 u87 87),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2204,(R Z5867 u112 112),Z2204,Z2204⟩,⟨Z2986,(R Z6970 u64 64),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z5206 u79 79) u126 126),Z7788,(R u107 Z558 107)⟩,⟨Z1494,Z5660,Z1494,Z1494⟩,⟨(R u45 Z2337 45),Z6366,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3235 u64 64),Z7104,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z960,(R Z5288 u79 79),Z960,Z960⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5732,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2617 113),(R Z6628 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3566,(R Z7289 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z1104,(R Z5417 u126 126),Z1104,Z1104⟩,⟨(R u40 Z1956 40),Z5798,(R u40 Z1956 40),(R u40 Z1956 40)⟩,⟨Z2779,(R Z6825 u24 24),Z2779,Z2779⟩,⟨Z3866,(R Z7500 u64 64),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4210 u79 79),(R Z7567 u24 24),(R u65 Z30 65)⟩,⟨Z1136,Z5457,Z1136,Z1136⟩,⟨Z2035,(R Z5818 u112 112),Z2035,Z2035⟩,⟨Z2821,(R Z6877 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R Z272 u14 14),(R Z4616 u126 126),(R Z7678 u24 24),(R Z272 u14 14)⟩,⟨Z1365,(R (R Z5544 u87 87) u96 96),Z1365,Z1365⟩,⟨(R u107 Z2238 107),Z6072,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3052,Z6999,Z3052,Z3052⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5230 u79 79) u87 87) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1518,Z5683,Z1518,Z1518⟩,⟨(R u113 Z2509 113),(R Z6456 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z7172 u64 64),(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩,⟨⟨Z1016,(R (R Z5310 u79 79) u126 126),Z1016,Z1016⟩,⟨Z1775,(R Z5754 u96 96),Z1775,Z1775⟩,⟨Z2666,Z6733,Z2666,Z2666⟩,⟨Z3639,(R Z7426 u24 24),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4330 u96 96),Z7598,(R u65 Z63 65)⟩,⟨Z1163,Z5475,Z1163,Z1163⟩,⟨(R u40 (R u8 Z2058 8) 40),(R Z5837 u126 126),(R u40 (R u8 Z2058 8) 40),(R u40 (R u8 Z2058 8) 40)⟩,⟨Z2870,Z6913,Z2870,Z2870⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R Z4686 u126 126),Z7702,(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1407,(R Z5562 u87 87),Z1407,Z1407⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6176,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3095,(R Z7030 u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u78 Z717 78),(R Z5260 u79 79),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1574,(R (R Z5700 u112 112) u126 126),Z1574,Z1574⟩,⟨(R u49 Z2527 49),Z6498,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3412,(R Z7227 u24 24),Z3412,Z3412⟩⟩,⟨⟨Z1033,(R Z5333 u87 87),Z1033,Z1033⟩,⟨Z1853,(R Z5770 u96 96),Z1853,Z1853⟩,⟨(R u49 Z2688 49),Z6780,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3762,Z7449,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4488,(R Z7632 u64 64),(R u65 Z126 65)⟩,⟨Z1292,(R Z5494 u112 112),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5853 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),Z6954,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4726,Z7763,(R u76 Z489 76)⟩,⟨Z1448,(R (R Z5580 u87 87) u112 112),Z1448,Z1448⟩,⟨(R u109 Z2323 109),Z6312,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3150 109),Z7080,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z906,(R (R Z5276 u79 79) u96 96),Z906,Z906⟩,⟨Z1590,Z5718,Z1590,Z1590⟩,⟨Z2574,Z6572,Z2574,Z2574⟩,⟨Z3506,Z7249,Z3506,Z3506⟩⟩,⟨⟨Z1077,(R Z5392 u112 112),Z1077,Z1077⟩,⟨(R u45 Z1892 45),(R (R Z5786 u96 96) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2748,(R Z6805 u64 64),Z2748,Z2748⟩,⟨Z3817,Z7472,Z3817,Z3817⟩⟩⟩,⟨⟨⟨Z194,Z4550,(R Z7652 u24 24),Z194⟩,⟨(R u26 Z1317 26),(R Z5528 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2214 43),(R Z5871 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2996 u90 90),(R Z6974 u24 24),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u76 Z599 76),(R Z5211 u79 79),(R Z7793 u64 64),(R u76 Z599 76)⟩,⟨Z1498,(R Z5664 u96 96),Z1498,Z1498⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6406,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3239,(R Z7111 u24 24),Z3239,Z3239⟩⟩,⟨⟨Z972,(R (R Z5293 u79 79) u112 112),Z972,Z972⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5736 u126 126),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2643,Z6694,Z2643,Z2643⟩,⟨Z3578,Z7402,Z3578,Z3578⟩⟩,⟨⟨Z1114,(R (R Z5426 u87 87) u112 112),Z1114,Z1114⟩,⟨Z1976,(R Z5802 u112 112),Z1976,Z1976⟩,⟨(R Z2784 u126 126),Z6834,(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3875,(R Z7507 u24 24),Z3875,Z3875⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34716 ok34716)
