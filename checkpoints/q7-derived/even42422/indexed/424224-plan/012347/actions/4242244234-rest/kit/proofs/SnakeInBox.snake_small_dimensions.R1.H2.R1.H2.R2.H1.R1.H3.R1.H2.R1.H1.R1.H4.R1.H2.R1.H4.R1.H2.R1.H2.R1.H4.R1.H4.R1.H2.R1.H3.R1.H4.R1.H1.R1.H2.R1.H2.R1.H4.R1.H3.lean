import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s26182 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 51199006) (lf 3589) (lf 3589)) (node (lf 14910510631) (lf 32257925166) (lf 14910510631) (lf 14910510631)) (node (lf 22274792260612) (lf 6203739358644244) (lf 22274792260612) (lf 22274792260612)) (node (lf 34288819919) (lf 8319482677219408) (lf 34288819919) (lf 34288819919))) (node (node (lf 46472841) (lf 12802238994456) (lf 46472841) (lf 46472841)) (node (lf 16654588003474) (lf 8952250549977160) (lf 16654588003474) (lf 16654588003474)) (node (lf 15192072781) (lf 6626778608066596) (lf 15192072781) (lf 15192072781)) (lf 66973427)) (node (node (lf 16530959) (lf 24469072926) (lf 16530959) (lf 16530959)) (node (lf 25818393768) (lf 14524550246442) (lf 25818393768) (lf 25818393768)) (node (lf 6237280849675981850) (lf 8175715893671974) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 201993)) (node (node (lf 14103628297) (lf 15416541862956) (lf 14103628297) (lf 14103628297)) (node (lf 25954186927) (lf 7330049980126216) (lf 25954186927) (lf 25954186927)) (node (lf 62771943) (lf 8317004481071152) (lf 62771943) (lf 62771943)) (lf 212301))) (node (node (node (lf 37556871) (lf 42768428) (lf 37556871) (lf 37556871)) (node (lf 25681548967) (lf 34139077686) (lf 25681548967) (lf 25681548967)) (node (lf 14112033289) (lf 9018901463585812) (lf 14112033289) (lf 14112033289)) (lf 15195757105)) (node (node (lf 28494080658) (lf 7049676660438040) (lf 28494080658) (lf 28494080658)) (node (lf 14961173) (lf 34145369166) (lf 14961173) (lf 14961173)) (node (lf 109267) (lf 6908803342692388) (lf 109267) (lf 109267)) (lf 66109)) (node (node (lf 18979) (lf 41457694) (lf 18979) (lf 18979)) (node (lf 33738816187) (lf 15349722413104) (lf 33738816187) (lf 33738816187)) (node (lf 59095765) (lf 8315629286219818) (lf 59095765) (lf 59095765)) (lf 203041)) (node (node (lf 23800924809) (lf 15420836846636) (lf 23800924809) (lf 23800924809)) (node (lf 34275684015) (lf 6697968228399112) (lf 34275684015) (lf 34275684015)) (node (lf 32407669417) (lf 8386823738390578) (lf 32407669417) (lf 32407669417)) (lf 207763))) (node (node (node (lf 9293627408781828) (lf 15419385626688) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 6589012521) (lf 26893914176) (lf 6589012521) (lf 6589012521)) (node (lf 8177644761352328) (lf 9019863536267284) (lf 8177644761352328) (lf 8177644761352328)) (lf 6633810031209926736)) (node (node (lf 6564361) (lf 8458425944022040) (lf 6564361) (lf 6564361)) (node (lf 5588619561984085014) (lf 15346493835284) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 114393) (lf 7331840444631076) (lf 114393) (lf 114393)) (lf 9024756340350174)) (node (node (lf 7394316839) (lf 7893279110618152) (lf 7394316839) (lf 7394316839)) (node (lf 17070651) (lf 17617452580412) (lf 17070651) (lf 17070651)) (node (lf 17622443342040) (lf 8386822664648746) (lf 17622443342040) (lf 17622443342040)) (lf 207147)) (node (node (lf 5372024291182269986) (lf 8949360842271790) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 33849919) (lf 9023160460562440) (lf 33849919) (lf 33849919)) (node (lf 62248619) (lf 9023166903013432) (lf 62248619) (lf 62248619)) (lf 205711))) (node (node (node (lf 9505146761122822) (lf 6414433812757528) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 50684591) (lf 30115151936) (lf 50684591) (lf 50684591)) (node (lf 32132931275) (lf 6626091413294116) (lf 32132931275) (lf 32132931275)) (lf 34557254321)) (node (node (lf 79507) (lf 8948396622106654) (lf 79507) (lf 79507)) (node (lf 94777) (lf 15349182394404) (lf 94777) (lf 94777)) (node (lf 25473561) (lf 6486041387098150) (lf 25473561) (lf 25473561)) (lf 34560926433)) (node (node (lf 86569) (lf 7261747114709032) (lf 86569) (lf 86569)) (node (lf 8740691487) (lf 6625950216243208) (lf 8740691487) (lf 8740691487)) (node (lf 120483) (lf 6697698719199280) (lf 120483) (lf 120483)) (lf 220475)) (node (node (lf 14642600485) (lf 8458016579948590) (lf 14642600485) (lf 14642600485)) (node (lf 25953661617) (lf 6627325411094542) (lf 25953661617) (lf 25953661617)) (node (lf 63036132) (lf 9021518172430396) (lf 63036132) (lf 63036132)) (lf 221565)))) (node (node (node (node (lf 83603) (lf 13216730873896) (lf 83603) (lf 83603)) (node (lf 8468057615) (lf 7261199237939254) (lf 8468057615) (lf 8468057615)) (node (lf 20746823) (lf 6696320571557908) (lf 20746823) (lf 20746823)) (node (lf 34288291503) (lf 9023582441102416) (lf 34288291503) (lf 34288291503))) (node (node (lf 107185) (lf 6556270813797400) (lf 107185) (lf 107185)) (node (lf 14968357) (lf 16520352668748) (lf 14968357) (lf 14968357)) (node (lf 11829658509416520) (lf 8174890991509540) (lf 11829658509416520) (lf 11829658509416520)) (lf 64868023)) (node (node (lf 15281266963606) (lf 8949633572697118) (lf 15281266963606) (lf 15281266963606)) (node (lf 25818386584) (lf 14525355555882) (lf 25818386584) (lf 25818386584)) (node (lf 113307) (lf 9020278269049894) (lf 113307) (lf 113307)) (lf 197903)) (node (node (lf 14107824649) (lf 48788524) (lf 14107824649) (lf 14107824649)) (node (lf 25954184863) (lf 6626774849970184) (lf 25954184863) (lf 25954184863)) (node (lf 64872167) (lf 8319478382252080) (lf 64872167) (lf 64872167)) (lf 218447))) (node (node (node (lf 43851399) (lf 99884) (lf 43851399) (lf 43851399)) (node (lf 32128196267) (lf 26892341306) (lf 32128196267) (lf 32128196267)) (node (lf 31325523653) (lf 8315626333429780) (lf 31325523653) (lf 31325523653)) (lf 17343766065)) (node (node (lf 40185491) (lf 7894513913724952) (lf 40185491) (lf 40185491)) (node (lf 31269) (lf 66693246) (lf 31269) (lf 31269)) (node (lf 15147331855556) (lf 8386546981433380) (lf 15147331855556) (lf 15147331855556)) (lf 17347436095)) (node (node (lf 84643) (lf 55655454) (lf 84643) (lf 84643)) (node (lf 33738290859) (lf 17622162800688) (lf 33738290859) (lf 33738290859)) (node (lf 48719) (lf 6697285597029418) (lf 48719) (lf 48719)) (lf 199973)) (node (node (lf 31317117577) (lf 108588) (lf 31317117577) (lf 31317117577)) (node (lf 8950050334534830) (lf 8316449356544008) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 16524007557288) (lf 6697974670850104) (lf 16524007557288) (lf 16524007557288)) (lf 218465))) (node (node (node (lf 22722974343) (lf 52528712) (lf 22722974343) (lf 22722974343)) (node (lf 15183667759) (lf 16518473619520) (lf 15183667759) (lf 15183667759)) (node (lf 20748875) (lf 9020138414176276) (lf 20748875) (lf 20748875)) (lf 32409246417)) (node (node (lf 20574972553) (lf 32252157976) (lf 20574972553) (lf 20574972553)) (node (lf 33200369331) (lf 16246155302932) (lf 33200369331) (lf 33200369331)) (node (lf 108231) (lf 8388196248887332) (lf 108231) (lf 108231)) (lf 8989227831901374)) (node (node (lf 5299825683971458054) (lf 7893828866436136) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17070637) (lf 5780013451320328) (lf 17070637) (lf 17070637)) (node (lf 24340948616226) (lf 8317003675764778) (lf 24340948616226) (lf 24340948616226)) (lf 203057)) (node (node (lf 25010198178) (lf 14593539208238) (lf 25010198178) (lf 25010198178)) (node (lf 33849917) (lf 6203738553337870) (lf 33849917) (lf 33849917)) (node (lf 65918635) (lf 8175856285416508) (lf 65918635) (lf 65918635)) (lf 213361))) (node (node (node (lf 45948551) (lf 7892177451498520) (lf 45948551) (lf 45948551)) (node (lf 32397157033) (lf 34141699136) (lf 32397157033) (lf 32397157033)) (node (lf 8389164252632206) (lf 9018628733160484) (lf 8389164252632206) (lf 8389164252632206)) (lf 32407659185)) (node (node (lf 49100435) (lf 16513910200350) (lf 49100435) (lf 49100435)) (node (lf 8739122729) (lf 16246159497252) (lf 8739122729) (lf 8739122729)) (node (lf 56994457) (lf 8315628749348902) (lf 56994457) (lf 56994457)) (lf 34560663776)) (node (node (lf 14103629349) (lf 8950596987555880) (lf 14103629349) (lf 14103629349)) (node (lf 8471211551) (lf 8314800089090056) (lf 8471211551) (lf 8471211551)) (node (lf 62247653) (lf 9019867294363696) (lf 62247653) (lf 62247653)) (lf 209815)) (node (node (lf 89647) (lf 16516057700398) (lf 89647) (lf 89647)) (node (lf 13288409755824) (lf 7331287736023054) (lf 13288409755824) (lf 13288409755824)) (node (lf 15195741743) (lf 8390123615475772) (lf 15195741743) (lf 15195741743)) (lf 215423)))) (node (node (node (node (lf 18092549) (lf 51204136) (lf 18092549) (lf 18092549)) (node (lf 23802500775) (lf 26891292726) (lf 23802500775) (lf 23802500775)) (node (lf 60661447) (lf 6274245542300692) (lf 60661447) (lf 60661447)) (lf 8460704723606702)) (node (node (lf 47000211) (lf 7259958260816920) (lf 47000211) (lf 47000211)) (node (lf 16016917) (lf 58769484) (lf 16016917) (lf 16016917)) (node (lf 32405562063) (lf 6486178557617188) (lf 32405562063) (lf 32405562063)) (lf 33355323)) (node (node (lf 17055257) (lf 14594340323358) (lf 17055257) (lf 17055257)) (node (lf 8202774059) (lf 16246161070122) (lf 8202774059) (lf 8202774059)) (node (lf 108187) (lf 9023576803957798) (lf 108187) (lf 108187)) (lf 208143)) (node (node (lf 31317118629) (lf 14183076237356) (lf 31317118629) (lf 31317118629)) (node (lf 34276212383) (lf 9019312169836552) (lf 34276212383) (lf 34276212383)) (node (lf 119401) (lf 6627330242932786) (lf 119401) (lf 119401)) (lf 209233))) (node (node (node (lf 6977933276680327) (lf 12805219316782) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 32123997839) (lf 55669818) (lf 32123997839) (lf 32123997839)) (node (lf 31329718981) (lf 6697282644239380) (lf 31329718981) (lf 31329718981)) (lf 15195230769)) (node (node (lf 41758355) (lf 7895063669542936) (lf 41758355) (lf 41758355)) (node (lf 93751) (lf 15346490689544) (lf 93751) (lf 93751)) (node (lf 45639) (lf 7331290688813092) (lf 45639) (lf 45639)) (lf 6886012573489609790)) (node (node (lf 84517) (lf 32253730846) (lf 84517) (lf 84517)) (node (lf 33737762475) (lf 17622164897848) (lf 33737762475) (lf 33737762475)) (node (lf 114383) (lf 8175441552633898) (lf 114383) (lf 114383)) (lf 197927)) (node (node (lf 31321313929) (lf 62971948) (lf 31321313929) (lf 31321313929)) (node (lf 98881) (lf 7331424369671176) (lf 98881) (lf 98881)) (node (lf 16524007018664) (lf 8316455798995000) (lf 16524007018664) (lf 16524007018664)) (lf 199017))) (node (node (node (lf 52769417) (lf 108707) (lf 52769417) (lf 52769417)) (node (lf 15183667753) (lf 7895481355115584) (lf 15183667753) (lf 15183667753)) (node (lf 11688645606021706) (lf 8317825356701716) (lf 11688645606021706) (lf 11688645606021706)) (lf 32409244337)) (node (node (lf 29173822089) (lf 6555859302240286) (lf 29173822089) (lf 29173822089)) (node (lf 25683650215) (lf 15346766466084) (lf 25683650215) (lf 25683650215)) (node (lf 126687) (lf 9023164218658852) (lf 126687) (lf 126687)) (lf 33881665)) (node (node (lf 24607805063) (lf 25008567336) (lf 24607805063) (lf 24607805063)) (node (lf 50428602) (lf 5780425768183816) (lf 50428602) (lf 50428602)) (node (lf 117443) (lf 8390121199556650) (lf 117443) (lf 117443)) (lf 211253)) (node (node (lf 16105367754402) (lf 13217513373742) (lf 16105367754402) (lf 16105367754402)) (node (lf 33849905) (lf 8314800894396430) (lf 33849905) (lf 33849905)) (node (lf 15195216429) (lf 7331843665856572) (lf 15195216429) (lf 15195216429)) (lf 203659))) (node (node (node (lf 54353551) (lf 6555858496933912) (lf 54353551) (lf 54353551)) (node (lf 91699) (lf 52467784) (lf 91699) (lf 91699)) (node (lf 10892384841) (lf 6626366291203108) (lf 10892384841) (lf 10892384841)) (lf 8495820645179568)) (node (node (lf 96917) (lf 6767377853209630) (lf 96917) (lf 96917)) (node (lf 17068569) (lf 14522670142502) (lf 17068569) (lf 17068569)) (node (lf 15422343712920) (lf 6627328632320038) (lf 15422343712920) (lf 15422343712920)) (lf 34556985536)) (node (node (lf 7661178377) (lf 27692932136) (lf 7661178377) (lf 7661178377)) (node (lf 17062196767) (lf 6626087655197704) (lf 17062196767) (lf 17062196767)) (node (lf 62245541) (lf 8175717235849264) (lf 62245541) (lf 62245541)) (lf 200005)) (node (node (lf 14911036971) (lf 8458428896812078) (lf 14911036971) (lf 14911036971)) (node (lf 17618139967664) (lf 9020137608869902) (lf 17618139967664) (lf 17618139967664)) (node (lf 6597710796860988462) (lf 8176268870715454) (lf 6597710796860988462) (lf 6597710796860988462)) (lf 11566789447704)))) (node (node (node (node (lf 3936775) (lf 25007256620) (lf 3936775) (lf 3936775)) (node (lf 25682075303) (lf 55667766) (lf 25682075303) (lf 25682075303)) (node (lf 9816541705) (lf 6485626654315540) (lf 9816541705) (lf 9816541705)) (lf 123505)) (node (node (lf 40184467) (lf 7049401782529048) (lf 40184467) (lf 40184467)) (node (lf 26133) (lf 55680078) (lf 26133) (lf 26133)) (node (lf 59089609) (lf 8315765919867940) (lf 59089609) (lf 59089609)) (lf 65922747)) (node (node (lf 38671498264) (lf 8950045889560606) (lf 38671498264) (lf 38671498264)) (node (lf 5660817894048293914) (lf 14523746509872) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 8811378329097370) (lf 6697148158074922) (lf 8811378329097370) (lf 8811378329097370)) (lf 213279)) (node (node (lf 24874667657) (lf 27669338156) (lf 24874667657) (lf 24874667657)) (node (lf 25684696735) (lf 7331012052807688) (lf 25684696735) (lf 25684696735)) (node (lf 24753131261992) (lf 6697973865543730) (lf 24753131261992) (lf 24753131261992)) (lf 218455))) (node (node (node (lf 9293625257364484) (lf 13218609922102) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 8386960926004366) (lf 34140126266) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 31329718921) (lf 6627326216400916) (lf 31329718921) (lf 31329718921)) (lf 17343763025)) (node (node (lf 48049799) (lf 15413589088280) (lf 48049799) (lf 48049799)) (node (lf 8470160935) (lf 15972884860936) (lf 8470160935) (lf 8470160935)) (node (lf 60999) (lf 9020140561659940) (lf 60999) (lf 60999)) (lf 34560929471)) (node (node (lf 30645766818) (lf 6556272961281064) (lf 30645766818) (lf 30645766818)) (node (lf 8809175004828826) (lf 16246165788732) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 33866321) (lf 6909079025907754) (lf 33866321) (lf 33866321)) (lf 207143)) (node (node (lf 8175442375036040) (lf 12530318601262) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 17071673) (lf 8316999112361992) (lf 17071673) (lf 17071673)) (node (lf 29152811) (lf 9020280684969016) (lf 29152811) (lf 29152811)) (lf 209257))) (node (node (node (lf 11279883) (lf 63014512) (lf 11279883) (lf 11279883)) (node (lf 10703754299202600) (lf 15421667328064) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 6020121941324106766) (lf 5992772710976548) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 34557254377)) (node (node (lf 14868143221896) (lf 14591119085598) (lf 14868143221896) (lf 14868143221896)) (node (lf 8668436978558102) (lf 15348108648484) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 126615) (lf 6274522836128806) (lf 126615) (lf 126615)) (lf 33874529)) (node (node (lf 8104935923207842) (lf 8457466018824232) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8740697631) (lf 5851894024521736) (lf 8740697631) (lf 8740697631)) (node (lf 118467) (lf 6697286402335792) (lf 118467) (lf 118467)) (lf 210235)) (node (node (lf 8199099941) (lf 25815449646) (lf 8199099941) (lf 8199099941)) (node (lf 34544647869) (lf 6626363338413070) (lf 34544647869) (lf 34544647869)) (node (lf 32274502884) (lf 9020693538703420) (lf 32274502884) (lf 32274502884)) (lf 211325))) (node (node (node (lf 14179607584390) (lf 7892864646271000) (lf 14179607584390) (lf 14179607584390)) (node (lf 32662972051) (lf 16521181061192) (lf 32662972051) (lf 32662972051)) (node (lf 15187877449) (lf 8385584908751908) (lf 15187877449) (lf 15187877449)) (lf 64874163)) (node (node (lf 29577262228) (lf 6767927609027614) (lf 29577262228) (lf 29577262228)) (node (lf 25952611993) (lf 15972892725286) (lf 25952611993) (lf 25952611993)) (node (lf 63059) (lf 9019865952186406) (lf 63059) (lf 63059)) (lf 209815)) (node (node (lf 6587435529) (lf 32256352296) (lf 6587435529) (lf 6587435529)) (node (lf 17062190623) (lf 9018624975064072) (lf 17062190623) (lf 17062190623)) (node (lf 27577895) (lf 8175854674803760) (lf 27577895) (lf 27577895)) (lf 211273)) (node (node (lf 8468585999) (lf 17483246926894) (lf 8468585999) (lf 8468585999)) (node (lf 102083) (lf 8389842563551246) (lf 102083) (lf 102083)) (node (lf 32409245359) (lf 8390123883911230) (lf 32409245359) (lf 32409245359)) (lf 42807320))))) (node (node (node (node (node (lf 5639) (lf 11979780283432) (lf 5639) (lf 5639)) (node (lf 8468059663) (lf 34136980526) (lf 8468059663) (lf 8468059663)) (node (lf 28506688194) (lf 6274108103346196) (lf 28506688194) (lf 28506688194)) (node (lf 34288819887) (lf 8389851421921360) (lf 34288819887) (lf 34288819887))) (node (node (lf 54861449) (lf 39868440) (lf 54861449) (lf 54861449)) (node (lf 16655124874386) (lf 32264740936) (lf 16655124874386) (lf 16655124874386)) (node (lf 15192072777) (lf 6697147352768548) (lf 15192072777) (lf 15192072777)) (lf 64874167)) (node (node (lf 5155429569463331854) (lf 6768202486936606) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25818393752) (lf 15349183967274) (lf 25818393752) (lf 25818393752)) (node (lf 113363) (lf 8316453383075878) (lf 113363) (lf 113363)) (lf 204041)) (node (node (lf 7663276553) (lf 45636652) (lf 7663276553) (lf 7663276553)) (node (lf 25954186911) (lf 8174474916549640) (lf 25954186911) (lf 25954186911)) (node (lf 64869095) (lf 8177091625394224) (lf 64869095) (lf 64869095)) (lf 210255))) (node (node (node (lf 39654023) (lf 27691621420) (lf 39654023) (lf 39654023)) (node (lf 23533014671) (lf 7894518477127738) (lf 23533014671) (lf 23533014671)) (node (lf 14114132489) (lf 6274932737073172) (lf 14114132489) (lf 14114132489)) (lf 15195755089)) (node (node (lf 8139287) (lf 25004373016) (lf 8139287) (lf 8139287)) (node (lf 29221) (lf 58828896) (lf 29221) (lf 29221)) (node (lf 108227) (lf 7331015810904100) (lf 108227) (lf 108227)) (lf 55869)) (node (node (lf 20003) (lf 8458426749328414) (lf 20003) (lf 20003)) (node (lf 25416263339) (lf 15972895346736) (lf 25416263339) (lf 25416263339)) (node (lf 115421) (lf 9019316733239338) (lf 115421) (lf 115421)) (lf 205089)) (node (node (lf 31319216805) (lf 16520352668716) (lf 31319216805) (lf 31319216805)) (node (lf 34275683999) (lf 6909074462504968) (lf 34275683999) (lf 34275683999)) (node (lf 31332864681) (lf 9020142440708146) (lf 31332864681) (lf 31332864681)) (lf 211297))) (node (node (node (lf 40178311) (lf 50415168) (lf 40178311) (lf 40178311)) (node (lf 8737021485) (lf 8950600208781376) (lf 8737021485) (lf 8737021485)) (node (lf 8177645701663880) (lf 6697969839011860) (lf 8177645701663880) (lf 8177645701663880)) (lf 6633810031209914416)) (node (node (lf 14955029) (lf 27688737816) (lf 14955029) (lf 14955029)) (node (lf 25684176563) (lf 14522665423892) (lf 25684176563) (lf 25684176563)) (node (lf 111303) (lf 8176265381054500) (lf 111303) (lf 111303)) (lf 9024756340341950)) (node (node (lf 5298136284355380230) (lf 8456229068233768) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 16021037) (lf 17622165946428) (lf 16021037) (lf 16021037)) (node (lf 17622443342032) (lf 9020141366966314) (lf 17622443342032) (lf 17622443342032)) (lf 216365)) (node (node (lf 5372023466279846922) (lf 6768204634420270) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8740172337) (lf 9023435338471432) (lf 8740172337) (lf 8740172337)) (node (lf 65920747) (lf 8390123078604856) (lf 65920747) (lf 65920747)) (lf 207215))) (node (node (node (lf 9505146765057546) (lf 7047752515075096) (lf 9505146765057546) (lf 9505146765057546)) (node (lf 32397157039) (lf 8952249476235328) (lf 32397157039) (lf 32397157039)) (node (lf 32132404879) (lf 7329778860313636) (lf 32132404879) (lf 32132404879)) (lf 32408707761)) (node (node (lf 95899) (lf 13765120645150) (lf 95899) (lf 95899)) (node (lf 17068599) (lf 14525085546532) (lf 17068599) (lf 17068599)) (node (lf 23368217) (lf 6626778876502054) (lf 23368217) (lf 23368217)) (lf 34560926401)) (node (node (lf 6587436581) (lf 7895065817026600) (lf 6587436581) (lf 6587436581)) (node (lf 17062723119) (lf 6907425195051016) (lf 17062723119) (lf 17062723119)) (node (lf 124611) (lf 7331017421516848) (lf 124611) (lf 124611)) (lf 197951)) (node (node (lf 14645748269) (lf 26889195566) (lf 14645748269) (lf 14645748269)) (node (lf 34544646841) (lf 8316175283941390) (lf 34544646841) (lf 34544646841)) (node (lf 122479) (lf 8319479992864828) (lf 122479) (lf 122479)) (lf 210303)))) (node (node (node (node (lf 99987) (lf 13426111840296) (lf 99987) (lf 99987)) (node (lf 14914706983) (lf 14594346614838) (lf 14914706983) (lf 14914706983)) (node (lf 54366919) (lf 7329639273875476) (lf 54366919) (lf 54366919)) (node (lf 34288279215) (lf 8390129521055848) (lf 34288279215) (lf 34288279215))) (node (node (lf 54878857) (lf 6767377047903256) (lf 54878857) (lf 54878857)) (node (lf 14968341) (lf 54041676) (lf 14968341) (lf 14968341)) (node (lf 30253883081) (lf 8315628480913444) (lf 30253883081) (lf 30253883081)) (lf 17487962426550)) (node (node (lf 15281266963598) (lf 7050089782607902) (lf 15281266963598) (lf 15281266963598)) (node (lf 95803) (lf 14526160865322) (lf 95803) (lf 95803)) (node (lf 114379) (lf 8177090283216934) (lf 114379) (lf 114379)) (lf 203023)) (node (node (lf 23800925861) (lf 17479744648236) (lf 23800925861) (lf 23800925861)) (node (lf 34276212407) (lf 7330462296989704) (lf 34276212407) (lf 34276212407)) (node (lf 62770855) (lf 8389847126954032) (lf 62770855) (lf 62770855)) (lf 201041))) (node (node (node (lf 52240007) (lf 34142485548) (lf 52240007) (lf 52240007)) (node (lf 32123999887) (lf 16517668313146) (lf 32123999887) (lf 32123999887)) (node (lf 31327621831) (lf 9019313780449300) (lf 31327621831) (lf 31327621831)) (lf 15195742769)) (node (node (lf 41759383) (lf 25809682456) (lf 41759383) (lf 41759383)) (node (lf 31253) (lf 32271032416) (lf 31253) (lf 31253)) (node (lf 7755433910044820) (lf 9019865683750948) (lf 7755433910044820) (lf 7755433910044820)) (lf 6886012574028586078)) (node (node (lf 85667) (lf 17483242732574) (lf 85667) (lf 85667)) (node (lf 25684698795) (lf 14524552343602) (lf 25684698795) (lf 25684698795)) (node (lf 65119) (lf 8315766725174314) (lf 65119) (lf 65119)) (lf 202021)) (node (node (lf 24876765833) (lf 34146941996) (lf 24876765833) (lf 24876765833)) (node (lf 8950050334530718) (lf 8386818101245960) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 8460291869348008) (lf 6909080904955960) (lf 8460291869348008) (lf 8460291869348008)) (lf 220075))) (node (node (node (lf 27017941639) (lf 99916) (lf 27017941639) (lf 27017941639)) (node (lf 8737020457) (lf 50370624) (lf 8737020457) (lf 8737020457)) (node (lf 31461054146) (lf 8316588406111252) (lf 31461054146) (lf 31461054146)) (lf 32409246385)) (node (node (lf 24870465161) (lf 8953343619162136) (lf 24870465161) (lf 24870465161)) (node (lf 25684176551) (lf 16247765915668) (lf 25684176551) (lf 25684176551)) (node (lf 126675) (lf 9021514951204900) (lf 126675) (lf 126675)) (lf 131713)) (node (node (lf 24607806119) (lf 24471694376) (lf 24607806119) (lf 24607806119)) (node (lf 17070637) (lf 6624438387743752) (lf 17070637) (lf 17070637)) (node (lf 118501) (lf 8317828309491754) (lf 118501) (lf 118501)) (lf 204081)) (node (node (lf 16105367754402) (lf 7894104549651502) (lf 16105367754402) (lf 16105367754402)) (node (lf 17068593) (lf 6485213532145678) (lf 17068593) (lf 17068593)) (node (lf 61707947) (lf 8316593774820412) (lf 61707947) (lf 61707947)) (lf 216433))) (node (node (node (lf 54337159) (lf 21246262296) (lf 54337159) (lf 54337159)) (node (lf 63267497) (lf 14183076239432) (lf 63267497) (lf 63267497)) (node (lf 8389164252630158) (lf 6204153822991396) (lf 8389164252630158) (lf 8389164252630158)) (lf 34557239985)) (node (node (lf 79509) (lf 41441310) (lf 79509) (lf 79509)) (node (lf 8739122713) (lf 16247770109988) (lf 8739122713) (lf 8739122713)) (node (lf 59093705) (lf 9019316196368422) (lf 59093705) (lf 59093705)) (lf 34560663744)) (node (node (lf 7663276583) (lf 16515252394024) (lf 7663276583) (lf 7663276583)) (node (lf 17062196791) (lf 9018487536109576) (lf 17062196791) (lf 17062196791)) (node (lf 61196997) (lf 6697973597108272) (lf 61196997) (lf 61196997)) (lf 217409)) (node (node (lf 6589011495) (lf 45652014) (lf 6589011495) (lf 6589011495)) (node (lf 9020487664496816) (lf 8175712672446478) (lf 9020487664496816) (lf 9020487664496816)) (node (lf 17074789935) (lf 9023442317793340) (lf 17074789935) (lf 17074789935)) (lf 217471)))) (node (node (node (node (lf 18098693) (lf 23396637740) (lf 18098693) (lf 18098693)) (node (lf 25682075307) (lf 15417615620150) (lf 25682075307) (lf 25682075307)) (node (lf 54365831) (lf 6626089265810452) (lf 54365831) (lf 54365831)) (lf 8953355324464302)) (node (node (lf 47003283) (lf 23393754136) (lf 47003283) (lf 47003283)) (node (lf 31283) (lf 17484844941388) (lf 31283) (lf 31283)) (node (lf 59089615) (lf 6626916047021092) (lf 59089615) (lf 59089615)) (lf 66975475)) (node (node (lf 25443865) (lf 7894514719031326) (lf 25443865) (lf 25443865)) (node (lf 8471209515) (lf 16240641883690) (lf 8471209515) (lf 8471209515)) (node (lf 128715) (lf 6274935689863210) (lf 128715) (lf 128715)) (lf 211225)) (node (node (lf 24876765863) (lf 15420031537196) (lf 24876765863) (lf 24876765863)) (node (lf 25684700847) (lf 6626912288924680) (lf 25684700847) (lf 25684700847)) (node (lf 15194165801) (lf 7331017689952306) (lf 15194165801) (lf 15194165801)) (lf 210263))) (node (node (node (lf 70153) (lf 13425308103726) (lf 70153) (lf 70153)) (node (lf 6697148857535630) (lf 30113579066) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 31325522569) (lf 7330601346556948) (lf 31325522569) (lf 31325522569)) (lf 17343765073)) (node (node (lf 48049811) (lf 26883428376) (lf 48049811) (lf 48049811)) (node (lf 8470687283) (lf 14522662278152) (lf 8470687283) (lf 8470687283)) (node (lf 61017) (lf 8175715625236516) (lf 61017) (lf 61017)) (lf 34560931575)) (node (node (lf 11817509) (lf 8953344424468510) (lf 11817509) (lf 11817509)) (node (lf 6697975103968410) (lf 15968178841148) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 130783) (lf 8316179042037802) (lf 130783) (lf 130783)) (lf 200999)) (node (node (lf 6486041818646664) (lf 17486992433196) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 8740698673) (lf 8175849306094600) (lf 8740698673) (lf 8740698673)) (node (lf 120427) (lf 8386824543696952) (lf 120427) (lf 120427)) (lf 201065))) (node (node (node (lf 52777609) (lf 108739) (lf 52777609) (lf 52777609)) (node (lf 10700453750265896) (lf 8458431312731200) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 106063) (lf 9021512803721236) (lf 106063) (lf 106063)) (lf 34557255377)) (node (node (lf 12664958429320) (lf 6766965536346142) (lf 12664958429320) (lf 12664958429320)) (node (lf 33199842983) (lf 14522669618212) (lf 33199842983) (lf 33199842983)) (node (lf 114327) (lf 8390120394250276) (lf 114327) (lf 114327)) (lf 17347437153)) (node (node (lf 31052357287) (lf 8949634914874408) (lf 31052357287) (lf 31052357287)) (node (lf 97855) (lf 5991532002289672) (lf 97855) (lf 97855)) (node (lf 117411) (lf 9023439901874218) (lf 117411) (lf 117411)) (lf 213303)) (node (node (lf 6588487205) (lf 7261198164197422) (lf 6588487205) (lf 6588487205)) (node (lf 5769115597764849712) (lf 9018488341415950) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 28613165) (lf 8176268602279996) (lf 28613165) (lf 28613165)) (lf 215971))) (node (node (node (lf 23529856647) (lf 6766964731039768) (lf 23529856647) (lf 23529856647)) (node (lf 15494707) (lf 7895482428857416) (lf 15494707) (lf 15494707)) (node (lf 13040393805) (lf 6696735035905060) (lf 13040393805) (lf 13040393805)) (lf 9023792654426288)) (node (node (lf 113301) (lf 7048852832017438) (lf 113301) (lf 113301)) (node (lf 14963225) (lf 15348109172774) (lf 14963225) (lf 14963225)) (node (lf 47691) (lf 6697697377021990) (lf 47691) (lf 47691)) (lf 199555)) (node (node (lf 14107824679) (lf 55660584) (lf 14107824679) (lf 14107824679)) (node (lf 8470158879) (lf 7329775102217224) (lf 8470158879) (lf 8470158879)) (node (lf 60132005) (lf 8316454725253168) (lf 60132005) (lf 60132005)) (lf 202053)) (node (node (lf 8468586023) (lf 27694505006) (lf 8468586023) (lf 8468586023)) (node (lf 17618139443376) (lf 7331837491841038) (lf 17618139443376) (lf 17618139443376)) (node (lf 6597710796859939886) (lf 8177093504442430) (lf 6597710796859939886) (lf 6597710796859939886)) (lf 21917358104)))) (node (node (node (node (lf 10228231) (lf 26221245484) (lf 10228231) (lf 10228231)) (node (lf 23802498703) (lf 30112530486) (lf 23802498703) (lf 23802498703)) (node (lf 14114132549) (lf 6626364143719444) (lf 14114132549) (lf 14114132549)) (lf 15195757161)) (node (node (lf 28628560531) (lf 14592996568088) (lf 28628560531) (lf 28628560531)) (node (lf 16020005) (lf 8459670142369870) (lf 16020005) (lf 16020005)) (node (lf 63283913) (lf 9019453366887460) (lf 63283913) (lf 63283913)) (lf 65918651)) (node (node (lf 38679886872) (lf 26885001246) (lf 38679886872) (lf 38679886872)) (node (lf 5660817894048289818) (lf 14524551819312) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 25475661) (lf 6908254392180778) (lf 25475661) (lf 25475661)) (lf 215327)) (node (node (lf 31321313959) (lf 30089975852) (lf 31321313959) (lf 31321313959)) (node (lf 34275686063) (lf 8175436989231112) (lf 34275686063) (lf 34275686063)) (node (lf 24754071572520) (lf 6909080099649586) (lf 24754071572520) (lf 24754071572520)) (lf 210267))) (node (node (node (lf 9293627404848132) (lf 51211318) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 8386960926002318) (lf 7261750335934528) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 8177645701663940) (lf 6697694961102868) (lf 8177645701663940) (lf 8177645701663940)) (lf 17343762993)) (node (node (lf 6414433838244998) (lf 16513104910360) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 5586648824694721558) (lf 14522663851022) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 60951) (lf 8175853064191012) (lf 60951) (lf 60951)) (lf 34560925375)) (node (node (lf 30645766818) (lf 6767379195386920) (lf 30645766818) (lf 30645766818)) (node (lf 8809037429298330) (lf 16247776401468) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 6345578553394901072) (lf 7331291494119466) (lf 6345578553394901072) (lf 6345578553394901072)) (lf 208167)) (node (node (lf 8175442375035016) (lf 7260510969424942) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 17331158585) (lf 8177086256685064) (lf 17331158585) (lf 17331158585)) (node (lf 62773995) (lf 8177092699136056) (lf 62773995) (lf 62773995)) (lf 207213))) (node (node (node (lf 73231) (lf 66684542) (lf 73231) (lf 73231)) (node (lf 10703754299201576) (lf 55672896) (lf 10703754299201576) (lf 10703754299201576)) (node (lf 6020685853485732878) (lf 6203878945082404) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 32408720081)) (node (node (lf 14868143220872) (lf 7892865451577374) (lf 14868143220872) (lf 14868143220872)) (node (lf 8668024526163094) (lf 14523743364132) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8670640303869078) (lf 6626366559638566) (lf 8670640303869078) (lf 8670640303869078)) (lf 33874497)) (node (node (lf 8104385361822854) (lf 25813876776) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17062723131) (lf 5992631513925640) (lf 17062723131) (lf 17062723131)) (node (lf 118435) (lf 8315767530480688) (lf 118435) (lf 118435)) (lf 212283)) (node (node (lf 14641550885) (lf 8950048037044270) (lf 14641550885) (lf 14641550885)) (node (lf 25954185905) (lf 8315213211259918) (lf 25954185905) (lf 25954185905)) (node (lf 32274502884) (lf 8177093236006972) (lf 32274502884) (lf 32274502884)) (lf 212349))) (node (node (node (lf 73353) (lf 8455814603886616) (lf 73353) (lf 73353)) (node (lf 32664020627) (lf 55677000) (lf 32664020627) (lf 32664020627)) (node (lf 15192072783) (lf 9018903611069476) (lf 15192072783) (lf 15192072783)) (lf 65922739)) (node (node (lf 81439) (lf 7049402587835422) (lf 81439) (lf 81439)) (node (lf 24878338713) (lf 14523476500522) (lf 24878338713) (lf 24878338713)) (node (lf 42523) (lf 6697972254930982) (lf 42523) (lf 42523)) (lf 220075)) (node (node (lf 14105727525) (lf 34135407656) (lf 14105727525) (lf 14105727525)) (node (lf 5730834862954798110) (lf 6204150064894984) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 29150759) (lf 8316592164207664) (lf 29150759) (lf 29150759)) (lf 214345)) (node (node (lf 14911036943) (lf 8459665847402542) (lf 14911036943) (lf 14911036943)) (node (lf 104131) (lf 8390117441460238) (lf 104131) (lf 104131)) (node (lf 34288819943) (lf 9023442586228798) (lf 34288819943) (lf 34288819943)) (lf 51195928))))) (node (node (node (node (node (lf 75399) (lf 13423695911976) (lf 75399) (lf 75399)) (node (lf 14914706987) (lf 7894105623393334) (lf 14914706987) (lf 14914706987)) (node (lf 30654171842) (lf 6485214337452052) (lf 30654171842) (lf 30654171842)) (node (lf 32409231023) (lf 8390126299830352) (lf 32409231023) (lf 32409231023))) (node (node (lf 90761) (lf 17475181238296) (lf 90761) (lf 90761)) (node (lf 8527424342803602) (lf 34143796296) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 11829656495364168) (lf 6908253586874404) (lf 11829656495364168) (lf 11829656495364168)) (lf 66973415)) (node (node (lf 25677346447) (lf 7894102402167838) (lf 25677346447) (lf 25677346447)) (node (lf 24878076056) (lf 14525087119402) (lf 24878076056) (lf 24878076056)) (node (lf 113355) (lf 8386822127777830) (lf 113355) (lf 113355)) (lf 206089)) (node (node (lf 14107828777) (lf 17478134029356) (lf 14107828777) (lf 14107828777)) (node (lf 34276212411) (lf 8315212405953544) (lf 34276212411) (lf 34276212411)) (node (lf 61198023) (lf 8317829114798128) (lf 61198023) (lf 61198023)) (lf 213327))) (node (node (node (lf 43848327) (lf 30107549740) (lf 43848327) (lf 43848327)) (node (lf 32123999911) (lf 8950049647657018) (lf 32123999911) (lf 32123999911)) (node (lf 5912387943877872648) (lf 6486038971179028) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 15195755057)) (node (node (lf 14430743) (lf 13214560583704) (lf 14430743) (lf 14430743)) (node (lf 29205) (lf 17484867501152) (lf 29205) (lf 29205)) (node (lf 124627) (lf 8175440747327524) (lf 124627) (lf 124627)) (lf 13378873889699900)) (node (node (lf 22051) (lf 27690310686) (lf 22051) (lf 22051)) (node (lf 33738290867) (lf 16246162642992) (lf 33738290867) (lf 33738290867)) (node (lf 113365) (lf 6486179362923562) (lf 113365) (lf 113365)) (lf 206113)) (node (node (lf 24874666633) (lf 54041644) (lf 24874666633) (lf 24874666633)) (node (lf 34275679903) (lf 7331286930716680) (lf 34275679903) (lf 34275679903)) (node (lf 32407655081) (lf 8316592432643122) (lf 32407655081) (lf 32407655081)) (lf 213345))) (node (node (node (lf 44372615) (lf 51216448) (lf 44372615) (lf 44372615)) (node (lf 15179472429) (lf 14182002497600) (lf 15179472429) (lf 15179472429)) (node (lf 8177645701662856) (lf 8175713477752852) (lf 8177645701662856) (lf 8177645701662856)) (lf 32409246441)) (node (node (lf 14955017) (lf 55652376) (lf 14955017) (lf 14955017)) (node (lf 24878343847) (lf 15348104454164) (lf 24878343847) (lf 24878343847)) (node (lf 126681) (lf 8177090014781476) (lf 126681) (lf 126681)) (lf 9024756338244798)) (node (node (lf 5299825684777029154) (lf 23397948456) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 31291) (lf 17623916806252) (lf 31291) (lf 31291)) (node (lf 17622443339984) (lf 8316591358901290) (lf 17622443339984) (lf 17622443339984)) (lf 198961)) (node (node (lf 5372024291182003210) (lf 12805196510254) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 17070649) (lf 8313701382760462) (lf 17070649) (lf 17070649)) (node (lf 62772939) (lf 9023441780922424) (lf 62772939) (lf 62772939)) (lf 209263))) (node (node (node (lf 9505146765057542) (lf 10878098357272) (lf 9505146765057542) (lf 9505146765057542)) (node (lf 63267503) (lf 32262643776) (lf 63267503) (lf 63267503)) (node (lf 8389164252632262) (lf 8174203796737060) (lf 8389164252632262) (lf 8389164252632262)) (lf 34557252305)) (node (node (lf 41760403) (lf 21226346526) (lf 41760403) (lf 41760403)) (node (lf 14970409) (lf 15349719267364) (lf 14970409) (lf 14970409)) (node (lf 59093717) (lf 7330466323521574) (lf 59093717) (lf 59093717)) (lf 34560918209)) (node (node (lf 7661178405) (lf 8458015774642216) (lf 7661178405) (lf 7661178405)) (node (lf 17062723103) (lf 7329637663262728) (lf 17062723103) (lf 17062723103)) (node (lf 124579) (lf 8175442357940272) (lf 124579) (lf 124579)) (lf 205119)) (node (node (lf 14645746213) (lf 14179586578478) (lf 14645746213) (lf 14645746213)) (node (lf 34544646833) (lf 6697969033705486) (lf 34544646833) (lf 34544646833)) (node (lf 17075330639) (lf 8389848737566780) (lf 17075330639) (lf 17075330639)) (lf 211867)))) (node (node (node (node (lf 26080781446) (lf 14178803555368) (lf 26080781446) (lf 26080781446)) (node (lf 14910508559) (lf 7894517940256822) (lf 14910508559) (lf 14910508559)) (node (lf 60658375) (lf 8314801699702804) (lf 60658375) (lf 60658375)) (node (lf 8953355324476622) (lf 9023448223373416) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 27963497608) (lf 7048852026711064) (lf 27963497608) (lf 27963497608)) (node (lf 29235) (lf 108620) (lf 29235) (lf 29235)) (node (lf 32401366729) (lf 8385997225615396) (lf 32401366729) (lf 32401366729)) (lf 65147)) (node (node (lf 15281266961550) (lf 13215365890078) (lf 15281266961550) (lf 15281266961550)) (node (lf 8471737907) (lf 15971283161130) (lf 8471737907) (lf 8471737907)) (node (lf 108235) (lf 8319477040074790) (lf 108235) (lf 108235)) (lf 204047)) (node (node (lf 24874667685) (lf 50364460) (lf 24874667685) (lf 24874667685)) (node (lf 25954180767) (lf 8174887233413128) (lf 25954180767) (lf 25954180767)) (node (lf 64868007) (lf 8390122004863024) (lf 64868007) (lf 64868007)) (lf 203089))) (node (node (node (lf 43855495) (lf 12530341407790) (lf 43855495) (lf 43855495)) (node (lf 25681546895) (lf 48797754) (lf 25681546895) (lf 25681546895)) (node (lf 31325523593) (lf 6486176410133524) (lf 31325523593) (lf 31325523593)) (lf 17343765097)) (node (node (lf 40185479) (lf 13764316401688) (lf 40185479) (lf 40185479)) (node (lf 18965) (lf 34150087776) (lf 18965) (lf 18965)) (node (lf 15147331855508) (lf 6697971986495524) (lf 15147331855508) (lf 15147331855508)) (lf 6886012574028577854)) (node (node (lf 87715) (lf 30106239006) (lf 87715) (lf 87715)) (node (lf 25684694683) (lf 15349186064434) (lf 25684694683) (lf 25684694683)) (node (lf 48671) (lf 9019454172193834) (lf 48671) (lf 48671)) (lf 207141)) (node (node (lf 31321318057) (lf 16522768597036) (lf 31321318057) (lf 31321318057)) (node (lf 8950050333482142) (lf 9020136803563528) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 16042568028328) (lf 7331293373167672) (lf 16042568028328) (lf 16042568028328)) (lf 200035))) (node (node (node (lf 27022135943) (lf 54101582) (lf 27022135943) (lf 27022135943)) (node (lf 15179471401) (lf 17480549963840) (lf 15179471401) (lf 15179471401)) (node (lf 14651005509) (lf 9020275853130772) (lf 14651005509) (lf 14651005509)) (lf 34557255401)) (node (node (lf 24870464137) (lf 34131213336) (lf 24870464137) (lf 24870464137)) (node (lf 24878337687) (lf 17620544847892) (lf 24878337687) (lf 24878337687)) (node (lf 108183) (lf 8319476771639332) (lf 108183) (lf 108183)) (lf 33881713)) (node (node (lf 23532490375) (lf 6768203829113896) (lf 23532490375) (lf 23532490375)) (node (lf 31277) (lf 7328125834763272) (lf 31277) (lf 31277)) (node (lf 120549) (lf 8319477576945706) (lf 120549) (lf 120549)) (lf 207153)) (node (node (lf 31452649122) (lf 25010140206) (lf 31452649122) (lf 31452649122)) (node (lf 17331155505) (lf 6625951021549582) (lf 17331155505) (lf 17331155505)) (node (lf 29678157) (lf 8386962519522364) (lf 29678157) (lf 29678157)) (lf 218023))) (node (node (node (lf 45956751) (lf 6133646028722200) (lf 45956751) (lf 45956751)) (node (lf 63275697) (lf 15420031539272) (lf 63275697) (lf 63275697)) (node (lf 8389164117101710) (lf 6274522567693348) (lf 8389164117101710) (lf 8389164117101710)) (lf 9023792654438608)) (node (node (lf 49624725) (lf 6415534129699870) (lf 49624725) (lf 49624725)) (node (lf 7664849433) (lf 17620549042212) (lf 7664849433) (lf 7664849433)) (node (lf 59093657) (lf 6626916315456550) (lf 59093657) (lf 59093657)) (lf 34560655552)) (node (node (lf 6587436553) (lf 44079144) (lf 6587436553) (lf 6587436553)) (node (lf 8471207455) (lf 6203875186985992) (lf 8471207455) (lf 8471207455)) (node (lf 61196965) (lf 6909079831214128) (lf 61196965) (lf 61196965)) (lf 222127)) (node (node (lf 8468586027) (lf 17478134044718) (lf 8468586027) (lf 8468586027)) (node (lf 17618139969720) (lf 8316450161850382) (lf 17618139969720) (lf 17618139969720)) (node (lf 6597710796861000750) (lf 9023579756747836) (lf 6597710796861000750) (lf 6597710796861000750)) (lf 219519)))) (node (node (node (node (lf 18106885) (lf 26218093612) (lf 18106885) (lf 18106885)) (node (lf 23802500751) (lf 47749174) (lf 23802500751) (lf 23802500751)) (node (lf 8106588688450694) (lf 6204151675507732) (lf 8106588688450694) (lf 8106588688450694)) (lf 8953355323415726)) (node (node (lf 7400970914441363) (lf 8948808133663768) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 13388309) (lf 62971980) (lf 13388309) (lf 13388309)) (node (lf 63283919) (lf 6697284791723044) (lf 63283919) (lf 63283919)) (lf 66975467)) (node (node (lf 25461279) (lf 8457464676646942) (lf 25461279) (lf 25461279)) (node (lf 5658706694147429402) (lf 16383600024618) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 104091) (lf 6486041923969066) (lf 104091) (lf 104091)) (lf 217369)) (node (node (lf 23800925833) (lf 16519547359276) (lf 23800925833) (lf 23800925833)) (node (lf 25684700831) (lf 7330599735944200) (lf 25684700831) (lf 25684700831)) (node (lf 24754071587880) (lf 8316180115779634) (lf 24754071587880) (lf 24754071587880)) (lf 214359))) (node (node (node (lf 9808654857) (lf 51207214) (lf 9808654857) (lf 9808654857)) (node (lf 8386960926004390) (lf 8952248670928954) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 31329723081) (lf 8315763772384276) (lf 31329723081) (lf 31329723081)) (lf 17343765041)) (node (node (lf 41758343) (lf 8950594840072216) (lf 41758343) (lf 41758343)) (node (lf 8470687271) (lf 15348101308424) (lf 8470687271) (lf 8470687271)) (node (lf 42567) (lf 8316453114640420) (lf 42567) (lf 42567)) (lf 34560931567)) (node (node (lf 10276865685341188) (lf 34132786206) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8809175004832938) (lf 15968178847292) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 114335) (lf 9019866489057322) (lf 114335) (lf 114335)) (lf 202023)) (node (node (lf 8175442375036068) (lf 66649132) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 17071677) (lf 9020274242518024) (lf 17071677) (lf 17071677)) (node (lf 29153899) (lf 9020143246014520) (lf 29153899) (lf 29153899)) (lf 202089))) (node (node (node (lf 27022144137) (lf 58803808) (lf 27022144137) (lf 27022144137)) (node (lf 5480322201191733288) (lf 27699223616) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 14919441935) (lf 8319474624155668) (lf 14919441935) (lf 14919441935)) (lf 34557255345)) (node (node (lf 14863981684872) (lf 11566098436126) (lf 14863981684872) (lf 14863981684872)) (node (lf 6697699689188502) (lf 15347303339044) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 126663) (lf 9023439096567844) (lf 126663) (lf 126663)) (lf 17347437121)) (node (node (lf 31052353159) (lf 7050091124785192) (lf 31052353159) (lf 31052353159)) (node (lf 8740697655) (lf 7328538151626760) (lf 8740697655) (lf 8740697655)) (node (lf 120551) (lf 6486180168229936) (lf 120551) (lf 120551)) (lf 214327)) (node (node (lf 8200149547) (lf 7894516866514990) (lf 8200149547) (lf 8200149547)) (node (lf 25954187961) (lf 6626088460504078) (lf 25954187961) (lf 25954187961)) (node (lf 12814822679287852) (lf 8317006091683900) (lf 12814822679287852) (lf 12814822679287852)) (lf 199555))) (node (node (node (lf 27829018247) (lf 11565293129752) (lf 27829018247) (lf 27829018247)) (node (lf 25146779283) (lf 8458432386473032) (lf 25146779283) (lf 25146779283)) (node (lf 15187877453) (lf 7330053738222628) (lf 15187877453) (lf 15187877453)) (lf 9023792653377712)) (node (node (lf 58030741) (lf 7893277768440862) (lf 58030741) (lf 58030741)) (node (lf 8739115545) (lf 15349182918694) (lf 8739115545) (lf 8739115545)) (node (lf 63069) (lf 8175441015762982) (lf 63069) (lf 63069)) (lf 201607)) (node (node (lf 14103629321) (lf 8459665042096168) (lf 14103629321) (lf 14103629321)) (node (lf 17062194735) (lf 8174200038640648) (lf 17062194735) (lf 17062194735)) (node (lf 16248995154084) (lf 8386823469955120) (lf 16248995154084) (lf 16248995154084)) (lf 206149)) (node (node (lf 6589009423) (lf 15421662609454) (lf 6589009423) (lf 6589009423)) (node (lf 35395) (lf 8387368662370318) (lf 35395) (lf 35395)) (node (lf 34288819947) (lf 8317830993846334) (lf 34288819947) (lf 34288819947)) (lf 26212325400)))) (node (node (node (node (lf 10231303) (lf 26886311980) (lf 10231303) (lf 10231303)) (node (lf 32124526247) (lf 8952248134058038) (lf 32124526247) (lf 32124526247)) (node (lf 10890807817) (lf 6696732888421396) (lf 10890807817) (lf 10890807817)) (lf 17343766125)) (node (node (lf 55913107) (lf 7893826718952472) (lf 55913107) (lf 55913107)) (node (lf 16019989) (lf 30118821966) (lf 16019989) (lf 16019989)) (node (lf 63292113) (lf 6627328363884580) (lf 63292113) (lf 63292113)) (lf 17488499299514)) (node (node (lf 38679904286) (lf 15414394394654) (lf 38679904286) (lf 38679904286)) (node (lf 25685227187) (lf 15349185540144) (lf 25685227187) (lf 25685227187)) (node (lf 49757) (lf 7330466860392490) (lf 49757) (lf 49757)) (lf 217375)) (node (node (lf 31317118601) (lf 32241653804) (lf 31317118601) (lf 31317118601)) (node (lf 34275686047) (lf 8316174478635016) (lf 34275686047) (lf 34275686047)) (node (lf 32407670473) (lf 8175717504284722) (lf 32407670473) (lf 32407670473)) (lf 212315))) (node (node (node (lf 4758337233296296964) (lf 51213370) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8386960790473870) (lf 7895069038252096) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 7614145052117128) (lf 7331013663420436) (lf 7614145052117128) (lf 7614145052117128)) (lf 15194169905)) (node (node (lf 78361) (lf 39884824) (lf 78361) (lf 78361)) (node (lf 5588619561984091174) (lf 14525079779342) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 6165082517612825622) (lf 8316590553594916) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 34291441343)) (node (node (lf 59853474) (lf 7048854174194728) (lf 59853474) (lf 59853474)) (node (lf 8809174868251802) (lf 17617452574268) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 9022690991124688) (lf 8175716430542890) (lf 9022690991124688) (lf 9022690991124688)) (lf 197931)) (node (node (lf 87595) (lf 7893829671742510) (lf 87595) (lf 87595)) (node (lf 17071665) (lf 8317823746088968) (lf 17071665) (lf 17071665)) (node (lf 65919723) (lf 8317830188539960) (lf 65919723) (lf 65919723)) (lf 197999))) (node (node (node (lf 10615537167) (lf 5921852599843864) (lf 10615537167) (lf 10615537167)) (node (lf 25950510761) (lf 17483251645504) (lf 25950510761) (lf 25950510761)) (node (lf 6020685853485730830) (lf 6274247689784356) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 32408720049)) (node (node (lf 15482395) (lf 8455815409192990) (lf 15482395) (lf 15482395)) (node (lf 8668436978551958) (lf 15348377084964) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 111193) (lf 8315216432485414) (lf 111193) (lf 111193)) (lf 33866305)) (node (node (lf 8104935117636742) (lf 8950047231737896) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8740695599) (lf 6203737748031496) (lf 8740695599) (lf 8740695599)) (node (lf 124651) (lf 9019454977500208) (lf 124651) (lf 124651)) (lf 215355)) (node (node (lf 14645746219) (lf 7261747920015406) (lf 14645746219) (lf 14645746219)) (node (lf 34544647865) (lf 6626775655276558) (lf 34544647865) (lf 34544647865)) (node (lf 63036138) (lf 8317830725410876) (lf 63036138) (lf 63036138)) (lf 213919))) (node (node (node (lf 90767) (lf 22588444696) (lf 90767) (lf 90767)) (node (lf 12806297306258) (lf 8459669337063496) (lf 12806297306258) (lf 12806297306258)) (node (lf 13040392777) (lf 6274934884556836) (lf 13040392777) (lf 13040392777)) (lf 17212950553778)) (node (node (lf 8140303) (lf 14592998140958) (lf 8140303) (lf 8140303)) (node (lf 25952604825) (lf 15348110221354) (lf 25952604825) (lf 25952604825)) (node (lf 63051) (lf 6909078489036838) (lf 63051) (lf 63051)) (lf 198921)) (node (node (lf 7661177353) (lf 12530312829996) (lf 7661177353) (lf 7661177353)) (node (lf 5733016363415919646) (lf 6485625043702792) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 31247911) (lf 8386960908909616) (lf 31247911) (lf 31247911)) (lf 216393)) (node (node (lf 8468059687) (lf 30110433326) (lf 8468059687) (lf 8468059687)) (node (lf 100933) (lf 5851895635134484) (lf 100933) (lf 100933)) (node (lf 32409243343) (lf 8317831799152708) (lf 32409243343) (lf 32409243343)) (lf 12528863702046))))) (node (node (node (node (node (lf 83591) (lf 12804414010408) (lf 83591) (lf 83591)) (node (lf 14910510607) (lf 7050093003833398) (lf 14910510607) (lf 14910510607)) (node (lf 30657317570) (lf 6625951826855956) (lf 30657317570) (lf 30657317570)) (node (lf 34288293551) (lf 9023445002147920) (lf 34288293551) (lf 34288293551))) (node (node (lf 107145) (lf 6415533324393496) (lf 107145) (lf 107145)) (node (lf 16020019) (lf 15420836846668) (lf 16020019) (lf 16020019)) (node (lf 11829658509417544) (lf 7330466055086116) (lf 11829658509417544) (lf 11829658509417544)) (lf 66973367)) (node (node (lf 15277104901262) (lf 25005945886) (lf 15277104901262) (lf 15277104901262)) (node (lf 13219017609368) (lf 15349720840234) (lf 13219017609368) (lf 13219017609368)) (node (lf 128733) (lf 9020140830095398) (lf 128733) (lf 128733)) (lf 208137)) (node (node (lf 14105727497) (lf 47737900) (lf 14105727497) (lf 14105727497)) (node (lf 25954184879) (lf 6486037360566280) (lf 25954184879) (lf 25954184879)) (node (lf 61197991) (lf 8388197859500080) (lf 61197991) (lf 61197991)) (lf 216399))) (node (node (node (lf 52236935) (lf 83500) (lf 52236935) (lf 52236935)) (node (lf 25681548943) (lf 7895068232945722) (lf 25681548943) (lf 25681548943)) (node (lf 28104298181) (lf 6626776460582932) (lf 28104298181) (lf 28104298181)) (lf 17343766097)) (node (node (lf 14433815) (lf 14594338750488) (lf 14433815) (lf 14433815)) (node (lf 16009749) (lf 63023216) (lf 16009749) (lf 16009749)) (node (lf 108179) (lf 8316178236731428) (lf 108179) (lf 108179)) (lf 130687)) (node (node (lf 26147) (lf 15421658415134) (lf 26147) (lf 26147)) (node (lf 25416259227) (lf 16247773255728) (lf 25416259227) (lf 25416259227)) (node (lf 49759) (lf 6626916852327466) (lf 49759) (lf 49759)) (lf 198949)) (node (node (lf 31321313957) (lf 17482429013036) (lf 31321313957) (lf 31321313957)) (node (lf 6768549873409182) (lf 8175711867140104) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 16524007557320) (lf 9023440975616050) (lf 16524007557320) (lf 16524007557320)) (lf 217441))) (node (node (node (lf 52761223) (lf 52512328) (lf 52761223) (lf 52761223)) (node (lf 8737021481) (lf 15418957797440) (lf 8737021481) (lf 8737021481)) (node (lf 104011) (lf 8316450967156756) (lf 104011) (lf 104011)) (lf 34557255405)) (node (node (lf 5047131659050690568) (lf 30104666136) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 24878343831) (lf 15349178200084) (lf 24878343831) (lf 24878343831)) (node (lf 111255) (lf 8317827504185380) (lf 111255) (lf 111255)) (lf 9024755801373886)) (node (node (lf 5299825134215644166) (lf 8948810281147432) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 16021037) (lf 17623919951980) (lf 16021037) (lf 16021037)) (node (lf 54887) (lf 8176266186360874) (lf 54887) (lf 54887)) (lf 201009)) (node (node (lf 31590276779) (lf 7260785847333934) (lf 31590276779) (lf 31590276779)) (node (lf 17070641) (lf 5992632319232014) (lf 17070641) (lf 17070641)) (node (lf 62772907) (lf 6909218880781372) (lf 62772907) (lf 62772907)) (lf 211313))) (node (node (node (lf 41754247) (lf 14589775330328) (lf 41754247) (lf 41754247)) (node (lf 50684585) (lf 8953348987871296) (lf 50684585) (lf 50684585)) (node (lf 7825252091006094) (lf 8314941286140964) (lf 7825252091006094) (lf 7825252091006094)) (lf 34557252273)) (node (node (lf 49102491) (lf 15414394378270) (lf 49102491) (lf 49102491)) (node (lf 14970393) (lf 15972892200996) (lf 14970393) (lf 14970393)) (node (lf 56994505) (lf 8174891259944998) (lf 56994505) (lf 56994505)) (lf 34557248193)) (node (node (lf 5513169417) (lf 26887622696) (lf 5513169417) (lf 5513169417)) (node (lf 8471211567) (lf 8174062599686152) (lf 8471211567) (lf 8471211567)) (node (lf 8530729332999330) (lf 8316179847344176) (lf 8530729332999330) (lf 8530729332999330)) (lf 207167)) (node (node (lf 10562741395806756) (lf 15416541878318) (lf 10562741395806756) (lf 10562741395806756)) (node (lf 34544644785) (lf 6909075267811342) (lf 34544644785) (lf 34544644785)) (node (lf 17075330607) (lf 9023167439884348) (lf 17075330607) (lf 17075330607)) (lf 213375)))) (node (node (node (node (lf 9703941) (lf 44123688) (lf 9703941) (lf 9703941)) (node (lf 14914706959) (lf 25817546806) (lf 14914706959) (lf 14914706959)) (node (lf 52792967) (lf 9018489146722324) (lf 52792967) (lf 52792967)) (node (lf 8953355324476590) (lf 9023586199198828) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 39660179) (lf 11977609993240) (lf 39660179) (lf 39660179)) (node (lf 16016933) (lf 16522768597068) (lf 16016933) (lf 16016933)) (node (lf 54894281) (lf 9019315927932964) (lf 54894281) (lf 54894281)) (lf 63035)) (node (node (lf 7824008685366414) (lf 7261196016713758) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8471737899) (lf 16240641877546) (lf 8471737899) (lf 8471737899)) (node (lf 128723) (lf 8390120662685734) (lf 128723) (lf 128723)) (lf 206095)) (node (node (lf 22726658697) (lf 26863505452) (lf 22726658697) (lf 22726658697)) (node (lf 34276212399) (lf 8315624722817032) (lf 34276212399) (lf 34276212399)) (node (lf 60657319) (lf 9023440707180592) (lf 60657319) (lf 60657319)) (lf 206161))) (node (node (node (lf 52252295) (lf 13424771230766) (lf 52252295) (lf 52252295)) (node (lf 32128196263) (lf 27697650746) (lf 32128196263) (lf 32128196263)) (node (lf 31327621829) (lf 6626913899537428) (lf 31327621829) (lf 31327621829)) (lf 15195230801)) (node (node (lf 48050839) (lf 7261744967225368) (lf 48050839) (lf 48050839)) (node (lf 10840917301282836) (lf 34154282096) (lf 10840917301282836) (lf 10840917301282836)) (node (lf 15146928408724) (lf 6909078220601380) (lf 15146928408724) (lf 15146928408724)) (lf 6886012574026480702)) (node (node (lf 91811) (lf 8952244912832542) (lf 91811) (lf 91811)) (node (lf 33738815147) (lf 15972897443896) (lf 33738815147) (lf 33738815147)) (node (lf 115423) (lf 6627329169190954) (lf 115423) (lf 115423)) (lf 208165)) (node (node (lf 31319216777) (lf 58769452) (lf 31319216777) (lf 31319216777)) (node (lf 8949980942916766) (lf 6909211901459464) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 16524007542952) (lf 8175718309591096) (lf 16524007542952) (lf 16524007542952)) (lf 209251))) (node (node (node (lf 44380809) (lf 30120429152) (lf 44380809) (lf 44380809)) (node (lf 15183667757) (lf 14596228291648) (lf 15183667757) (lf 15183667757)) (node (lf 5984586550283113540) (lf 8317000722974740) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 32409244369)) (node (node (lf 29165431433) (lf 6133646834028574) (lf 29165431433) (lf 29165431433)) (node (lf 33200369319) (lf 17622155460628) (lf 33200369319) (lf 33200369319)) (node (lf 114375) (lf 8389845516341284) (lf 114375) (lf 114375)) (lf 33881697)) (node (node (lf 24606232199) (lf 7894103744345128) (lf 24606232199) (lf 24606232199)) (node (lf 50690747) (lf 8383657005292552) (lf 50690747) (lf 50690747)) (node (lf 124645) (lf 9023165023965226) (lf 124645) (lf 124645)) (lf 208177)) (node (node (lf 31455794850) (lf 8949635720180782) (lf 31455794850) (lf 31455794850)) (node (lf 33849913) (lf 8174063404992526) (lf 33849913) (lf 33849913)) (node (lf 29678125) (lf 9020281221839932) (lf 29678125) (lf 29678125)) (lf 219505))) (node (node (node (lf 54345359) (lf 6415121007530008) (lf 54345359) (lf 54345359)) (node (lf 16518490709160) (lf 16519547361352) (lf 16518490709160) (lf 16518490709160)) (node (lf 107089) (lf 6485628801799204) (lf 107089) (lf 107089)) (lf 9023792654438576)) (node (node (lf 96923) (lf 6556271619103774) (lf 96923) (lf 96923)) (node (lf 17068585) (lf 17622159654948) (lf 17068585) (lf 17068585)) (node (lf 56988313) (lf 6697285060158502) (lf 56988313) (lf 56988313)) (lf 17695059853504)) (node (node (lf 14105727527) (lf 8458428091505704) (lf 14105727527) (lf 14105727527)) (node (lf 17062196783) (lf 6485350165793800) (lf 17062196783) (lf 17062196783)) (node (lf 62245573) (lf 7331292299425840) (lf 62245573) (lf 62245573)) (lf 198981)) (node (node (lf 6589011471) (lf 7895478939196462) (lf 6589011471) (lf 6589011471)) (node (lf 17618139969712) (lf 8386818906552334) (lf 17618139969712) (lf 17618139969712)) (node (lf 6597218146260130862) (lf 7331843934292030) (lf 6597218146260130862) (lf 6597218146260130862)) (lf 221567)))) (node (node (node (node (lf 69127) (lf 24470383660) (lf 69127) (lf 69127)) (node (lf 32124526251) (lf 27696602166) (lf 32124526251) (lf 32124526251)) (node (lf 102985) (lf 6274520420209684) (lf 102985) (lf 102985)) (lf 8953285932850350)) (node (node (lf 76309) (lf 6767926803721240) (lf 76309) (lf 76309)) (node (lf 26149) (lf 66649164) (lf 26149) (lf 26149)) (node (lf 32405562057) (lf 7330603494040612) (lf 32405562057) (lf 32405562057)) (lf 66975419)) (node (node (lf 25461273) (lf 25811255326) (lf 25461273) (lf 25461273)) (node (lf 5660817894048293930) (lf 17620550615082) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 128667) (lf 6626779413372970) (lf 128667) (lf 128667)) (lf 218393)) (node (node (lf 31319216807) (lf 52465708) (lf 31319216807) (lf 31319216807)) (node (lf 34275686071) (lf 6627324605788168) (lf 34275686071) (lf 34275686071)) (node (lf 12674084653010984) (lf 9019867562799154) (lf 12674084653010984) (lf 12674084653010984)) (lf 217431))) (node (node (node (lf 9291426234108932) (lf 12806293058614) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 8385998717799566) (lf 32261070906) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 31327621769) (lf 9019451219403796) (lf 31327621769) (lf 31327621769)) (lf 15195218481)) (node (node (lf 48053911) (lf 14176633788440) (lf 48053911) (lf 48053911)) (node (lf 15986880039) (lf 15349175054344) (lf 15986880039) (lf 15986880039)) (node (lf 61011) (lf 8386821859342372) (lf 61011) (lf 61011)) (lf 34560931519)) (node (node (lf 44124834) (lf 44062760) (lf 44124834) (lf 44124834)) (node (lf 8809175004832922) (lf 16243057796668) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 115297) (lf 6697972791801898) (lf 115297) (lf 115297)) (lf 204071)) (node (node (lf 8174891678910600) (lf 6556823522405422) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 8740696625) (lf 7331836686534664) (lf 8740696625) (lf 8740696625)) (node (lf 28628523) (lf 8316593237949496) (lf 28628523) (lf 28628523)) (lf 207209))) (node (node (node (lf 13766483841670) (lf 58820192) (lf 13766483841670) (lf 13766483841670)) (node (lf 10703752285149224) (lf 8951012525644864) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 6020685853485732934) (lf 9023436949084180) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 32409232049)) (node (node (lf 14868143221908) (lf 7259546749259806) (lf 14868143221908) (lf 14868143221908)) (node (lf 8668436978558118) (lf 14523474927652) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 102039) (lf 6204154091426854) (lf 102039) (lf 102039)) (lf 17347428929)) (node (node (lf 6415535501558918) (lf 7894516061208616) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8740697647) (lf 8313700577454088) (lf 8740697647) (lf 8740697647)) (node (lf 124647) (lf 6626917657633840) (lf 124647) (lf 124647)) (lf 220471)) (node (node (lf 14642600491) (lf 8457466824130606) (lf 14642600491) (lf 14642600491)) (node (lf 25954187953) (lf 8314938333350926) (lf 25954187953) (lf 25954187953)) (node (lf 32274502884) (lf 8387374836385852) (lf 32274502884) (lf 32274502884)) (lf 201607))) (node (node (node (lf 27829026447) (lf 14591117512728) (lf 27829026447) (lf 27829026447)) (node (lf 32664022707) (lf 27701320776) (lf 32664022707) (lf 32664022707)) (node (lf 13040393801) (lf 8174478674646052) (lf 13040393801) (lf 13040393801)) (lf 9023792384942256)) (node (node (lf 113341) (lf 6556821374921758) (lf 113341) (lf 113341)) (node (lf 25952612009) (lf 14525086070822) (lf 25952612009) (lf 25952612009)) (node (lf 42571) (lf 8316178505166886) (lf 42571) (lf 42571)) (lf 203659)) (node (node (lf 7663276581) (lf 30108860456) (lf 7663276581) (lf 7663276581)) (node (lf 17062194719) (lf 8314937528044552) (lf 17062194719) (lf 17062194719)) (node (lf 29151847) (lf 9020142172272688) (lf 29151847) (lf 29151847)) (lf 209221)) (node (node (lf 14911036967) (lf 55663662) (lf 14911036967) (lf 14911036967)) (node (lf 101059) (lf 8177087061991438) (lf 101059) (lf 101059)) (node (lf 32409245391) (lf 9023167708319806) (lf 32409245391) (lf 32409245391)) (lf 12528862129176)))) (node (node (node (node (lf 18632199) (lf 26894700588) (lf 18632199) (lf 18632199)) (node (lf 32128197295) (lf 32260022326) (lf 32128197295) (lf 32128197295)) (node (lf 11964549641) (lf 8315214016566292) (lf 11964549641) (lf 11964549641)) (lf 15195757137)) (node (node (lf 55915157) (lf 24467500056) (lf 55915157) (lf 55915157)) (node (lf 31289) (lf 32266313806) (lf 31289) (lf 31289)) (node (lf 16522794081480) (lf 6697697108586532) (lf 16522794081480) (lf 16522794081480)) (lf 66157)) (node (node (lf 38679904280) (lf 16513910216734) (lf 38679904280) (lf 38679904280)) (node (lf 25685227179) (lf 14525088692272) (lf 25685227179) (lf 25685227179)) (node (lf 47693) (lf 8174891796815914) (lf 47693) (lf 47693)) (lf 218399)) (node (node (lf 24876765861) (lf 38956) (lf 24876765861) (lf 24876765861)) (node (lf 25683648159) (lf 9019861925654536) (lf 25683648159) (lf 25683648159)) (node (lf 32407669449) (lf 8316454993688626) (lf 32407669449) (lf 32407669449)) (lf 218459))) (node (node (node (lf 9293627408781830) (lf 15418975371328) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 90673) (lf 8458018995867712) (lf 90673) (lf 90673)) (node (lf 8177095005538440) (lf 8316176089247764) (lf 8177095005538440) (lf 8177095005538440)) (lf 17343750705)) (node (node (lf 6565385) (lf 17475181254680) (lf 6565385) (lf 6565385)) (node (lf 5588619561984091158) (lf 14521860114452) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111315) (lf 9020278000614436) (lf 111315) (lf 111315)) (lf 34290392767)) (node (node (lf 85543) (lf 11979757476904) (lf 85543) (lf 85543)) (node (lf 96829) (lf 17620555333692) (lf 96829) (lf 96829)) (node (lf 15491736383696) (lf 8316453919946794) (lf 15491736383696) (lf 15491736383696)) (lf 199979)) (node (node (lf 7931189803) (lf 24473267246) (lf 7931189803) (lf 7931189803)) (node (lf 17331158577) (lf 8319473013542920) (lf 17331158577) (lf 17331158577)) (node (lf 62248651) (lf 8319479455993912) (lf 62248651) (lf 62248651)) (lf 203119))) (node (node (node (lf 9502945590383622) (lf 6132958833949720) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 46489257) (lf 8459668263321664) (lf 46489257) (lf 46489257)) (node (lf 28105873095) (lf 6485353923890212) (lf 28105873095) (lf 28105873095)) (lf 34557254353)) (node (node (lf 81563) (lf 22590017566) (lf 81563) (lf 81563)) (node (lf 8668436843023510) (lf 14524548673572) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 25473609) (lf 6274935152992294) (lf 25473609) (lf 25473609)) (lf 17343758913)) (node (node (lf 8104935922943110) (lf 13766463885352) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740695583) (lf 6485212726839304) (lf 8740695583) (lf 8740695583)) (node (lf 120515) (lf 6627329974497328) (lf 120515) (lf 120515)) (lf 219451)) (node (node (lf 8200149541) (lf 7895066622332974) (lf 8200149541) (lf 8200149541)) (node (lf 34544647857) (lf 8315625528123406) (lf 34544647857) (lf 34544647857)) (node (lf 62248164) (lf 8388199470112828) (lf 62248164) (lf 62248164)) (lf 219517))) (node (node (node (lf 107151) (lf 11977602127896) (lf 107151) (lf 107151)) (node (lf 16655125669538) (lf 30117249096) (lf 16655125669538) (lf 16655125669538)) (node (lf 15187876425) (lf 6486041118662692) (lf 15187876425) (lf 15187876425)) (lf 33353271)) (node (node (lf 16530971) (lf 7893827524258846) (lf 16530971) (lf 16530971)) (node (lf 13219017609368) (lf 14523744937002) (lf 13219017609368) (lf 13219017609368)) (node (lf 63003) (lf 7331290957248550) (lf 63003) (lf 63003)) (lf 200969)) (node (node (lf 14107824677) (lf 12805191785516) (lf 14107824677) (lf 14107824677)) (node (lf 25954186935) (lf 6626362533106696) (lf 25954186935) (lf 25954186935)) (node (lf 27037223) (lf 9020279611227184) (lf 27037223) (lf 27037223)) (lf 211277)) (node (node (lf 6319525391) (lf 8952247060316206) (lf 6319525391) (lf 6319525391)) (node (lf 11404968918811652) (lf 5992633124538388) (lf 11404968918811652) (lf 11404968918811652)) (node (lf 32409243311) (lf 8319481066606660) (lf 32409243311) (lf 32409243311)) (lf 42810398))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ce9c3d775c6fe1a787d1774c1be7655dcf24a88d5771ca6a7715dcb29a871277280420865dcb76581ca00649a326889b2771c70670f495b2508959770c55264d5dbf15f8eab3e98ea976eca661c88d8628b821176dca661c89c3576ccd2a3498acd33ec94a3498cf976bc40e6ba5dab2998d2e1ce8d91254c9422544f533d58f51769cb763229d1d304cc0e3048acd768cbea2fd8acd767c5ce15f5d9b06c80427605d9729a871205b8211033c16a0334eaf3b68ead764c1520568019763cfca3f15d8b04f81f1761ca5633f86ee35642a70a985bd760c1320065d7f20588853edcfba3ed5d7b1ca816e70f5d7705581ad3c4cf123ed4e3f3d58e3d75cc15e34385b175bc15670f4bc32978bc109ac02a09a5d6b1129ca5759c076398ce623ea8df9758cb1e2c689b5757cd2e756cd0e3615ccf0958b1e73341272ae8ac20498505755cb82754cad22ef4e2f3d58e2d753cad22d45d4b11d8f7f2e3839f096839d2eccc962ec4e6b39a8d523e88f7e2f643830e08e5174ecb0e74e5d4730c8bb90e8c4260e85d432e08399742ccba2ee45a70978cf21699d0a0ae5d3f2ae8bb174ec0520af5d3732e8ad22c3832e2d45d3335d8dd574bcb7210380b20e15d2b10d8b0e0cb8a91749c12213ec25e13e495b2908959748c25e33d85013bacf423ba442b10a8399747cad22eb5d1b1ed832610c84dd745ca9e2ae8bbd744c4ca2ee5cff2078019200c7ea2004df309396ca73f974a1568df1743c25e2aa8aba0af9d0b0028509741c25e13f8aba0e75cff09385525b25cf727389b5733c05e0ae5cc71a7971572dce923dacfa23da5caf2dd8bb1074c1d20065ca32b89ce1721cada738427b09b825209e83715ddc446014839a2aa82bd09ecada09e576f3128b295cccb9228c572b73e84b15c0c1de5b9dd022ef56ab2b882713d7cb0e2d4480f1fb880d3d6c05e26d4b572c08b552a4c0520ad43833eb8e8d09cc25209c424f09b824e0e086160948a925cc851a5ca854a5aa4a9309383820948a925ca9ca25d28f5e72b97012a4c34e5dd831a5b98af20b0824e0e09cb609484e609e8ae22b9977a5db87ea72b97027218b6e0a28a923998fae3d65caf70a824e0e08616094839d728c24e0e0861672897155aad6aa048827a2a78505728c24e0e0861617b86a15c5c2527284f5f185861e5d8858613e812215596a939ecfaa398424f09196e609b831a5cc824e5ca824a5c0825273d96aa048827a2a78506191853e5d243830e0826d391cb022d443830e0972a14985325d28df307896a937bcdee39a4deb2a48df23d74de73e08e450e0dcb65c5825273396aa0489c2a09e8a9e2b68ae270985065dd977a3188dea37983820f4839a73f4de70eb83c672b97010e0c2c212a8e8a3798e7a0e097021919cc50e0cb6e0e04deb73396aa094827a2a79c2615881221419cb65c59d065d2864618e97025d88dea1db9731741c53e1d997321619761740cb7a2df8a3173fd7025c59c860f685a25d841eb07a8a3173ece623ea8e890aacace00682aa2b3801a344817216e5ccf733970273dc2527388a9a155974a191839d733dcb65c5825273d83ae7335cf715297320d397760de9cb60c69c860b097167388ae25de8b6e3188382732ce7a3798e7f3a284ad37ac37a0b09cb65c582520c6834e5b99c865dd8af20a28e6637a8e7e09e8ae25de8b6e0eb838172ddcb65cc9cca15296a973ccfae39f5cef0c5826d73accc22ec5ce7071866d738c25209e5cdf1fb8ae62025cdb2e0839d735c2522b68271734cfaa39e5ccb0949cca733d77a2b88279732c1e2731cd465d25cc32739cbf29289593b9cfa23b95cbb109839172dc33e09bc25209b42770948ae609d4e573e88e5572ccb960e75caf191974972acb822ef5ca72e38399728c4fe2a782792f0ca422728a7d2eecbba2a68bc1727c24a00e83fe0a35c9b2c08b4d38dc97a38d8fa63ca5c9709781c20718505724c0362bc828d723d26e2c9932d722c3720d98ada2d343a32e083a12d8cb6248d4efb3e68ef9721d6e65c583d65c05c8329789d624c8a7d033c0ce71e4b6346f8b264984b5f2d88a962d75c7f0b782c65b35c7b06f820d715ca627155c77218885226d5c732e38c2171bcb920e65c6b71a8c7a31b9b7d71adaca3179acd712c67634dcd3634c8acd222dc4a006487f222898621f5c670948ae609e5c632e28b8628c5c5f0708019716c9de06c4f133ee8f49359ca6626d8d6628c4df737d8f11715c8162355c5334b8d893c5cd2e33d850530ad6da5c382e65c64c272e383a1244cc2a2aa8c2506dc3920e681c62e48b9628c41a706d898e069466b20e87fe2448ee23eb8f15199c66a28b8665713caee2dc8bdd712c162072821d711c4620af5c432aa8a962ed5c3f073821170ecc4630f9bc570bc1aa06b809e180522f70b922e53082264555c2f70b925a088918d70dc1be0845c3370c85e2173941d70cd156171913d70bc22e08a90d570acac22a68279709c1221405c230908269) (ReplayFast.packedGroup 6 0x7d8c86a21589b57d7cb0a2c189b57d6cc1a11b5f5708992617d4c22644f5f474758226441424b09283a609a5f3f0ec83be6915dc37cf9dc26d15f3f149852e65c4fc73f18a4d7cbdf2e17e869e0799f3e1ee87b61c09f4629b93ee4d49f1e1a6848a6bb5f3f17e81420479dc60799f3e1a785ee55492524628226551951a7c794324d49df62e686ee1a68bba6e55f4f07981b57d2ca3e5465f471c19f43462954608992517cfc5fa1a7870a7c39f3b04881417cdccf27095f2f7cb8d9617e869e07187de12e81420489f3319b9c521995f2f079870a7c85f2b2488a853f7cb960e54eaf3ab8fdd7c9c1620505f235548d9a3679f1f5539df65515f1b78787aa263821176fd46246294325549e221b5814a1398cfe76f8fd17c5dcf23a35f1302a85f60579c597c3c1c67bc5f0b3018d8d3f1cfc63d14e3b38e88b97c1c7f628c5f0336793697bfcc065b25e771b79e757bec4ba7bdc2960da5ef334b866d7bbc71676c8d857bac2f26b45ee73bb8e5d7b8c9da3f05edf2b788097b6c82a26d4fc32919e1d3b0cec23f05ed704f89d272f5ed334b8d917b3c9aa2215ecb20588c97b1c15e06c5ec3024815a06a5ebf02881a57aec98a26c81a97adc8123ea40e7039801929dc05229d5eb302781a57abc0ce7605eab33f9c917a9cae62035ea30559c6d7a7c9b206c4f4f3c38f4d7a6c60206c5e9727e88a17a4c15a79b5e8f2658a317a2c7460845e873c38fd63585e8333d9c253ccca560528cfe3cc8fda3555de322b9de23555e7f26c821179ecd2e3615dcb0718d2e7724e3b3c38e3979dcbce3575e3727e8d553e8c9ca3e848c771888c62255dcf20588cd720ca467204f9b05c8f99772cd822308a31729c8ba7788d5d3e7c0ce7294df722b8c8237d8f9d729c0fe7939c6d724cd1a3565c7f2639c6d711ca4629f4383708838212d577705881293f2cd0e3614fbb2b588093ebc29611d4fab22488ad3e9cbca22b404f01389b53e8ca4229e4f9b059801904dc9d204d466b1fa86693e2c16e772488b29a888906dc25a06d458333f85813e0c55678d4f7b2989dcd3dcc25a5dd43a309683a13d5c25a7294f430b69c7d3b6c2ea7244287091828529dc256711428f091828d0a2c2460a2438709283850e2c24a0e247ff1fa87fd22cca5222c4a4f2938a75356ca5635642072968205357ca563574d572958d5522eca5222e48af29488ad22dca5222d4ec33b68ec1280cf562804f333d58f31380cfa23804ee33eb8ee1394cfae3944e873e68e853cacfa63ca4f2f3ee8f2d3c0cfba3c04f373f28f353accfca3ac4ed33b48f893cfced23dc4f233b48f213bbced23bb4f1f3d08f1d392cf423924e1f3d08e1d382cf423824ecb3e08ec93cecfaa3de4ec73ea8ec5384cfaa3844a033cf8a013cdcf362804f2f3ce8a0125ecf2e25e4f2b3ca89793cccf3225e4293091829179cc6560e45e2b06f9d6b0558211358ca563584b1b2779e29169cb1a1695d3b0959d3974bc24a74b442b09684292a4c2562a45c7b0969d69033ca6a0335c6f29a9c79714c25a71b56cb2999c513c5c25e3c54c270968c2504ac94e04a42bb09582b90afc2560af439309683912a1ca5e2a14a7f2978a7d29eca5e29e42b709582b50acc2560ac42af09582ad257c94225749572508955225c7f622548071fb8805202c7ee20248cf29888cd2a2ca5e2a2482b1fc88290e5c25a0e5439b0968399234ca6223448cb29888c9235ca6223548db29888d9364ca663644d832998d81362ca66362424f09396c9141c25e141450b0978509140c25e14044ff09784fd709c25e709421b29a8219083ca6a083421329a8211361ca663614d8f2998d8d33ecd0233e5cdb0969cd974ac25674a5cb30969cb179bc01a760815206a5ddf2919ddd79aca462a0ca5e2758a81799ca4629789d624b8a7d798c1be05b873e087ca6a0875c3729a9c35797ca6a03380f6006816271e5e5b2408b9a7035e57205891e2215e5300281411ccc0da0738732085ca6a0855e4f0588019792caae2d45e4729281f2790c13a0065e3f26c81ad78eca6220589b578dc54a156993904dc1ae06c813677c5e3321689b578bc9ae2214ef73e98ef578ac15602881a9789c8e24cd4fc73f28a563f18d59788cd2229586d633f8d59777ca5e7775d5b29a87467565e1f2978a81212c8122125e1b02889360465d5f2999d5d785c3125b55e130699e0f06a815e1804efb26b81a938acefa38a4f073f28f05750c25a75045831ba8581782dd8e3e34f973e68f9575bc73a2999d6d70fca6a70f4c2b673831230a45830a0858116bcc0637845ab16a89b216b5e0704f815e27481ad780ca0e284866d75eca6a75e5dff0348119757c72e7575dfb0289c5977dca5e3739ddd77cc0860065def13687e5730c9427304eb73ee8eb5766ca4606f8a6a05589da70d9c7a2a087b21ee9d9a07c5d8b2929d8977acc0e7794f273f28f2625e5de73408d0a2b35cbf2509cbd778cfd63c3cf9a3c35ddf24e8a85776ca6a)) (q (ReplayFast.packedGroup 6 0xd4827155bc33a83d556355895c255b830259761033828e5983fcb160ae60fb32c9d4d74bc9a626081ad58ec70e1f455eb2c382b9579ce4e7349d2d568d5a258e95b20b295e5568e0fa56882ee57a60fb0b582c657060f72c3a0f301282b92dbcb6e0e160e72c582b1573c0520ab544b1bc94492eacb6a2ea557322a9c4d558d5620c482fa573556355c82fe558556b15ea0e683c963a0b282fa55a60e715e82c256c95c20b58306568a0e655860f30b082c60bb82f257aa0e655b556b0b0857a579a0e655a60ef01282b583ac04a0ab60e701296472c382b557cd64683995a20bd95f1839c2de0b195cd591d5b259182d257960e3467928208990d9837d2ee36792f5836c03682e60d72c582b5834ce8e12b60cf312a0cb2bb8b2d831c03a106a0b9830d2724a386e2467529b4a691a21b292a582fc18a01b60bb2bd828d7c5c0b27c560b7329891182cce023a460af0a3a0ab2cba0a73cf8e75828ca5e29a929e4688226438609f2c58a9115ec57a597963a0bd95c115ec57a59182fe56c457b0bb830a573457718e85a213f419315e897615d41770648175826c4460e660970e9a0930079c2110acb8210a5f172dc83e212b9f160e1608b00ea089823c4560e6608b2bca0870fa84ae73e828d812c0767a1ceee383585b7a1985a15399217a1c522147980979dc71a7c95b272f58d5d22cc81223b88b1453c22608a914d61ec4c21f4551379d987a651852a6c954eb53a94de23b951179dde76619854264b5e7714485166055e5b79685421459931796d94e14a9b29535c90253554db23a88f253654d723d890653554eb23988fa53a5b7b36c9e596ddd8a266385426de5ac72038879293c9be28e8a4d694cd2279d4f4f05b871208648af23d8bca2588d5625989722938f4e22b49633f58fda3c38f5222b89622935a272f28fa633f9e85219cad6219880966fdb7a6b18c626dd442f10b8399255c13e25559b3096825609799be69499b20f99a255b6c83653756b35b682f60b7830e5ac56db81283020b496d9812e04a5ae60838209a7a65983a66b8608382083aa0ef98ed820d9120ec9a3d723dc8e4d8607f2338c2181ec12214260770808b6181cc4da1f75a9f6a783b2668606f0b482de64051bb43d822646e606b68c99060ec9ad5819e06681a997a0f1995981ac3be0f09b95819d9066bd83ca6b560630b482de641605f40b84e640c605b2968609815c4e64c460536ae851a6b4604f6aa9ac21899a29811c37e811604b0ba98b5811c48263543430d0826d810c4e651b520f4839201677d4661399435636d8da6779ab60e99931677c3ae0ed98f9636da5668983c263659bf67783da0fe99bd677dab20f599dd80fc5ca648603b80e8546152980580ed85a156992129dcb1629d603729089ca7874b072c18d1580ccd8a3638d0a76c602f0339fa21ea9fed80aca3629360270339fed808c256094836d807ca9a308601b2928951805ca4a3af49fb27e88ad804c9262f0600f13f8cf633c8d85802ca0e2848671801cb7e225600327388857ffc39a2e38b823395ffb2aa8b4d7fdd6f606098297a0c6727a086657fcdca22b4836d7fbdc5e7915f977eb9f960865de77798d8d7fac0d20065fe75cc839d7f8c08a0065fdf0e78d2a28c5deb3619dea3625e4f0339e4d7f6c69e1f75fd72a784fd797c0de79781197f4c0a60465fcf3cf8e5d7f2c7061f75fc70229c5d7f0c706073866d7efc11a24d88057eec1ce0855fb720980d62335fb30f098e57dec0a67de5fa37eb9dbf0338019296c5ee17e90a24299fa21708a5a7ec80ce79395523679dbd7ecd0a24299f99296c5fa2969f417ebc1ca05882117eac2264755fa7367919915fc52615f520f139920d7e8ca5a5515e4f7939db57e7dee61ff5f9b7719f8e7e5c16a006577707297757e4c3a66ab5f8f0589dc57e2c1be07c5f872cb9f8301d9f7f3828f6d7d9cd2e2688d857cbc16a7934fa723f88922048fa57c9c0da0855f232498a8576ecdca76e5e7f1c680da0865dbb79f9e1e262898e76e5e7f2848a0e1c89e7e7c7c7223615f1b3478b9a352492f275892e2a24ea70708a832258a31296c5c217e8a5a2919f1a7c88ebe5188ea655485ee7c99e1e2628a8253d8a8623792521b484e67d98a6e1339df62499f1e54695322049f2e1ea8d862ee8d262e684fe6d25f2f3af946206e81f21f78a2e1c78d824fb8bc602e8e393a9d2521b481ba1399f663488cfe15f8ea63ad86321a193517c9cd963729dbd38ece3a0815f2317b94317c6ca4606f81f21f19f193afc1c61a781f1280ca023ef4a5b17b94327cb94621398a593aecba63524a5b3479f2217e85c27c99f661a2918a49481ba1b4822618c95463ae8ebe3728eaa15f896e29192522968a862499f4a54695322248a017c9df2217e9f2676d5f237cb85fa17b9f217decb4a24d887d7c8c5c25549dbe7c88d9e29195457dddc660db5f730e983c20ef9a7d7dbc3b20ed9ae505dc11e05d5f6b03881197d9c14e05290d5) (ReplayFast.packedGroup 6 0x2d7633324d8ced8cbc73611d495b276813e256632b2768a4624e8a7d8c9e3263008c064f7632754d8c164fd6323343872e7b4631f01f8e023904917275891629e631b19c8ed72e588953a1ce863b55eff1cd9efd8c5c9d6205891621e5cff1fc9cfd21dcade2b488758c4c35a184630f3438742364630b34387427c25f2b3709f298abcf9a343a2ad1fec7fa85363070e999718c0cdc2777621328fa2118bfd282121926d8bec29a0db45af36185ae3644ec33478a3e3b062f70a584be1194f372479c5525ac8923c18f3625a8fa98bcc98e85d585b616993a6c8852a61c627f75882b96dfd99a89f9b7d695c25669561332b18abe1fda1318bbc7f67605d3b0d99d3a0dd48db2ac87f22af87f623662eb2a98ab609582522d38369341c5ba16a8d0614162e70448a858b8c6ee81962df2a68aaa2d4486f21b8b5d8b6c91e7da62d72b483758b4c5266b562cf0789cbd8b2ca9a2a78d398b1c12214162c3292a2bf2579cc289a88098aedcde85362b70ab82b20169d618acc1e289862af2079cf58aac3be66a62a78a986e21b494398a9d46a1bb9409899d6ae89962a31f987d21c28dd1217c85e3ee629f13387e58a6c1c634b86718a5c1d628c61f728c9c6287d6293262898e16c628f01a818d8a2c92622562871c58fc98a0db7e65383025ce56af061818a5ab627f0bb9b1189ec5aa16e81661415b876b39b7e3129b8589dc51261a62733438d8d89bc98228c5fdf2999cb27f7626b2b7895d74fca9e74f626761f81825ce62632728959897ca4677d625b2988a31895c8922398bd62588d61894c81e221624f2e08395892c0660466247239a029890c4da37187e188fc2a211d623b88e86e21bc939588ed46a1b693fd88dc69e371870a81c6233292a1f3730a1f188bda8669183be63d622b2928a31889c4da1f4622330280e2234621f1c287dd886e01681662171c296c93b0e2121a3837e3b062133478eb9883cc063d54ec33b086353aec68e3ae620b1c29e79881cba62284b1b7ab8b19880c0ce790411f0479c3587fc0de71b5f131c880de0855e0f7c49e0d87ecd1a3f161f7305889587cdcde257619f02889de8679e6d87bc70e61e61eb207a1a5879c37e18d61e30238885877c5ee1339dd57a5c78a1e59ae60449bb93e4c9d62459d7d128c4a2127926d27acf8e3e49d8e3c08d5a27a9e95876c14207c5f5b5f697a20ec97b5695cab60968ac27d646236959a8a6d286226e55a578769a7e1869a55876c6261879b3d875dc2a0e74ea72538ea5874caa62ad8b4e80861cf3328cbe6c45e932639e9170bc98a26c8d0e70b61cb25f899a06a61c72a68aaa2d661c30548129642dada64283ca6c061bf25f899a06b5e3f2629e3d86ec15a0185e0f27780a27839ebd86ddca20dd5bef132892a7da576b5da9bee0c0997d3bec9863be61b386c878a1e59aed86cdad21e39b6986be1ae1e287721e59ad586be1ae6b0878e6d461af1de876a6af61ab2078061869c88621e8ad620340833f38eb618c407f01f800202061a3057809e17d81b1867c15a02581a9866c9da291810e29f619704f9cbd474cb9a2e991d1864c39e11c618f05b873e70d5fd324d9fd1825c92629f898626388ce822ca2a083411f05a811e0065f772d280a67dd9f7971ac2de82248af36988ad66fdc6a66f5f1b28f9f19231ca0a23154eb53594e9536c8f65365f6f058820d7d9c2f28255f231ce9f657a2c3a67db5cbb2919f2105dc04605d442f2e3842d09ac16e7a24243090826933cc25a72e4c2333c8aba2ab8c2233d8d91862c15677149fb2f289fa3575db323588260064d0b3428d0276c9da23625cf72509cf5861c942292a1832318a3185fc1ce083617b0559df206c61771fba01922cc89222c617336e90897c9c1be7c9616f06f9e7585ada966c283aa6ee6167859853e154994d859db621519969858c51a6d8615f1fba15b25590a57bcc69e071870a7bc49572928955855c7ee85390a55acc7f62af87f22ac89265ac88cd854c7ee853c9ca290895184ccd3a28c5c077009b063109c055acc0e230788c9236cc1e2364f435aca1323d098ca0bc96e9852ccb604396b2820465b1968a31851e14269983c268a61430e983b66b3613f182870e1f75f937e4992584edada5f383de69c4957274895584dc7ee1fc80a2277887984cd6b25c699120b399cd823c346735603f0898ff5583c4e680f55fb1c087dd18bc73679e462b18b89fe18a55cb2e3a08d56ce1121f455ab56c95ca58383be56a55cb0ea95c956cd64256c83b257e61137508702736564f844a1320ef83ca593613356c83c657556532b7880d577d5de5a183be5944bf32ff8bf22b350e706290e584bd55684acd9e557568f5a396860f295dd849c25e0968675821c03a8214edb0918ed9269c99e269829a0186123269898206a611f2aa8399846c22243c6117096839e2af8019572c3a6572611359d96420f095c9843ca9a09c610b08a91390e8c63e0e86107165a0f72c382b1597cada))) (q (q (ReplayFast.packedGroup 6 0x28c88be2258ed62a68aaa2b08aba00685020178056712846e1d346ab1ac86aa47b86ae47646ab1aa86ba4775afb2998d6a7188a316bcdaf26be8c366bd5f076ab876a6ac5e132669f067648a322b0a289723cac222546bf3bb8e0e01c455309b9ee237289da8669e120789ee272089da8668dca784813e3708b5e37294b61549912640869272345531549ae25c4830207f46b31ac86bd58dca6686b8d7226d96361e2963d912c256096846d7a6c29a0129e991d3e44a71b874d912c15e055874d87dca6635aa1f5718dc622308895911cbce2f5934570ee44670e9bb630d9bb9911dbbe6f28c5e6f45f7303e820d7a2e4467dc9e8a68b6447640996a0eb98e1910c0de3d3450b1c1871214258730be82e26304f833e0987190fc552648643b90e851a151992590ed93a14b9b2190dc12270986fe14164331c58d0e75c8f16361642f0cd95e990ac64614164270fb8bdd908c15685f49733c19d8e3ea8972355641f1c187d9906c32e59161e72629e1d6dcceb66dc602b3c4a029020c4e60209e216dccd1e1a3a1e56bfe41a6bf87ae1ea9ad16bfe41a6dc87c26bf641b1f187b21f29ac1258cbd622489626c964177568a2e09a641301782b5903c9da711472b1ca9e29025c15a0259c59902dbd665c83b66a1640705b8211900cd2e1a863fb0e687020e762431118b0e2a46173226883a1ff61032768a89242cc3e22a890978cc98e16692cd753c87278c52cf73382ba01689b54a8ccba75351bf85c90ad408d3fa36e93b1407cc5231f8c6a7024ebb40785523ae501f407855614c9925407d806149980d3aec55a14b985d2eacc3e2ea4e83167956d21ac86a2d749fb008a10201d49770308e1e3a0421f28b821d18acad62d641ff8fe90fa07f92b608891be408901e3e7862a4bb8bc24b941ff18a92ee4b689fa07f92963ae897646f4ebb2919df64bc9c824b38a1276ea16e4b892f64a286ea689497718a92ee2919df64bc81fe4a59c824b392e6804a3ce4b892f625bc6ee68941ff18a92ee72092ce2919df64bc88fe77491be4b9a036804a3ce4b892f63468bca3e9896e3c381fa07f8fd625d49fb18a92ee365a0364b9462b28e89fa8fe90fa08991be08b92b685b928a7749296890867e1a7926e4a88d1e13986ce0df862a3ac8fb23ae92d9890e3fa43e822646f80ce408901e7fb92e527ee3fa43e822e4ad822646f9dd28fb8d9e4bd8722182a24122ddd8e3c18bca22d820227e63ff24e8dce2a2617b3028ce53c2c15606ca17a04181cb072820d25bcbca2048a5636588923e99de23c2896e28f8f2d8feded64b94a132498a118fdc13e80559d71ea8605624d892150852a6cb5893620851261b454f0b382f26754523624854e607852264d454f153851e61b589365c989214a9b458fcd75a2109bb1369cda636ae3f236a8dbe55663f35558dae5574da736994c18fbcdb24bc63eb3679269840e10209062ff36c946d4c0c3760da804a0af448f8bf848e12593018f9c84201f9e861ff420706e814e1b482058f8caf22118c5e2cb63df3b687fe3b88e658f6cb920e763d729a81be7c1560f099960d8f4c686139826664948b73c19d8e22d63cf372a035781c5f27815d7778a9f8a1ea9d758f2c03a0fa828d825c04a0c780ad78dd8fe65282de62f4f2b14c980938fc1be0854e377589ed9356c7021c9860522ecb920e548b722e88b625c9e35284c0de8258a0a28488ce27fc9ae08349f717c9df927cc9f23568fd23f68f2a38f89f608149f327f89f238d82058f1cd2e36063c32ae85058efc8421ff587361c855260261cf2e5839952ecdba36794b9521cd9e36e9485465cdba465605b8168605852ccd687348c728a88c57dbc1ca7db5d0f16884421959d0e0e55dcb044a149298ca627725eef3439eed19ac02219a63bb1cd9ed18eac69a8ea63b714f8d498eccd1a35263af253894a14049773578d6227f897625c8e3927ecd6225c89f9534cdb25324da75348da6532519736794d1176cd9e36c9195160c5da160612b36ca1298eacb9e3524d178718ce12c4cb1234563a70a59c892b3cb3e2b363a326385bd2cecd2e0718a6619c81b63d589967b44acf2ce8acd7c1c9467c1639f0d48ced8e6c29a86e63973b88f658e4c73677a638f343871636348232088f798e2c8168db63872ce887d77fc4be77f625728da2557a7c2666554faf2629e9d0a9c7260a94d0b3428d85227c0b63eb46bf1af889d8e0c986233637f3b48e758dec2da83663777909cc17f4c4d67f46373097825a199636f0388c0a3de636b01482b98d9cade2544e2b0638e2a212635323c881202ea3514edc6da4ed6363343872e7689ed18d7c226452635b1c5a2418d5c7161f863531b68bd238e634f3338de1878e22637487d973fdcfe878404301080198d2c40e0e2610f843839916bcd0e1d085ad227c6c24db47fb1fe889d7cadf2a30089222828a0e23289aa3605eb72389eb58d1c296343874216e634324c8bc18cfc34a09b633b301a30d8cdc35a) (ReplayFast.packedGroup 6 0x1c1872206489a20559ed67ab8b1a766a1fe0e4826e006a1c213f8a9e2ab8aba2ef8c2e2d68c227dc902b1a69e89308c6a61ec87ae337954e50193c64f993d64fea12a68949a31c1871a1c886a6064856229a8c221ec87aa09b902a4e689a244a928e4fc85ce13982662508a4a64893da13f8ba62a7970265349a33668d9e26893f940ad02a40d90da1729e9d40dc5ce3ab9956099927140ad12a4a382661739955308c0ce06f87061c687221a981927918c224fc93923d6ccfe7248fce3eda2123ab911d308cd964fc8d9a36793ea268ddde500419309a935606489a21a987221c687064c290fe3ab92fd2acdf2e87f49a3064904e15881ce40a9fa1160df320e68aba14041cf29a80da1cc9e7679f84c20738a2226389b24b38aaa2c5a191073c0da1cc84c27528465064d04e4d5926e15883d20a081922ac85ca073860a67941cf160819241383d21b386ea07390567e841cf7eb85623718e3e037931207389a276a8d2e572867a3088501160d26e064856241383d22ac828209a9a121b386ea16093167ee80de4d3869e7f284da3d6891268845837c890367e8419349b93561a987221c185821728191160c26a440931605285823aa8fd27aa41931c8936a1a9926e0a0826a7888fd23aa84e606453570559e7e49b93061728282862826a4c4a0561b381923aa8fd27889355722c2be7225eb72f289713f5c6d63abccfe3ab9e213c3cfd63c39eb5767c2ca6b24eaf3ab9d9d7cacdc27ca61971ce9fa184cc93a2f05d9f05284e676760af17c9ec57eac9da8ff5f27903893a3c5535705592a676d93557c0cbca25c8fb14cbdc824cb4a032809f194d9c0da1d4474b1d29f253d6c8a69118bd24d9426b865826938dcf5a38d426b09a9f017bbcaae3449e2714185b177eddfa025815200651cf008a3bd09ade264c6a0ae4d884da7ea9e264c6826a3659eee47387221f85eef87481f684c4bf71c5a2722fd9eed7eae1d24419e2682b93627ea931a09a8d961c884da1f8644f67a82f6670644b61c96e18f7d9c65ee83fe68b62eb2538942288a1d98b4c596839619b1a795f9414c71a7e8426b09a9052180a19a4d7826a86690527c0a2d28a2e28a47562d306f872275a86098a2c226895d106874ded64d45f1f2a58aaa2ef8cdd28bc21a08589b228b9f1d2acc2b25738ab27e555fb13195f9246c91a7b261af2ab8b59866cd9609a90527b88609754e1c6754426b09aa197365a02f80d935109ae02e4c69f024d78d9634387163618a2e09a85f27d1602f789a19686b505341485ee8669319414e02e35b905186bcdb64d8619b36d9362414a1973659ddd80bd052365a03681650534d78dba4c685fa2969052413a02e84c5f037c0935d84cdf464d760af36c935d82aca462a15e2736e935d4c9d32623b9e254c9d326239931d829c2224415f0780d8a597b9c2224755ec300c884201d9f7e2cd5e9b18e84fd784c3fe00e9c9e02f9d933878e712eccb762ec5d7749d8dba4a05d6f89c8d0e10ea27925dcc5e21183122cd438b02c840e22a89760e25ca710ea0d5712caf27125c632bc82ea712cb2e8299c9d388cc3e2bd88aa0308bde3b48e211afc032008883a1afa1716bcc2ea6bc5afb3cf8b316bccaf221080228f78eda2e8a0a9009c02620059830b48af200ea0ad5fcc43a0ad57ef2029cc220357eb2bc874d5f9e3962cd569f7b588055a6c8027b9824158dc5f234385b958ccbd672953e375b86a14f0c4fe2ae8cf63a952a7292813e2749d7547bc15687f51db06f8a6a251a3d6190a131470cf067ad4daf36b86c689551a32e288953c5dee20708dd5364e3ce372a05a1f8496328d88e62584d737a481b135bcd967b84d6b35a86da1b791c135ad1a21bc92a5359c9b621681b1256c25e09585a922fc8be23f88e24f848bf4f088ea4ee474f0a3a0a62ca46b31ac97ed1aed7f25fa88425a746b35a688425f946ab2109981154e3ae7098cf628c44a31a086964c444932528505070c1c2044a40d070c1c27b88dca25694b5070c6aa41386aa7b88dc24d889da2919ee23708dca15486aa903849241484a2868809e79b800a05680d27b09e9a07081e201889926be86b211d44934c184924d846ab154849e7b88dc2276a19655341c3070801a0569df207581a9154e40e25690a61ae874e22f80fe15488962b09d81154c8be1ae81e207589da299895a4299ee237294b61548dc2291a40e1aa8a32784899258d819a720a1d279b46ab078813242994b635b8d2e35a8f1678aa1ae7c185f61aaa44a76046ab1aa94b522fc74e1ae81e207581322768a6625690a67b88dca52d8dc25538552291a40e056809206c85f622f80fe71b8d723598a321ac805e34b8d6a3c584767c186ab1aaa2d135ce3ae58f852658c48bf024815a06c85f62998a1a2899c622258ed61ac8b7e19c9e2a36489aa03f806211c83361aa9af11d3c92690346bb27685521ae809e06a46bb154895a4299ee23709d92720a2ea065a1d11acca6635d8d7235b89b6)) (q (ReplayFast.packedGroup 6 0xb7962d149caee0c2976d12ac5960a4c45a573428b2c5845e0af407b0c7a0ed010caf60a240271d995a6009804209b81e20d295861529601009c76656982925808346586807a57d95660c3876656980420a49602350826e72881e2719831a588958658595e231880262bca3962cb429317082921529585010d60a2888a1e252894e149867219d850215885a216195e201e95f658087860b58766569825272896220f195fe597804258695763188af20fa84a957fd602250894e57f814214e958557fc99a25f81b12ccc3227354527252894e14195fe14996090d1c34e7354293250894e266897e06c814101ed6361d995a65ac82c20c5833e0d195e25809c665868af2559803658580222108b323d88f6e39e8e0a0a485ce01e56b31d9826e56956371d983425694baf32f8bad58bcaf28f2562b0b48af22cb56133118b2d465c4b608b807d251c3ee8de47672518766281897e0448a7d350c9425ba4947350961258d89465824d431d98d424658cc23785197350962e58a96b2197c65e46594c15acd62e5ac8d3e2ee96215acc7662878996360962e3258d3e588562b281897e7874d431d996b258087ce1f0962e35096091d9d5f61d989471568945584c9424d447671d9961a0bd960a0ef89425ac960249b8a5a1e393191d9d60a0ef826a58b96b258089425c395e20b1926e0d88a5a559931a0078766584971a58a83ee8de8e663949c215c6cc9a74c570f58283be5ac96020cd926e0bc956655b858a14795fd5c0c99a25f810a06c56eb20b884220196155b7c03201d56b314d854258289470789585010c94625380415a6d63657483ba56956370f283b2588560f25fa26d4fcc2ce4e653db078801a07781293c6c89a3c6539b2bda0c64e4e37e2f7538f398806d4e2c8aa8318e7238780c14e0dcde254537f2a58a9a3075377250a2294dcc53e18e8f1143fcda236d955d3e0cdba53f4c2326a8d7e232465f3688c2114fcf8214f854a151980d07ae43a14981e914fc53e3e0465b19786590cac32a43f4f1b85c883a3b98f1a242536f2109779200c84220049b326c9e314d9cd2e8e45357008a3e5440c02a440534f1c19fd928bc72228b4093024a3994c5c02a5a6530b05796354bfc69e9074b6f0eb8b6d4bec45e8b452a71619e9938ac33684148db23688ad286d6b222b48c728688c5256c4462a48aaa82642ab25682a9294c9c638a496b294896949cc4d67dd51db28fa205344c08a77f42a734482a5449c5f21f4510f292880d440df9e09050ff0129ca542ddc1a66a83025e140171d480161d750b3594a0027b7509b118a09d2dbc3de02c8b6d425d096426990e0b79989426c2d20b19b05425da1667282f66315093036839130ad0924258c2a0c283065ba509742496de670830e67a509342490960b682de5cd5097424970e0ba9ac9424c2d60b982e25c6507b424907a78d82d60b99911424d09291382ee0bf99cd424d8be62d830a632507b0b182d2767421329a8a32266821141de1c63374c273099a1e0fd97ad309c3ee0fa97f5115c456309506b05b8d0512ac4aa73e8289419ca9e792505f1c180de7ee477341787721e59af5417dace1de9b6d416ddaa26c9dd9400c0ba2f497f53d1c7021a79879258cbca33f8d55212cb2621248af857a15642b8ff622b907a089822e400908a1c1905a70d48b3089900122bc8b2426a15642b88ae41790028579dd241d8d1e85b909641a86ce3d190b636789613d1c4da3d1505f85590ae857a03d22be15642b87ee22b82268568ff522bd0b2347a15642b909a28e909622488ae42d88b24009db6416c98e85d90a53f1c5f28d64f5b17ca4313d1ddd276d8722371898e1f8a1768164a0369d9a3a0ef98e922cc8b23d690a522ce15622c49bf3478a522248a0122cd09242b909642691be26fa2463d18f0622c80b64228fc67a8903708b8ff5402da866bb83ae6f550070369ea13f6d56e11d4fc708a90013d6c9ce85d4f530df93191d1c1ba8d4421f1d19d5a05b821d3caddd250f4f1380e851a14b8f293abdc364d99c6d07ac1ea90fa43907ac53e90e41db07681e9388cd222f28d5d2f9cb828264be34ff86ae51a4a8f2f88a8e2f94c2346595592accb6a38840272108025270dc5a2779e2d005c71a00593fa1c689c25008dce80d93ed270c7121c6937e27087061c687221a9939a5018d9a3ab49c31c68c22449401730887061c687221a98ab2005911244a8d9e3d690fd005c7221c694062ac8d9e1a99eaa3f68f5233f8d1a2708a3a3f188de1c687063ab90664188016797938a891938d005c4ce0054deb36794052acc7121c687224e08d9e30887121c6910e27087064db93724be8ab23c4a2112acd05e416a2462ac9375308c71a4a993ed091c2462bd8de92c6c8e24f349a35b082da63040171c1871a0648016268825e0949006418a3d2094825e1ea960d005c71a1c881922a8900a09c801607b91d9142de5a61f40171c6870641980162b1850a8f449a3158871a03381be) (ReplayFast.packedGroup 6 0x2f287fa5388812138942a33f89627788fce2798fb68ea933d138de060decd1a2f088de80d8d968d0897213887fa538917a20489ee516868a0de92428638f4e4f580b61b796310dec8122f281461b881ba1d18e2238e93d63f38fd202d870e3ad8ef618d884a0dea2f64b649ef138a34280d8d962f088de1fe94e220489723468f0a2909df68f38a1a4049d7a49080ba4f584c2877869e2d792da7fb810e0a88f4102ec6f202e9631138c9723468a4277da3422fb8bc2249a036365a3ce5458b9a1388bce51786fe75e89ee49289124f986f26fc4bcf346868a7c68fb27638d5e69486e24f9a18e49244e32f089265458b9a25c8d1a290a3422fba0363658bce4f984c2863870e49289ee517868a1b881ba7c69b963ec87c63ac84e24d249ef2f08926461a18e49281465458a3e8d094ee271a036365934a8eaa2623efa1de3d1812e38b92e2170a28d25cca428d08bee2f08926237a0363658972461942e54585ce3f58b9a517901227b8bce4f984c21cc870249286ee6db87c6819934927bcbc2249a34280d8d96237897250b951628f8cfe3468d563f38fb68ea934925ccd1a2f287fa50a94e245e8cfe20489c677889ee3cc47fb2f28d1a28f8b9a22489723bf87f9388c6e2388484b271806a21251ef194864e3b58a31404e3428ae4f0b2a997792fedfa21ee8f092fbc9ca8d9977927fdf9a1a787068dc48232fe8821254c25e0948eb9085d75a65c83026f3400f27f8bee3028c0247b800e03791ea24a9d4a2a98252096a1fe26389ae05b99e62828a2628a8216849875213681f205089522ef880a40a9fd2064902d003c0de24a91ea404800e75250fb52e94b1427d84a14c9aa9417c5e217790f9404cc0227f400f094825e41780de24a800e04684d671b816e05585fe3f8c1e23c4400f27f905e0378a1287f898e26b816e05599e628a8216003a2ce427400f0428252095800e7f485fe404907a3f8501319799d53f8d01208b8fe1675c2520978c9a78c400f0428252095825e00380ae675836a326865e78c505f03791ea24a905e75249ff037892a2348f7a28a89fd752c0de0069f2e8229fb5417c1e2094a44241784fa0378e3e1ea8f11155c26662da06e0b785566004a032809d5a0ec9d49756dd5a6585e3378c9b2e151993556dd57e14c95b57a2d5ba14c9581792c4fe2a7a1ad791c5fa7ac5e3702889de79b9ed687a5e33146852e6555e2f0b7962f0fa972a58b5e270079e0b00d8af27e15dff5c483b25bd5de761383a660d5dab6a083f65ec5da30089ec147ac7f647a5d9f72d84b175cdd72655991e0c196d575cdd725cf82ee5c85d730be9ee9756ca020ea990d752da760e99add74ce22e74ca3066bb5d337cf83aa6475d231fc87f623288ad497e2a647f920a1b5925d4d0c8ca5728c0a87388cd4ccd33264e9a5e0e99abd4ccd33268a83be63753330ec83aa63f53273398b0233b53234c993424cc88fa4c858b762c98b60ea98c173edcfa66d83a66715cfb0ef83b266b5ccb00e838b2dc838947ac7f267988ad010d72a0104bf330288ae2fc4d07341a23a47a86de4975ca733b8cde2a58a9a24a8c2d624d8926005c5b0fa99b56d0da460f09aa56b2d8f6689991d685c26681159e724a88cd18cdaca18c4d0788e920918cd9e663f45bb34185ba0489e3d138c63618c84e26d0590768599055beccde24da1c55a9d6a606081865be56a75a9818a60c5c230c7826d6d2db4a60c85326925b4b152851a60b5b477388a9e8b15b4368483ae6d2851a6db5a270e983ae66a590768999056b2e14663783ae653589360a83ae606450b89d8509582d892582981d6b0c3c262b5ab37d78b59689daf60ed9a31688c51a56d58836208546152981d620d8821569955687ca9a0e7587761d855a64f5a136849ac1685da1665e83a66a25a170eb9fb1684c51a6ac59eb0ed9851679e14268a582b60f982a0f097fd673c3ae72898ad4c2c7164c259cb80d9ee205059c31999d2219c56eb6d485466564fcb5ba8fc9648dfae05b821a41a9eee2a44d6b35aa0c1632e3ee4bb58c73758a855fdde0a32057af34b86795dbc49e1259285174d76e17a85d244f57875e1854614698f95e1d8fe14b9aa95dec80a853576f43e92b61759295398c06e398a0d95cdc30270853b336d93b15c6c3ae0f79cca2db560336c960134ade8a09a4c133498d2a3049de55c3e1626cf56eb3498d2e343a27a8e38b160ad800a05c9e255acc6ce47a563714fa2c607a56236a183fa68356176e796166d1561b3498d2a7689de5585c6266a1560b655851664d5603240a02a7c651d347496e13d6c7163d6a38d57fc5ee7be55f717ba34555ddb426ab83e255d55e32b589513d6c5f24c28f5a75c87e2048832a06949f705789f51d3c03a2bc83ea1d351d34749a01569ca766834a532c98a51561c3fe1039a0955dc39669355675c482ea6b851d30c098c1124c94e12451cb47491c9350c9267da494b11383911e1c4460e440430fb804112bc3f612b4767)))) (q (q (q (ReplayFast.packedGroup 6 0x5933681c86fe1369aee1f995fa59f968605b8a5a29281b66a1913a4fe416f54581fd005cf2e777801502ace7a39f40171a281be3cb80ce005874a132a16e036873e3ab91ea058801a845825241240171a28f2e00580aa05ba1fe70d9c6e08d9aee86c8596123927203f83926f0932274c9ca2402423705b828902ac68a3cb80161d880aa08d860686c42371d884d617440ab1a28f2e00581be07d817a76282363908e561159aee86c848e0b080aa02788065d69bb21d493ea21084866f382420d39971115c1560a2c1be7dc4017005816e774a41687f9c6e4ea94c651194a22f59bda1158ec26a140171ba86ce136a0726bb801644e828a4249a851bac0ce1ba872281c428b5f8828a71b40ab20b82c205e80aa1d497590a2c16a0fd83ea6f6828a6834f538fc9bcd3cbc68a06f9336348cfc282a898e03f820d2f8d4da53988fe54347538c782351bad07e4209fee52c46cf1d49b9e2f886ce1ba93a90d5c2c20d683560cf83266f3975a65c9a0e8249fce58a46cf51a943a1b393fd1a2d3d61a28d21174c5d21839b69348ddde3484ec33d493a9348d45e48b488f24d9e351a2d3d67778ec24f5924a4969466131967a5a087de1c3888e549868a509488f06e955a50d8d227888a3e3f38f2e22388922719539492cd066e7875e1369aee1f9859617b9a0e49292ed545daee4929a0e4be8e2a83a8cde5aa8215492c2de0b182da6f3924a65c4ec34f59dde3b054bb1c787dd3b0d3d6496946606ea0721a9871e4fe95223b0935d517ded6551504b74c904950bc6066da513b0f583de0f891390a7d4660a793f94f5d3d67b893354f5d3d650b922e80d925150bd45e088942e48b545f50a94c1516c22250be036462542b80d94b54f9ca3e8ec53d74cd939b4d69aee1f981162969e6a2918fc22a1886a6f381fe0c382f60b7975a65ca096683535b291a2e54cdcbba4cd4fdf3f797314cddbd64b8d2e24d68b9a4cd53832e48d394bdd89260a83a667a52e32e78ba654752db0b698d149acb9e2e9917538bcb9e2e994911bac6de1ba9409259c96638b8fb1492d65e5d651c31ee87be6af513b6f695a65f850035c49ade20e9ad9236c8ae03791ea2364fd30df940a0a0929d3efdf622d342470918e752acc41a2ac4fb72bda425020cd220204f1b7489db12fec4d62fe45d31d885d13c3c0223c641cf1c681cd281cc463c349b3281a2e9266c99a26c4f8b0baa3e13d3c01e5cd4a17008a171231ca162314f337579d6d359c9de3594ab300e8ab11b5c7ee77e40831b5808137dc9f678341cf86381cd2f8cdf62f84f2b02c9e113c3c40e55c4bf73718bf5364c1c23644f0b22a841a4e64ef72d69079304dd5e87da32116dcc1277a429f0df935d05cc1720a785b53adc8ae24a9d213aacda23aa4eb32f58f0e6c94eab52e954938ec39634a4e3723388ad38bdd8e7244e2722b9fe9072c1ca0034e232cd9f7e01f4df71b186b64e54d5f037a421355c4420d941b3056808606c4d4b26d8d0b758a4111cfc73e9014bfb2d2a3312fbcb028078e452f4d7ba76b9a2d2f3c00a0549ed9171c5c644e4a576c899e215c9b51212c8f22124a43305a3b9283ca0e8794a1b39e8ed927cc2c665849ef24088fa53c49e71c09879271c92a88849730389cb211c49632898a2a19b489f5868d0921bc3b66c747fb121976d1a2c6e206e8d221a2808118dc73a34b81be29a8a4670d905a38f899a860457f1168a91138cba62e79529063ced6196414b0438bc1045ca4277d81168f3955e7b58a4277d8116464814a179818e4bc437b75e9921052ca4277d811654aa3422fba036272818e4e092f24d8869a2e98266052994d063ca4277d8bc2249811654fa342541881234684e2237a03636584ce0638cfe50f8f2a17b926202e94028ae9ef5063c4ce0458a4277da34254191922718bc2249953e204952a2248d1a2958f0a8f38a1a237a0363659de22f18bd650090524988146063946e3f586e250f89f21c3889d063c1162909df68d08f0a8f38a1a41492621338bee404a1de1a787024d8a2e250f414b1f19969045c116404a3422728a428f38bc22fb84e2249954254b8b9a0de944215f84ce54286360dd8066898809e04b919a27185ce052818e6e18e262f191c118dc4ce8f3a3422909df61388f0a2fb8a1a80d894229787c67fb936a022902a0db829a06d457f54b8b9a54292f64e08b2666682664da437b8f38bc2249954254b88928d0950a2048a421388bee237a03636589ca2508a5e0de92f64e08b2637d999a2f18bd250184c26c482c60bb9a1a6e1859e1668e350dee3422909df61388f0a2fba3ce2868bc2249a2ba17b84ce0de83763e29269138ca4227295e25de437b133954257f837624494060419001045e3423c28a4277d8bee8f38a1a2f0892680d8d96272837a2fe84e253b95164928a3e2e6857e50b85f282ba1a24e0811621b92e22c99b7d15fcd1a33f814e1bb9d863f38fd23ed8eaa352a3b615f44e380d8bc28d08d1a2378d96) (ReplayFast.packedGroup 6 0x38a868926dc01609a8d2a25686ce2c3964e1ff899a26d8442819877e1f7821a08091a526ddc5283d8e2a0e4858a739490b005826a30c8d2a0cd80fe1b387fe216dabe1e7c032007818a1e7806e3818de608c85120809aae7439ad51ffc032007826a0f09b626f487531e683f6167c59e12c46cf5ee83c25f645d367183c268145c71f59abe6ba9ad6354877640585b64ae459f3a48e0282f435f06297c1092c3165aa416f00c80c100bc35e2c3842283b40033d88f6639e8ee20a380021ff4017005802e092810a05b42ef31e962d092dca26bb816e65c810e6f080f65f8824a20b80a60bb9da66f38c7a0bd85d274c926d0bbc0a603d97e26f099726bb9bda7158c5622a82ee6f38cea0bd92dd0bbdd2202399726bb967e5a1885a21c859e0bb82c66da9a0e3a0a42e0958f9a26d424b05b80f65f8810e6f099726bb9ede6ec85c67699bce31e82f620d85d26a19d320f78249174dd4271e83d26609a0d171c5c633a8bb9171dd2265c9aee16782c20bb82c66da9a0e095804a55b801a02b9c5e162819a870459f6f09aee6f68c5603d97e27559aee6a19d327c5424b0928e52834416f728816e5d69972007859e6f085c66f3821621180fa5f8803201d8dfe3838ee23cf88026ec8ade2ec9bda2bb9611171dd0a05b459f05b8cc62ee416f728816d148c0220e0d6de7dfa0cd05bdaee5d6997200782f21679bc20e09bce31e88467829a0e095816e115c87e1fb965242c881e8dd416f0e09bce5d69972007859e6f088466bb82f231e9e0a6839ede6ec85c605b97e22f99d310e0c59e65c9aee5d68ad20e084562b49bc21488bb672b8b7e6f69eca31587510e0cad216799725d68fba6ec845605bdbc205b9aee0bc801e29b903e440903a4c88902797838208a91c5167d75a6bb99720bc801e03f97e21679bce1718ade7b7882e24d96de72b85d238345c765c975a00c9aee0bc801e6eca3f25b789fa37e8e0e74c8e7a3cf87668339a0e71e9bd9167d9726bb8ad232d8bb672b8b826f69a8674c95e67d945230bc8b4a49b445772a9d3100bc02e042845512bc59e26d445700b84561d29aee6f5810e6f08c6e5979bce33b84ae029827617192d512bdcde6ec889a5b644576bb802e59f968665c84560b082ee0bd82c66da9bce683804a55b8e82162859a75380ae0668521115dbd66bb99720f0802e005810e49b9bc20298c6e1158cee4ca88fa4ce44576bb88660d89bb200a86cd00bc02e11584ae1d2c2c209b44af82382525d69bd612b811221f87ee7a989ce8949fed12bc11203e9bc25f880321d2445700b975a0059aee11582c20c39cd66f344576bb975a6f584ae4029c866f38c62242882e8cc845625ddc6621f44576bb80fe5f889766f68f561149b9e1f7877a115497783383f63db8f3e3828e9e01f822e12c490b6f59bce6bb8c62402975a7379bb28fc80227829a0e71e8cde2e994dd1d2dcde05b9bb2008a04a28544af6bb975a6f59c866f38c6212b9bc233b874a21f9ea62739d7e1d4d33a239934512bdbd66f39aee318875220b80fe5f89c6a5c69a0e6a19c7a6f6a0ce72d84ad1d4daee6f59bce3189cde8fc80fe5f89c6a5c69a0e6a19c7a33793291d2dcde05b9bb2226931d1cfc0367598945178c9468df8fb500bd75a6f5801665c802e6bb85e200783c20bca0923968e0a20b873e6f08c6e01f822e0e0473f00783c20bca0923968e0a20b873d178d75a00b85e11cfd6de1cf46eb062807d178c01665c9aee0bc9bd60f0a0923968e0a3948e8e1788e4e73486ea6a18b6e1cfc0fe5f846eb6bb83c20bca0923948e8e3968e0a007801603f97e200c806e08b83821298c420f48f566f646cf86c8381178daee6f59bc231b816e465402f65c975a6f5967e5a1802e0ed9a8617882c208582ce0be9a0e6da8b0e1088e2a0e481b60ac868b1629e01178dbd665c802e0ed9a865d6868a178882e0ed9a8610b9bda00780fa5f8803201d8e0e3c88ba6242468b178842e6f6825a6f588de30f816e748868a6ec880a2018fba2a68cda0e692ca3449fed1a2c16e6f69bd630f889a4af84d6537402f00b85e30449bc10d5cc36832402f65c975a59f968623785e26ec802e0b082160b382fa3ee8ad621888526839b6a8698b0e2669cf61678b52132a2b500bd75a007a0923968e5e3828f3e1a28a962b59bce2118c5e3e28b2e25d80766838aee6da802e6f683565fc468b5d6880a20b807600c80fa5f845e365c975a20e889a28591023ba82c208582ce0be8f766839b6a2ea9bda10ea0f61629dc1174cf3e8339bd905bc84620e9bce3ee9bb1005c01659f968605b8a467b89dde3f09cba2a1898e04480fe71b8bba6bb939a50a9bd61de945a6e7818e40291c9171c89a6ec44574c68bba38b9bd50a2df061f9423734b8d8a79e88c22628a7905bc16e0059d7a4cd816e00582364bf934e134828908dd4c200581c608d845650b428b862860905bc01605b8289115c5e2171403f2bf803e0a3428b071922e08ddd8a551416f)) (q (ReplayFast.packedGroup 6 0x8dcd2e29982367a39e7927ed4ba34a8b8e8878e3926ccb8e096890a46f8c6a31f9bba3d5839e30593662d1893d245c0d208680162db8baa2458bde12189fa26ca12d2f7cada391491734a8b8e11284522f78a4624584861f789f9245cb022d789163064bdf84b8c6a632996a0b19a052eacb6e2f78baa0a289fa1218b022b69c822d34bab84b8da62ea84852f7cd2a2e384522f7828a27e84862c09cba3064bdf1f78da52dbd37e2db827209a8bde0a289fa12293b12f7e12e12287852dbcf5634a448731a8c766f1427f7cb9c6d034c21a2f780d22998c0209fa07235e87e608691a209b8a5a2929376075a1f109fc21a0348c062f7801609f9dde408826a120866d09fc27e043a39d09fcc06777902209a84863d58bfa73782c230c8b6e269a13a36e832209f88425204b6f03f9c8633b40d32f780d209b49b37b8a13e1f949a737a97b20f597a9034cdaa2f782520868b6e33b893624a87e673788ae17e8a5a0d29fee26c8a4a4688e2a03495fa2699ce28b2a2962574e2b7389c2a2a58c2d37ac3de7164dbb5a583de5bf4dab0059dde1974bdf086801634a8b8e2f7a3fa81c4d530da8b164c04c2721096dd2f7ddde34aa20e197490b2428dba5554bdb79a8b5d2edc4021e74bab7358b6f0d387e5086c21a1f5c7d6005466f19b92b5265c9962878d812bfe3ee4ba4af71d0a27127ed0fe53247535219479086c21a09b89fa2bf8cde0058752086834a2bd4aff27e965e08649fb086801627e826e2bf837233787522db828a29685ee1f7a12e738a23250fa2161c78a9a749940281095752dbccde1d48a792bfccde1d4831a2bdc7e629ec7a253249fb7218219266cb6a3c2490b53494bd216c30e0b69a011e1cdea4fe466f36e92ed174dfa646345c7171974e0c19b5d171c30e0c2972d0f8ddaa0f883de5f7427f69e9bc65c697d5086c21a1718786005421b00585c634a990209f97120b399c60c09ae20be9abe26882c25908b0e266a24224297ba6b59ae6005821a1f7878227e45c709f8016242866e12585c61d482c234a810e339a0aa21682c62bd8a7a174485b65a885a6584af70bd8a8f0f09bc529ec10e339956e2c3a0ee110a0661f7a27235494cd19bc0162428d2a09f86ce26d866e0bc830664e89a20b0964e2c3899a2568496819979a65a821a1f789fb0808ba648649b726d96c20c3996526dc2f60bc974d268c44238a46cf26882f20b196e109fc01609f86ce5c487876b9810e33989b66b746cf1e18ce6005875209f890a171866e03d86ce65a996226dca7282a92e11b3c01634a83c21b39bba0fd88aa29c87a212c8e923a28e963a68dee3ce8de63c7a0c62a3823e24385d2354817a20b804a81980ae11083321f993ad242c26a00547ff0fba0b91e1c01609f810e34f975119bd6c20f09751178caee2bd9a0109fc0660058d2a09f826a1789d2270e87866b799026b99aea6b8884600783563db8e0a7828076174803219b97b91e1dc3a748806617187fe65a99666588b6a2bb88468338f6239e8f3a25185d219b979a0fd88aa2f7466f096895a1e1a09a3dc80520dd81d22e4858a165866d1ffc06600783c26ee9bc6211a0ce7828f6e1748e0a5b786ce2568f720dd858a14b9b3d178c5e21f5cd3e6b945e309a8cde34a875217185e265a996603f979a0fd852265787a238b84b21f78e928fe8f6a2a6835620b8809178c26a0f09bc62bb80fe5f683f61e884b23a48f6a2ca4523210852109fc01634a827e33987fe09a964e1789ade6b9963e6ba8c3e2da8f0a5ee87d606d8a46216ca724b845e3005827e1ff826a00d8ce61d485c62518e72382890a0f08b6a17899623c288a62169799242dbba65a801e01d88bf20b883a3ee9ba9216c94639e8e8a39d8ed20fb8af6005826a34a83c22da99622f687d635393d222f84b27208da91ffc01609f8ce634a826a174a24a3dc87867578052111895a8779d7a3699cba03c45c76f483c265b427f17180360058d2a09a964e09f99026b9963e6ba801e30e8b6a2bd80fe5eea0c610693f239c8e762298e0a3b48ed62f68d526b5806e060984e07581e61969fe51f5caf60f4844e8368e6a819479f2bd939283647770968d368f6427f1d480fe09f879e5f68c266f48776831479f09a83c265b89460fb877739e8e8a1a2c7a212c45e30f0996e2da85e1171c016171826a1a287766b99aea30e8ba64b5477700587521a2801609a85d217192d626d8ba665a468b005826a174885e34a833603f868a640885a5ee468b1d48776657996e5e6993a00886891ddc26a1ff86cd174c5d2630475331a8c526f445c70058d2a096826a171990265a996e6308752256979a0fd8776110a0661df8eb61f782023e791a51ddcba649f4753217995e008996e6408c3203f83365e6993a1a2c0321d445c7005826a5938c3234a85d22428b0e25686ce26d868a110a066171899a1f7821a080878246945c76ba8d520969abe1f585c61dd92ba2a696ca0e7468b58fa0f60e4879e6af81b6) (ReplayFast.packedGroup 6 0x6ed4aa35358be127ec9fa26c43d70f583e669b424365982426e949fb0349ca208180d23228c9608d89fa1978b762ef8aa22a9a0de0da8a5a292a2be04e9fe127ec0d272882060348c8a325836e216a0dd1fdc3a669c47f31fc87f638d4207034820627e8c228859cd9308c28a034820627e9d427bf9cd92bfc47675049fb26c820603489fa2b89ca927ecc222bf80d20818b8227e8bbd2bfcafe30882368374c23136865d2bfc9b219780d232e80d2081a1121f7485b2bf99c62bf885a5b846cf72880d1081c0d27288206102cbba034420710280d208189fa1b387e62428a5927edff22b489f30438ce9242c26a2ef95aa2df8b7a4dd81d68b046cf0a2840a08180d219786ce03f80f67fc87a333a8b4a3ad80d27b7826a2ef87a22b08b7e2dea0323088d811e8ca0229c952222e87a24008f8122ed47a23894a11b3c9a611b9021102c206100c4d624241430048141081c8ba1b389f227e928a83789a6102840237aa2168e3872203f86a63968a724a491b64a7820606e8e326dc826927ec46a1c7a0dd22ec6ce27c84da13088ba03e89f922ec8ba4a146cf35f8db618b810e03d86ce269846e38e8a726ba8c7e4fd4e3b3138a724fd4db735f80d236d9d1e2aa92a135fc0d235f862e08d8cb61b380f6269846e29c93f935fc4da27cc66e27c8d7e18b902203d89a5100d9c668b84026ba49f319b8d7e11b80f618b46cf6b789f267f423708d99c681b9ae118bc62e1b399c535fc0fa35f4db70428b4535fc9fa4089d120344d7b012819617c81a289f4bd32b68f5d0f8c3e22f445c71719ae26af83125c449b726d99025c483026b84c5b2a6839930ec3ee5ca89452e1cb865b04c1f1978c064084bef21097e64734b8b3848df92e1c2425d1404f011804d269c9a68f74b5752e866d2bfd5660b782da5d34a638709df118bc6ce18b990126cc9b284b4a2f4a08d9e4a34a2b1c58fc905dc42e8858cf205d49b384a8d9a55641778858a61034c0d226c801605d890b133828905dc26e0348112242817626c801603484c22bf84ce28a8a2e84b4a2b00580d226c817624284c22bf84ce0428a292bfcc3a3169d2a0cb887228bcb16426a0e60ad8716343805e3618a262e1a07d28ac9b200580d284b8afe8e3841683d87b635e48bb36c928121ccb022448c1e4df8b8a7738b55104da5e6d883b664e4177034811224280d2133801621c8db622e80d230e842e316890a26c8b5e3918bee4df80fa05d841209aa3ee1c5870a1f592e23f49a7d22ecdb24fe487326c890a0348db6005940284b80fa04284ce2bf8c661ed841210b88b905dc81638e8a2e10488ce1ed871635f8a0a28a8c6607c887205d9e3936dc90a13080d1242c9b2005828b242828a36d94c1396d9fe69d84026ef4c67319a44a6784c6731982ce61c9939319d6c20b2972d316cc666ee8c5a6ed4c673198c726f14c3b3969bbe30e9bb9396cc4e3199bd12eac59635e47532ea8751394d96e0ed9a8136ac40e49e4bdf2f79ba62119745104c41236a4bdf20d883a5d349b303484d609b80d2136801603489b21358bdd2fecbfa6f14e432119e252f7c66e390865e301a0e6426821e0ca842e3288cae35e92fa393826a2f78c6a1e0820229c9225393dbb665883025d24e430428ca22d1866d38ec02655e83fe57b441310497aa0fe97b1104c41210199b538ad6c25d483b65bf4dbf36e9926145980d36ec512150985d36ad7ca67d83fe69b49172459bb935ecd7a65996c20c4993935ecd7a0be82fe5d34da741785e64554d7b6d783025cb4d2b6f29a7a10397d531ada6e65683b66e549b326c80d28238c692d1cb464744cd384782b122ed6ca22e8d8926cc01603489b231ac11233647d71f59a052fed9660ed9a792d1cb460b482ea5b04bdf2db97d92ead48636895012dbd79a0ed97b12d3d6fe5d5840e5a54b47659974e0b39a01102cb461029a0a0fe9a812d1da6e6e6840267d44172658a6689c8d8e262a2b5102c41610299b529eceaa43e4a638f68d8926cc26a13284da1358cd203e8a6226c9bd269f97da103902126cdd222458a7219790225488a6626589fa226825683d89b23e68d0e71d8fb9298c10a13284da1358cd20e6a1ce0e49c522a68aaa071865e2d68a668f1937626289aa6b149fb27e9a0a66d840e5ea49fb27e958610097dd27eda8210697b126cd95e0ed9a71245da760ed99611f5d8c20ed99b51dfdda25c4462f0b39711034c0d21f544870eb9a5d08dc2360b182de659423763082f6680421b69d83d667f40d324580d2086801608d826e34a8b8e18b8d2a08d826a3d58452819877e1f794d24ab849a242428b36f94d108dc23612189b20a28a7918bc62e3d549b308d848624289fa0948a661f9834a0c68a5a1f79c667388d7a88ca01a2a881d67908986263a18601842372c082362b6834e2d39e6a1f9890a31a9b621e694d2530423734a8b8e27e89b208d862f3f0898a18b839d08dca4634a8b8e2c09c7238e81c608d8d7e82a9e1e25f8a61))) (q (ReplayFast.packedGroup 6 0x4949462347918a8f39e6a53d9cba54c81ba82a88de3f0898e26281461d193ee1c784c23638d922f195f625a92e63bc884927cc3e20e2a3ce546490b25f81b5127e3020e243e38ac94b60419ee28ac918a8ac849e0f8467f3f0898e82a80fe71b464306192f516dcd9a16d438b0e2810680d95527778d9a553438b041867e82a88de80d9cba7779552546954e54c8d1a7c08389127c1be0418d210e2ca3e8ec8ba64d44107041838a8ac94b5105cbc252d4107041838a1058f1619041078ac8222494849e04184160e28dd61ce86a1231cb9e2e9923d1e8c93a9038bc2116477f01280ad1b8e0fe11c438b0e28dce12ac116553438b0e28dca04595510e2c49e1ec81060459c821a78dce365867e4d48b9e2ee9f4a8ec8fb23c184a9041ce3e041838912acb9e54694f6518925223f8fa61b895322499be9127c77e1e8849e12a8f16455931a1708e2e2ee81e2899477f1e884aa365869e37281162ee954e170877e231890a462477f17084b61df490b4d48b9e07896ad231c9da7b147a38ac849e1e894b51b7c6e21b791e122eca9a7fe485b2a6a2ca3a947f70449a551e8c11636584aa1ec87ca1f18dca55381161b384b6720869e1e8877d12bc4ae43547a3494935251895522e786e26bf9b6e122849a71093ee8e981fd1dfd432518918a3f595511b3c38a03f8e3d12dc1e206944af46686e2451449f1d884aa1278dd61d88a4612d449f1d884aa3c584ae12a849e190e2b2462449f2ee8222475849e2f09251127cb9e1278112078971e060985112bc76212a8f161d884aa1a88642291876212b8dd5190c4aa166c59a46445b72e693e5166c22249844b71a884af06f8d2e1ce905a08488c638f44ab1058dce84c94b5105e32a2918dce12a81be10544ab84c845b0f89189105c93a28480ce711838a22b898e1a8863a19093da723960d0f8c222494438b2919c362638a7d092ca4671f8a7d08dc8d623489862828a7d086dbfe66183b66a342072f08805040c9ae34240d300c8389005c016015c20608681020158206086843674a80d208d824a0f88c9611695ce19b8416197445b08684d60f844172ea84150f8c28a092c21a1368056081821a10d824a42695ce8e389b1092c4ce0864237015821a09280d1086c21a03d8205086c056081821a42680520f896465738236116841616585c619b445b08d865d0f8c2360158206086909a0f880d208696aa015820601495ea26d81fd08dc056081821a1f984aa1f7421b08180f608686ce116820601580d208d8be603f865e12b8cea2b487a112bc05212b8a7508dc0fe1f9833617b8a7633a421b0a2820603f845a0349d421b382c201580521d887e60cd85ee2f882be2c790b221f8236280821a29c94f908dc2363a484b664090024c59ad912be41630080f1123cbde31c446319791be227445b0158206118848e116833603f8cea0a2445b015820603d80e222b845a09580d212b85b62b8a2d512bc056081865e123c45a1f742432a58241102c59a12b44032b88bbd086c21a820884212343e32bd865d086c7f65c4420701580d208196aa0f8810a1009d4274d840a32584da408821a34a8b4e0c0866d1a2c22e4aa44030f884ca13082890f8c0d208196aa10284021df9d420f8868a33a810e26d92891a2c2061df805610280d232d8b0e1a2477f100840a03482065aa877e33a810e26d8b56837477f10280560348cb6216a30a1df485b19780d22b48402216870e72a8471216c40a034805632d877f55b8119100c40a03482060158b1632484021a2e0ee046440310280560f4845e1f78c1d090caaa2ef421b65b979a10398e1081c4020158256034840a30c91ea081885a0cd8cea24d82427b7821a7509cda0a69efe7fb8a79086c26a0cc831a0cd82c20f8a082123821a3cf8e9e1a2877e5ee424309a840a0818056216833633a89360cc831a47a82560348a5a7b787de84483e2820848e2428a9e7fba2c20a6a43609088424f1485b081840a015885a0ce89f1216c0d286d840a0348cb6046480322e88fa23994751fdd6fe0e996c1123d95e1fd9ad9086cb362ca88422bb9755081c40a01580d2324820608642435b0852e5c942373958ee62e182423d3995e087c022200421b034840a322823630187e60868d520dd821e027922d08dc7e6197421b10280d20158c920c78119081c332046405727e82061028c060348c8a3258b1a01596aa75080f608d89a64a240572c689fa081840a30180d23248c8a3258c3221696aa750805675d821a09aa08229c92ae12399c66408e425c4405731f89fa081840a30180d27508b1a5aa8c96322885a3008c921f7872203c805642c887e09a8a022f78a724b14c7f081840a0348c9632481192c6c9fa081840a30180d23248c9630c9d4231f80f602989a61b3826a2808a728c98b1a4ef4c7f3228c9631f4d8353a94fa54788e254d421b0869add35fcb767474c7f728836d31cdbb65d288426e84c2346e92e92f8cbe231f8c726b84be36b78c76) (ReplayFast.packedGroup 1 0x3e30df84828119a2a0b299ad0e2ca3e26f41070f8849e0e2a3ce041869e27c9f4a76ea3ce7b8954e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,3331477452921895407655),(3,32400817810),(5,34418554940),(9,55399466),(11,16035439529609),(15,20213067698215),(16,1035019521879541567527),(19,8670640303837831),(21,17622300164668),(30,15828877396617),(31,18151616032777),(32,4512335069474330),(36,6978554304994439),(37,27026076295),(42,10387092936349736),(46,1182883747329690066463),(51,81543),(52,3911039375384073),(57,6837815878689935),(64,4006810751321329831),(65,115389),(69,59091649),(71,13357122403989),(73,31590016667),(74,12252775786643),(77,7507627572015766),(80,28496965781),(82,59091593),(91,9505146761122825),(92,8668024526164615),(93,17626462249643),(99,4006951489753675435),(100,13285449297452),(105,24736245896),(108,29039342215),(109,15285306875051),(112,66962073),(114,16589218720910),(115,25949982879),(116,13356719748742),(118,8811376984816277),(122,25281258660),(127,86056),(129,30253617349),(131,21381065870),(132,8811238468959898),(133,2365369207839256508457),(134,2180902048993206372397),(135,43514104329),(141,16385489084046),(144,121575),(145,20287171626023),(146,30253596302),(147,14311925762056),(154,66092),(155,86181),(156,59855013),(157,51728549),(158,12668049640072),(159,26080788110),(161,10347922430381574),(162,32271073409),(163,10351220965264902),(164,13149891808911),(167,15418172948523),(169,8140465103265430),(170,2236279437564038966930),(171,12530342776454),(172,15829952975015),(173,15828877659782),(174,15829951401606),(175,15829952974470),(187,1894366182268489231),(202,32124522121),(208,46484105),(209,61174437),(213,12674016471191592),(215,3393190610472279049),(222,6697699688140959),(224,1025688344581793124868),(225,10492233332577802),(226,1182630138306683237914),(228,48848043),(229,31455796395),(230,61430955),(231,61437099),(232,16312201208491),(245,3429362069131255335),(248,870541814626131463920169),(256,62248101),(258,4006810751190003367),(260,2180108993246312558637),(261,30253613120),(266,31856088719),(267,62743211),(277,8354667073717384),(278,28495654977),(280,2365532748931426501761),(289,1737314581096188371501),(291,4186672297880359484),(292,55407795),(296,48792125),(298,32271336048),(299,8949633579515416),(301,25415463560),(312,62970413),(318,25012299410),(319,32529542323),(320,32528492178),(321,32529540754),(322,2180036724131590326804),(328,2003297341852884489),(329,24753937347121),(335,25281251476),(339,4617889892538796553),(340,4006950936773473429),(341,889431280557622005357097),(349,16655798593191),(350,8178123510204457),(351,15831159361167),(352,1755833985930114184338),(358,16513920720961),(359,529496370439674709412868),(361,16998722261159),(362,13081444705446),(363,8989224867032751),(365,26130476472892),(366,1755797851649368208022),(369,4185967784194242601),(372,17484851773976),(374,8953343619940888),(376,8175715895529020),(392,4258096022131628091),(394,16042560686760),(395,3392910798750775337),(396,4257884090190032941),(397,34284598943),(400,2179892327468524395033),(406,4006951489216804523),(407,34150121601),(409,13081982624938),(410,3947257635310089),(411,15418976698920),(415,67224223),(418,3609646659247558681),(426,1921997983236976035849),(428,2143576213353649967630),(430,2199348791139014054414),(431,3840672102620681),(435,59079839),(437,13839104033945),(439,3464897469303782971),(440,898931462159047847648390),(442,18151620497417),(458,25146769049),(460,49110687),(463,2002134881976193540),(466,84521),(467,3947871806180879),(468,8952250567295560),(473,20217631886863),(476,8316593255798849),(477,17279518606507),(479,13766487781513),(481,17484857541166),(487,1035021001272032513545),(488,32405535809),(501,2180108500390225402406),(508,54625934),(509,4584115860775192206),(510,8456229055914541),(511,10351839843208710),(512,4042487016460687936),(513,55677125),(514,59871429),(515,59877573),(520,32407133838),(522,15833181032070),(534,4583729727922599059),(535,61186757),(537,61180553),(538,16524004139688),(539,2365440840735095281189),(540,2347068378107919028366),(541,8354461990884038),(543,15970888681608),(546,6838846670838918),(547,16588422595737),(549,61447371),(551,4620674625356528802),(555,105667),(556,26213925401),(557,7444458926604590623),(558,32273978056),(559,2180919777644983384073),(561,16513909414430),(562,16383207118022),(563,14321487285390),(564,16383207117966),(565,16383207115918),(566,34142510239),(578,15285308710059),(580,17487022103726),(581,2180469421953995798573),(582,16593392080073),(587,34423030473),(593,20218437193225),(594,25684432527),(596,49366676),(597,55937177),(598,22995357327),(599,29583837332),(600,13975604524722),(601,26199333843518),(603,1182883430601354145311),(604,4294723985883095215),(605,15970888665736),(606,7642263195390348310),(613,34426707155),(614,2021525599668948495),(616,16037322249895),(617,3392911073898690607),(620,34154332289),(621,4185967232827815977),(624,8177095001846408),(625,32400839855),(633,13288141058223),(634,3405734601147296029246),(635,8458844699402829),(637,27028450969),(639,26088928927),(640,3753621669412905005),(641,12885122160547343),(643,34425663201),(644,59088543),(645,22279761463817),(646,26745981390345),(650,4620671320913173672),(651,4583550500527692840),(656,17556538488495),(659,24206461149257),(660,273595754514950913516906504),(661,1755833880101017120823),(662,28504847017),(664,3501067282336262281),(671,30256771280),(672,4511848055746174106),(673,34418833616),(674,34418831568),(675,2180901762968771123749),(676,15828877659791),(680,15420864127569),(684,3912966606691850),(691,4367979984651125922),(703,4295778621809577102),(705,17487962428086),(708,17487962431158),(716,61165221),(718,8987158718281390),(721,4185966545633048617),(727,32273436840),(728,8458015786717726),(731,1737062170685143538190),(738,139017),(747,17692776581329),(748,32140282033),(749,1035021001271629860361),(750,123117),(752,59091664),(755,1163827537165161588667027),(756,16523991273125),(758,17624459494056),(763,3947875437662217),(764,8531211577286306),(765,4602166747720937122),(766,2180901767518229657645),(772,4601426638014340762),(776,4331348507741970472),(777,4759500312589111812),(778,8175442374234153),(782,2021522502997528073),(790,60120235),(793,3393192273727485993),(794,2180145162780820404269),(820,12530343563431),(828,25684435627),(830,66971314),(833,4583551325974347839),(836,27963249287),(837,2227128407416117485736),(845,8847113526539938),(848,15489711562376),(850,2272956331814239162006),(853,1764984912863398545544),(854,13150567358104),(855,27832172185),(856,13449243307596862),(857,2273154701307704062614),(858,4582213494395928104),(859,59060865),(860,7613180688282248),(862,2051378419188260221577),(863,32275028713),(864,8459670165446737),(865,17626477227198),(866,17626477223102),(867,17626476174526),(873,13216727986729),(874,1847814831323652837391),(875,2291987043023356463),(878,6626913899541029),(879,6626916070094905),(889,204577),(891,203559),(892,27952979976),(893,27025814164),(896,203529),(898,207625),(900,199439),(903,207631),(904,3947874893180937),(905,14179742852239),(906,2180108500249028352520),(907,16518472826925),(911,49888910),(914,207649),(915,2143575933390501738537),(916,2198555244319261095981),(920,1024624368480483019780),(926,199463),(929,164653),(937,8812203233877139),(939,8950049662385814),(940,1182883747260702948399),(942,25279678612),(943,29578589844),(945,199487),(946,204607),(949,54105771),(950,20217631100425),(952,201541),(955,208709),(957,1088250829250164868859945),(958,26749511816),(960,213837),(961,211791),(962,2021525393510518287),(963,3912966614556169),(964,24742807700),(965,32271335577),(966,8388202033915022),(967,207697),(968,208721),(969,7444104811786046486),(970,3591766269508623),(972,2365785440754230715055),(973,31998186126),(975,208745),(976,8174891275718697),(977,25953136815),(980,2365369490963500667452),(981,62741675),(982,17626462252697),(983,16524007002279),(986,203625),(990,16593392077966),(991,62747819),(996,15973171958408),(997,217969),(998,26086294679),(999,28102444191),(1000,34418830032),(1002,11759150178277958),(1003,33200091784),(1006,61182149),(1007,1163919969537734050685590),(1009,17555863727769),(1013,8813154168345),(1014,2199366597185455856777),(1015,2171499380147937171098),(1016,25415476388),(1025,45956761),(1026,2365441266262491559981),(1028,59091621),(1031,8390126304813617),(1032,15418978271790),(1034,8316454741559341),(1037,26212352577),(1044,13357528466591),(1046,34288006815),(1047,22588457529),(1049,32677941928),(1050,3429292678999260818),(1053,2365533101605555101864),(1054,8175442374248489),(1061,4186670920545378345),(1062,32122162831),(1063,6486180192350256),(1068,8354667072948872),(1069,2365442813545666369577),(1081,3464685942296825865),(1091,59882181),(1097,6803665794719897),(1107,14594338767391),(1128,62758091),(1136,4636504151418761264),(1142,22825623917613),(1147,4006951489753151147),(1155,12806291744286),(1163,30115183768),(1175,4583551327048089663),(1178,16513104108056),(1190,2346201817734237156392),(1193,16655798596275),(1203,2273100658525699920039),(1206,2364179410627099641865),(1208,32271030880),(1213,4257602202086955540),(1214,16449639108775),(1215,17618139181215),(1218,17549418646681),(1225,9023792384680112),(1227,59019308),(1228,3393192961734897709),(1232,8493755160693931),(1237,3699591021080585),(1238,67224241),(1243,2180467588098120782405),(1244,13150567090324),(1245,17209721459866),(1248,17488499274923),(1250,1025255083605281739782),(1251,10382141768862724),(1261,2346201392622937601567),(1264,4006951212189050515),(1270,6838780099636358),(1272,17549285998233),(1298,2346201810574659575327),(1334,15420035998287),(1348,7331017712019536),(1368,8178123507044393),(1370,7858783027546153),(1371,31320526473),(1384,7858783025449001),(1386,7859057904404525),(1388,8351984325320875),(1389,14523743414308),(1394,62740111),(1395,12530342776463),(1399,4619545076330201133),(1402,16036109831814),(1404,8178122433841193),(1406,9023786602034863),(1407,8176061791425188),(1408,3982511666657339),(1410,9019867572283520),(1411,17209454072986),(1413,2364612604068494342203),(1416,2364575941122489874479),(1418,12674084645129765),(1421,16655395156132),(1422,6803527818895535),(1425,16035036089990),(1427,8318861535430701),(1428,62236869),(1431,61164169),(1443,4620004879959654445),(1446,8318034482592301),(1447,52529817),(1449,6485626675287065),(1450,62214309),(1451,8313700577473049),(1452,2069175407332450659870),(1458,17626474052795),(1463,9293627406422532),(1465,8354394079863962),(1466,6697974697589820),(1470,2365533101605557461160),(1472,28368265881),(1475,8316455817369660),(1477,25012299429),(1498,2365369278208000687145),(1501,23932512403),(1502,30660733640),(1505,12668320696368),(1515,8985096728695962),(1530,3947871403527686),(1531,59869844),(1533,6904026008852156496),(1558,6627330270242872),(1565,6697697131134008),(1566,13288409755823),(1568,17616925173888),(1581,1737170469839078444068),(1585,8953353441747136),(1586,16522783293992),(1590,4257672983957496877),(1601,4258095196422569005),(1602,2180253249584195723309),(1644,13080365655087),(1647,4259575140955775544),(1648,3429363253768696978),(1650,34418797202),(1651,2364160833278637790740),(1655,15418175045683),(1668,6697699017522224),(1669,3176526758849305129),(1671,60126379),(1672,14523743367716),(1673,4620000817427274283),(1703,2365368574519478876717),(1708,2153160793249573589142),(1712,2365439855572811008532),(1714,2365440843636904319524),(1724,1967268544432590345),(1726,27982946668584),(1744,2365440843632050721829),(1745,25011505813),(1746,12668319115306),(1757,4258729064066504784),(1758,9023444998210125),(1787,32400825992),(1793,2199422119911302156368),(1800,43862665),(1801,32528492181),(1802,120485),(1803,17556668756628),(1804,25817591865),(1805,49888918),(1806,4295746327954907708),(1807,25550470806),(1809,59093200),(1810,2021311945715502607),(1811,6597218146119605291),(1812,65887403),(1815,26080786054),(1816,2021311945715228169),(1817,101029),(1822,62740135),(1824,115401),(1825,119461),(1826,581372385701554392704290950),(1829,63530651),(1830,16524813650120),(1831,10351220562611727),(1832,121509),(1833,2365767394338899583150),(1836,53310635),(1837,185137),(1839,56732308),(1840,55939732),(1841,13288273962661),(1842,3911039375396367),(1843,26757124263),(1844,199467),(1845,61165733),(1846,62223531),(1847,52529829),(1848,116901),(1849,17205419931314),(1850,17692776581297),(1851,46485157),(1852,201515),(1853,8670639898856598),(1854,3392911073873251365),(1855,4186954599242474631),(1856,8354875116201114),(1857,25012299435),(1858,62247601),(1861,124653),(1862,16518358590119),(1866,31319215759),(1867,29978866324),(1868,4618312797868064813),(1870,1700385279739406917256),(1871,63824109),(1872,62217387),(1873,121457),(1876,31870783656),(1877,62247595),(1879,34426681015),(1881,10384342939601924),(1882,25543128217),(1884,4618172059567063081),(1886,49114783),(1888,13353361943174),(1892,151311),(1893,25952075418),(1894,7929841245044377),(1895,12709263508266024),(1897,62773993),(1901,34276195990),(1902,34284602015),(1903,26080788114),(1904,17617465723008),(1905,25953123990),(1906,1140280033179974147004969),(1908,50687647),(1909,13288006053552),(1910,34274623126),(1911,67232481),(1913,1737170468588169218580),(1915,17624583207096),(1916,13353361941641),(1919,1737170467761924885000),(1920,15212555105970),(1921,28639063705),(1922,2021311945312571908),(1925,2364142396675182580260),(1926,16588417872526),(1927,34418833624),(1930,49888921),(1931,3947873821806095),(1933,14320679863449),(1935,33200091796),(1936,14663329327750),(1937,25948402324),(1938,8211727604344488),(1939,17549555483807),(1940,28494080647),(1941,15971963998856),(1942,8316180130486293),(1944,24607800974),(1945,63292105),(1946,67224265),(1947,7613177733124230),(1948,25682599083),(1949,25949978266),(1950,17626476149947),(1951,25949978262),(1952,3429363253768696981),(1953,166665),(1954,15348377135140),(1956,13353361944200),(1957,8316445591110201),(1960,41759374),(1961,55675557),(1963,13353363518101),(1964,24740442772),(1965,3811562971044455161421),(1966,33191962760),(1967,27026076308),(1969,14868151087752),(1971,8706511870202504),(1972,17556546616507),(1973,109209),(1975,62230725),(1977,21223462937),(1980,34276210354),(1983,17626474837679),(1986,9024755802143919),(1987,17549017314994),(1988,17551300312730),(1991,9023792653389488),(1993,59080857),(1994,34288812751),(1995,26080788119),(1997,33199580821),(1998,28501160085),(2000,30120426648),(2001,21246296620),(2003,15283955259029),(2004,12527371316255),(2005,16513910227481),(2006,2180108500249846241806),(2011,41756302),(2012,23798297750),(2014,32399263913),(2016,12706511497464836),(2018,29577264788),(2019,25953123987),(2020,1737206709590933658155),(2021,13357122403982),(2024,26088129695),(2026,32405553817),(2027,49888915),(2031,8494028689579144),(2032,8809381163263135),(2033,13354303829641),(2037,30784711859),(2039,8987161402103450),(2040,13354303825033),(2041,4006951489215485594),(2043,14663336150150),(2045,3176525669672703001),(2047,9023788612148395),(2049,62233803),(2050,15212555105962),(2051,9024748271529139),(2052,59091663),(2053,28639065748),(2054,56732356),(2055,8460704186473646),(2056,15966585308808),(2057,14663336150175),(2059,67224108),(2061,67224277),(2067,1755761611263844315184),(2068,9019867575418928),(2070,28502748312),(2071,12806293055020),(2072,3428939450392531495),(2073,4258096021861596205),(2074,1755833598076016681005),(2075,3392910653373043239),(2076,17624583208124),(2077,4330504082799492623),(2078,16655125669525),(2080,4185967233640484909),(2081,2021204812185488911),(2083,61170341),(2085,13766353039497),(2086,31451860623),(2088,7858919386936360),(2089,20418156575),(2090,67224272),(2092,156425),(2093,9059870506851502),(2094,10351839440555526),(2095,9292596612697092),(2097,20218434833935),(2099,12674015925658152),(2101,16447352950406),(2102,10351839440555529),(2103,17484855968296),(2104,4041358912985783336),(2105,16448428265639),(2106,12530342776457),(2107,15828877659785),(2108,15829951401609),(2109,16036111405223),(2110,17692776320168),(2111,16448426692230),(2112,34418827417),(2114,4041639275942919704),(2115,23398797477),(2116,31860293291),(2118,4041146698897313823),(2120,29970737288),(2125,27970078361),(2130,9058973100593200),(2132,59091651),(2137,16243077761132),(2138,2180469422367125315629),(2139,50683551),(2141,56732355),(2142,4620181697868947631),(2143,25140472974),(2146,25953123993),(2147,48062111),(2149,17549553910943),(2150,17624583206575),(2151,13838695608980),(2153,7614420870335624),(2154,7083486392946823),(2158,6977933679333511),(2159,28368253588),(2160,12252776573075),(2161,31602348200),(2162,28360124552),(2163,53304491),(2165,48846501),(2166,7755155661992082),(2168,8952249627277496),(2171,13288140271279),(2174,1182883607762182381630),(2176,14663329332885),(2178,17626476151483),(2182,6803459233362068),(2185,16587347818680),(2188,55921300),(2189,34288796347),(2191,4294124475286101127),(2192,16034633436815),(2195,31858449579),(2196,8177645701632135),(2197,22552),(2198,8811239547180186),(2199,63292097),(2200,59091604),(2201,8316176096614425),(2202,16317309627028),(2206,4440069733091471014),(2207,2051487103507484191878),(2208,2180901626364667392041),(2209,17626477200055),(2210,41468460),(2212,14937676148402),(2213,8811378329097365),(2214,17549017314986),(2215,17618139443369),(2216,4331350229764632752),(2218,2365440418530687476269),(2219,2355966573977028871303),(2222,30254928037),(2223,31867382420),(2224,62237332),(2225,32529540757),(2226,34157218490),(2230,14251955674760),(2231,32273978024),(2235,13971837233798),(2236,55936663),(2237,6697629893874318),(2238,4185544952321740935),(2239,16517672780346),(2240,66970337),(2243,17557083483823),(2244,16037456470680),(2245,15489718126728),(2246,4510861583625320090),(2248,34288006839),(2250,63292057),(2251,4602058374685478030),(2253,16523999670961),(2254,17557084270255),(2255,48581257),(2256,59091657),(2258,5372203513187933706),(2259,17692237070513),(2261,9024748673658544),(2263,6765857840594975),(2264,2356327848965063929506),(2266,15829951401615),(2267,32400837807),(2269,14664277247110),(2272,14940098106510),(2273,8495335842613384),(2274,32400839343),(2275,17626474054327),(2280,8670293209736358),(2283,55405747),(2288,31590016658),(2291,34284612289),(2293,33612203679),(2294,65893547),(2298,17475987358238),(2301,28639065753),(2302,31457640107),(2304,34291417277),(2306,2365441265849369393197),(2307,59089049),(2310,16035440316038),(2314,16655527532178),(2317,16656067552917)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s26182,get4 s26182 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s26182 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f87ae078850a14a9e5a4b88a72044951114ad7fe60198126068626144cba62e79455142c50a14a854279683b6692450b14283b660c851260b43fb36f8e3a1f283f938ec51604f4dbf04f87c21f198da6b281e214a9ac26154bab04189b1176cbaa08985d92f1d57e0aa495325481e27a295b60aa495304f8fe209981e207b839e2a697ee2578a5a07f42ab72c81de07b9fe5004c2aa0049085050c3a66074013004822e3fc9ed6428401342a801204181c20508aa68d09779004c2aa421895242a80123ff822242a8bc69038ff12f1c11225440130048bc66728dbe2f08cd60aa8dd536fc0122f199ca06f8a4604182aa36fa1d92ebc1be7dc898e2eb4dbf9038cd63754baf0449c45254c95242a49cb14c852e607495309682520418aca29181062eb89da272814305089512ebcac22a98a7e2eb9e1d14dc53636f45df177826612598fd2b2d02a04f451718c98da07885164bd43fb07896090aac3fa2b08aa62ef82aa04f825a094825e159d8da14c81e24bd43fb09482aa1f0825e3f842ab094801209782aa0fe99ca3ae43fb38d825209787ce07a42ab04f825a0978e461a68ac20948aa625c8e360aa8e3a390961664983b673a86210aac7ee096825e1998aca2b0825200482562a983fa130906239587ce5ba82aa41b85662954e5725c825a09596222af4e4f2a98ac22ef4e47094825e38d87b607a4e3704f84bb2b0825a0948aa638943fb096825e199813e09482566cc9a4e67699260fe8e36099906212e900d390ce3a04f8686094801218996ea65687ce14a8abe672988538ec13e1a1825a09480120979a4e638851214a9a5e60d87ce58599ca25c4e37094825e7e44e331ef8da5389cbbe40a4db31fb82be014827d2f1ca460419f892e6ca968074ac76b49a6a0eb9b8927fc7ee1309e460279d820a689fd255c7ee0219c5e2554abf25c9b9d27fc3727218365255e1c200648b30789e451fbd0a685490ae1fb89563fd89fe42288b2429a1762638a4a2af8ac62f19db634ea3d527fd0a61fba15242b895640d478f27f878e1e59b6127fdae61e29acd236d2f614c98d922bc8365d947230f2991d1b1d8fa14c98011b0cdb24029a460ee9b1d128c79225c426b0808f29064c192477939e1b29385064c1921b09449064d2121b1920504fd3527b588da09a813e4c685824da84a277481be79d8722793902e817902606499b1128c1be09a88ae7c4905504fd35209a84a21d8822e04f910a3fa8fe686586a123cca668ab48db7d184a118dcd2e0718a667c386761cd81b504fc1be292813e07c8fea3f9a20109ae25618d931a09a88f206f9d96236869e4c48fd64c348f38a284a1236d35218d931a8958a4a353826a06f9d96033a16e07c88da79089fe40c8fd640b4637128822e89544a34d784a24c681164d444a34d784a218d893a903a0a518dc4a21d8935e3c5a0a5128d1d64d7932e18d8d1a128810623c93061b188da2848b9a80993512e6c26a4108eb241148f34d784a21fd40e77eb80e638f47f728480da22b824a09f893a1fd46374da84a34d78e264c68e3237084a20709ee644144a318d84a24d8904e041932e2848bba22b933e4d28f9e23c8b9a6ee4e3380b935d389d35e8f3935137ae29a3744dbb4c28dd12f7c1062f74a3b28ea1f9160c7061a79f8e77481be1cc858136dc7161a7a29a8c88c163d54d8311f8d823644db340283aa0f19aa5369e40a36999aa0ee98f5369c3b20f29aa504fc13e7e24d9f75e8505072c1ca6c19b1230f9b15072c1ca3178c466c641cb0729b09364dc063158c6e7054d833128c7a7024d7b08589b63358e4d354c3ba5e34d2b0e4a081348c53a11c4d1f0e49029303e1ce7148a312f2d02a0e4839e8f68c0e8c34b1f2b69c9916ec9f647945ab05785ba16a496723a8b1e2f28f8e320453b0388e2514dd85a14d853a143980516dc5b62599601342d9f25bc82fa63445cb172920131fcfde0e54bd33179ae1026c09a8944b4f2d394351b9cbd24828bd24e586e65024c730b296d530dd9a26e082fa5e04c1f08991452f9c9726f34bd32f491fe1b693792f4c6d25ac4bcf176918d153cbd22f3854e4b64be3275a1a52f7c70a37287dd2f4cbce5b582c65bc4bcf5c8854e6474bc7771a2f227f40eb14081e9024c0ea0244bab36c8d9e4994b8704281a52d5c9de2d7409320980912d3cdb250f49bf367947123dcd9e51041cb30d9b0d058c16224089bd058d17623d916d003c1ca058800d072c0de072458316099c12cae0e683d8cdd1d1c4ca1d1490b26089092c7c8ea7ad4b1b17e8d792bdc3222f44aa30b08da529ecaa2360453714d8db9148c30e1484a771ec91c11fcc10e03d87f209f4a3f2538bcd27ec2ea78249f384d9e35271c7423cc474f73e98b503bc2de1d340e703b88ae03949bf2399181064c4ce06440570159aed25ccd96015496b6fb89c68db80e2302809e72c9cce11b484b8db9bee20980ad1b7c6b61b747473028972271443710d9e61127c48a1269275) (ReplayFast.packedGroup 6 0x261907a8718d3a3a98f7a76980f31768631025c13e1ec80961bfa1ee0e48aca4cc8cb2820907a0bf830a168990214398f9025cd9602580a20678aa62ad82563bd40971ec8d960a4842a8fe8aaa0258cca41e84420ac40978fe8b962e3811a338894a113a1c6862891a02580f10a4ccb232f907a0a48119067c0a202187b2043862a2538152067842a8fe8b8e345419f32c907a15e82ba0aba27e2ab8702067875313f8f1118ac7ee77c462719587d110ccd960a2a20a26c442b2b28e3204f43a31b793b648c432b41792b50a7c29e56f852e595429f1519a2105bc1065514103078988102dc7ee7e8402f13295c256f810a04480fa5af99465e5810210b802e0e6995265381b62a68f0e443994100bccc6330842a65199565e58a72365810210b995222c841e64f88aa23780b6132a1ce23484da00b8cda0e8993a1e49dde528402f040842e65488b210698be135802e5af829e18a410304f84d613284da637816e6558432103837e0ff995262f8ca2325a0e60ca994a65396be0ee8102211993a0418a725139d5e1d4443305b995602d8a72189995222a8431189d8de04f84d61328c323288c96652994e0ee810a64e96be041884618981024ef443305b995629c98de30c995210c8cba6529c4e3e18f1e243882e20d9ede6504433654816e63780b213588de6538cda2ac810a62f96be0a7843105bd8de02c8caa21c99523e188aa103810a387816e5af48b302d813e13288de873842e65488d222a88b26558cc26538ba64f248b310b995222a84ca87388de02d88d23659dde29c93dd21cccce32a994a281995118ac4d674a979610ccb0e32e8ca265399523c3862a650429f04499460408cba21c994d040c112042887e09d99460a780fa044810a65295be57099465e588b22219e560409cce10c843a863993e654820222a8c4649148b36528112651810a21f898642c994e31780fa5e588b23cd995222a953d22cc13e10e842e13798de0ee812664e429f03e8112042887e09d979657095be5af994a27084da132810226389d627388b2654842e32a98de6558a7248ba17e0a748b309d88aa2038c5a63780b2281840e3e18e1e05b4103040888521cdcd621c8ad63d78cce34f995521cc7ee03e9cd65e5810a5af811209599421af8f0e05e8182654980a328843a839a0d621c84de207871623c887a7cea291189d8de62f994a5af9c625e545cf7eb863a5dd451734285160b88c71145d73e0b399550f6c1660f68dd21c584ce44943db296a29e059c13e04183da4b8816677488c6173851309b8125059c12609b83da04f81661ea81064b881267198a5a17ea01a49a898e0899c362d3416704f83da1a781265c5851204192e205987e2145826e0e4871a23185cf08988b249a451704f81e26d283ae34fa051144c1e20f6813e14587b21f1869e14481064b8816604985ce5c59dd2231822649a81a67088db9173db4a0eb9a1281386261529845145c12670a869e0e741671a785161f087ca04983da041813e4b885120898b4e774971605984e61738d3e6cb4b4f0f688c604f45170f6813e1f081260d084b649a43db2ee81260f681e21a785162f187c2041813e30597161598b4e88c84e62969ab6632849a5534c1717b826d2f1cd9604187e214283425c581a68998bce8a18d0e3499cee89e45171a781e20f681262ee81061ea850a5c5871626c43db0498bba1a783da1459b8a09b8a5a078a2310f6c69e049a1d60f6450b1428bc614c9b290f6c126078a2321ec87c61f2869e2ee8c226b39b6e61f9a660f69ce209b85322a78ada6ca85065c59fae7918dbe03f810e5f1a2f68998c1536fd9be5534c2307887b21f187ca1a781267198bba1d88bc65c59dd21529852625989e60f83da738826e2b682c262a9e4630898a220d8c7a12c9cb62cd4c2362580fe043978a8bd96ae305c20242f4bc71528509254cc163744517152851a62b9b466d3450b61a851a61f43fb1a782a9049c69e04941672e7943d049c3fa13383fa1f081e204f816609981262e1810a1f287c22ee810604f850a0ed96a649a450b89990f243a90f60449b790fec1e204f81660498bba15692f5059c1260fe8bba041813e078816625486321ea87c66419aca3088bc6645850a774858a17b85166328b5e1269cc2553450b04184fa8039fae1424bc70418bc64b84c231f187aa04185f280389b12f1c7ee004813e49a82267e888c5254c1662ee81061f087ca65399564b88a720449945059c1e20498bba17681661529819176c5c204f81a6042818715292f5059c12604f81e22ee926a06281865a8810a4bd41270fe84922ee813e72c9d060e4839e0788aba2e4812690a816679f81ee0aa84c2583895217695d62f181ae570818649a4bc72ee95d604185f2150495304f855a56283c256545db5608bc5159e2fe51943fb2548bba04f83fa1f08565150c13e14ad2e249a82262314517645999a6338c760b78c21142c5da49743fb2548bba04f85162ee89520fe8106)) (q (ReplayFast.packedGroup 6 0x65744070ac8aae58d42ff84080150abc2c209b81ce044801227c87ee07380fa0bf82ae004828202582c204f82661a1827e1018b620a487b61f3976a08097a50a4c1ce044a40e0a0815e1308096069829207987be2ce8dd1101d4522c9946d0bfc0960b08b5e073801204489f10abc1ce13082c204f82ae0bf826e66842ff09883ca6a79d4270642af0a081ce13082c204f87ce09b82ae0ec83ca0bf82fa8a09d4269842ff5df9d425c142af1fb801207387be0a087ce0699fa20b0826e5588112270970203e84c25b3994a65d979e66282021729ec6274880607981b666198ee20e840616e429330d82920bf83025cf429378599550a0c10a073c15e1fb82c20258292073a2de2d780a2720906673584f600485f20e7a19e7099ef226c8dd21f789a215341cf0b0826e1fb84f60a4801217c809604f828259381ce02180a2066810e03d9df22538b1a425a40e7178a7a0ab81f27418a0a19588d21f789523d5450f14399662a39ae1073c28204f89b6073850f14383be0f29b11143d99a0f19911073c13e0a084f63d0829217c82c2334844281981ce25680961438b6209982025e4830e5a4450f1fb82920049ed613d8f4217c82c233484421f79cce04f828259380962779c82795a19e2208ed607981d620385526879ef237444f702582c209b8bba2b244730ea96b50a4c2c209b82910f8dace6c482e6674429305787d202582c20a08aca8fe8a9a2aa8b5241e84420ac86fe0e542830258bb9067c71e374415f02582c214440970b084da06789f617c9dd609b809605785aa1f882822c3a1c632681e20e781a603d847283b428306785f213682c209b815e025857a06ac7ee17c84da1f89dd616a9e0627d8012201826e07881a686f808603d9df204389560fe84f206a8c8e09084720ad41ab2ba8ce22fca0d5067c19e88d81aa06784da0b0813e1d285da0258aca0a084f674c87ba32383e20a444f71368d9657e86290a0c5da1d281aa06786167ea84da04f874e13d95fa74c87860a088f650d44f72b29dca280874e32c8c8e8208f420b782d203d98d65e49cca64641ab0b0826e17684da067809606a87de36582c204f84f6334844671e86ee2378cca14346ef046a0f255b824233844f717684da067809606a87de371801204f870213d8cb2819819e8629ed649494321bb955113dc7ee3d095f2068808602880f677c81d20ab84f61e48afe33847933d58b123028bfe28f4703332810e3d041ab13682c21ee87028448f5606aa3f9025c4da0b0826e02545db1a7819d0abc7ee0668a6106ad6fa7ff419f0049faa04f819e0ab87aa1f19e2a1d281aa741879217683921f184da0b0882a153819a255482b1119c7a7869a1e20a8b0e7c7482b2d69cda33747931fb9a1e22745db1878266176943649784e664a45db8fa88f613986d264a41ab1fb85da1d2819e0ab87aa1f180127ea84da0b0813e07b81e207786e27aea1ca7a481aa1e4862a3d0882a227a00e2b488d920ac61e68587851e4c9827b59e2a7ea84da04f896a7c2861e1e4990605b92521b488f5176c74a06782ae1f187aa13682c207886e21539eba18a9f0a17646e31fb8012867810e25584fe2a78aae2ae8b5a2ef8ced18ac2b20908b29176c7ee00482ae1d284da04f819e1f181de07881ee1ea82c225a85da18aa1ca7a481aa26086e21e4dd022ef88968b2960d1b8d2f61569ac918ae0f204382424c945db11980f615342af0b0826e1fb819e0049faa13682c204f82ae1f785da18a871e0e5a24e1b8879209082b2772811a0668086717801a8709d1613f47930b080f65739d523d046e300486d724d89f1176c4da1f7813e74c85da2529e1918ac9721a1861f26f9465176c13e74c8392844839e11490750abc7ee00484da0b0813e36582ae2b2839e2e3888e8718ce2237850f043869a35e42af7368c8e06787ba0ab84da0b0846a0f8c472090a3690abc4da0b0813e0a482ae0e58cb232fa24e323909634a874e0b780f681882d281b98d65e4991a1879cc90e5cd1e04f42af1368f420e48cb22b24293573a0ea334811a32f8ac9067c4da0b0826e067809777b80961f4419f0b0826e136819e0b082ae0e584da09b857a136829207881a686f808603d83fa1b843970b0826e55ba0f606981e20f842af0b0826e13695a241e839625f89de0ab83e20a483fa1f88c9a11a43e313682c261e809677b43970b0826e0f884da41e80120e582ae871850e03d839e136846e1198c8a0a48ac9143c7ee35c439724d80a21b588790abc2c209ba1c60e59d5213682ad0f8c4da41e95a20b0898626b89aa2648b0a06c8d666aca1c620a8ad225a83960abc19e2b242931fb80121c0896a07b81e20699df2255815213f81ae2ae8cf62608ea5067c7ee00482c2078888e069a0ea2559e4a41e415f0259faa781819e0579d71067c70e1c586fe04f8786120978679c85a20f89461057c7ee02587e600480861bf89f61c3956a057871604f839200681ee07893da03d84f206b8576) (ReplayFast.packedGroup 6 0xec83ba6534c371989381308cc2256b95d20f195c5308cc220ef83ca5924c2359c83c258f40275a6802659c83b65714c1f282a3812f1cbc6232499329789220388a4687381b62649341305c92208d40e32488c0a03882352ffcbfe6c24bf73058c1e2fd96b9307c3c20f196c1305d71e5b483be5d44bff0f2990d2fdc3ca5c44bf32488cb282a4bc72619c452d8dce222cdca222c4b5349d90da08b82224a0824a4674b4f2dc80b28d24b2b07486751cbc72e3764b27262a3a12a8ccca3ef48c323091a10cacaa20ca46bf06286bd2c6c6528f64b13151851a56e4b0b3f881e92bfc52e5704acf2b38c5631b9c1d2b3dc0e3109c112add83a15698e52acc602181819a0db4aaf0db8a8f3d081fd27dc8fa239915d1b1c6c6156852e61149e727d89e5298d8f6156984128fd2a67eb8d9e1404a3b647855a61548ff23f9479287c40a1804a07041865d11ac58a161846927fc1060a249d734385bd272c9ca275993527dc55a14c9929279d86214b9811277d97e1569899274c9d264b853260549db665855a62949d7156986d274c52e156986519eca1e8eb8679270c10648e895652349bf1919d0525ac4ce13589be25a813d26fc01203e827d26ed7fa14c98b926ad5560899191268e35e523496f433822e493496b38b8956231496747f822e430495b7408ade2ef495708a81061d881f648b9ed605b49530789855252c1e262b491b86a893d23dded6494479323d87926bd83aa6a247930f1879123ddb9669b83ae6b548f304f84e61f941cb0728d823188d9122ccada338489f25c967d225c84227e488f61585326ae400f0039dd21a7801229a81e207b85ba4f09775222c1e200485ba17386a1220c106376487b85e9ffd166c22a55540f303c955637594ca3c5867e16640f303c955521cc9726a141c30eb83a66e59ca265641570708156056cf1637841570559db6004815a37441c3070809648a41c321c87620708de121cc7623c58ddd212c02621283aa0e995c5212d63e0ec95ad17ed9f65d09b8e6e49af26e544e70cf834e0d2831a09485fa29685ee719971621287ba1a6887202d901267784e67d4920d139c4e6307920d21cdaae6cc9b365c999da6ce821e0f98a1a3b7484b404882b1a68015204c68e45147ef8978bb91e4c3ba68c44371e484366c447930ea83c66a647770ee96f513ed1927d5955510dc3ba68f437b7eb84fa41a84360de475f614875e6239596564813e09b83fa4bd475f04f83be09b98191c1dce22a6a3f91c0c9726f546ef079a2951b8dbba65883c26b746cf8e28849176dc7a0cd8cdd172c7ee86745bb1fb9dbd16cc7ee41445ab1fb877509fc7ee09f45671fb93d9154c7ee227454f1fb9fe1144c7ee2fd44f71fb9f2d12ac7ee8dd44331fb8acd10ac7ee7f144071fba361047c7ee04743db1fb9e910bfc7ee79042cb1fb8f99074c7ee07442af1fb9fed06cc7ee7e541af1fb8f9d06ac7ee7ab41371fb813505cc7ee760415b1fb9d99054c7ee71741331fb8d3504ac7ee222401b1fb8019045c4da05940bb045951a03c813223f813e2e8812a897811604195524948d9a2ee8d1a02e9532249869a6ee40bb23f813e2e88966204896e02e8b2650c93ee4b985ee87b4133720811653d412b1b387062eb80ce85b9dd2720a25e04581060258bba38d83961fc826e738a05a2a59c8903ce25e12a409702585fa03c409702581fd03cc7ee03c8132004801a04a80f20bf81b225f898207581e60549ca27408bbe2a79635054c12a05487e636587d206c8986021815a03c801204c82fe05c839610a853a110806105cc01206a82fe738817209b41ab04a81521f487e606c89da0bf813e374871e0e48bba0b29029054c12a04f84ce136826e2ee83d904ac1e203cc1a604280f20418e360ab40f31fb81a602180127179e4609b9ebe86f82fe006815204a81ae260840605982aa07b843262087b203c9d027548bbe06a9fd503cc0f204f44337918096365a0de3f186e10bfc69e0bf8407791826e14f43db138a1650bfc7ee00482ae0bf84da2ee84ce09b81321a789e604f81e6006810a5c081b23eb898210c81b6369842a37a42ff1fb869e1f4870a1a987e63659dd600481328fda2a222382fe26e81b200642ff0bf954654688fa53d42ff551955228e8cfe50c41731fb8a9e0278fae7ac81328b182fe05c80190bfc7ee7ac9eae07889fe77ba226371875d0b2dce22b88a9e0949ed60ab813e05982ca069826e13383da8a8a07a0bf954e2e7970d0bfc1668a8813e1a394610b2c09e09b42af1fb89da71181b20439e6d0a0c4ce09b41cf5ad98b20b898dd057c3ca057973a0b296ed057c2fa0b399ed025c2ae0738d960258282057801604f89b23d68686159a20a7bc9f367ae42af35b81cd0a4c29266683b26a642930f283ba63b41cf1fb82ae004828205781ce13080960b0817a04f80fa044826e0bf87ce1ef8fae06989f25a79e927608d722d789860a4806210185b28b19d3e099a1665b099625e686be))) (q (q (ReplayFast.packedGroup 6 0x64c1920e886ae1b794051f6c2520968ac91f3e31a28c47cb29181062978aca0758ed62168a311efc31e83c46e31b88bfe0f183be66347b75fd8d611eccd1619083ba0f298f111ec58616284791e8ce2a0eccd2a0f283b25c247830b997e903ac60207080e91b9c89e57683ca5a246d325c878115dc6e615d86d234a47836f58be66ec9a0e6bc97591d1d97e2af83ca6fd46e70f283b20988bfa0c097091b4c2ea31c46433948d1514cdb4e14c98ad18ada5a14c984117ce40236245c3301a4028c3860115dd8ce66682ea5b445570cf835a2ba44ab1e094b50e5ce2e49a8222231417712a85560e584aa80d8a5a1ed87f60119dba04f810605d8b6e1709e6a03e8b5e15d45c332ba0a90e5e3020e54577283a0762fe45574048537296826d12ad35a347447314d985911acb8e2dd8ac907ac7da0a087d1070c53e04881e9011c0461368bb9035c87e59490b220782ad013c04e006404704f80460789ca203587de8449d321fb813e066c69a25c40d701181c211a819a1ee8472035825a7509cda31980f62ee8c8e11d83321df804a12a9f41035c1c21ee80460789ca204f80d62b0811d11adca211a87ee11ccdce2ee446b01181e204f882a00480460709ca21ee811e0359d420358bba32c8cbe04684462ab424331083be11a40470119cda1a79ca2745855609081c20119cda1a7a2c22968bba8449d420969e021f78cbe025811a14e84ea18242430708046736869e8b08a5a2ee82428449d4203d8ebe81c9e023238476162a0f1011c09607080462928a5a07b9ca23ae847218240470709ca28af8ebe7458bba155800e011837313f812717c83d5011c1c272883728af8a5a7458bba15587c627287aa27980120418ebe170809603d810e0498cea2748b7629c8bbe011856602b898e26b8875011c046012846634189d61b9455707c9c963ae4473774858603587dd0dcc1c2728847207b83728af8a590dcc1c2728837211c9d161a7855613f816600387aa1f1809600485c2049862a3d08576279462b09082ba8da862a002811a3248d2115dd0e243786d242e45570709ca20dc847205987aa1f181ee041809600485c217b82ca049a2be155858a3d090ed155c09627285d28e389d6324909a046447304f801211c8bba897882911cc0d61ee80b50dcc1c20dc81ee8af817a0f5e05a774816d0dcc1c204fa2c229696aa084c3d60dc8212060846b11c96b90f5c3d611a8182779446b77f83a65bf43d760381825b043730ef83b27fd421360083aa5ff41c32ee81c2084828256c8212745824232c828200481c288983d685b87121fc80ce0af83725aa846a14f43d70849ca203542137289d16070853e11a87d9070c69e7459ca207b81e23c4a2be13f9dd2025816d049cad22ef9da607781e207b8126299899674041272b48bbe74581262b48bbe2df8b7a1ea82125839cbe05b41271a7813e04187e23c4849215d84fe740870e568966282896060df8a2d035c12607085562ee813e0be82820498cb282081d6079884a56a9d160908cbe3238dc61ee9d0234680d61999e8217b858a1d381fe1a6a06d035c13e2b081d6079809621295aa34e8a322b3874603580f63cd8f1a002813a29680ad035c09604f811a03582ae2968a921d38f4235aa0e281a8c460f545570a082fa07081261f49d1611ae43607a404f02389e201341c30be853e0be8282049a2c21ee8bba3718c8e32c9d163ae9c9607ca00a04fa0822968096816846a162855635aa06a0708ab50bec12602581ee078a2be05bd25205b822646241270a08aca0be8dc604942fb025828204f8aca1f186321ec99061a781e219084ad0a0c2821ef87ce1f287a10a0c28213087be1f387ca0be83922ce81e614f42fb04487be34684ce13682821f387ca04280fa04f8bba8a68e3e1048b6e2458a0e08088c6498924224091b6519868e0be4c6713d9c3d30dd98a0f29c01018c98626380612dbcc3631a4a0f7d68b6e0f28a0d073c412319815e34a81ce0b883ba63349172458d360ee83ca63a4d376a583b266342fb38a82fa65a4d2b5ad83ba5b44a0f3549f591fdcd8e2838d890e5c10602e87f61f7871e2ee83951fbc1061f780ba1fd871e1fb8395347c10602e8dca1f94d1b37280b9345daa26f483b26694d0b0629751322e1ce19683912fec2922fe4c730ee98b12f7cbde74c4c4707083be6394c3730d83ba0ec997930dd8e60f29a89303e24e0e54bdf72886c12ebcf024764acf3b5a0062b241c30ea81c10bbc2de0bb490b0259c2d22cd01e2b348970088895139c4e604f485b33d8c351fdcbde02e41731649f35021c086054817207c47a302ea1e1116c05204641bf06f893a2f0a32a1d88d4e11681c629181062978a121cc9d7a04f893a8ca8bae711897e3039c321818c464cc8a962a68c2e22c41bf2918d4e0418a5e1e881be284813e24e8bae1fd9c46242897e2b085ba2168c470418a5e73896e640a4ac32a982522b08e25310ddfe5ae44131048c4263783ca6994c43) (ReplayFast.packedGroup 6 0x1a38b4d06ec2c20c49cd66c4414f00c86a63659b1a3218d763e3a0b63c1845e67482e201f8dfa39e8e120a18eda00f80c215b87b63ea917d020c3d21039b1a35d891101cc2e60a0800e011809613987d21a98d1a2b2813e3659cde0ee80820538592690971e6c0919200881ba4569162240a16a03f893e5ef88a602c803201c8dfa38480c2103837e6c68c864508d76775916a44c8cfe27a41bb2b29cde6c08022690884220e9b1285a9cd60c880fe24f82c267497be229803602c83fe14d414f0a0800e2b29cde025813e36585c60ea9626699961e5c286260c18022464848a06e884220e883220f9a9a85a9cd60c880fe24f99ba5ed88a600d806e37e8e7a38482861ff80ca053856e3208f9625e41bb025813e4468f461a19141020c282003809604f8d961219ae65d4818a0c1919212286de431911a1c78f461c3916a450913206e80811b7caca7379baa0089a7e210883a6f1a16a735832203f893e68197da229803602c853701b8b8a03043bb0b9800e0a084e61f48d1a011813e0ee853618983aa3428485189da660629709171dbaa0ea9a91150c13a55145370b9828200380460258d1a04f8d96463853615088de24a91664618a4e2248bae3d2454385a88fa45943bb30c82820038aca737809604f85926b39a425c79b0246385360ee9b128529cd6326832285a82c26c699d22398b722ed43bb0c4884238842e70a0800e011809613987d2346813e18985420b983ba1718ba614dc09645e43fb24d89762d29cd50eec282003804602584e61f48aca1f6813e0f183ae12196fe06283060ee882e24d807e69d8dfe3b88a1669c9ea609d82ae2738b4a02643bb0039cde69c83ba69e8cca69d883a22691590eecba64d542e702582820038aca04f876259780f60eea0960b983c60eb97b269e9e2e66d42e70a0800e0b985350eec2820038aca59780a609c81fe2a583f90b9c13e04386de03d8aca5978096737a0961d782e60ee9a3622694e10b9da2e67197ba6b882e6712475f1d79ada20d9ae11d7c3ba10d883668d46df68e83ba6b7462704f8d1a0258c3214a45c70a0813e003853606287765c445370a0813e12183ba68a448704f800e6d8848629d44e70a0800e0118aca14d81c6139826d14dc00e0a080462b287ba17181f22928535171c1d609b8a5a17b84e604e99c1164d71e0629acd15ec50a10d83c60ee8c5e68e450b1428c6e2f4450b6ed8c626b744af6b99bc65f682ee68144076b99bc63129bd10fec28204f800e0fe84060ee8a766b885c60b999c683c870e01e44073519a2d0fec3c60eb9a7a0c29a5d0aac03a1e0425f88c853507dcc5e31e9ae5013c046013417372581f2048a1d905acd2e8f6404f003813e05a8282308964e2b2825e346809605c81f617b85920aaa01613a804e2fd83fa1d7818246243fb101813d0aac2aa371816a0a0800e2b2809605c81f616285ee09787ba02d813e8198c0e3df89aa11d82ae03d8bf60fe84072e995190fec75e06084ad0aac16a0a0800e2b2809605c81f61628592346813e308964e0aa8bca37442ab09782ca0258d1a0a0a01613a8dd2006804e8c88db6572891a04641f78869d0505cc00e0a08d1a05a87ba2b2813e308964e097812205c81d6079801a06d89aa19887ce29088268db8dd105ac2820038aca18982820038aca303839e2ae963a13f400f078816a02582aa00381f688c816d0bec6de14242ab078816a00381f60be87c63c4864612489d20fe400f078816a059816a00382aa88c92510aac16a1f1828210182fa3c489be19184920aa8392260857a57f9cbe46c4957078a232170c106255898e04185c1255c10625585c1265c106268498f45394b1076c64626581d9194c106275416b263816a0a7c10648b41db19486468738f120a781d9270c26e0cf896a14249a30e889c2255822e432416b0418dda1a8873a0049dda7eb816a006467b2888679263c10637693e223d496f2e99239242d5ca33848ff24088fd220d77616e46df1b783ae6d247a71e59e2d0f3c3ce3a187a521dc036210802222580761228a1a37e45cb848834a74b45c325b922105dcdca05d440704f888200481e27218f121018ad217088da21d85ca26345c31018a9a72188820788f1224281060e68dda1708de1101dc8622081e23c4890a00481061a88dda3788cfa3268406416860623dded623d45c32d085c1242dc861f18fe2220c8821f1869e124890a87581e227482a9242c88226882821f1813e7218185220c106220813e1a8864618ea34e3788cca3268cb28c89ed23409c262d88186242860523dc8f625594b5275d15225590d1274c9d2151855a56349d3560854a57049ab002a3c20e74187078818618c46df1b7909d268ccb205949972c48afe59647534dc8751263c2828c44877333a335212db1e6bb991e0f2813d1fbc7ee0f083c665b47f71148f551fbdbd20ef99a518dc6367f746df152851a61146af464955626a822e48a45bf0b285bd0e8c9a2486402f099802d)) (q (ReplayFast.packedGroup 6 0x1180920039aca0679b41083c13e00381e28cf809229881de0b480f60428a3a0e986060038a3a272858e162858608382ca27742d300381e28cf89ca0778092298809e180858a16189de75a810a28e83a603d82cb024800e11981265e942730d28271067c0920039aca689886d049c3f2080877a478409306786a20e480921328165024c12602486a1049c00e1a79cb2078839e0e481ee0778b1a2a68aba5839ce272f82ca1f88126025a059049c00e078869e0e4839e2ae8a9a73882ca1f881ee0779cb22c6960e72f81250b2c7aa1c387510afe3ea496419f1a78093067809207882be7ac826d0afc19e18f80123198955024c1e2067a33e18f801207b80b6255a122872864e191a1c200481b647b826e0248019067c00e0af819e076dd5e281419f06789fe00381061979efe07642a7004800e04184620a2419f0b282a6191863e00381060a2865e17c9efe71e90222ac819d0b2c63e00381060a2865e1328f5617c42a70a982bf191800e07889c90a9c63e004800e04186020a2865e2d08551067c9e61b183e6067427b291a01205c424f2629ecd08fdbbe0f2999102ec17602e41d724c880906ec6aa093419f26e855a14b9821058c00e14c414f05397626f788426f9414f053975e2119be1053c83a22b41338cf804e181800e0428c220e781c60e6810e013872604c816a3048a4616b4133013800e3768dd67209c4629180e207c87ca2c983321df40c70318b962e4800e0428c22593810e03d804e04c40c7031838e2e3800e0428c22593a32206d8a4601c40c72e3810a03d804e0e480c611d833218440c70e48b962e4800e0428c22593810e03d804e031874204cc6ee1838b8e2e5825a10a836207c8ce204c40c72e38b962e4810a043825a01c8a6e7209c46291960e10aa1c60728ce203c40730138dd9018c20248a404f02080720038282011813e01387ba8fe8a9a2e48b9609c814d013c2820118072018800e1f680b602087d209b800e04f8282819804e04386e203d80961828562058886606780c66459ae61479ab5031c096346813e1d8800e03183be5f682020fc924206e800623a88aa13e8c9a1fb41bb3868e123798e8a08e890209984b1031c04e1d8800e65a97a264c82020fc861a1bd8ece3878e4a08e924223980070318006032419f003813e0a0a06606783c20f1995e5e6889a06e419f003813e0a0a066642889a067979206ec202490419f0f297ba080826646a4163003813e0a086e20258d1a1d8850e0588ce271e819e06e81d609981fd075c00e1a6990106ec13e1d883c20f198c20bb9799067c69a12b416307f84fa1268c5e072991671e82d26744083018800e0a080461f68082296808a0ab408301c808201c800e0a087d2011a3fa2e58b92053813d04cca4604380a61b888d229e406301c8282003806204c81ba058823e06e8d1a04c800e04f80460a08062308804e01c87da2968eba0ab81e60758d1218d819d08fc1ba04c800e011828201887da8be83760ab8a5906ec13201c800e0a080620138c0e71481ba0dd87ba73941bb01c800e0a080627148c0e0139ce604f807200380460a080620e68aba2aa8a9a3038132308964e1ee870a1bf83662c182be74e805a2a88119067ccca374416335587d104cc07200380460a0806201387da04c85b23039c527f0413304f800e01880460a0809601c804e05887ba06e819e8f68d3205a9c522e487da1828d1a3748eba6fb82ca0a9813208f8aea332843204686e214e813a1509252546822627d423f00380460a080721f68ad607e80fe32984767ef82a20ab41fb242811906ec96272c419f01180620a0800e04f8c22593804e1bb8eb9058c00e0a0804601880721f4a3fa2e48b96003813e0a0814f308964e01386ee11c406309b814e01c800e0a080461f68a5a0c69c667388a9a0e6a23280682fe04e853a018414f01c808300382821c187d101cc082003828213987d201c87121c680462b2827a2b287da36c8a96738408301c80460a0800e1f687f101cc4e6346828200380462b2813e1d880960b9807203d810e85a8082029826d020caca5979cde82584ae10d814e69097be6749b020f8883602094da712414f0ea8c7a5ed9e2e66e408369097be67480b20ff803a2bc80c27649c9d01cc2e60a0800e011809613987d22b2813e1d8807220b83fa02084866b9966e69f97520628306464807e1228dfa3818e12379823e08c814e058a16a03f97da02c803207e80c202591920a0800e13987d23468d968a88dd21c7911e0e29111020c00e04f82820118aca13980720fe882e0b980961f48d1a1d880820ea9a665c286260c1919201f848a3818de608f82320538162067813e365911e4488a3622488a23bf88b644a870a204414f8b6891e447890285a408300382820118aca13980720fe882e0b980961f487621649ace5c7919206e807e3818de608f80822409179020c82e04f82820038aca06e807e37e9cd20259192690a16a03f891e5ef80b2020814e) (ReplayFast.packedGroup 6 0xfc00a6809ba65d380220f4966a5998dee380a0da0a1828e00f807601b9bca2be883e05f81821148f2617e8ea215c855d031c79616740030029ce22a78a9a7199c8609b9ca209480026f183ae69ea1d60e68d12058801a8cf9b5e146854a6ce80c662240030029c66721826e728800205b80ee6ee8c7a20d819e5d480f68cf9c221e384ad067c00a719816e0b08876681831a6d8818a38840ef0029ca2719816e09b82c2721857a0eb9a7622680ee2fb96fd03bc00a03d9c225ec80ee66d416f0029baa0eb9a71000c00a7388a9a7199c8609b9ca2094a1d60e683d2344801a05880f68cf9c220009ba26d597ce67e8c7a0aa416300283d204681fa21f848e572a09a11381ca17e877a51f808302087dd000c00a7388a9e09b82c27219ca203da33e70880021e384ae6ee4003002850a058816e20d889a000416f00297d21e99b59058c00a678851a15299da60980c713a9c25000caf20008b2d00bc00a042813e043965e1b8964e2b280c67779ffe00b93263398ed63df8c0611495fa819865e212877a0588b3e2009495058cf7e07185aa4dd94b5031c00a0588c9a013810a5978aca1f680f603186d6027a1c606740c7002813e597810a2b281da031800a04f965e0428c222b28b925938b9605b41db002804e597810a0588c9a2b280f6067c39a0e78dda05aa33a1cd8fd9058c00a326813e597810a5938aca308810e03d8a468ca9c8208d81b60588ed6061839e06384760ce877d061c00a2e4816f1bb853d058c3628718131050c00a04f965e04287da1fc8aca0438162013816e7c99c82050839622e81321e3416f002810a043965e1f687f205881670138de1058c00a04f86e22b287da82a95564b887020588f5611487de819876a52388fe27c922d058c00a22c9b1a3138849050c04e378804e043841504ec00a0ab813a73f4117002968d041c00a15d8bf9040c00a07c409300284a100bc92a21e400f1de8055002c102083802e0028092003810604f869e0509ce20788a9e04582fa1f8871613f41437288009041c16e040c00a728813e058810605086061a8810200381d9058c1e207b81de0029ce22a6810609b831a003802e0d18cee8cf8012172a1ca17d8efa24a80fe0f68a8286e85661929715050c1e204181170978009041c02e0028092003811604181e20be9c867388cee3378a962a6869e07781ee12497168b287e21c388c28968c2d041c106040865e045c02e00280920038a66045a40207882fa7219ce20778cde2a68c0207b86a2757863a19e8a81045c1e200b809200382fa8d59cc6002402f045800a04081060a284d609b400b050813e024819e07892f600b8166002855a058818606096ba5b483ae5ad419f04181020028046197402f078800a00b801222085ba02d84f628f85ce13c87aa3ab4143050802d061c096040810617441431f08141059c1e20028102041814226c809600b87c2003810e07b804633b83d6219895d050c142002c00a04f40af52c949e2399519002c00a1a8800e00b9d5e18180ae1ce88f502bc00a00386a27578106040828a071a402299809217c82a65eb8c022fa8a9e14081ee3a9400b078802e024800e1f087aa1a780460028d0e80388d9002c02e1f08092011869e1ea81e20038d86349800a0dc88d9002c02e1ea800e3618d26024802e1f0804607b81e272f89ce0049ed61a788da25784fe14185ee162800a02b81661448ad62a3402f04f819e00b809206180461a8420f2ea8101067c19e040800e041869e19781e278f937279e419f1a7802e024820e0678631083c1e207b8102067a2be4dc84aa61d419f040800e041865e7579c3100bc1e20678b8600b419f067888900bc02e06781e2040811204289962e9a2666dd8a72194419f3f8869e13387ae0de819e08381020248106837878618782be099837e1b698e5083c10204184c626c419f1eb800e803a28628a8cf6271402f00b820e04081060a28c961a88102003810619796ca18e8fe100bc19e0118102041828a00b866d067c04604284b60ca416f041828a040414328181030a7813e050810206781e288c826e7288a5a0b484b605b9dd25c582c9067c29e04f809200381e26208a621f0804606742d305080920039a6a1528546146984263d9b46696429f1a881430788141058c10623d922d050c1420a7813e07180920039842566959e60783b662b81ee7408bbe003829e04f8092610814260781ee0ed98ae058869e2a7a26a272988228f85c1050c1420a7800e078826e728896a62b414307881420a7813e024800e61099ce61541430a7813e024800e078984205098550a7c12e004829e17385b90a7c12e058869e0a741631a788f604f869e04080920039e2a1ca863a069860218a89ca0cf9ca205842cb2708163003888e0eb8161083c4d20594103040820e024800e04f83427288ac615282d20b2834200389510b4dca2152800e25242cb04f854a024800e0eb81e26104103083800e040420f8cf820e04f87c2)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac00a11f805a03a80024268ce2890805f7358ac9016c00a00a9baa04c9752000893a24d82161c09bc63358ca62109ae66f4830e4b1a0ce3db8e0a013868a01f4053002802a6ea81325d480ea01497da016893a08587026f18cd632981da6b9405b03a805204c811a00281325d4802a6ea9bba20e80ea01497da017800211f84da132813e0168d963338caa6f1887e6f48f7a22a92c24ee94760c0831210783cd016c00a078402b00281325d4800230c802a6f1805a09d80fa044996a5f69bba007830200c884601d8e0e3cf8b2e2bb9bd232a80ad016c00a00a9bc604c975203a82560009ae60c38136016819a33b8ce2013909a835a0fe4be844a301858a6e5812a19986224a6419b002805a03a825624d82ae201405b002813604c802a03a8002017805a066893a24d8702737804e2b281c32028a9a0e6969e0a885fd066c00a5d49676066413700281325d4802a6f19ae60c380ea0009676070805e0168136066c26265a819a2b242637379ea60939cf504dc00a6d881325d480ea0958002237893a24d88061c0804e04d9e9643941c3002825609d81c2006402b00281325d480ea000967259d8b0e0858fba2b58862214880e00a8cce6b9826257a840a6d883060a3857e01387724ad428f04c82162b5880e00a8cce04642630858ad6203802a333813211680e9061c00a0c182f26d8834665a4133042810e04c802e338413300280ea0128002835844a09b8ac903ac00a0008c3268180ea5d481866ea88666f181326b9810e33880f65f69e2e09d877a2b2825f1fd9b9504cc00a04c9a05061c00a68180ea5d48186042800a6f180ea5d49ae609780f65f6425f00282de2bc80ea5d48c321d98e763cf8b2e20d82470439bb9061c00a68180ea00b975104cc0ea042975103ac00a03a82da0b382ea6b9996a8239bc503ac00a0008c32061813220b82466ea9cde3ee9bc62119bba24e87023358ca66b98aca6f4880a30e8a9a2a7804e1de9b960e7872e03a42470028c32225883a6f182166ee41870028022007818504cc00a00d800230c80763838f3e04c9bc6225962a061dbaa09d996904cc00a078800a3268cce6f4873e6b9402b0028fa21c0400300284d600081326f18b4a2d0880a6ea82166ee82465d4883a65a802a2b29ae60b0967259d811a5729bd21cf9a060cd8446826a1ce0614247002813200b9bc504cc4d60008b22091810e0278cee338813e002846a2b29c7a04c8369091c00a2c882465f684d60008aca65a9ae61f697520db819a71e89366f485226ea880a7ef8a9a0ab829a0e6424700284d60008aca03d80fe07e4217002893a3328701000c00204f41ef002834a1e3400300284d66b98c3207b9bc6000975203d831e0d297da681878e78b400300282160009ba9085c00a07b84d61f69ea67378936273809a0ab400300281ee6f184d66b9800224e80fe1c097da32981d9000c00a13580026b9419f0f7819d083c00a6f1889607cdc666ea41ef00284d66b982c22d2965e0c8834e3ee97526819b626ea803600881ee1e69bd63268cca6f49bba251883a75941ef0028322681965e5d484d66b982c230c8c3a6f48c9a078ddde1c041df002882e210880a6ea41db1489bd1067c4b282c96dd066c00a0079bba30c9bc6338884627e9c7a68140430b5856a010417f013800a1f94173088924505bc7fa12793ae12092b1035c00a04f8bb204280fa04480122ee9d0a2ef84ca33080d62e08b7e777880a234869a25c88725f89bda1239bc210388aa4ee40af002811213584da132813e0039ce277780861b98da604580ee0e6a1ce7148cda2ae86ee14f80ea1848df687140870028199003c00a777813e0048a9a00384ca0e684d609b80860668da5021c00a04280fa04484d61328a9a0e69dde04f8c9632e8ade035869a25c88725f89bda123821636a400f05b8a9e2a6839a0e7800e866819d003c00a2a6813e0e781c60e69efe05f9dde011808624aa00619795de770885a195937652d86920039b9d021c0462a6839e0e69efe777865e002801205f8a9a04f839e0e69efe0718ad22a78cea5728c0a046a0065779dc2216937602b81e6021817102bc00a2a6813e0e781c60e68ad233a8c0a801817e5779efe770885a4dd9dde01184522778a3a276877a02b419f0678cee339802e072d5ca046419f002817e2a6839e0e69efe777801204380fe06781ca32780ea1979dc213a872688f8019072ccde71e8aad067cb420dd85da0db417f002813e2a6839a0f49dde2b88ada2b98cee337810e71e869a1b4416f0029dde04f819a2f740ef0028f56369403f0029ca209b9c867199bc66e9803e0cf83420029b5e03b974d058c0222859e8682f40ef00280fa04497d61af9bb500fc00a7219ae2000800a721803e6b84083002808100fc00a7388a9a7219ca26f183ae69e839a09b80fe04397d62e7800a7199ba65d3802200c83d26f183ae69e87ea0b082620319b5e0c69a0200f8e9212c877a6e484526f28b6a091a0c5) (ReplayFast.packedGroup 6 0x199bd20fd800201f9bc610192860bd82de0c3830a65a9a065d49b6201e8a9609c407f0029ae601f9a06029975203c82c603240f300280a65d4806201697da6b980666f483f6000928603acc5609140a7002805a5f680626b980666f483f600082da4a18c526f5804e05b813d01fc00a01880023d78af62a6839a2b2406300280666f49ae61f6805a5f6807e65a8aca0188c563149bba6f5810e01397520bc80a603a9a061109b961de820206c91a503ac00a029807e65a80666f49ae60188c566ee810e5d4801e0bc8406000873e20b8b5d029c00a01f996a01980621019bd26b98c566ee810e5d4801e0bc805a2b280020299a0611d83661cf812a20b817a22e8d5a0e740a70028336859406301f805a02980520188083046800a65a80525d4801e01697da00c82c22b29ae60199bd20fd800259c96760319b620cd9a0630e812a08b818255580f262389262b38135018c00a01f80a60148aca6b987da01697da000836e8be84426e5801a7db8082018405300280666f487da01697da000809e043854e4649bba0149f6e22a804e1ab823605c94a5029c00a01f80a66f1800a65a9ae60bd80024bc40a7002807e65a805a5f69ae60199bd20fd800259c967602981265d4803200781320319b6221a8b5e20b893221580ea1c09a060138a1d04cc00a6f4805a5f680026ee88aa4b78f3604c92c9049c002043805201392b20178141029c00a01f8aca65a9ae601697da00082c60bc9a065d4844255b810e6e5a18e014804e018407f0029ae601f9a0600e82da0b797525979bc500ec00a01697da00e9ae60199bd28318e7238280a63158406735800a6ee834e0d49b625d4885e6ea802282f40a7002805a5f680666f4a0c639e8e8a6b983f612c826e00281ee02983461e340a7002820e5d4407f00280666f49ae601697da0008b326f1840601f82c20c3830a5d49b620439bba01488aa01380a68258f3652980c3125813d029c00a012805a5f6800259c967605581a2065820289f85966e5407f00280662cc84066f1805a5f69ae66f4807e02997521489cde6ea40a70028002043831e6ee92ca09d88366ea407f00280662cc84066f19bd26b9805a5f680023cd807e09d92de6ea88aa1489bba043975101fc00a20b80661019bc601697da6b99bd20fd8002029831a0a597526d8943e3888b361759d9d019c00a0008066681807e2bd800a6f1800a01f80666818b166b9805a5f68002030810e1ef807a6ee8052863845e31e804e6e580631de8061030c00a01f80666819c7a01697da69f80b26b983de1f6975200c830e030845e6e581b21de820202f8e1a3848de63a284b231d9bd601391a60c69b620628231030c00a6b9807e00080666819c7a69f9752016811a03087da5f689122e6816a6ea81d61c0804e35d9b9606c812505ac00a6b99752016830e5f68032008884201d8dfe3b8821d030c00a0c3805a5f6803202c83de229891e0309cde3859baa3808022309407f00280666819c7a2b24067002807e6b980660b682c65d480cb5979969019c00a01f9ae601697da00080665d4965e2b2846a0e78f5604387321149bba0149b96013877a080922a46980a648589060504067002807e2c0805a5f6803a000967259d8066046885e6ea8022032806e06281826d8988e0d18aca11a8f5623081363068d42059870104dc16a1bb40cb002807e0168b025f69ae60fa803a0008dfa3848ec67218aca11a839e3d586161149b961de82021be80ca35388a6306413300288bd01fc00a01697da6b983ea00e9bc61d98e72387813269f80b203088a60b78af23ca8aca39e8e8a3828e6673c800209a9b9604d810e5d4820e31d9bd635d818612983860888b6601f8c1a2a581dd061c00a04397526b99bc60b7887607c41370029ae601697da0009bba01482ee31e805e35d80f104cc00a6f1800a6b981321de825d04cc00a2e3805a5f6876639b8eca37983ea0009e2e31d8f560e79bd611486160139b9608086fa353823a29b8ddd016c0fe016412b0b680360fb8e6103ac2da1cf405b01680ea7208205016c05a03ac0520008165016c00a6ee80fa01681f66f19ae63159bd20009c822c795ca2b2405b01480020169c820139556532805f08a822e0559191016c00a6ea80520139bba000805a5558a7a03786ae055822a5249ed627b405b0029bba0008bc253c800a20e80f65d44053002a0aa1c0402b0029bd20b09bba6f19c3a2118aee27e8b2e6818f6e0c98e0a1ba9b61000c00a0179ae603e800a03a8002014805e6b984ca8359bd20ad8aaa00a8132016a41a21f97526ea9bba20e97da20888aa4ee840e0e69a7d017c00a04c975200a9baa0169bba20e805200880ea000847e04a97da061964604d8ce6112805d061c00a5d4803211f9baa6ee883a0088c326f1887e338830e83596de0f4845e1128c0637e9b9669f92d238480b206786ca02f4137002803230c8c9a5919bd20f488aa06196de37e8e0e3828e123c88e9a032890e08a84b1)) (q (ReplayFast.packedGroup 6 0x3fe405b00487f204592960338a6a079813e047801a09f894e03695ce03e826e322805a0bf82fa0b88241045c04603c929602d813e1fc888209f80da57380fa30a9cd60169e720bf82121e2912d03cc0f27a8811600481aa03d81a5045c04618040f30119f2650d9ed647e804608a941d03ac22244f40bf089912d029c16e0678002338826224d80fe73780ea0a5803200888421d280a502ec16e06781de07680020e181e2065831600781fa24a893603f8ca603a826200c80960b58842029df820d54097011880620282ae2928a9a06d839e8be81c6063837a11d86620708b0901fc2da0d488aa0da40572738139013c04601581e64d6810a01383260df811606d84be10984220058376145876a4ad404f4d680ae013405704281a602b80464d6828a0c9825a03e827e48b404f0a2804702984ce09b80a613084ce02f80ba015831e013807e011809604f82de03c92fe05d86fe2f381fe04281ce334815e179852a65342df02984ce01380ba01f80960b79d5e18242df02f80ba26c8055029c0be02e8056029817626c40bf01380ba01f804604f84da0b7a19a02f81e20e082d28739c5219586ee0ba40bf01380ba01fa19a88d838a13680467388346729405701584da02f805702e8046013813e01580a61c1832902fc04e02e807e011809604f84ce130826e160832614a810a0e6a2de42d81fd029c04e02940830198057015808202f8215020c0828aa405701580826c741cf0d981ce0eca0f60c4829105dc1761c2807d002c00a123427b002827908fc00a08f43a700284b90e5c00a190438f0028be50e2c00a77b438700287d9090c00a09043830028c210dfc00a1b9421300282110dec00a1f343770028745009c00a009437300287a10dac00a1ec436700284110d8c00a2b341cf00281cd0d7c00a2fd435300289150d3c00a2ca434b0028b6d0d0c00a227433f0028f510cec00a1b8433700287910ccc00a143432b00286c10c9c00a369405700280550c7c00a25c431700289b50c3c00a0d7430700285e10c0c00a29542ff00293310bec00a1d342f30028a010bbc00a26942eb0028eb90b9c00a14f42df002a0710b6c00a28342d700299090b4c00a59342cf002a0810abc00a0ab42cb00298c10b1c00a68042bf00299650aac00a5f342a70029b550a8c00a6e3429f0029bb10a6c00a69c42970029ad90a3c00a67e42870029ba10a0c00a5f442730029bad09ac00a6ef42630029ae9097c00a5d542470029bc908ec00a6f6423300297dd087c00a6d942170029971083c00a65b420b00298e107dc00a65741f3002995907bc00a5b041eb0029939078c00a2b241df002963d076c00a59041d7002968506cc00a19c41a3002974d067c00a6b8419b00299c5065c00a64041870029add060c00a67f417f002996105ec00a5b841730029b5905bc00a5c4416b0029799055c00a19d41430029a7504dc00a5ec41330029a7904ac00a5bf41270029695041c00a5cb40f300281e903ac00a5ee40e70029bc1034c00a68340cb002975902cc00a5f8407f002813e1a6897202c807e013997274c805673680bf0f0800101fc00a02c807e09b40b3002828220a813d029c00a1f740830f1872101fc04e23c407b00281062d140170028015019c00a74c8b82019406f0029d5674c40670038bbd018c00a81b9ae20b19965016c00a18b405300287d5010c3ee1db804100ec1e65dd402b082865a31f4003002803a01697da04281125d49bba00c8002002a08e6f188467199ce209b9baa15582c20c580226d8a0be6818e0e2bc9af9000c00a65a80021519b61000c00a00e996a0449bba01697da00a80620f480660009a060149a7e10b84266f49b9622aa0c60808e723878005014c00a00e810a5d4802a019800268183d2014805a5f680320449bba02c806e6e5843e4e29bd101bc0b2007803208080be3858dee380828601b856205e85fd000c00a00e805a5f6810a5d481126ee80020958422746843a69f9b966f4820222a80d2188847a73388d603991ad019c00a00e802a01481126ee810a5d4805a5f6800259c96760b383026819bc61089d1a10e8b0e69f9bd20348616188847a16992ce2d5860d018c00a65a802a014803a00084dd014c00a00e82824d6870100ac00a00e810a5d4801e01697da00c81126ee82c212f835a00a83263d59bc66819a7e2bc88467599c9d00ec00a0009ae60199bd2018807a0b0807e681803a65a8aca01497520db801e1cf882e22e8399014c00a01e80666f49ae603a805100ec00a01e82c201f803a681407f01e807e0c6817e002807a01f831a029806201697da6b980666f483f6000878e4eb407f002807e5d4807a0b0806201697da6b980666f4996a2b2801e0209bc61489baa0e0882e3168809020c0a601f807a0168081029c00a01697da01f975201e80626b980666f483f659c967631484066f583220cd8aca6d8804e1e3818a4459f4e7ac407f002807a019833a101805101ec00a018805a5f69ae6) (ReplayFast.packedGroup 6 0x2801a01980fe32983c202f808a0c6803e068812601b810500fc13a0b0803e21082aa0a9806f0fd879612c8e923da8525019cc320198cd632980fe24d800604e836e73780b602f830601c806e05ba086049407333580fe3298936001836e737813a24e8cbe01c800202983ae024812901cc36e8759ce201c8a9a8cb8399006c16e006819d024c132210829901bc03601b819e225829501bc3ee02a87fd019c066001836e0029cde7a989ce026a0220ab401f007813a777831e0e380ca21180e5007c82e0028c321359dde09d831e0e3821603280d200789f9019c4d6001405b05e825e37c899a049402f08aa119004c29a3c38135001c08e01680060428cd6333800a5a7801227c40070018386016808e00086d604f80467b5813a201806e00b810e33880660eb80e23d58c0601c406f01680060e19ed602386d6201813a01b8cca09b813e00080ba0f0808b0d7833221081f501bc0c2002405b0238006000813e024806e297a3027998a460229c462f0813a201897e26280c2002810a1df838633880660eb80e23d58f7e11481c60de885a16f805a0be81aa0c040c304f808e0018002333802e73580f20d780a30ce83c220e81f501bc02a04f800601b8001024c02a04f808e001800224e806f01b80cd023c00600084e204f40634648ba2079404b49a88c608882f1006c8420a540072ee8d9632c8cbe00180f60069ede0048455006c0da05d400732c8cbe330801a00181fd006c01a5aa804a065401b04681fa04f96aa006808e5a7806604e4007001804b099813d001c47e32c96aa0c58062323820e0af82ca0c2804a07a80f605a83f60308c8e5aa820e32f817e05a88aa32c82be0018092082400705a8c327138f86387800608081f216582ba2088261024d6aa05a82567509cda110873207481f2080822605186cd023dc8200a80a20764067061819e20d8295006c10e0428066006808d019e0aa0248065023c77e2ee810a03d810e32380de7509cda11d86561c981aa2c2401b3938bba04280f60438696799808e02480820068c8e03a81220778b0903ad6aa0ba82e606a84ea1629cda037c46e0bb82ce03a82fd036c116057406f01b822208b896d01bcba601b9171033cba60c440bf0978272210824502dc17a0a388420b1400b21f800a04e406f432822a079403b04f80f603f9c6600e402b033801202d827e03685ba03e80de1fc81ae0ab813e00a9ca2750965202f8156063806d00ac02a7a9803b721887e04e869a002402b2538a6a0d881e200a83921958039063c67e021415704f81e22ee8cb259480bd038c29a050883a20d812a04c965e32c8191022c922063808a05581920389c463d5898687388c9064c10a078415726489222f0892205588062058be1055c13e8c5813a022818e0dc808a06381e2248835203e884620e82363288219022ca4604f808a721892203d8bc2799880604e800a1a48211022c26e721818e248819a3388c0a0649f2a0948f560468a12027808a0748a7e26188ce289834e0558279011c0467c9431301183a10bfc0462d4415b01181590bec04670c42f701188010bcc04638b42e301184dd0b7c04652642d701194890a7c046486428b011948d098c04652a424b01194ad090c0464e94227011921d084c04652d41fb01192b5079c04645241df0118611076c04648b41cf01193a1070c04648a41b301191e106ac04618341a701194c9066c9227778caa08d419306489223058caa2a14193721818e2488ce23029f2a0e4813e011824a06487560cd418f2fc818d055c04605581b213b8759063c92282a8c8e330818e3e489227b7813e06680be1008b7e2f1419b0389d41063c9220638c8e03d8235063c92203d8a8a3078a8502fc0be05dc87e04e415f0cf8cbe002414b0c7829d04ec14a04e815e8c08175057c15e541413b04e9509047cbba1a5811d057c13e30c814a1a58b9e2ee800104ec04604e8d4e063815e29198c6052822242381ae48d415f0119f26459413b066815e052813a53f419b3688149057c046353818e0668dd619f80460669f26459815e48d419b066814a1a09451066c18e05294fe54194521ad85b6538418f05281be05dd4fe08b91667b594f5057c222052c046520413b08a813a48d414724a8f7a2348826282a2ee040413b08b9d7a45994224018d5e33f94e24f18dae53b412f0118de2005411f2e98001045ccb232d806903cc18605b883a0a540eb018819a0bd82c902fc2f20b38846090800901ac29e032883a039405b01180f217f804601a805a03c80ea47c80be50640eb03c805a01a896603c806a088a10901ac05a03c806a052811e03a91f901ac046720805a03c929604591f2503912e051806a0478bc2898a012237893a04b941250f9c32294411f0119415045dc82045a26204f805a03c811d045c11603c92967209e522f0a2ba04f811217741170119c8203c805a04582ae04f9416047d1364a585ea047806a08891f5047c696041411701190723fb8222))) (q (q (ReplayFast.packedGroup 5 0x71880a203910e0158101004c14e05d400f02b800e035400b0068012007a08e0024013007801a0048016002843a328832e0b84017006801210b804a3288d7e01a801a004842e0128ca235f8372007800200c8022014803620e8a163bb8e0e01d82c2005403307d83b60a640130078042004801e006811203e8032132803a33384d60e680022a68aaa2d6892e0c7814a03280e602c8f0e08e403300680fa044801200582c212f832e750800200c805a0978c3e37c4033004801a044801612f839a2d99d42000832e0b080fa096801e00c803e0a182aa0a38c3e3c2403f008800203e81120d6832e013803e060828200d841a019403f20e889a30f8f0e04e866a0c3805e27c806100cc01a03e8112007827209a823200c80160b084be0d69d420878162000401300f8011019c18205ca0ba062938d005c08e2f68015004c066006839604480020ed801a007837205080fa004406f0119191019c01e00681ee07d820e00f806601ac1120d440670008f0e03e8169012c01e010c01a002c112002403f2ee803b007801a3318cba002401f007801a00e84ca135827600f831e04480060d081d603b83263368ad644381b500fc01a00e893a135800624b820500ec03a012880500ec01a0448bc204b401f006801e2ee8cc632e90b1007dede006881e20688522138bba1328cc200784d60ad401b006803e59489427b78bba0e9804201990b232c8b4a7209cd600e4067006803e24d9edd010cade443899e2078152256403f0068bba006803e24e9dde32c800900fc01a0c780da04e89368e180427de800a83e808100ec31e020401b006803e00e9cde7218009006c01a012c04a7208165012dc82005401b00f801a0128ce63388b4a001404b01281e200f81c9012c01a00f9c66010c00a7de9cd5006c03e04e803a737801a01a9dde0c7403b04e835e0ce803a2118fba0cc403f0e180fe00f893624e892a0c780420e082d207880823328ca60258019010c03e24d9cde721803e24e831e24d813a006833d00fc38606b803e012800100fc15a011801500ec35e00080a203c401b04e80060008c32006893a00280f232683c200f806607d803a046403f0b0800207b832200e8059006cc3204e80060b080020068cca32680f20f083ae038803e019828609c81f62da83460c882a60a383ee1e780423c288e223b82a20aa844e4f340670b0883a008826a0ce83460c8817206080360fb80c500fc3c272181ed006cc3204e80060b08002) (ReplayFast.packedGroup 4 0x3338caa33084ca04f84d603e8006004801a007825a0058cf1007c0fa0038caa04f84ca3308cce33584d604280060068276007813a3cd824e01f8026008880e273888626b899e2078d4a01e901a0ab40230038cc204f84d61328caa3338cd603e8006006827601f810a007813a3cd801200a8a962a9802201e81fa46b9c8227c802d008c2b216585a22c2401f20b880a2a6839a0dc83522118291006c10a21f813a007826e006401f042826e21f813a30d801e0f281b9007d36e6fe401b006884620d96c60f29771006c01a0f2998666796ce3c3979d006d77e20e9bfd004c00e135800603e813e32a8cc200a84ca004801a09b801d006c01200384d6001813e3308caa3338cd604280fa00684ca843876a87388d221f813a00a802200c8202107829e08988e208f9c0900cc4ca00a800e3338cd6135810a03e80060068caa87388d2008876a21f813a1ac86ba00c82260b586f20bda30209240332f588e223b82de8c08289008c76a21f813a00881ce09088e21ac40231da820206c401b00384d600180fa3358cce32a8cc200a84ca04f8276006801f0b6836a080841e1da81b1004c4d604f810a0038cd63338cc2132801209d834a006c25a0e480170e68a9a)) (q (ReplayFast.packedGroup 2 0x380120438015000c69a000401b006802a0769ed6084401b0098bc208440170068015009c93a00540130048015008c1be005401f3708015006c09e5978cee5aa8011003c00e005c02a069801a005859a006c1c248f811e04f400b1a58009005c22201b4013020808604f400f0038cd6) (ReplayFast.packedGroup 1 0x18001002c00a04f40077518005002cb9e001c02a0068006009804682a8bc2008801e4668222495400704f801a1a5800a00a81da0278006))))) (ReplayFast.packedGroup 0 0x2813e))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z727:=zu 14 0 [15,12,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z801:=zl 15 0 [14,13,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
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
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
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
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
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
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  intro h8 h16 h26 h58 h62 h70 h72 h78 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u69 := (R u78 (R u72 (R u70 (zu 5 1 [4,7,13] (by decide)) 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 (zu 5 1 [7,1,13] (by decide)) 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,21] (by decide)) 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 (zu 5 1 [7,13,37] (by decide)) 70) 72) 78)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u122 := (R u58 (m.sepC 57 (by decide)) 58)
  have u57 := (R u62 (R u58 (R u26 (zu 57 0 [56,61,25] (by decide)) 26) 58) 62)
  have u60 := (R u62 (R u58 (R u26 (zu 57 0 [59,61,25] (by decide)) 26) 58) 62)
  have u50 := (R u62 (R u58 (R u26 (zu 57 0 [61,49,25] (by decide)) 26) 58) 62)
  have u42 := (R u62 (R u58 (R u26 (zu 57 0 [61,41,25] (by decide)) 26) 58) 62)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s26182 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R (R (zp true [14,59] [32] 0 1 (by decide)) u60 60) u124 124),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z1161,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u60 60) u124 124),Z1161,Z1161⟩,⟨(R (R Z1755 u42 42) u50 50),(zp false [9,17,23] [] 0 0 (by decide)),(R (R Z1755 u42 42) u50 50),(R (R Z1755 u42 42) u50 50)⟩,⟨Z2821,(zp false [39,51,53] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R u72 Z385 72),(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1304 u90 90),(zp true [35,47,62] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2063,(zp false [17,23,29] [] 0 0 (by decide)),Z2063,Z2063⟩,bk107.2.2.2.1.1⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [14,26,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1461 u90 90) u124 124),(zp false [20,27] [40] 1 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u45 Z2312 45),(zp false [18,29,51] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 3 2 (by decide))⟩,⟨⟨Z1005,(R (zp true [21,22,47] [] 0 0 (by decide)) u86 86),Z1005,Z1005⟩,⟨Z1600,(zp false [3,20,39] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk113.2.1.2.1.2.2,(zp false [23,33,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [21,37] [16] 1 0 (by decide)) u86 86) u102 102),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1185,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1185,Z1185⟩,⟨Z1853,(zp false [9,20,63] [] 0 0 (by decide)),Z1853,Z1853⟩,(zu 55 0 [54,53,23] (by decide))⟩,⟨⟨(R (R Z509 u66 66) u90 90),(zp true [11,28,35] [] 0 0 (by decide)),(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨(R u26 Z1321 26),(R (R (zp true [38,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,27,33] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(R u62 (R u58 (zu 61 0 [63,57,29] (by decide)) 58) 62)⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [14,37,59] [] 0 0 (by decide)) u60 60) u102 102) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1496,(zp false [23,29] [46] 0 1 (by decide)),Z1496,Z1496⟩,⟨bk109.2.2.1.1.1,(zp false [20,23,53] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 15 2 (by decide))⟩,⟨⟨Z1027,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z1027,Z1027⟩,⟨Z1616,(zp false [3,29,30] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨Z2667,(zp false [24,29,54] [] 0 0 (by decide)),Z2667,Z2667⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨(R Z167 u8 8),(zp true [31,47] [32] 0 1 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1202,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1202,Z1202⟩,⟨Z1887,(zp false [9,27,63] [] 0 0 (by decide)),Z1887,Z1887⟩,(zl 55 0 [54,53,51,63,39] (by decide))⟩,⟨⟨(R u16 Z576 16),(zp true [11,38,55] [] 0 0 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1385,(zp false [9,17] [46] 0 1 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,33,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z941,(zp true [19,22,47] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R u62 Z1523 62),(zp false [29,63] [46] 0 0 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R Z2484 u80 80),(zp false [20,29,54] [] 0 0 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(zb 20 4 (by decide))⟩,⟨⟨Z1064,(zp true [22,26,62] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R u16 Z1635 16),(zp false [3,51,63] [] 0 0 (by decide)),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk113.2.2.1.1.1,(zp false [27,51,63] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨(R Z323 u8 8),(zp true [11,14,26] [] 0 0 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u72 Z1235 72),(R (R (zp true [31,47,59] [] 0 0 (by decide)) u60 60) u124 124),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2025,(zp false [17,18,29] [] 0 0 (by decide)),Z2025,Z2025⟩,(zu 55 1 [53,63,23] (by decide))⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [14,19,62] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1413,(zp false [17,27] [46] 0 1 (by decide)),Z1413,Z1413⟩,⟨bk43.2.1.2.2.1.2,(zp false [18,23,27] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 63 1 [62,55,47] (by decide))⟩,⟨⟨Z989,(zp true [19,35,38] [] 0 0 (by decide)),Z989,Z989⟩,⟨Z1580,(zp false [3,17,29] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk113.1.1.2.2.2.1,(zp false [23,27,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 28 5 (by decide))⟩,⟨⟨Z1108,(zp true [22,35,55] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨Z1662,(zp false [6,27,29] [] 0 0 (by decide)),Z1662,Z1662⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(zp false [29,39,63] [] 0 0 (by decide)),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,(zb 61 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [19,31] [16] 1 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1165,(zp true [26,31,38] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨bk43.1.1.2.1.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2831,(zp false [39,54,63] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),(zp true [11,22,28] [] 0 0 (by decide)),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R u26 Z1309 26),(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R Z2075 u8 8),(zp false [17,23,51] [] 0 0 (by decide)),(R Z2075 u8 8),(R Z2075 u8 8)⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R Z773 u80 80),(zp true [14,28,62] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(zp false [20,30] [40] 1 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk109.1.2.2.1.2,(zp false [18,30,63] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 6 0 (by decide))⟩,⟨⟨Z1009,(R (R (R (zp true [21,28,59] [] 0 0 (by decide)) u60 60) u86 86) u124 124),Z1009,Z1009⟩,⟨Z1604,(zp false [3,23,29] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.2.1.1.2.2.1,(zp false [23,51,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (R (R (zp true [21,59] [32] 0 1 (by decide)) u60 60) u86 86) u124 124),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1189,(R (R (zp true [28,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1189,Z1189⟩,⟨Z1866,(zp false [9,23,53] [] 0 0 (by decide)),Z1866,Z1866⟩,(zu 55 0 [54,63,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,31,47] [] 0 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u58 (R u26 Z1325 26) 58),(R (R (R (zp true [41,59,62] [] 0 0 (by decide)) u42 42) u60 60) u124 124),(R u58 (R u26 Z1325 26) 58),(R u58 (R u26 Z1325 26) 58)⟩,⟨(R Z2202 u122 122),(zp false [17,27,54] [] 0 0 (by decide)),(R Z2202 u122 122),(R Z2202 u122 122)⟩,(zu 62 0 [63,54,30] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [14,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1501,(zp false [23,63] [46] 0 1 (by decide)),Z1501,Z1501⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [20,24,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 17 1 (by decide))⟩,⟨⟨Z1031,(R (R (R (R (zp true [21,41,59] [] 0 0 (by decide)) u42 42) u60 60) u86 86) u124 124),Z1031,Z1031⟩,⟨Z1620,(zp false [3,29,53] [] 0 0 (by decide)),Z1620,Z1620⟩,⟨(R Z2676 u124 124),(zp false [27,29,30] [] 0 0 (by decide)),(R Z2676 u124 124),(R Z2676 u124 124)⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨Z175,(R (R (zp true [35,59] [32] 0 1 (by decide)) u60 60) u124 124),Z175,Z175⟩,⟨Z1210,(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),Z1210,Z1210⟩,⟨bk45.1.1.2.2.1,(zp false [9,29,63] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨Z593,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u60 60) u124 124),Z593,Z593⟩,⟨Z1390,(zp false [9,53] [40] 1 0 (by decide)),Z1390,Z1390⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,39,54] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z960,(zp true [19,26,47] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u26 Z1530 26),(zp false [3,6,17] [] 0 0 (by decide)),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R (R (R u49 Z2505 49) u50 50) u57 57),(zp false [20,33,53] [] 0 0 (by decide)),(R (R (R u49 Z2505 49) u50 50) u57 57),(R (R (R u49 Z2505 49) u50 50) u57 57)⟩,(zb 23 2 (by decide))⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R (zp true [22,28,41] [] 0 0 (by decide)) u42 42),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨(R u16 Z1641 16),(zp false [6,17,23] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.2.1.2.2.2.2,(zp false [29,30,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 55 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z332 72),(zp true [11,14,47] [] 0 0 (by decide)),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1245,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1245,Z1245⟩,⟨Z2046,(zp false [17,18,63] [] 0 0 (by decide)),Z2046,Z2046⟩,(zu 55 1 [51,39,23] (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [14,21,55] [] 0 0 (by decide)) u86 86),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1418,(zp false [17,53] [40] 1 0 (by decide)),Z1418,Z1418⟩,⟨bk107.2.1.2.1.1,(zp false [18,23,53] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u124 124) u126 126)⟩,⟨⟨Z993,(zp true [19,35,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1584,(zp false [3,17,53] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.2.1.1,(zp false [23,27,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1148,(R (zp true [22,37,55] [] 0 0 (by decide)) u102 102),Z1148,Z1148⟩,⟨(R Z1672 u80 80),(zp false [6,29,39] [] 0 0 (by decide)),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨Z2797,(zp false [29,53,54] [] 0 0 (by decide)),Z2797,Z2797⟩,(zb 62 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zp true [19,59] [32] 0 1 (by decide)) u60 60) u124 124),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1175,(R (R (zp true [26,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1175,Z1175⟩,⟨bk107.1.1.2.2.2.2,(zp false [9,18,24] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,22,38] [] 0 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1313 26),(R (R (R (zp true [37,47,59] [] 0 0 (by decide)) u60 60) u102 102) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2083,(zp false [17,24,27] [] 0 0 (by decide)),Z2083,Z2083⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u16 Z783 16),(R (zp true [14,31,41] [] 0 0 (by decide)) u42 42),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1471,(zp false [20,53] [40] 1 0 (by decide)),Z1471,Z1471⟩,⟨bk109.1.2.1.2.2.1,(zp false [18,54,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 6 5 (by decide))⟩,⟨⟨Z1019,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z1019,Z1019⟩,⟨Z1608,(zp false [3,23,63] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨Z2628,(zp false [24,27,29] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 39 5 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [22,28] [16] 1 0 (by decide)),Z139,Z139⟩,⟨Z1193,(R (R (R (zp true [28,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z1193,Z1193⟩,⟨Z1877,(zp false [9,24,30] [] 0 0 (by decide)),Z1877,Z1877⟩,(zu 55 0 [53,51,23] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,35,47] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1360,(zp false [3,17] [46] 0 1 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,29,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(zl 62 0 [63,58,54,46,30] (by decide))⟩,⟨⟨Z883,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u60 60) u124 124),Z883,Z883⟩,⟨Z1510,(zp false [27,63] [46] 0 1 (by decide)),Z1510,Z1510⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [20,27,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 18 0 (by decide))⟩,⟨⟨Z1035,(R (R (R (zp true [21,55,59] [] 0 0 (by decide)) u60 60) u86 86) u124 124),Z1035,Z1035⟩,⟨Z1625,(zp false [3,30,39] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R Z2680 u124 124),(zp false [27,29,53] [] 0 0 (by decide)),(R Z2680 u124 124),(R Z2680 u124 124)⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R (R (zp true [41,59] [16] 1 0 (by decide)) u42 42) u60 60) u124 124),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1219,(zp true [31,38,47] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨(R Z1967 u6 6),(zp false [9,39,53] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,(zu 55 1 [54,51,23] (by decide))⟩,⟨⟨Z611,(zp true [14,19,28] [] 0 0 (by decide)),Z611,Z611⟩,⟨Z1397,(zp false [17,18] [46] 0 1 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,51,63] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R u62 (zu 63 0 [62,61,31] (by decide)) 62)⟩,⟨⟨Z979,(R (R (zp true [19,28,59] [] 0 0 (by decide)) u60 60) u124 124),Z979,Z979⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(zp false [3,9,17] [] 0 0 (by decide)),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨bk113.1.1.1.1.2.2,(zp false [20,53,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 25 0 (by decide))⟩,⟨⟨(R Z1094 u69 69),(R (zp true [22,31,37] [] 0 0 (by decide)) u102 102),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u16 Z1645 16),(zp false [6,17,53] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2750,(zp false [29,33,39] [] 0 0 (by decide)),Z2750,Z2750⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨(R u72 Z336 72),(zp true [11,19,28] [] 0 0 (by decide)),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1254,(R (R (R (zp true [35,37,59] [] 0 0 (by decide)) u60 60) u102 102) u124 124),Z1254,Z1254⟩,⟨Z2050,(zp false [17,20,29] [] 0 0 (by decide)),Z2050,Z2050⟩,(zl 55 1 [54,53,51,39,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(zp true [14,22,31] [] 0 0 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u26 Z1425 26),(zp false [18,20] [40] 1 0 (by decide)),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R Z2294 u124 124),(zp false [18,27,29] [] 0 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u124 124) u126 126)⟩,⟨⟨Z997,(R (R (zp true [19,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z997,Z997⟩,⟨Z1588,(zp false [3,18,29] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk113.1.2.2.1.2.2,(zp false [23,29,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 33 1 (by decide))⟩,⟨⟨Z1152,(zp true [22,38,55] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R Z1676 u80 80),(zp false [6,29,63] [] 0 0 (by decide)),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨Z2811,(zp false [30,33,51] [] 0 0 (by decide)),Z2811,Z2811⟩,(zp true [11,19] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [21,28] [16] 1 0 (by decide)) u86 86),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1179,(R (R (R (zp true [26,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z1179,Z1179⟩,⟨Z1841,(zp false [9,20,27] [] 0 0 (by decide)),Z1841,Z1841⟩,(m.sepC 55 (by decide))⟩,⟨⟨(R u78 Z486 78),(zp true [11,26,35] [] 0 0 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u58 (R u26 Z1317 26) 58),(R (R (R (zp true [38,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),(R u58 (R u26 Z1317 26) 58),(R u58 (R u26 Z1317 26) 58)⟩,⟨(R u72 Z2093 72),(zp false [17,24,53] [] 0 0 (by decide)),(R u72 Z2093 72),(R u72 Z2093 72)⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(zp true [14,31,62] [] 0 0 (by decide)),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1489,(zp false [23,24] [40] 1 0 (by decide)),Z1489,Z1489⟩,⟨(R u109 Z2328 109),(zp false [20,23,30] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 14 1 (by decide))⟩,⟨⟨Z1023,(R (R (zp true [21,37,38] [] 0 0 (by decide)) u86 86) u102 102),Z1023,Z1023⟩,⟨Z1612,(zp false [3,27,39] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨(R (R Z2652 u50 50) u60 60),(zp false [24,29,30] [] 0 0 (by decide)),(R (R Z2652 u50 50) u60 60),(R (R Z2652 u50 50) u60 60)⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(zp true [26,31] [16] 1 0 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1198,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1198,Z1198⟩,⟨Z1883,(zp false [9,27,29] [] 0 0 (by decide)),Z1883,Z1883⟩,(zu 55 0 [51,63,39] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,37,47] [] 0 0 (by decide)) u102 102),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1371,(zp false [3,51] [46] 0 1 (by decide)),Z1371,Z1371⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,29,63] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨(R (R Z931 u86 86) u90 90),(zp true [19,22,28] [] 0 0 (by decide)),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1516,(zp false [29,53] [40] 1 0 (by decide)),Z1516,Z1516⟩,⟨(R u16 Z2455 16),(zp false [20,29,33] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩,(zb 18 4 (by decide))⟩,⟨⟨Z1040,(R (zp true [22,26,37] [] 0 0 (by decide)) u102 102),Z1040,Z1040⟩,⟨(R u16 Z1631 16),(zp false [3,33,53] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.2.2.1.2.1,(zp false [27,30,63] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [55,59] [32] 0 1 (by decide)) u60 60) u124 124),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R Z1226 u8 8),(R (zp true [31,41,47] [] 0 0 (by decide)) u42 42),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2018,(zp false [17,18,20] [] 0 0 (by decide)),Z2018,Z2018⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨(R Z616 u80 80),(R (zp true [14,19,41] [] 0 0 (by decide)) u42 42),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1409,(zp false [17,23] [46] 0 1 (by decide)),Z1409,Z1409⟩,⟨bk107.2.1.1.2.1.2,(zp false [18,20,24] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(R u62 (zu 63 0 [61,55,47] (by decide)) 62)⟩,⟨⟨Z984,(zp true [19,31,55] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1575,(zp false [3,17,18] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.1.2.1.2.1,(zp false [23,24,30] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 28 0 (by decide))⟩,⟨⟨Z1100,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1100,Z1100⟩,⟨Z1655,(zp false [6,20,29] [] 0 0 (by decide)),Z1655,Z1655⟩,⟨(R (R Z2782 u86 86) u126 126),(zp false [29,33,63] [] 0 0 (by decide)),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,(zb 61 0 (by decide))⟩⟩,⟨⟨⟨(R Z352 u69 69),(zp true [11,19,47] [] 0 0 (by decide)),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1296,(R (zp true [35,41,55] [] 0 0 (by decide)) u42 42),Z1296,Z1296⟩,⟨Z2055,(zp false [17,20,54] [] 0 0 (by decide)),Z2055,Z2055⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zp true [14,26,31] [] 0 0 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1445,(zp false [18,51] [46] 0 1 (by decide)),Z1445,Z1445⟩,⟨bk45.1.2.2.1.2.1,(zp false [18,27,63] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z1001,(R (R (zp true [19,55,59] [] 0 0 (by decide)) u60 60) u124 124),Z1001,Z1001⟩,⟨Z1592,(zp false [3,18,63] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.2.1.1.2.2.2,(zp false [23,30,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 35 0 (by decide))⟩,⟨⟨Z1156,(R (zp true [22,41,62] [] 0 0 (by decide)) u42 42),Z1156,Z1156⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [6,51,54] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2817,(zp false [30,53,54] [] 0 0 (by decide)),Z2817,Z2817⟩,(R (R (zp true [11,59] [16] 1 0 (by decide)) u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [19,22] [16] 1 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1162,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1162,Z1162⟩,⟨(R (R Z1779 u66 66) u102 102),(zp false [9,17,24] [] 0 0 (by decide)),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2822,(zp false [39,51,54] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨(R u72 Z386 72),(R (R (R (zp true [11,21,59] [] 0 0 (by decide)) u60 60) u86 86) u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1305 u90 90),(R (R (zp true [35,55,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2066,(zp false [17,23,30] [] 0 0 (by decide)),Z2066,Z2066⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z750,(zp true [14,28,31] [] 0 0 (by decide)),Z750,Z750⟩,⟨(R (R Z1462 u90 90) u124 124),(zp false [20,27] [46] 0 1 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk109.1.2.2.2.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 3 3 (by decide))⟩,⟨⟨Z1006,(R (R (R (zp true [21,22,59] [] 0 0 (by decide)) u60 60) u86 86) u124 124),Z1006,Z1006⟩,⟨Z1601,(zp false [3,20,51] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨bk113.2.1.2.2.1,(zp false [23,39,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [21,38] [16] 1 0 (by decide)) u86 86),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1186,(zp true [28,31,47] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z1856,(zp false [9,23,24] [] 0 0 (by decide)),Z1856,Z1856⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [11,28,59] [] 0 0 (by decide)) u60 60) u124 124),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u58 (R u26 Z1322 26) 58),(R (R (R (zp true [41,47,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),(R u58 (R u26 Z1322 26) 58),(R u58 (R u26 Z1322 26) 58)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,27,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(R u62 (R u58 (zu 61 0 [57,53,29] (by decide)) 58) 62)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [14,38,55] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1497,(zp false [23,51] [46] 0 1 (by decide)),Z1497,Z1497⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [20,23,63] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 15 3 (by decide))⟩,⟨⟨Z1028,(R (zp true [21,38,55] [] 0 0 (by decide)) u86 86),Z1028,Z1028⟩,⟨Z1617,(zp false [3,29,33] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨Z2670,(zp false [24,29,63] [] 0 0 (by decide)),Z2670,Z2670⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R (zp true [31,59] [16] 1 0 (by decide)) u60 60) u124 124),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1203,(zp true [31,35,62] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z1888,(zp false [9,29,30] [] 0 0 (by decide)),Z1888,Z1888⟩,(zl 55 0 [54,53,63,39,23] (by decide))⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [11,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1387,(zp false [9,20] [40] 1 0 (by decide)),Z1387,Z1387⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,33,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨Z957,(zp true [19,22,55] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R u26 Z1524 26),(zp false [29,63] [46] 0 1 (by decide)),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R Z2485 u80 80),(zp false [20,29,63] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,(zb 21 3 (by decide))⟩,⟨⟨Z1065,(zp true [22,28,31] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1636,(zp false [3,53,63] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk113.2.2.2.1.1,(zp false [27,53,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 54 4 (by decide))⟩⟩,⟨⟨⟨(R Z324 u8 8),(zp true [11,14,35] [] 0 0 (by decide)),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1236,(zp true [31,47,62] [] 0 0 (by decide)),Z1236,Z1236⟩,⟨Z2038,(zp false [17,18,39] [] 0 0 (by decide)),Z2038,Z2038⟩,(zu 55 1 [53,39,23] (by decide))⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u26 Z1414 26),(zp false [17,29] [40] 1 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.2.1.1.2.2.1,(zp false [18,23,29] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨Z990,(zp true [19,35,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1581,(zp false [3,17,33] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.1.2.1.1.2.2,(zp false [23,27,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 30 0 (by decide))⟩,⟨⟨Z1110,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z1110,Z1110⟩,⟨Z1664,(zp false [6,27,53] [] 0 0 (by decide)),Z1664,Z1664⟩,⟨Z2787,(zp false [29,51,53] [] 0 0 (by decide)),Z2787,Z2787⟩,(zb 62 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [19,31] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1166,(R (zp true [26,31,41] [] 0 0 (by decide)) u42 42),Z1166,Z1166⟩,⟨bk107.1.1.2.1.2.2,(zp false [9,17,39] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2833,(zp false [51,53,54] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u72 Z398 72),(zp true [11,22,31] [] 0 0 (by decide)),(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u26 Z1310 26),(R (R (R (zp true [37,38,59] [] 0 0 (by decide)) u60 60) u102 102) u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2080,(zp false [17,23,53] [] 0 0 (by decide)),Z2080,Z2080⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R Z774 u80 80),(zp true [14,31,35] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1466,(zp false [20,33] [40] 1 0 (by decide)),Z1466,Z1466⟩,⟨bk109.2.1.1.2.1,(zp false [18,39,51] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zb 6 2 (by decide))⟩,⟨⟨Z1016,(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),Z1016,Z1016⟩,⟨Z1605,(zp false [3,23,39] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk113.2.1.1.1.2.2,(zp false [23,51,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 39 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1190,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),Z1190,Z1190⟩,⟨Z1869,(zp false [9,23,63] [] 0 0 (by decide)),Z1869,Z1869⟩,(zu 55 0 [54,39,23] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u58 (R u26 Z1326 26) 58),(R (R (zp true [47,55,59] [] 0 0 (by decide)) u60 60) u124 124),(R u58 (R u26 Z1326 26) 58),(R u58 (R u26 Z1326 26) 58)⟩,⟨Z2203,(zp false [17,27,63] [] 0 0 (by decide)),Z2203,Z2203⟩,(zl 62 0 [63,60,58,54,46] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [14,41,62] [] 0 0 (by decide)) u42 42),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1503,(zp false [24,27] [40] 1 0 (by decide)),Z1503,Z1503⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [20,24,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 2 (by decide))⟩,⟨⟨Z1032,(R (R (zp true [21,41,62] [] 0 0 (by decide)) u42 42) u86 86),Z1032,Z1032⟩,⟨Z1622,(zp false [3,29,54] [] 0 0 (by decide)),Z1622,Z1622⟩,⟨Z2677,(zp false [27,29,33] [] 0 0 (by decide)),Z2677,Z2677⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨Z176,(R (R (R (zp true [37,59] [32] 0 1 (by decide)) u60 60) u102 102) u124 124),Z176,Z176⟩,⟨Z1212,(R (R (R (zp true [31,37,59] [] 0 0 (by decide)) u60 60) u102 102) u124 124),Z1212,Z1212⟩,⟨(R (R Z1939 u69 69) u102 102),(zp false [9,30,53] [] 0 0 (by decide)),(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,(zu 55 1 [54,53,23] (by decide))⟩,⟨⟨Z599,(zp true [11,55,62] [] 0 0 (by decide)),Z599,Z599⟩,⟨Z1391,(zp false [9,53] [46] 0 1 (by decide)),Z1391,Z1391⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,39,63] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.sepC 63 (by decide))⟩,⟨⟨Z967,(R (R (zp true [19,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z967,Z967⟩,⟨(R u62 Z1534 62),(zp false [3,6,29] [] 0 0 (by decide)),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨bk113.1.1.1.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 23 3 (by decide))⟩,⟨⟨(R Z1090 u86 86),(zp true [22,28,47] [] 0 0 (by decide)),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u16 Z1642 16),(zp false [6,17,27] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.2.1.2.2.2.1,(zp false [29,30,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨(R u72 Z333 72),(R (R (zp true [11,14,59] [] 0 0 (by decide)) u60 60) u124 124),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u72 Z1246 72),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2047,(zp false [17,20,23] [] 0 0 (by decide)),Z2047,Z2047⟩,(zu 55 1 [63,39,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R (zp true [14,21,59] [] 0 0 (by decide)) u60 60) u86 86) u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1419,(zp false [17,53] [46] 0 1 (by decide)),Z1419,Z1419⟩,⟨bk107.2.1.2.2.2.1,(zp false [18,23,63] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124) u126 126)⟩,⟨⟨Z994,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),Z994,Z994⟩,⟨Z1585,(zp false [3,17,63] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.2.1.2.2.2,(zp false [23,29,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 31 3 (by decide))⟩,⟨⟨Z1149,(R (R (R (zp true [22,37,59] [] 0 0 (by decide)) u60 60) u102 102) u124 124),Z1149,Z1149⟩,⟨Z1673,(zp false [6,29,51] [] 0 0 (by decide)),Z1673,Z1673⟩,⟨Z2807,(zp false [29,53,63] [] 0 0 (by decide)),Z2807,Z2807⟩,(zb 62 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [21,22] [16] 1 0 (by decide)) u86 86),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1176,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1176,Z1176⟩,⟨bk107.1.1.2.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u60 60) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u58 (R u26 Z1314 26) 58),(R (zp true [37,47,62] [] 0 0 (by decide)) u102 102),(R u58 (R u26 Z1314 26) 58),(R u58 (R u26 Z1314 26) 58)⟩,⟨(R u72 Z2084 72),(zp false [17,24,29] [] 0 0 (by decide)),(R u72 Z2084 72),(R u72 Z2084 72)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨(R u16 Z784 16),(zp true [14,31,47] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1477,(zp false [20,53] [46] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk109.1.2.1.2.1,(zp false [20,23,24] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 11 0 (by decide))⟩,⟨⟨Z1020,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1020,Z1020⟩,⟨Z1609,(zp false [3,24,29] [] 0 0 (by decide)),Z1609,Z1609⟩,⟨Z2647,(zp false [24,27,39] [] 0 0 (by decide)),Z2647,Z2647⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [22,28] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1195,(R (R (zp true [28,47,59] [] 0 0 (by decide)) u60 60) u124 124),Z1195,Z1195⟩,⟨Z1879,(zp false [9,24,39] [] 0 0 (by decide)),Z1879,Z1879⟩,(zu 55 0 [53,63,39] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u60 60) u124 124),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1361,(zp false [3,20] [40] 1 0 (by decide)),Z1361,Z1361⟩,⟨bk43.2.1.1.1.1,(zp false [17,29,51] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨(R u26 Z894 26),(zp true [14,55,62] [] 0 0 (by decide)),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1513,(zp false [29,51] [40] 0 0 (by decide)),Z1513,Z1513⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [20,27,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zb 18 1 (by decide))⟩,⟨⟨Z1036,(R (zp true [21,55,62] [] 0 0 (by decide)) u86 86),Z1036,Z1036⟩,⟨Z1627,(zp false [3,30,51] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨Z2681,(zp false [27,29,54] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R (R (zp true [41,59] [32] 0 1 (by decide)) u42 42) u60 60) u124 124),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1222 u8 8),(zp true [31,38,55] [] 0 0 (by decide)),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z1996,(zp false [9,39,63] [] 0 0 (by decide)),Z1996,Z1996⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨(R Z612 u80 80),(zp true [14,19,31] [] 0 0 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1401,(zp false [17,20] [40] 1 0 (by decide)),Z1401,Z1401⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(zu 63 0 [62,55,47] (by decide))⟩,⟨⟨Z980,(zp true [19,28,62] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1572,(zp false [3,9,20] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk113.1.1.1.1.2.1,(zp false [20,53,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 26 1 (by decide))⟩,⟨⟨Z1096,(zp true [22,31,38] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1647,(zp false [6,17,63] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨(R u62 Z2754 62),(zp false [29,33,51] [] 0 0 (by decide)),(R u62 Z2754 62),(R u62 Z2754 62)⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z343,(zp true [11,19,31] [] 0 0 (by decide)),Z343,Z343⟩,⟨(R u26 Z1255 26),(zp true [35,38,47] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2051,(zp false [17,20,30] [] 0 0 (by decide)),Z2051,Z2051⟩,(zl 55 1 [54,53,63,39,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [14,22,35] [] 0 0 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u26 Z1427 26),(zp false [18,23] [46] 0 1 (by decide)),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk45.1.2.2.2.1,(zp false [18,27,30] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.conC 0 (by decide))⟩,⟨⟨Z998,(R (R (R (zp true [19,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z998,Z998⟩,⟨Z1589,(zp false [3,18,39] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk113.1.2.1.2.1,(zp false [23,29,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 33 2 (by decide))⟩,⟨⟨Z1153,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1153,Z1153⟩,⟨(R Z1677 u80 80),(zp false [6,33,39] [] 0 0 (by decide)),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2812,(zp false [30,39,51] [] 0 0 (by decide)),Z2812,Z2812⟩,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86)⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1180,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u60 60) u124 124),Z1180,Z1180⟩,⟨Z1849,(zp false [9,20,29] [] 0 0 (by decide)),Z1849,Z1849⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨Z489,(R (zp true [11,26,41] [] 0 0 (by decide)) u42 42),Z489,Z489⟩,⟨(R u26 Z1318 26),(zp true [38,47,55] [] 0 0 (by decide)),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u72 Z2094 72),(zp false [17,24,63] [] 0 0 (by decide)),(R u72 Z2094 72),(R u72 Z2094 72)⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (R (zp true [14,35,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1490,(zp false [23,27] [40] 1 0 (by decide)),Z1490,Z1490⟩,⟨bk45.2.2.1.1.1,(zp false [20,23,33] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 14 2 (by decide))⟩,⟨⟨Z1024,(R (R (zp true [21,37,47] [] 0 0 (by decide)) u86 86) u102 102),Z1024,Z1024⟩,⟨Z1613,(zp false [3,27,51] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨(R (R Z2654 u50 50) u60 60),(zp false [24,29,33] [] 0 0 (by decide)),(R (R Z2654 u50 50) u60 60),(R (R Z2654 u50 50) u60 60)⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (zp true [26,59] [32] 0 1 (by decide)) u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1199,(zp true [31,35,38] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z1884,(zp false [9,27,30] [] 0 0 (by decide)),Z1884,Z1884⟩,(zu 55 0 [51,63,23] (by decide))⟩,⟨⟨Z559,(R (zp true [11,37,55] [] 0 0 (by decide)) u102 102),Z559,Z559⟩,⟨Z1381,(zp false [6,20] [40] 1 0 (by decide)),Z1381,Z1381⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,30,51] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨(R (R Z932 u66 66) u86 86),(zp true [19,22,31] [] 0 0 (by decide)),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1517,(zp false [29,53] [46] 0 1 (by decide)),Z1517,Z1517⟩,⟨Z2456,(zp false [20,29,39] [] 0 0 (by decide)),Z2456,Z2456⟩,(zb 18 5 (by decide))⟩,⟨⟨Z1041,(zp true [22,26,38] [] 0 0 (by decide)),Z1041,Z1041⟩,⟨Z1632,(zp false [3,39,51] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨bk113.2.2.1.2.1,(zp false [27,39,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 53 4 (by decide))⟩⟩,⟨⟨⟨Z300,(R (R (zp true [59,62] [32] 0 1 (by decide)) u60 60) u124 124),Z300,Z300⟩,⟨(R Z1227 u8 8),(R (R (R (zp true [31,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2020,(zp false [17,18,23] [] 0 0 (by decide)),Z2020,Z2020⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨(R Z617 u80 80),(zp true [14,19,47] [] 0 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1410,(zp false [17,24] [40] 1 0 (by decide)),Z1410,Z1410⟩,⟨(R u107 Z2241 107),(zp false [18,20,29] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u62 (zu 63 0 [61,55,31] (by decide)) 62)⟩,⟨⟨Z985,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z985,Z985⟩,⟨Z1576,(zp false [3,17,20] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.1.2.1.1,(zp false [23,24,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 28 1 (by decide))⟩,⟨⟨Z1102,(zp true [22,31,62] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1656,(zp false [6,20,53] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨(R (R Z2783 u86 86) u102 102),(zp false [29,39,51] [] 0 0 (by decide)),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,(zb 61 1 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),(zp true [11,19,55] [] 0 0 (by decide)),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1299,(R (R (R (zp true [35,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z1299,Z1299⟩,⟨Z2057,(zp false [17,20,63] [] 0 0 (by decide)),Z2057,Z2057⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z724,(zp true [14,26,35] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1447,(zp false [20,23] [40] 1 0 (by decide)),Z1447,Z1447⟩,⟨bk45.1.2.1.2.2.2,(zp false [18,29,30] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(m.conC 10 (by decide))⟩,⟨⟨Z1002,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1002,Z1002⟩,⟨Z1593,(zp false [3,20,23] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk49.2.1.1.1.2.1,(zp false [23,30,53] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 35 2 (by decide))⟩,⟨⟨Z1158,(zp true [22,47,55] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,53,54] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2818,(zp false [30,53,63] [] 0 0 (by decide)),Z2818,Z2818⟩,(R (R (zp true [11,59] [32] 0 1 (by decide)) u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [19,22] [32] 0 1 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1163,(zp true [26,28,47] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨(R (R Z1780 u66 66) u102 102),(zp false [9,17,27] [] 0 0 (by decide)),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2823,(zp false [39,53,54] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1306,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z1306,Z1306⟩,⟨(R Z2072 u8 8),(zp false [17,23,33] [] 0 0 (by decide)),(R Z2072 u8 8),(R Z2072 u8 8)⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z764,(zp true [14,28,47] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R (R Z1463 u90 90) u124 124),(zp false [20,29] [40] 1 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk109.1.2.2.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨Z1007,(R (zp true [21,22,62] [] 0 0 (by decide)) u86 86),Z1007,Z1007⟩,⟨Z1602,(zp false [3,20,53] [] 0 0 (by decide)),Z1602,Z1602⟩,⟨bk113.2.1.2.1.2.1,(zp false [23,39,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1187,(zp true [28,31,62] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1862,(zp false [9,23,27] [] 0 0 (by decide)),Z1862,Z1862⟩,(zu 55 0 [54,51,23] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u58 (R u26 Z1323 26) 58),(R (zp true [41,47,62] [] 0 0 (by decide)) u42 42),(R u58 (R u26 Z1323 26) 58),(R u58 (R u26 Z1323 26) 58)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,27,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(R u62 (zl 61 0 [60,63,53,45,29] (by decide)) 62)⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [14,38,59] [] 0 0 (by decide)) u60 60) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1499,(zp false [23,53] [40] 1 0 (by decide)),Z1499,Z1499⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [20,24,27] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 15 4 (by decide))⟩,⟨⟨Z1029,(R (R (R (zp true [21,38,59] [] 0 0 (by decide)) u60 60) u86 86) u124 124),Z1029,Z1029⟩,⟨Z1618,(zp false [3,29,39] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨Z2673,(zp false [24,30,53] [] 0 0 (by decide)),Z2673,Z2673⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R (zp true [31,59] [32] 0 1 (by decide)) u60 60) u124 124),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1205,(R (zp true [31,37,38] [] 0 0 (by decide)) u102 102),Z1205,Z1205⟩,⟨Z1889,(zp false [9,29,51] [] 0 0 (by decide)),Z1889,Z1889⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨(R u16 Z582 16),(R (R (R (zp true [11,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1388,(zp false [9,23] [46] 0 1 (by decide)),Z1388,Z1388⟩,⟨bk107.2.1.1.1.1,(zp false [17,39,51] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z958,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u60 60) u124 124),Z958,Z958⟩,⟨(R u62 (R u26 Z1526 26) 62),(zp false [53,63] [40] 1 0 (by decide)),(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,⟨(R Z2486 u80 80),(zp false [20,30,53] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,(zb 23 0 (by decide))⟩,⟨⟨Z1068,(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),Z1068,Z1068⟩,⟨(R u16 Z1637 16),(zp false [6,9,53] [] 0 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.2.2.1.2.2.2,(zp false [27,53,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨(R Z325 u8 8),(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u72 Z1237 72),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u60 60) u124 124),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨Z2043,(zp false [17,18,51] [] 0 0 (by decide)),Z2043,Z2043⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [14,21,37] [] 0 0 (by decide)) u86 86) u102 102),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u26 Z1415 26),(zp false [17,29] [46] 0 1 (by decide)),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk107.2.1.2.1.2.2,(zp false [18,23,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(zu 63 1 [62,47,31] (by decide))⟩,⟨⟨Z991,(zp true [19,35,55] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1582,(zp false [3,17,39] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.2.1.1.2.1,(zp false [23,27,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 30 3 (by decide))⟩,⟨⟨Z1113,(R (zp true [22,37,38] [] 0 0 (by decide)) u102 102),Z1113,Z1113⟩,⟨Z1666,(zp false [6,29,30] [] 0 0 (by decide)),Z1666,Z1666⟩,⟨Z2795,(zp false [29,51,54] [] 0 0 (by decide)),Z2795,Z2795⟩,(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(zp true [19,38] [16] 1 0 (by decide)),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1167,(zp true [26,31,47] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨bk107.1.1.2.2.1.2,(zp false [9,17,53] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2834,(zp false [51,53,63] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(zp true [11,22,35] [] 0 0 (by decide)),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u58 (R u26 Z1311 26) 58),(R (R (R (R (zp true [37,41,59] [] 0 0 (by decide)) u42 42) u60 60) u102 102) u124 124),(R u58 (R u26 Z1311 26) 58),(R u58 (R u26 Z1311 26) 58)⟩,⟨Z2081,(zp false [17,23,54] [] 0 0 (by decide)),Z2081,Z2081⟩,(R u62 bk45.2.2.2.2.1.1 62)⟩,⟨⟨(R Z775 u80 80),(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1467,(zp false [20,51] [40] 1 0 (by decide)),Z1467,Z1467⟩,⟨bk109.1.2.1.2.2.2,(zp false [18,51,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 6 3 (by decide))⟩,⟨⟨Z1017,(R (R (R (zp true [21,31,59] [] 0 0 (by decide)) u60 60) u86 86) u124 124),Z1017,Z1017⟩,⟨Z1606,(zp false [3,23,51] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.2.1.1.2.2.2,(zp false [23,53,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 39 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [22,26] [16] 1 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1191,(R (R (R (zp true [28,37,59] [] 0 0 (by decide)) u60 60) u102 102) u124 124),Z1191,Z1191⟩,⟨Z1873,(zp false [9,24,27] [] 0 0 (by decide)),Z1873,Z1873⟩,(zu 55 0 [53,51,63] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,35,37] [] 0 0 (by decide)) u102 102),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u58 (R u26 Z1327 26) 58),(R (R (zp true [47,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R u58 (R u26 Z1327 26) 58),(R u58 (R u26 Z1327 26) 58)⟩,⟨(R Z2204 u122 122),(zp false [17,29,30] [] 0 0 (by decide)),(R Z2204 u122 122),(R Z2204 u122 122)⟩,(zl 62 0 [63,60,58,46,30] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [14,47,59] [] 0 0 (by decide)) u60 60) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1506,(zp false [24,27] [46] 0 1 (by decide)),Z1506,Z1506⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [20,24,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 17 4 (by decide))⟩,⟨⟨Z1033,(R (zp true [21,47,55] [] 0 0 (by decide)) u86 86),Z1033,Z1033⟩,⟨Z1623,(zp false [3,29,63] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨(R Z2678 u124 124),(zp false [27,29,39] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨Z177,(R (R (zp true [38,59] [32] 0 1 (by decide)) u60 60) u124 124),Z177,Z177⟩,⟨Z1214,(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),Z1214,Z1214⟩,⟨Z1955,(zp false [9,30,63] [] 0 0 (by decide)),Z1955,Z1955⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨Z605,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u60 60) u124 124),Z605,Z605⟩,⟨Z1394,(zp false [9,63] [40] 1 0 (by decide)),Z1394,Z1394⟩,⟨bk107.1.2.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R u62 (zu 63 0 [62,61,55] (by decide)) 62)⟩,⟨⟨Z968,(zp true [19,28,31] [] 0 0 (by decide)),Z968,Z968⟩,⟨(R u62 (R u26 Z1537 26) 62),(zp false [3,6,39] [] 0 0 (by decide)),(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,⟨bk113.1.1.1.2.2.1,(zp false [20,51,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 23 4 (by decide))⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1643,(zp false [6,17,29] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨(R u62 Z2748 62),(zp false [29,30,54] [] 0 0 (by decide)),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨(R u72 Z334 72),(zp true [11,19,22] [] 0 0 (by decide)),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u72 Z1247 72),(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2048,(zp false [17,20,24] [] 0 0 (by decide)),Z2048,Z2048⟩,(zl 55 1 [54,53,51,63,39] (by decide))⟩,⟨⟨(R u78 Z703 78),(zp true [14,22,26] [] 0 0 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1421,(zp false [17,63] [40] 1 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.2.2.1.2,(zp false [18,24,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u124 124) u126 126)⟩,⟨⟨Z995,(R (R (R (zp true [19,37,59] [] 0 0 (by decide)) u60 60) u102 102) u124 124),Z995,Z995⟩,⟨Z1586,(zp false [3,18,23] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.2.1.2.2.1,(zp false [23,29,33] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z1150,(R (zp true [22,37,62] [] 0 0 (by decide)) u102 102),Z1150,Z1150⟩,⟨(R Z1674 u80 80),(zp false [6,29,53] [] 0 0 (by decide)),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨Z2809,(zp false [29,54,63] [] 0 0 (by decide)),Z2809,Z2809⟩,(zb 62 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [21,22] [32] 0 1 (by decide)) u86 86),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1177,(R (R (R (zp true [26,37,59] [] 0 0 (by decide)) u60 60) u102 102) u124 124),Z1177,Z1177⟩,⟨Z1833,(zp false [9,20,23] [] 0 0 (by decide)),Z1833,Z1833⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨Z455,(zp true [11,22,62] [] 0 0 (by decide)),Z455,Z455⟩,⟨(R u26 Z1315 26),(R (R (R (zp true [37,55,59] [] 0 0 (by decide)) u60 60) u102 102) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u72 Z2085 72),(zp false [17,24,30] [] 0 0 (by decide)),(R u72 Z2085 72),(R u72 Z2085 72)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R u16 Z787 16),(zp true [14,31,55] [] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1487,(zp false [20,54] [40] 1 0 (by decide)),Z1487,Z1487⟩,⟨bk109.1.2.1.1.2,(zp false [20,23,27] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 11 3 (by decide))⟩,⟨⟨Z1021,(R (zp true [21,35,55] [] 0 0 (by decide)) u86 86),Z1021,Z1021⟩,⟨Z1610,(zp false [3,24,39] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R (R Z2650 u50 50) u60 60),(zp false [24,27,53] [] 0 0 (by decide)),(R (R Z2650 u50 50) u60 60),(R (R Z2650 u50 50) u60 60)⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨Z161,(R (R (zp true [22,59] [32] 0 1 (by decide)) u60 60) u124 124),Z161,Z161⟩,⟨Z1196,(zp true [28,47,62] [] 0 0 (by decide)),Z1196,Z1196⟩,⟨Z1880,(zp false [9,24,53] [] 0 0 (by decide)),Z1880,Z1880⟩,(zu 55 0 [53,63,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,35,62] [] 0 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1365,(zp false [3,23] [46] 0 1 (by decide)),Z1365,Z1365⟩,⟨bk43.1.2.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨(R Z906 u50 50),(R (R (zp true [14,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1514,(zp false [29,51] [46] 0 0 (by decide)),Z1514,Z1514⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [20,27,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 18 2 (by decide))⟩,⟨⟨Z1037,(R (R (R (zp true [21,59,62] [] 0 0 (by decide)) u60 60) u86 86) u124 124),Z1037,Z1037⟩,⟨(R u16 Z1628 16),(zp false [3,30,63] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.2.2.1.1.2.2,(zp false [27,29,63] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨Z187,(R (R (zp true [47,59] [16] 1 0 (by decide)) u60 60) u124 124),Z187,Z187⟩,⟨Z1223,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1223,Z1223⟩,⟨Z2006,(zp false [9,51,53] [] 0 0 (by decide)),Z2006,Z2006⟩,(zu 55 1 [54,63,23] (by decide))⟩,⟨⟨(R Z613 u80 80),(R (zp true [14,19,37] [] 0 0 (by decide)) u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1407,(zp false [17,20] [46] 0 1 (by decide)),Z1407,Z1407⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,53,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 63 0 [62,55,31] (by decide))⟩,⟨⟨Z982,(zp true [19,31,35] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1573,(zp false [3,9,39] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk113.1.1.2.1.2.2,(zp false [23,24,27] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 26 2 (by decide))⟩,⟨⟨Z1097,(zp true [22,31,47] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1652,(zp false [6,18,29] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨(R Z2757 u50 50),(zp false [29,33,53] [] 0 0 (by decide)),(R Z2757 u50 50),(R Z2757 u50 50)⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨Z345,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z345,Z345⟩,⟨Z1292,(zp true [35,38,55] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2052,(zp false [17,20,39] [] 0 0 (by decide)),Z2052,Z2052⟩,(zl 55 1 [54,51,63,39,23] (by decide))⟩,⟨⟨(R u78 Z716 78),(zp true [14,22,47] [] 0 0 (by decide)),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1430,(zp false [18,27] [46] 0 1 (by decide)),Z1430,Z1430⟩,⟨bk45.2.1.1.1.1,(zp false [18,27,51] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(m.conC 1 (by decide))⟩,⟨⟨Z999,(zp true [19,47,55] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1590,(zp false [3,18,51] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R Z2574 u122 122),(zp false [23,29,54] [] 0 0 (by decide)),(R Z2574 u122 122),(R Z2574 u122 122)⟩,(zb 33 4 (by decide))⟩,⟨⟨Z1154,(R (zp true [22,41,47] [] 0 0 (by decide)) u42 42),Z1154,Z1154⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [6,33,54] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2815,(zp false [30,39,53] [] 0 0 (by decide)),Z2815,Z2815⟩,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86)⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [21,35] [16] 1 0 (by decide)) u86 86),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1181,(zp true [26,47,62] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1850,(zp false [9,20,30] [] 0 0 (by decide)),Z1850,Z1850⟩,(zu 55 0 [54,53,63] (by decide))⟩,⟨⟨(R u78 Z492 78),(zp true [11,26,47] [] 0 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1319 26),(R (R (zp true [38,47,59] [] 0 0 (by decide)) u60 60) u124 124),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u72 Z2095 72),(zp false [17,27,29] [] 0 0 (by decide)),(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126)⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),(R (zp true [14,37,47] [] 0 0 (by decide)) u102 102),(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1493,(zp false [23,27] [46] 0 1 (by decide)),Z1493,Z1493⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(zp false [20,23,39] [] 0 0 (by decide)),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,(zb 14 3 (by decide))⟩,⟨⟨Z1025,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u86 86) u102 102),Z1025,Z1025⟩,⟨Z1614,(zp false [3,27,53] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨Z2660,(zp false [24,29,51] [] 0 0 (by decide)),Z2660,Z2660⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨Z165,(R (R (zp true [28,59] [32] 0 1 (by decide)) u60 60) u124 124),Z165,Z165⟩,⟨Z1200,(zp true [31,35,47] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z1885,(zp false [9,27,39] [] 0 0 (by decide)),Z1885,Z1885⟩,(zu 55 0 [51,39,23] (by decide))⟩,⟨⟨Z565,(R (R (R (zp true [11,37,59] [] 0 0 (by decide)) u60 60) u102 102) u124 124),Z565,Z565⟩,⟨Z1382,(zp false [6,29] [40] 1 0 (by decide)),Z1382,Z1382⟩,⟨(R u43 Z2225 43),(zp false [17,30,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(zp true [19,22,35] [] 0 0 (by decide)),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1518,(zp false [29,63] [40] 0 0 (by decide)),Z1518,Z1518⟩,⟨Z2482,(zp false [20,29,51] [] 0 0 (by decide)),Z2482,Z2482⟩,(zb 20 0 (by decide))⟩,⟨⟨Z1042,(zp true [22,26,47] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨(R u16 Z1633 16),(zp false [3,39,53] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.2.2.1.1.2.2,(zp false [27,39,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨Z320,(zp true [11,14,19] [] 0 0 (by decide)),Z320,Z320⟩,⟨Z1232,(R (zp true [31,41,62] [] 0 0 (by decide)) u42 42),Z1232,Z1232⟩,⟨Z2021,(zp false [17,18,24] [] 0 0 (by decide)),Z2021,Z2021⟩,(zu 55 1 [53,51,23] (by decide))⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [14,19,55] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1411,(zp false [17,24] [46] 0 1 (by decide)),Z1411,Z1411⟩,⟨Z2242,(zp false [18,20,53] [] 0 0 (by decide)),Z2242,Z2242⟩,(R u62 (zu 63 0 [61,47,31] (by decide)) 62)⟩,⟨⟨Z986,(zp true [19,31,62] [] 0 0 (by decide)),Z986,Z986⟩,⟨Z1577,(zp false [3,17,23] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk113.1.2.1.1.1,(zp false [23,24,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 28 2 (by decide))⟩,⟨⟨Z1104,(zp true [22,35,38] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1658,(zp false [6,23,29] [] 0 0 (by decide)),Z1658,Z1658⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(zp false [29,39,53] [] 0 0 (by decide)),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u60 60) u124 124),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨(R Z1301 u90 90),(zp true [35,47,55] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2060,(zp false [17,23,24] [] 0 0 (by decide)),Z2060,Z2060⟩,(R (zl 56 1 [57,58,60,40,24] (by decide)) u122 122)⟩,⟨⟨(R u16 Z726 16),(R (zp true [14,26,41] [] 0 0 (by decide)) u42 42),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1456,(zp false [20,23] [46] 0 1 (by decide)),Z1456,Z1456⟩,⟨bk45.1.2.1.2.2.1,(zp false [18,29,33] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zb 3 0 (by decide))⟩,⟨⟨Z1003,(R (zp true [21,22,26] [] 0 0 (by decide)) u86 86),Z1003,Z1003⟩,⟨Z1596,(zp false [3,20,27] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨bk49.2.1.1.2.2.1,(zp false [23,30,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,(zb 35 3 (by decide))⟩,⟨⟨Z1159,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u60 60) u124 124),Z1159,Z1159⟩,⟨Z1731,(zp false [9,17,18] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨Z2819,(zp false [33,39,53] [] 0 0 (by decide)),Z2819,Z2819⟩,(zp true [14,26] [16] 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [19,28] [16] 1 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1164,(zp true [26,31,35] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨(R (R Z1782 u66 66) u102 102),(zp false [9,17,29] [] 0 0 (by decide)),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2828,(zp false [39,53,63] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(zp true [11,22,26] [] 0 0 (by decide)),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u26 Z1308 26),(R (zp true [37,38,47] [] 0 0 (by decide)) u102 102),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2074 u8 8),(zp false [17,23,39] [] 0 0 (by decide)),(R Z2074 u8 8),(R Z2074 u8 8)⟩,bk107.2.2.2.2.2.1⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1464 u124 124),(zp false [20,29] [46] 0 1 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk109.2.1.1.1.1,(zp false [18,29,63] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 3 5 (by decide))⟩,⟨⟨Z1008,(R (R (R (zp true [21,26,59] [] 0 0 (by decide)) u60 60) u86 86) u124 124),Z1008,Z1008⟩,⟨Z1603,(zp false [3,23,27] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.2.1.2.1.1,(zp false [23,39,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (R (zp true [21,59] [16] 1 0 (by decide)) u60 60) u86 86) u124 124),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1188,(zp true [28,35,47] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1864,(zp false [9,23,29] [] 0 0 (by decide)),Z1864,Z1864⟩,(zu 55 0 [54,63,39] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,31,41] [] 0 0 (by decide)) u42 42),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u26 Z1324 26),(R (R (R (zp true [41,55,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,27,53] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [14,41,47] [] 0 0 (by decide)) u42 42),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1500,(zp false [23,53] [46] 0 1 (by decide)),Z1500,Z1500⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [20,24,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 17 0 (by decide))⟩,⟨⟨Z1030,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),Z1030,Z1030⟩,⟨Z1619,(zp false [3,29,51] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨(R Z2675 u124 124),(zp false [24,53,63] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R (zp true [35,59] [16] 1 0 (by decide)) u60 60) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1206,(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),Z1206,Z1206⟩,⟨Z1890,(zp false [9,29,53] [] 0 0 (by decide)),Z1890,Z1890⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨Z589,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u60 60) u124 124),Z589,Z589⟩,⟨Z1389,(zp false [9,27] [46] 0 1 (by decide)),Z1389,Z1389⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,39,53] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨Z959,(zp true [19,22,62] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u62 Z1528 62),(zp false [53,63] [46] 0 1 (by decide)),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨bk49.1.1.2.1.2.1,(zp false [20,33,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z1083,(zp true [22,28,38] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨(R u16 Z1639 16),(zp false [6,17,20] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.2.2.1.2.2.1,(zp false [29,30,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 55 0 (by decide))⟩⟩,⟨⟨⟨(R u72 Z331 72),(R (zp true [11,14,41] [] 0 0 (by decide)) u42 42),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1244 72),(zp true [31,55,62] [] 0 0 (by decide)),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2044,(zp false [17,18,53] [] 0 0 (by decide)),Z2044,Z2044⟩,(zu 55 1 [51,63,23] (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u26 Z1416 26),(zp false [17,51] [46] 0 1 (by decide)),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk107.2.1.2.1.2.1,(zp false [18,23,51] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(zu 63 1 [55,47,31] (by decide))⟩,⟨⟨Z992,(R (R (zp true [19,35,59] [] 0 0 (by decide)) u60 60) u124 124),Z992,Z992⟩,⟨Z1583,(zp false [3,17,51] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u113 Z2521 113),(zp false [23,27,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 30 4 (by decide))⟩,⟨⟨(R Z1121 u6 6),(R (zp true [22,37,47] [] 0 0 (by decide)) u102 102),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1669,(zp false [6,29,33] [] 0 0 (by decide)),Z1669,Z1669⟩,⟨Z2796,(zp false [29,51,63] [] 0 0 (by decide)),Z2796,Z2796⟩,(zb 62 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zp true [19,59] [16] 1 0 (by decide)) u60 60) u124 124),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1168,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u60 60) u124 124),Z1168,Z1168⟩,⟨bk107.1.1.2.2.1.1,(zp false [9,17,63] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2835,(zp false [53,54,63] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1312 26),(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u72 Z2082 72),(zp false [17,23,63] [] 0 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u62 bk45.2.2.2.1.1 62)⟩,⟨⟨Z776,(zp true [14,31,38] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1468,(zp false [20,53] [40] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.2.1.1,(zp false [18,53,54] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 6 4 (by decide))⟩,⟨⟨Z1018,(R (R (zp true [21,35,37] [] 0 0 (by decide)) u86 86) u102 102),Z1018,Z1018⟩,⟨Z1607,(zp false [3,23,53] [] 0 0 (by decide)),Z1607,Z1607⟩,⟨bk113.2.1.1.1.2.1,(zp false [23,53,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 39 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [22,26] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1192,(R (R (zp true [28,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1192,Z1192⟩,⟨Z1875,(zp false [9,24,29] [] 0 0 (by decide)),Z1875,Z1875⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,35,38] [] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u26 Z1328 26),(R (R (zp true [55,59,62] [] 0 0 (by decide)) u60 60) u124 124),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨(R Z2206 u122 122),(zp false [17,29,33] [] 0 0 (by decide)),(R Z2206 u122 122),(R Z2206 u122 122)⟩,(zl 62 0 [63,60,54,46,30] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,47,62] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1507,(zp false [27,51] [46] 0 1 (by decide)),Z1507,Z1507⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [20,27,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 17 5 (by decide))⟩,⟨⟨Z1034,(R (R (R (zp true [21,47,59] [] 0 0 (by decide)) u60 60) u86 86) u124 124),Z1034,Z1034⟩,⟨Z1624,(zp false [3,30,33] [] 0 0 (by decide)),Z1624,Z1624⟩,⟨(R Z2679 u124 124),(zp false [27,29,51] [] 0 0 (by decide)),(R Z2679 u124 124),(R Z2679 u124 124)⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (zp true [41,47] [16] 1 0 (by decide)) u42 42),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1216,(R (zp true [31,38,41] [] 0 0 (by decide)) u42 42),Z1216,Z1216⟩,⟨Z1964,(zp false [9,33,53] [] 0 0 (by decide)),Z1964,Z1964⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨Z606,(zp true [14,19,22] [] 0 0 (by decide)),Z606,Z606⟩,⟨Z1395,(zp false [9,63] [46] 0 1 (by decide)),Z1395,Z1395⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,51,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R u62 (zu 63 0 [62,61,47] (by decide)) 62)⟩,⟨⟨Z970,(zp true [19,28,47] [] 0 0 (by decide)),Z970,Z970⟩,⟨(R u78 Z1548 78),(zp false [3,6,54] [] 0 0 (by decide)),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk113.1.1.1.2.2.2,(zp false [20,51,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 23 5 (by decide))⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(zp true [22,28,62] [] 0 0 (by decide)),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u16 Z1644 16),(zp false [6,17,51] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u62 Z2749 62),(zp false [29,30,63] [] 0 0 (by decide)),(R u62 Z2749 62),(R u62 Z2749 62)⟩,(zb 55 4 (by decide))⟩⟩,⟨⟨⟨(R u72 Z335 72),(zp true [11,19,26] [] 0 0 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1249 u86 86),(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2049,(zp false [17,20,27] [] 0 0 (by decide)),Z2049,Z2049⟩,(zl 55 1 [54,53,51,63,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(zp true [14,22,28] [] 0 0 (by decide)),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u26 Z1424 26),(zp false [17,63] [46] 0 1 (by decide)),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.1.1.2.2.1,(zp false [18,24,30] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u126 126)⟩,⟨⟨Z996,(zp true [19,38,55] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1587,(zp false [3,18,27] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.2.2.2.1,(zp false [23,29,39] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨Z1151,(zp true [22,38,47] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R Z1675 u80 80),(zp false [6,29,54] [] 0 0 (by decide)),(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨Z2810,(zp false [30,33,39] [] 0 0 (by decide)),Z2810,Z2810⟩,(zb 62 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨Z88,(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),Z88,Z88⟩,⟨Z1178,(R (R (zp true [26,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1178,Z1178⟩,⟨Z1837,(zp false [9,20,24] [] 0 0 (by decide)),Z1837,Z1837⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z459,(zp true [11,26,31] [] 0 0 (by decide)),Z459,Z459⟩,⟨(R u58 (R u26 Z1316 26) 58),(R (R (R (zp true [37,59,62] [] 0 0 (by decide)) u60 60) u102 102) u124 124),(R u58 (R u26 Z1316 26) 58),(R u58 (R u26 Z1316 26) 58)⟩,⟨Z2092,(zp false [17,24,39] [] 0 0 (by decide)),Z2092,Z2092⟩,bk109.2.2.2.2.1⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [14,31,59] [] 0 0 (by decide)) u60 60) u124 124),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1488,(zp false [20,63] [40] 1 0 (by decide)),Z1488,Z1488⟩,⟨bk109.2.1.2.1.1,(zp false [20,23,29] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 11 4 (by decide))⟩,⟨⟨Z1022,(R (R (R (zp true [21,35,59] [] 0 0 (by decide)) u60 60) u86 86) u124 124),Z1022,Z1022⟩,⟨Z1611,(zp false [3,27,29] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨(R Z2651 u50 50),(zp false [24,27,63] [] 0 0 (by decide)),(R Z2651 u50 50),(R Z2651 u50 50)⟩,(zb 42 3 (by decide))⟩⟩,⟨⟨⟨(R Z162 u8 8),(zp true [26,28] [16] 1 0 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1197,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u60 60) u124 124),Z1197,Z1197⟩,⟨Z1882,(zp false [9,24,63] [] 0 0 (by decide)),Z1882,Z1882⟩,(zu 55 0 [53,39,23] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [11,37,38] [] 0 0 (by decide)) u102 102),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1369,(zp false [3,27] [46] 0 1 (by decide)),Z1369,Z1369⟩,⟨bk43.1.2.2.1.2.2,(zp false [17,29,54] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R (zp true [19,21,59] [] 0 0 (by decide)) u60 60) u86 86) u124 124),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1515,(zp false [29,53] [40] 0 0 (by decide)),Z1515,Z1515⟩,⟨Z2435,(zp false [20,29,30] [] 0 0 (by decide)),Z2435,Z2435⟩,(zb 18 3 (by decide))⟩,⟨⟨Z1038,(zp true [22,26,28] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1630,(zp false [3,33,39] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.2.1.2.2.2.2,(zp false [27,30,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R (zp true [47,59] [32] 0 1 (by decide)) u60 60) u124 124),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1224 u8 8),(zp true [31,38,62] [] 0 0 (by decide)),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2017,(zp false [9,53,63] [] 0 0 (by decide)),Z2017,Z2017⟩,(zu 55 1 [54,39,23] (by decide))⟩,⟨⟨(R Z614 u80 80),(zp true [14,19,38] [] 0 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1408,(zp false [17,23] [40] 1 0 (by decide)),Z1408,Z1408⟩,⟨bk107.1.2.1.2.2.1,(zp false [18,20,23] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 63 0 [62,47,31] (by decide))⟩,⟨⟨Z983,(zp true [19,31,47] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1574,(zp false [3,9,53] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk113.1.1.2.2.1,(zp false [23,24,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 26 5 (by decide))⟩,⟨⟨Z1099,(zp true [22,31,55] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1653,(zp false [6,18,53] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨(R (R Z2781 u102 102) u126 126),(zp false [29,33,54] [] 0 0 (by decide)),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨Z346,(R (zp true [11,19,41] [] 0 0 (by decide)) u42 42),Z346,Z346⟩,⟨Z1293,(R (R (zp true [35,38,59] [] 0 0 (by decide)) u60 60) u124 124),Z1293,Z1293⟩,⟨Z2054,(zp false [17,20,51] [] 0 0 (by decide)),Z2054,Z2054⟩,(zl 55 1 [53,51,63,39,23] (by decide))⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zp true [14,26,28] [] 0 0 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1444,(zp false [18,29] [40] 1 0 (by decide)),Z1444,Z1444⟩,⟨bk45.1.2.2.1.1,(zp false [18,27,53] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(m.conC 2 (by decide))⟩,⟨⟨Z1000,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u60 60) u124 124),Z1000,Z1000⟩,⟨Z1591,(zp false [3,18,53] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk49.2.1.2.1.2.1,(zp false [23,29,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 33 5 (by decide))⟩,⟨⟨Z1155,(R (R (R (zp true [22,41,59] [] 0 0 (by decide)) u42 42) u60 60) u124 124),Z1155,Z1155⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [6,39,51] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2816,(zp false [30,51,63] [] 0 0 (by decide)),Z2816,Z2816⟩,(zp true [11,26] [16] 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [21,35] [32] 0 1 (by decide)) u86 86),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1183,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u60 60) u124 124),Z1183,Z1183⟩,⟨Z1852,(zp false [9,20,53] [] 0 0 (by decide)),Z1852,Z1852⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨(R u78 Z498 78),(R (R (zp true [11,26,59] [] 0 0 (by decide)) u60 60) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u58 (R u26 Z1320 26) 58),(R (R (zp true [38,55,59] [] 0 0 (by decide)) u60 60) u124 124),(R u58 (R u26 Z1320 26) 58),(R u58 (R u26 Z1320 26) 58)⟩,⟨(R Z2096 u102 102),(zp false [17,27,30] [] 0 0 (by decide)),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u62 (R u58 (zu 61 0 [63,57,53] (by decide)) 58) 62)⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (zp true [14,37,55] [] 0 0 (by decide)) u102 102),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1494,(zp false [23,29] [40] 1 0 (by decide)),Z1494,Z1494⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(zp false [20,23,51] [] 0 0 (by decide)),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,(zb 14 4 (by decide))⟩,⟨⟨Z1026,(R (R (R (R (zp true [21,37,59] [] 0 0 (by decide)) u60 60) u86 86) u102 102) u124 124),Z1026,Z1026⟩,⟨Z1615,(zp false [3,27,63] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨Z2666,(zp false [24,29,53] [] 0 0 (by decide)),Z2666,Z2666⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨(R Z166 u8 8),(zp true [31,47] [16] 1 0 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1201,(zp true [31,35,55] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1886,(zp false [9,27,53] [] 0 0 (by decide)),Z1886,Z1886⟩,(zu 55 0 [63,39,23] (by decide))⟩,⟨⟨(R u16 Z570 16),(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1383,(zp false [9,17] [40] 1 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,30,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z936,(R (zp true [19,22,37] [] 0 0 (by decide)) u102 102),Z936,Z936⟩,⟨Z1519,(zp false [29,63] [40] 1 0 (by decide)),Z1519,Z1519⟩,⟨(R Z2483 u80 80),(zp false [20,29,53] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,(zb 20 1 (by decide))⟩,⟨⟨Z1044,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u60 60) u124 124),Z1044,Z1044⟩,⟨Z1634,(zp false [3,51,53] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨bk113.2.2.1.1.2.1,(zp false [27,51,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 54 2 (by decide))⟩⟩,⟨⟨⟨(R Z321 u8 8),(zp true [11,14,22] [] 0 0 (by decide)),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u72 Z1233 72),(zp true [31,47,55] [] 0 0 (by decide)),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2023,(zp false [17,18,27] [] 0 0 (by decide)),Z2023,Z2023⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [14,19,59] [] 0 0 (by decide)) u60 60) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1412,(zp false [17,27] [40] 1 0 (by decide)),Z1412,Z1412⟩,⟨bk43.2.1.2.2.2.1,(zp false [18,23,24] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(zu 63 0 [55,47,31] (by decide))⟩,⟨⟨Z988,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z988,Z988⟩,⟨Z1578,(zp false [3,17,27] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.1.2.2.2.2,(zp false [23,27,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 28 4 (by decide))⟩,⟨⟨Z1106,(zp true [22,35,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1660,(zp false [6,23,53] [] 0 0 (by decide)),Z1660,Z1660⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),(zp false [29,39,54] [] 0 0 (by decide)),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,(zb 61 4 (by decide))⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),(R (zp true [11,21,22] [] 0 0 (by decide)) u86 86),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R Z1302 u90 90),(R (R (zp true [35,47,59] [] 0 0 (by decide)) u60 60) u124 124),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2061,(zp false [17,23,27] [] 0 0 (by decide)),Z2061,Z2061⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u16 Z727 16),(zp true [14,26,47] [] 0 0 (by decide)),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R Z1460 u90 90),(zp false [20,24] [40] 1 0 (by decide)),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk45.2.1.1.2.2.2,(zp false [18,29,39] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zb 3 1 (by decide))⟩,⟨⟨Z1004,(R (zp true [21,22,28] [] 0 0 (by decide)) u86 86),Z1004,Z1004⟩,⟨Z1599,(zp false [3,20,29] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk49.2.1.1.1.1,(zp false [23,30,63] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 37 0 (by decide))⟩,⟨⟨Z1160,(zp true [22,47,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨(R Z1754 u50 50),(zp false [9,17,20] [] 0 0 (by decide)),(R Z1754 u50 50),(R Z1754 u50 50)⟩,⟨Z2820,(zp false [33,51,53] [] 0 0 (by decide)),Z2820,Z2820⟩,(R (R (zp true [14,59] [16] 1 0 (by decide)) u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
