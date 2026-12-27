import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523833403) (lf 57349) (lf 57349)) (node (lf 12550627467) (lf 17047249022) (lf 12550627467) (lf 12550627467)) (node (lf 3691323417) (lf 123156980039726) (lf 3691323417) (lf 3691323417)) (node (lf 1826967) (lf 7674638245168773726220) (lf 1826967) (lf 1826967))) (node (node (lf 40134926016521) (lf 3326229) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486285992611741450374) (lf 95667712540696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17114292383) (lf 9150593969139103825978) (lf 17114292383) (lf 17114292383)) (node (lf 1040479) (lf 1044925284241702948) (lf 1040479) (lf 1040479))) (node (node (lf 87420906365067) (lf 3293511) (lf 87420906365067) (lf 87420906365067)) (node (lf 59926403964941) (lf 927841584031383580) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107668906121) (lf 950373879711924232) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 8707655926492527198244) (lf 16577798375) (lf 16577798375))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 92363272060968) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 1062937482117349384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203773255855))) (node (node (node (lf 1335431) (lf 8523800687) (lf 1335431) (lf 1335431)) (node (lf 10805829787) (lf 918813493921415184) (lf 10805829787) (lf 10805829787)) (node (lf 1531963) (lf 1116991671687970868) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 846764700405825550) (lf 14564368585) (lf 14564368585))) (node (node (lf 110512261177481) (lf 3522847) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128485) (lf 1008889885857677336) (lf 57727649128485) (lf 57727649128485)) (node (lf 581699) (lf 13825065024) (lf 581699) (lf 581699)) (node (lf 827459) (lf 846770199171924010) (lf 827459) (lf 827459))) (node (node (lf 7600842271574514024582) (lf 3375445) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026184060967) (lf 8322023452) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710789) (lf 950362886474530852) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915977) (lf 8707655927592038826022) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 954846693886673028) (lf 10940039198) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4094074931) (lf 11274813480) (lf 4094074931) (lf 4094074931)) (node (lf 114912858316945) (lf 6936777487219280986120) (lf 114912858316945) (lf 114912858316945)) (lf 68727597867093))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 352291) (lf 1116971880478670864) (lf 352291) (lf 352291)) (node (lf 9224218816401005428890) (lf 1144013269855338548) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 614427) (lf 8707709957593427836942) (lf 614427) (lf 614427))) (node (node (lf 11476770955) (lf 3260715) (lf 11476770955) (lf 11476770955)) (node (lf 128104447385737) (lf 10201563160) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670170696942895236) (lf 123158724870216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 882803394237464626) (lf 1925315) (lf 1925315))) (node (node (lf 79724190736521) (lf 3375457) (lf 79724190736521) (lf 79724190736521)) (node (lf 11745452199) (lf 17046683676) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323589) (lf 950362887279837232) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 8707709972986590625834) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159251) (lf 12214255651) (lf 12282159251) (lf 12282159251)) (node (lf 33538661720085) (lf 95665833492524) (lf 33538661720085) (lf 33538661720085)) (node (lf 1745107) (lf 6493893502061884063756) (lf 1745107) (lf 1745107)) (lf 9150688575524852891828))) (node (node (node (lf 4764803079) (lf 3293449) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682362613922) (lf 837753097467166744) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 68723570745373) (lf 12214829110) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810525) (lf 6936723450620822208532) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017453136196747268) (lf 3326265) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90068884532266470469812234) (lf 95661806960668) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48933166948361) (lf 139651802185806) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443580645) (lf 1062963872007028816) (lf 16443580645) (lf 16443580645))) (node (node (lf 97317584773257) (lf 3309933) (lf 97317584773257) (lf 97317584773257)) (node (lf 35737416622097) (lf 10603724830) (lf 35737416622097) (lf 35737416622097)) (node (lf 61028331806735) (lf 720654014831771656) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307833233612) (lf 8707746011679214305340) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 119307817394313) (lf 13423108168) (lf 119307817394313) (lf 119307817394313)) (node (lf 1499191) (lf 14227767340) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 6272631652368769122316) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2039929)))) (node (node (node (node (lf 90119) (lf 17114816699) (lf 90119) (lf 90119)) (node (lf 10478020865789331144716) (lf 711647907975233552) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362510361) (lf 139649654702126) (lf 4362510361) (lf 4362510361)) (node (lf 9076798002143725928598) (lf 8707664920497642422284) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 79791760605864921497911300) (lf 3522841) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 98966247473176) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114194079) (lf 139650460008506) (lf 17114194079) (lf 17114194079)) (node (lf 2089183) (lf 765703206855852070) (lf 2089183) (lf 2089183))) (node (node (lf 113810124972175) (lf 3457353) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538393350157) (lf 100063880069148) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262138234951729288) (lf 846754800841752590) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911047) (lf 9002812838871671652388) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801155093) (lf 3539325) (lf 46732801155093) (lf 46732801155093)) (node (lf 92487031319406406334308386) (lf 1116985074618040360) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412365) (lf 6936714436824497684488) (lf 53331750412365) (lf 53331750412365)) (lf 1144045712696787118))) (node (node (node (lf 1335443) (lf 17114783983) (lf 1335443) (lf 1335443)) (node (lf 10671546511) (lf 783705508321542160) (lf 10671546511) (lf 10671546511)) (node (lf 12685107379) (lf 112162266251316) (lf 12685107379) (lf 12685107379)) (node (lf 16711950553) (lf 6493992582353198022670) (lf 16711950553) (lf 16711950553))) (node (node (lf 7379454313395251101828) (lf 3260709) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3288670217) (lf 1143997876692058136) (lf 3288670217) (lf 3288670217)) (node (lf 1613893) (lf 14227767360) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 1062942981286101034) (lf 942147) (lf 942147))) (node (node (lf 44531361898509) (lf 3539285) (lf 44531361898509) (lf 44531361898509)) (node (lf 61026049810447) (lf 109959484866588) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 950352991003951142) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 8560136018197622521894) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 954862087250813060) (lf 11275624488) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 33538661834789) (lf 900812292772921384) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709085556937) (lf 8560136001704948105224) (lf 123709085556937) (lf 123709085556937)) (lf 112434676557187077582389300))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 1400995) (lf 113259361976336) (lf 1400995) (lf 1400995)) (node (lf 35738222026781) (lf 837769594571014198) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810635) (lf 765699907515662356) (lf 1810635) (lf 1810635))) (node (node (lf 13624500363) (lf 3522863) (lf 13624500363) (lf 13624500363)) (node (lf 8560081976655523119240) (lf 819741997224149020) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 98531217785703672605851654) (lf 1144024264971616328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 1098976176351641650) (lf 1876069) (lf 1876069))) (node (node (lf 88520417992841) (lf 3514795) (lf 88520417992841) (lf 88520417992841)) (node (lf 16040452267) (lf 10603560990) (lf 16040452267) (lf 16040452267)) (node (lf 130306960629957) (lf 1062972119417978928) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 7674692308155511570480) (lf 16846282987) (lf 16846282987))) (node (node (lf 1253401) (lf 100066497888310) (lf 1253401) (lf 1253401)) (node (lf 103915996995749) (lf 12080021548) (lf 103915996995749) (lf 103915996995749)) (node (lf 1744981) (lf 6936642381429482881036) (lf 1744981) (lf 1744981)) (lf 8121147447))) (node (node (node (lf 10134560903) (lf 3293453) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 1116976278524887064) (lf 1368103) (lf 1368103)) (node (lf 95509714830349899516968988) (lf 900822184887844922) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510321693) (lf 6936777493816350752788) (lf 6510321693) (lf 6510321693))) (node (node (lf 918813498284261508) (lf 3522875) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1053937981793255562) (lf 954858784151683100) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99135164195684672269221896) (lf 136353669906516) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906676933) (lf 1099008062188847212) (lf 15906676933) (lf 15906676933))) (node (node (lf 7674638247921714299016) (lf 3342703) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 91880723694654925561987088) (lf 109961766567966) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 100949364644900102929465358) (lf 720657313366704136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307833233612) (lf 8781587031169715273788) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 972861642219094152) (lf 13825761358) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12282388647) (lf 1015852) (lf 12282388647) (lf 12282388647)) (node (lf 679959) (lf 7674584201973245181964) (lf 679959) (lf 679959)) (lf 991337)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8389615725) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 85837127663780156267462668) (lf 927820693310242832) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362412057) (lf 100067638165556) (lf 4362412057) (lf 4362412057)) (node (lf 8120901717) (lf 8707709956493916209164) (lf 8120901717) (lf 8120901717))) (node (node (lf 84122371432583) (lf 3473693) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288670247) (lf 9150404799263056248856) (lf 3288670247) (lf 3288670247)) (node (lf 139650460401822) (lf 954873077803057216) (lf 139650460401822) (lf 139650460401822)) (node (lf 123709890896033) (lf 882796797167697958) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 96217938911367) (lf 3440973) (lf 96217938911367) (lf 96217938911367)) (node (lf 59927477723173) (lf 102262903357468) (lf 59927477723173) (lf 59927477723173)) (node (lf 5302231115) (lf 90170691674148) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 8707709969688055742500) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840616371454885892) (lf 10939924496) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 102816485367955) (lf 98967321215016) (lf 102816485367955) (lf 102816485367955)) (node (lf 53331750412305) (lf 6936723444023752441864) (lf 53331750412305) (lf 53331750412305)) (lf 16577896691))) (node (node (node (lf 872488965) (lf 8523849793) (lf 872488965) (lf 872488965)) (node (lf 123705863954577) (lf 9150404794865009737744) (lf 123705863954577) (lf 123705863954577)) (node (lf 103916399648939) (lf 9150539922645040398388) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711884953) (lf 6936741461720796839950) (lf 16711884953) (lf 16711884953))) (node (node (lf 1138699) (lf 3211559) (lf 1138699) (lf 1138699)) (node (lf 97318121824421) (lf 918817895189413912) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115941660810297348) (lf 123153624596544) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 846773497706807344) (lf 1990885) (lf 1990885))) (node (node (lf 26939175837705) (lf 3490135) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879702699) (lf 13825064988) (lf 11879702699) (lf 11879702699)) (node (lf 100344827885064449117683724) (lf 950357389318963242) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1049465172316979368) (lf 8707800042780114944038) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1677910023) (lf 1335340) (lf 1677910023) (lf 1677910023)) (node (lf 64324987412517) (lf 11275305000) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229322191048) (lf 7674728314962298044424) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 136905641320661))) (node (node (node (lf 13221601413) (lf 3326211) (lf 13221601413) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 136349106503696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 33539064438813) (lf 100063880151094) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826971) (lf 882793497827508244) (lf 1826971) (lf 1826971))) (node (node (lf 42333143932939) (lf 3162419) (lf 42333143932939) (lf 42333143932939)) (node (lf 1400875) (lf 954849988058529820) (lf 1400875) (lf 1400875)) (node (lf 13893165191) (lf 136353133035596) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 1062952876890751036) (lf 7047258149) (lf 7047258149))) (node (node (lf 114909770817679) (lf 3178857) (lf 114909770817679) (lf 114909770817679)) (node (lf 131403384938639) (lf 819741997895434270) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132676) (lf 1062972120223285308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 9002857881465015205936) (lf 15772246187) (lf 15772246187))) (node (node (lf 5972893717) (lf 116561319460928) (lf 5972893717) (lf 5972893717)) (node (lf 134702322573477) (lf 12214255660) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632900) (lf 792721504743063564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130803))) (node (node (node (lf 11208351879) (lf 3408145) (lf 11208351879) (lf 11208351879)) (node (lf 88859811084653856798556166) (lf 6641584554839210524696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548474) (lf 12482773050) (lf 1548474) (lf 1548474)) (node (lf 8389369933) (lf 9002857866071852417044) (lf 8389369933) (lf 8389369933))) (node (node (lf 112159850864772) (lf 3350935) (lf 112159850864772) (lf 112159850864772)) (node (lf 33538393350187) (lf 819754091852234780) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035271) (lf 15033401440) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 8560036937906308562980) (lf 15369543845) (lf 15369543845))) (node (node (lf 82814444134824463330082835) (lf 3228021) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11215908654132547092496) (lf 9150539910550412492830) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 131405666967751) (lf 747685508200841224) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826438094895) (lf 8781713131959281877052) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 2080612379) (lf 116561319788628) (lf 2080612379) (lf 2080612379)) (node (lf 16577388711) (lf 927837185984954414) (lf 16577388711) (lf 16577388711)) (node (lf 103367511432038938879508502) (lf 6936723446222775697420) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905708437736)))) (node (node (node (node (lf 1335429) (lf 8389500989) (lf 1335429) (lf 1335429)) (node (lf 1288081172555055126) (lf 86871082516496) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 11511056562061215858712) (lf 102266661453876) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 8120901705) (lf 738678309348737038) (lf 8120901705) (lf 8120901705))) (node (node (lf 92919001325701) (lf 3408159) (lf 92919001325701) (lf 92919001325701)) (node (lf 7046766631) (lf 9150422813661565763608) (lf 7046766631) (lf 7046766631)) (node (lf 532541) (lf 13690830912) (lf 532541) (lf 532541)) (node (lf 1013431976714698912) (lf 1071947981517602854) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7600770206283894702214) (lf 3440975) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941189349415) (lf 116553870213148) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 116011094507580) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 6494019617145101828134) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516071190661) (lf 1335324) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 9150404808059149271080) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 7674611221371986198536) (lf 53331750363153) (lf 53331750363153)) (lf 9224480056519836713138))) (node (node (node (lf 1409392645) (lf 8389599297) (lf 1409392645) (lf 1409392645)) (node (lf 123156108132496) (lf 900799095143661584) (lf 123156108132496) (lf 123156108132496)) (node (lf 12550824091) (lf 136351522422836) (lf 12550824091) (lf 12550824091)) (node (lf 778267) (lf 8707655914397899292686) (lf 778267) (lf 778267))) (node (node (lf 5033271307) (lf 3326247) (lf 5033271307) (lf 5033271307)) (node (lf 128104984289447) (lf 954846692208443416) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747289221) (lf 136347764326464) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 1062946279820984368) (lf 1990887) (lf 1990887))) (node (node (lf 10035389073414974177288) (lf 3440987) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 97318524477583) (lf 15033171996) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 1044951123436044330) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 8707664936990316838954) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268893331) (lf 12080930868) (lf 10268893331) (lf 10268893331)) (node (lf 7852236853) (lf 810743593928343596) (lf 7852236853) (lf 7852236853)) (node (lf 1728595) (lf 8781587002582412951560) (lf 1728595) (lf 1728595)) (lf 136905641074869))) (node (node (node (lf 1105927) (lf 3457287) (lf 1105927) (lf 1105927)) (node (lf 99517145063557) (lf 1143993478646038544) (lf 99517145063557) (lf 99517145063557)) (node (lf 68723839311925) (lf 116560447045686) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056395) (lf 1098966279941685268) (lf 2056395) (lf 2056395))) (node (node (lf 42334217707533) (lf 3309875) (lf 42334217707533) (lf 42334217707533)) (node (lf 58827831894059) (lf 11274616860) (lf 58827831894059) (lf 58827831894059)) (node (lf 40136939708425) (lf 116562057658446) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 1044942876427747396) (lf 7852564549) (lf 7852564549))) (node (node (lf 114908697043081) (lf 3342697) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189365801) (lf 9150422816960100646942) (lf 26941189365801) (lf 26941189365801)) (node (lf 8707854107422429315212) (lf 720652915320127496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590604) (lf 8707709977384637136946) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 88520954929289) (lf 548928) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702859460757) (lf 13422362668) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470204565) (lf 936836692819181580) (lf 134704470204565) (lf 134704470204565)) (lf 17114783987))) (node (node (node (lf 7305658333200028598407) (lf 3178773) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 100616656707719) (lf 756688308603781144) (lf 100616656707719) (lf 100616656707719)) (node (lf 12550856863) (lf 113262180548666) (lf 12550856863) (lf 12550856863)) (node (lf 15101305037) (lf 801730904363253796) (lf 15101305037) (lf 15101305037))) (node (node (lf 43433863553039) (lf 3227973) (lf 43433863553039) (lf 43433863553039)) (node (lf 24741897609229) (lf 98964368424988) (lf 24741897609229) (lf 24741897609229)) (node (lf 119310502109321) (lf 17046683772) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927719) (lf 7674611236765148987428) (lf 7449927719) (lf 7449927719))) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 97318457376912) (lf 10604216350) (lf 97318457376912) (lf 97318457376912)) (node (lf 131405532684431) (lf 846764700003172360) (lf 131405532684431) (lf 131405532684431)) (lf 140203773485263)) (node (node (lf 10671579283) (lf 16644595832) (lf 10671579283) (lf 10671579283)) (node (lf 8120623157) (lf 113261375242286) (lf 8120623157) (lf 8120623157)) (node (lf 1777815) (lf 6936741460621285212172) (lf 1777815) (lf 1777815)) (lf 136905574121688))))) (node (node (node (node (node (lf 90117) (lf 8255332411) (lf 90117) (lf 90117)) (node (lf 837756402512576650) (lf 139648916504700) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8120623145) (lf 9150593962542034059310) (lf 8120623145) (lf 8120623145)) (node (lf 2023623) (lf 8707655913298387664908) (lf 2023623) (lf 2023623))) (node (node (lf 40134926082057) (lf 3375385) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 810731500105793560) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12282355871) (lf 1008908579434659898) (lf 12282355871) (lf 12282355871)) (node (lf 778271) (lf 1062939682751217700) (lf 778271) (lf 778271))) (node (node (lf 113809185431691) (lf 3375433) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538393350181) (lf 954863182198259740) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769540) (lf 1004417075240370184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 6936777502612443775012) (lf 15638257863) (lf 15638257863))) (node (node (lf 46730922074131) (lf 3391869) (lf 46730922074131) (lf 46730922074131)) (node (lf 32439284441139) (lf 918826688060948520) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 1098966279136378888) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1144045712696983758))) (node (node (node (lf 1597575) (lf 14093884496544902529118) (lf 1597575) (lf 1597575)) (node (lf 88521357582479) (lf 9664036880) (lf 88521357582479) (lf 88521357582479)) (node (lf 33539064487979) (lf 98964368523316) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885013) (lf 882793497424855054) (lf 16711885013) (lf 16711885013))) (node (node (lf 110512261243017) (lf 3178789) (lf 110512261243017) (lf 110512261243017)) (node (lf 2751766537) (lf 10201071640) (lf 2751766537) (lf 2751766537)) (node (lf 1614019) (lf 1117005965339246656) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 882798996190953514) (lf 876647) (lf 876647))) (node (node (lf 1187857) (lf 3391829) (lf 1187857) (lf 1187857)) (node (lf 61026184060943) (lf 139646432968732) (lf 61026184060943) (lf 61026184060943)) (node (lf 42336231399437) (lf 1004406082002976804) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 6936777503711955402790) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 954862087250813074) (lf 13087522846) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3557187621) (lf 1116985074618204200) (lf 3557187621) (lf 3557187621)) (node (lf 123709085573321) (lf 7674647250169005228040) (lf 123709085573321) (lf 123709085573321)) (lf 68727597867061))) (node (node (node (lf 4630814725) (lf 3195139) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 79173159223312) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 8264979114614571089974) (lf 1548349) (lf 1548349)) (node (lf 1007643) (lf 8781496933888400261134) (lf 1007643) (lf 1007643))) (node (node (lf 13624254603) (lf 3309867) (lf 13624254603) (lf 13624254603)) (node (lf 128104984289417) (lf 139648178307096) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670172895966150788) (lf 136352864600136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 936846589766008882) (lf 1925283) (lf 1925283))) (node (node (lf 88520417992845) (lf 3408225) (lf 88520417992845) (lf 88520417992845)) (node (lf 96218744414351) (lf 136347764326428) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724033677) (lf 1004406082808283184) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846266603) (lf 8781496949281563050026) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282224791) (lf 12215148598) (lf 12282224791) (lf 12282224791)) (node (lf 64325524299813) (lf 98960341893164) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728707) (lf 6936615359831718608908) (lf 1728707) (lf 1728707)) (lf 1103514964915290292))) (node (node (node (lf 2617368583) (lf 3326217) (lf 2617368583) (lf 2617368583)) (node (lf 1026913085091496068) (lf 83567178907672) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 95507501207548606221221916) (lf 139650191573046) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510321749) (lf 6936741465019331723284) (lf 6510321749) (lf 6510321749))) (node (node (lf 81000834017453136398098436) (lf 3359035) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90068884532267569981440010) (lf 900815587817930780) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259970569) (lf 1117005965608026190) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 1098992669026058320) (lf 15638241477) (lf 15638241477))) (node (node (lf 114909770817673) (lf 3342701) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737416605737) (lf 1116979577060065310) (lf 35737416605737) (lf 35737416605737)) (node (lf 61028197556239) (lf 6493893499862860808200) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906717924) (lf 9002893916859104002108) (lf 15906717924) (lf 15906717924))) (node (node (lf 720660063086346376) (lf 13691543628) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691405351) (lf 1117009263874179116) (lf 3691405351) (lf 3691405351)) (node (lf 9003002017000365523092) (lf 6493992581253686394892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8121147497)))) (node (node (node (node (lf 155655) (lf 16846315707) (lf 155655) (lf 155655)) (node (lf 10478164980977407000588) (lf 783705503086903312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8120705077) (lf 7379517383576880857140) (lf 8120705077) (lf 8120705077)) (node (lf 1777753) (lf 7231970430594467725324) (lf 1777753) (lf 1777753))) (node (node (lf 79791760605869319544422404) (lf 3375389) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2751782949) (lf 9150395792063801491480) (lf 2751782949) (lf 2751782949)) (node (lf 102266796621982) (lf 1116994970491748410) (lf 102266796621982) (lf 102266796621982)) (node (lf 1826975) (lf 792724804620124198) (lf 1826975) (lf 1826975))) (node (node (lf 113811198713999) (lf 3539273) (lf 113811198713999) (lf 113811198713999)) (node (lf 59927477755949) (lf 102258876825628) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443769480) (lf 950352989795991572) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911015) (lf 7231970443788607258660) (lf 16040911015) (lf 16040911015))) (node (node (lf 46732801187861) (lf 3359103) (lf 46732801187861) (lf 46732801187861)) (node (lf 92487031301390908245950482) (lf 783718698434543656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523155985) (lf 7674584199774221926408) (lf 44535523155985) (lf 44535523155985)) (lf 1144045712428351662))) (node (node (node (lf 1597587) (lf 1148555360443678942) (lf 1597587) (lf 1597587)) (node (lf 8191075032088930599054) (lf 98965710602256) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12685107371) (lf 9150503893848021368884) (lf 12685107371) (lf 12685107371)) (node (lf 15101272217) (lf 6936714440123032567822) (lf 15101272217) (lf 15101272217))) (node (node (lf 7379454317793297612932) (lf 3309861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7046832169) (lf 109961363914776) (lf 7046832169) (lf 7046832169)) (node (lf 46734412161093) (lf 116556554731584) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 1071950180540858410) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175854089) (lf 3359063) (lf 26939175854089) (lf 26939175854089)) (node (lf 61026049777679) (lf 927853678659469340) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551661581) (lf 950362886608748582) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 8707709970787567370278) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1237015) (lf 92369916493864) (lf 1237015) (lf 1237015)) (node (lf 33538661834773) (lf 116559507521576) (lf 33538661834773) (lf 33538661834773)) (node (lf 114912724066449) (lf 8707709954294892953608) (lf 114912724066449) (lf 114912724066449)) (lf 112434528969722038816768052))) (node (node (node (lf 13221568645) (lf 3285391) (lf 13221568645) (lf 13221568645)) (node (lf 1466531) (lf 927820696397660176) (lf 1466531) (lf 1466531)) (node (lf 68723839311931) (lf 1008906378532094006) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056413) (lf 792721505279934484) (lf 2056413) (lf 2056413))) (node (node (lf 7453250302387237781643) (lf 3178801) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044928033423917192) (lf 86865713807388) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893181639) (lf 113263388508236) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 882808891795603516) (lf 7315726437) (lf 7315726437))) (node (node (lf 97316511015049) (lf 3539297) (lf 97316511015049) (lf 97316511015049)) (node (lf 131403384971407) (lf 783713200876404766) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793800333) (lf 1044951124644003900) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 8560136023695180660784) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677910037) (lf 107214598537270) (lf 1677910037) (lf 1677910037)) (node (lf 103915996995733) (lf 98964368425004) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972254741) (lf 738678309214519308) (lf 48933972254741) (lf 48933972254741)) (lf 8523800691))) (node (node (node (lf 11208302727) (lf 3162383) (lf 11208302727) (lf 11208302727)) (node (lf 30239724216359) (lf 83571205439512) (lf 30239724216359) (lf 30239724216359)) (node (lf 12685099188) (lf 918836583665762362) (lf 12685099188) (lf 12685099188)) (node (lf 6241820749) (lf 9002812830075578630164) (lf 6241820749) (lf 6241820749))) (node (node (lf 918813498284261508) (lf 3178813) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1053944578863022218) (lf 11677319196) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485877768) (lf 14228095060) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 6494001601647080685604) (lf 15906676901) (lf 15906676901))) (node (node (lf 1204243) (lf 3482023) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681343016) (lf 112160789856286) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100949364644900102929432590) (lf 6936642379230459625480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906668748) (lf 9002947960054632546364) (lf 15906668748) (lf 15906668748))) (node (node (lf 972865490711134344) (lf 13826023502) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12282388631) (lf 17046683692) (lf 12282388631) (lf 12282388631)) (node (lf 778263) (lf 8560027917512914272268) (lf 778263) (lf 778263)) (lf 136905775554793)))) (node (node (node (node (lf 1106053) (lf 68727732084797) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038557708) (lf 9663905808) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 8120705065) (lf 9150404814656219037748) (lf 8120705065) (lf 8120705065)) (node (lf 5973385241) (lf 8781496932788888633356) (lf 5973385241) (lf 5973385241))) (node (node (lf 92919001325703) (lf 3490077) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786663433) (lf 819738703387082776) (lf 26940786663433) (lf 26940786663433)) (node (lf 139650191966366) (lf 13422362688) (lf 139650191966366) (lf 139650191966366)) (node (lf 1013431976714764496) (lf 936839992696242214) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 113810124955783) (lf 3457357) (lf 113810124955783) (lf 113810124955783)) (node (lf 59926403915789) (lf 109955995140124) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 122606553661476) (lf 5302214667) (lf 5302214667)) (node (lf 1908841) (lf 8781496945983028166692) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840616371656237060) (lf 13087408144) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 133602810945683) (lf 9150395800859894513704) (lf 133602810945683) (lf 133602810945683)) (node (lf 53331750395977) (lf 7674593206973476683784) (lf 53331750395977) (lf 53331750395977)) (lf 16443662515))) (node (node (node (lf 1409359877) (lf 8523817025) (lf 1409359877) (lf 1409359877)) (node (lf 123705863905425) (lf 819734305340571664) (lf 123705863905425) (lf 123705863905425)) (node (lf 103916399583387) (lf 123157382692916) (lf 103916399583387) (lf 103916399583387)) (node (lf 761931) (lf 6567833601843698991118) (lf 761931) (lf 761931))) (node (node (lf 1006739467) (lf 3227943) (lf 1006739467) (lf 1006739467)) (node (lf 92919941079177) (lf 113259898847256) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681115943859833552900) (lf 16643981376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 882802294725836848) (lf 1876163) (lf 1876163))) (node (node (lf 44531361882121) (lf 3539287) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318524510351) (lf 113258019799068) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947084) (lf 950362886877184042) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1117020816129196200) (lf 6936768498711723900970) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3691192343) (lf 1597484) (lf 3691192343) (lf 3691192343)) (node (lf 64324987412501) (lf 139649252048936) (lf 64324987412501) (lf 64324987412501)) (node (lf 941365585509941392) (lf 8781532959386884407304) (lf 941365585509941392) (lf 941365585509941392)) (lf 136905641320629))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414894044227608610) (lf 9664692240) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 68723570860077) (lf 109963377180726) (lf 68723570860077) (lf 68723570860077)) (node (lf 1728715) (lf 936836693356052500) (lf 1728715) (lf 1728715))) (node (node (lf 15944059559941) (lf 3195187) (lf 15944059559941) (lf 15944059559941)) (node (lf 32438747504683) (lf 1008893184392282140) (lf 32438747504683) (lf 32438747504683)) (node (lf 8486430125394151096454) (lf 13691224140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 1071960076145508412) (lf 7852630117) (lf 7852630117))) (node (node (lf 114910844559503) (lf 3211625) (lf 114910844559503) (lf 114910844559503)) (node (lf 16040452239) (lf 100066161770526) (lf 16040452239) (lf 16040452239)) (node (lf 8117504253868195217548) (lf 1098981670956720188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 8781532981377116962864) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573011789929414664) (lf 123158389325888) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702322573461) (lf 102258876825644) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 801728703997820940) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 17114800375))) (node (node (node (lf 13355835527) (lf 3457297) (lf 13355835527) (lf 13355835527)) (node (lf 88859811120682653817520134) (lf 7379454317788934766616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12685099188) (lf 102262903406650) (lf 12685099188) (lf 12685099188)) (node (lf 6241755165) (lf 747687708834709540) (lf 6241755165) (lf 6241755165))) (node (node (lf 1171471) (lf 3547567) (lf 1171471) (lf 1171471)) (node (lf 26941055131661) (lf 837768490630152220) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595147913) (lf 139653010145376) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 6494019616045590200356) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3277173) (lf 10134659219) (lf 10134659219)) (node (lf 97318524493969) (lf 123155906297886) (lf 97318524493969) (lf 97318524493969)) (node (lf 114912858267791) (lf 765699906710355976) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584176538450182222) (lf 9003083068043453907004) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 3959660571) (lf 15033720928) (lf 3959660571) (lf 3959660571)) (node (lf 1107986125593821334) (lf 11677466670) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777875) (lf 7674593209172499939340) (lf 1777875) (lf 1777875)) (lf 136905708437720)))) (node (node (node (node (lf 1597573) (lf 68727329366077) (lf 1597573) (lf 1597573)) (node (lf 1288081172555055118) (lf 7379454313390888255504) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 11511308769138041061416) (lf 837768495059386420) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 5973286937) (lf 747685508603494414) (lf 5973286937) (lf 5973286937))) (node (node (lf 110511187370117) (lf 3440927) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112241161) (lf 837753101896597528) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362575921) (lf 1117004865827602496) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976446263456) (lf 1098969579281874982) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7600842263877932630150) (lf 3457359) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189349391) (lf 123151745286172) (lf 26941189349391) (lf 26941189349391)) (node (lf 13893197963) (lf 129756533358700) (lf 13893197963) (lf 13893197963)) (node (lf 108807751456828358694338600) (lf 6936741474914936373286) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 117110136316053) (lf 1597468) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929061900174174208146) (lf 819747499480105000) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12396644407632502292552) (lf 6936768480020026228744) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 2007157))) (node (node (node (lf 2483134469) (lf 8389402689) (lf 2483134469) (lf 2483134469)) (node (lf 123156108083344) (lf 918813493921579024) (lf 123156108083344) (lf 123156108083344)) (node (lf 16845856947) (lf 12080611380) (lf 16845856947) (lf 16845856947)) (node (lf 680011) (lf 6936777490517815869454) (lf 680011) (lf 680011))) (node (node (lf 2885804043) (lf 3162411) (lf 2885804043) (lf 2885804043)) (node (lf 128104447402121) (lf 123155503644696) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412670172896167502018) (lf 112163608428616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 1071953479075741744) (lf 1892547) (lf 1892547))) (node (node (lf 10035389090457605750796) (lf 3490139) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 131403519221927) (lf 123153624596508) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871749) (lf 1062965521945559082) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 7231970447087142141994) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671562903) (lf 13087703092) (lf 10671562903) (lf 10671562903)) (node (lf 3557072917) (lf 95661806960684) (lf 3557072917) (lf 3557072917)) (node (lf 696403) (lf 9002947931467330224136) (lf 696403) (lf 696403)) (lf 134705544077493))) (node (node (node (lf 1006706695) (lf 3178761) (lf 1006706695) (lf 1006706695)) (node (lf 125906229469349) (lf 83565836730392) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221912093) (lf 123157516910646) (lf 35738221912093) (lf 35738221912093)) (node (lf 1663131) (lf 6567779561946705330196) (lf 1663131) (lf 1663131))) (node (node (lf 42334217805837) (lf 3326259) (lf 42334217805837) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 92367298560028) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 123159127523406) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 1062957274937262148) (lf 7852564517) (lf 7852564517))) (node (node (lf 97317584773261) (lf 3178861) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416622125) (lf 900806791725056030) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898083468) (lf 6493884492663606050824) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429788191944845590572) (lf 8781496953679609561138) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88520954912905) (lf 1597504) (lf 88520954912905) (lf 88520954912905)) (node (lf 134702322458773) (lf 13690830892) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 1044923083876270092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114783975))) (node (node (node (lf 1122313) (lf 3227925) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 819738698689380376) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114292407) (lf 116560715481146) (lf 17114292407) (lf 17114292407)) (node (lf 14832804045) (lf 846766900637040676) (lf 14832804045) (lf 14832804045))) (node (node (lf 43432789794823) (lf 3260741) (lf 43432789794823) (lf 43432789794823)) (node (lf 59926403964965) (lf 100059853537308) (lf 59926403964965) (lf 59926403964965)) (node (lf 128106595131529) (lf 116009886015530) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798631) (lf 8707628904894762926116) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 11879694480) (lf 139648580960286) (lf 11879694480) (lf 11879694480)) (node (lf 8781650092566125297862) (lf 882793497022201864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203773485231)) (node (node (lf 10671579275) (lf 1335420) (lf 10671579275) (lf 10671579275)) (node (lf 4362526761) (lf 9150512897748741242926) (lf 4362526761) (lf 4362526761)) (node (lf 1728711) (lf 7674611223571009454092) (lf 1728711) (lf 1728711)) (lf 2056315))))) (node (node (node (node (node (lf 155653) (lf 17114816755) (lf 155653) (lf 155653)) (node (lf 15944730714125) (lf 684626311150501904) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120623129) (lf 136351119769646) (lf 8120623129) (lf 8120623129)) (node (lf 1630359) (lf 8781442889593360089100) (lf 1630359) (lf 1630359))) (node (node (lf 79790579942186610048679940) (lf 3408153) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 7379508360984463310872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 17114259631) (lf 136351925076026) (lf 17114259631) (lf 17114259631)) (node (lf 1843423) (lf 1071946882005975076) (lf 1843423) (lf 1843423))) (node (node (lf 87420906365063) (lf 3408201) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055082509) (lf 1008906378532012060) (lf 26941055082509) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 950352989259120652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 8707664933691781955620) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004497941) (lf 3416479) (lf 29139004497941) (lf 29139004497941)) (node (lf 63225610002451) (lf 954855485616783400) (lf 63225610002451) (lf 63225610002451)) (node (lf 1712209) (lf 6125057697579801018376) (lf 1712209) (lf 1712209)) (lf 1144045712696983726))) (node (node (node (lf 1204363) (lf 17114816759) (lf 1204363) (lf 1204363)) (node (lf 10805829783) (lf 783705504295010320) (lf 10805829783) (lf 10805829783)) (node (lf 11585104750433446281242) (lf 109963242962996) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14564368537) (lf 936836692953399310) (lf 14564368537) (lf 14564368537))) (node (node (lf 6198790635083801870468) (lf 3195173) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7046766629) (lf 1116976278525181976) (lf 7046766629) (lf 7046766629)) (node (lf 1630403) (lf 113258019799104) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 936842191719497770) (lf 942183) (lf 942183))) (node (node (lf 9346855575561) (lf 3424597) (lf 9346855575561) (lf 9346855575561)) (node (lf 25841409253391) (lf 927851479636181020) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 1044957720103157796) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835899593) (lf 7231970444888118886438) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7822230218758660702340) (lf 107212987924510) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187605) (lf 7527172394363048755240) (lf 3557187605) (lf 3557187605)) (node (lf 114912858284177) (lf 7231970428395444469768) (lf 114912858284177) (lf 114912858284177)) (lf 66528305913909))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 109960827043856) (lf 1351843) (lf 1351843)) (node (lf 35738222026805) (lf 102266795671606) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608356753915930) (lf 738678309751390228) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476787339) (lf 3326251) (lf 11476787339) (lf 11476787339)) (node (lf 792726454291169416) (lf 1143997876692549656) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1630279) (lf 13422788680) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 1044932980823097394) (lf 1990851) (lf 1990851))) (node (node (lf 97316511015053) (lf 3440993) (lf 97316511015053) (lf 97316511015053)) (node (lf 131403384971431) (lf 92369580261406) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301325) (lf 1044957720908464176) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726091) (lf 6936777509209513541680) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282159239) (lf 12214362166) (lf 12282159239) (lf 12282159239)) (node (lf 64325524299797) (lf 900818886352863276) (lf 64325524299797) (lf 64325524299797)) (node (lf 1990867) (lf 7674485122781442850828) (lf 1990867) (lf 1990867)) (lf 1117027413064843444))) (node (node (node (lf 79187223900077411688054791) (lf 3178765) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8412526037914533249156) (lf 1008889885857382424) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 95509714830349899919687724) (lf 1116992771468492854) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6510321741) (lf 6567833605142233874452) (lf 6510321741) (lf 6510321741))) (node (node (lf 112709673787531) (lf 3391803) (lf 112709673787531) (lf 112709673787531)) (node (lf 837765199679471754) (lf 918829986595848220) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 57729796874249) (lf 123159530176596) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1062977066146562152) (lf 15638241445) (lf 15638241445))) (node (node (lf 114910844559497) (lf 3162479) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737416605713) (lf 86869740617758) (lf 35737416605713) (lf 35737416605713)) (node (lf 100949364644900102929465414) (lf 6936615357632695353352) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307833233612) (lf 8560226102284798001212) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7969714099905612644488) (lf 13691805772) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7986405427) (lf 15033172012) (lf 7986405427) (lf 7986405427)) (node (lf 729111) (lf 6567779557548658819084) (lf 729111) (lf 729111)) (lf 991349)))) (node (node (node (node (lf 155659) (lf 16846250171) (lf 155659) (lf 155659)) (node (lf 10478164998020038606868) (lf 837748699420655632) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 3557105689) (lf 7527091336166825705524) (lf 3557105689) (lf 3557105689)) (node (lf 6510288981) (lf 7674692288364302270476) (lf 6510288981) (lf 6510288981))) (node (node (lf 79791760605869320014209030) (lf 3391773) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 22542605918217) (lf 810731504132325400) (lf 22542605918217) (lf 22542605918217)) (node (lf 139650460467374) (lf 1144016568390221882) (lf 139650460467374) (lf 139650460467374)) (node (lf 1843297) (lf 801732003874881574) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911371) (lf 3375437) (lf 96217938911371) (lf 96217938911371)) (node (lf 59926672416781) (lf 1008908577555300380) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443753096) (lf 90170691575844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 7674692301558441803812) (lf 16577781927) (lf 16577781927))) (node (node (lf 83417800140907063963435012) (lf 3383707) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 92487031319405306755432466) (lf 95668786282536) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412361) (lf 8560027915313891016712) (lf 53331750412361) (lf 53331750412361)) (lf 1990771))) (node (node (node (lf 7158066364012550996100) (lf 8523849849) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88521357598865) (lf 9150395787665754980368) (lf 88521357598865) (lf 88521357598865)) (node (lf 12685107355) (lf 113261777895476) (lf 12685107355) (lf 12685107355)) (node (lf 16711885001) (lf 6494001589552452780046) (lf 16711885001) (lf 16711885001))) (node (node (lf 7379454317793767399558) (lf 3326245) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 57727649128457) (lf 9150485864056349065240) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115943860034904130) (lf 15033172032) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 1098971778305130538) (lf 1892581) (lf 1892581))) (node (node (lf 44531361898505) (lf 3424599) (lf 44531361898505) (lf 44531361898505)) (node (lf 11142328842871013425166) (lf 13690830876) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 100344827939109294114947140) (lf 1004406082137194534) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117020816129425608) (lf 8781496947082539794470) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1677910035) (lf 107213659013160) (lf 1677910035) (lf 1677910035)) (node (lf 64325524299827) (lf 9150539916047970631720) (lf 64325524299827) (lf 64325524299827)) (node (lf 123709085556881) (lf 8781496930589865377800) (lf 123709085556881) (lf 123709085556881)) (lf 112434676543674628493180980))) (node (node (node (lf 10000375941) (lf 3293443) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 116557896908816) (lf 1351717) (lf 1351717)) (node (lf 33539064504349) (lf 12214337590) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810587) (lf 801728704534691860) (lf 1810587) (lf 1810587))) (node (node (lf 1155085) (lf 3211569) (lf 1155085) (lf 1155085)) (node (lf 1044931881915957384) (lf 900806791724777500) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15503794375) (lf 116561923440716) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 936852087324147772) (lf 7852597349) (lf 7852597349))) (node (node (lf 114908697059465) (lf 3162467) (lf 114908697059465) (lf 114908697059465)) (node (lf 11745419407) (lf 95668115193886) (lf 11745419407) (lf 11745419407)) (node (lf 130305886822541) (lf 1044957721713770556) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 8707709976285125509168) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677910025) (lf 13087752250) (lf 1677910025) (lf 1677910025)) (node (lf 134702859460787) (lf 100059853537324) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327672045637) (lf 747685508469276684) (lf 64327672045637) (lf 64327672045637)) (lf 7986896951))) (node (node (node (lf 13355786375) (lf 3293455) (lf 13355786375) (lf 13355786375)) (node (lf 88858040197222780681601030) (lf 86871619387416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685099188) (lf 954865381221597242) (lf 12685099188) (lf 12685099188)) (node (lf 8389369941) (lf 7231970434992514236436) (lf 8389369941) (lf 8389369941))) (node (node (lf 112159850864778) (lf 3195197) (lf 112159850864778) (lf 112159850864778)) (node (lf 8633913991695749628042) (lf 1116988373152940060) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527527676485861384) (lf 139652204838996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 6936723459416915230756) (lf 16443547845) (lf 16443547845))) (node (node (lf 1543675923) (lf 3178869) (lf 1543675923) (lf 1543675923)) (node (lf 11215841098488869093392) (lf 113260301500446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 100949364644899552838074382) (lf 7674512142180183867400) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 8707908141265799938108) (lf 1957999) (lf 1957999))) (node (node (lf 972865490711117960) (lf 14228414548) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 100617327796375) (lf 98967723868206) (lf 100617327796375) (lf 100617327796375)) (node (lf 581655) (lf 8707601870102859120652) (lf 581655) (lf 581655)) (lf 136905641238745)))) (node (node (node (node (lf 1138821) (lf 8389566573) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 79173158928400) (lf 1302559) (lf 1302559)) (node (lf 8120705049) (lf 819754096549871668) (lf 8120705049) (lf 8120705049)) (node (lf 6510288969) (lf 8707908114877520871436) (lf 6510288969) (lf 6510288969))) (node (node (lf 110511187370119) (lf 3522845) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128487) (lf 837753097870065688) (lf 57727649128487) (lf 57727649128487)) (node (lf 1144016572148727966) (lf 1117002666804314176) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 8302034753247350751392) (lf 1044926383753330726) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 113811198828687) (lf 3359055) (lf 113811198828687) (lf 113811198828687)) (node (lf 59927477723149) (lf 112155286831132) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893214411) (lf 116009886548010) (lf 13893214411) (lf 13893214411)) (node (lf 13282196222757368004680) (lf 9002857874867945439268) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 99516071190675) (lf 10939990040) (lf 99516071190675) (lf 99516071190675)) (node (lf 6863008549520194945170) (lf 810740300225347624) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 44535388905489) (lf 8560036922513145774088) (lf 44535388905489) (lf 44535388905489)) (lf 16577880243))) (node (node (node (lf 2483101701) (lf 8523620417) (lf 2483101701) (lf 2483101701)) (node (lf 88521290481808) (lf 837748699823554576) (lf 88521290481808) (lf 88521290481808)) (node (lf 138001394393259) (lf 9150593965840568942644) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007709) (lf 6936768483318561112078) (lf 1007709) (lf 1007709))) (node (node (lf 1812045835) (lf 3260711) (lf 1812045835) (lf 1812045835)) (node (lf 128104447402149) (lf 116558433779736) (lf 128104447402149) (lf 128104447402149)) (node (lf 117111747322053) (lf 1015872) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 936845490254381104) (lf 1876131) (lf 1876131))) (node (node (lf 44533509398541) (lf 3359067) (lf 44533509398541) (lf 44533509398541)) (node (lf 131403519221931) (lf 14227767324) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114897932) (lf 950367284923760682) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020815994978472) (lf 8707655929791062081578) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 2080563207) (lf 11678277678) (lf 2080563207) (lf 2080563207)) (node (lf 4094074917) (lf 1116985074887098408) (lf 4094074917) (lf 4094074917)) (node (lf 1008921229322190992) (lf 8560226073697495678984) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 136905641205973))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 139647641436176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860061) (lf 112162400469046) (lf 68723570860061) (lf 68723570860061)) (node (lf 2056403) (lf 1044923084413141012) (lf 2056403) (lf 2056403))) (node (node (lf 24740957921293) (lf 3227955) (lf 24740957921293) (lf 24740957921293)) (node (lf 25841543503883) (lf 10603446300) (lf 25841543503883) (lf 25841543503883)) (node (lf 1646665) (lf 139651667968076) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1098981673909780540) (lf 7315693637) (lf 7315693637))) (node (node (lf 88520417976457) (lf 3228009) (lf 88520417976457) (lf 88520417976457)) (node (lf 8781442908838841073806) (lf 9150404802561591132190) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 1098981670956818492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 7231970451485188653106) (lf 1941613) (lf 1941613))) (node (node (lf 88520954929301) (lf 524323) (lf 88520954929301) (lf 88520954929301)) (node (lf 103915996881045) (lf 12482723884) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 846764700271607820) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16712130791))) (node (node (node (lf 11208417415) (lf 3522833) (lf 11208417415) (lf 11208417415)) (node (lf 88859811120685952352403462) (lf 7822176175558769311768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548468) (lf 109963645616186) (lf 1548468) (lf 1548468)) (node (lf 8389369885) (lf 765702107344224292) (lf 8389369885) (lf 8389369885))) (node (node (lf 25840603766799) (lf 3178821) (lf 25840603766799) (lf 25840603766799)) (node (lf 59926672416811) (lf 98960341893148) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 16644014200) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 6567806592340562624548) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403094675) (lf 3309941) (lf 10403094675) (lf 10403094675)) (node (lf 97318457376912) (lf 9150593953745941037086) (lf 97318457376912) (lf 97318457376912)) (node (lf 131405666967695) (lf 792721504474628104) (lf 131405666967695) (lf 131405666967695)) (lf 13503584176538450182190)) (node (node (lf 3959676955) (lf 15033983072) (lf 3959676955) (lf 3959676955)) (node (lf 4362526773) (lf 1116988373153087534) (lf 4362526773) (lf 4362526773)) (node (lf 1777863) (lf 6494019602851450667020) (lf 1777863) (lf 1777863)) (lf 1121531563521933528)))) (node (node (node (node (lf 1138823) (lf 114852565098911132447113276) (lf 1138823) (lf 1138823)) (node (lf 1288081172555022350) (lf 92368640737296) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 11511308763640348606488) (lf 954862082686713908) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 8120901657) (lf 765699907113009166) (lf 8120901657) (lf 8120901657))) (node (node (lf 92919001391241) (lf 3473695) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288670245) (lf 900803493190172696) (lf 3288670245) (lf 3288670245)) (node (lf 532529) (lf 112158508154944) (lf 532529) (lf 532529)) (node (lf 843877) (lf 792727003643379754) (lf 843877) (lf 843877))) (node (node (lf 7600842271574581174410) (lf 3539279) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61026184060971) (lf 524316) (lf 61026184060971) (lf 61026184060971)) (node (lf 8634004080183119200394) (lf 950352990869733412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282196222757367775272) (lf 6936768496512700645414) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 117110136283269) (lf 10939760668) (lf 117110136283269) (lf 117110136283269)) (node (lf 8929061901273685835922) (lf 9150422822457658785832) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 7674638242969750470664) (lf 114912858317001) (lf 114912858317001)) (lf 68727329415221))) (node (node (node (lf 4630618117) (lf 8120967233) (lf 4630618117) (lf 4630618117)) (node (lf 303139) (lf 927820693310537744) (lf 303139) (lf 303139)) (node (lf 12550758555) (lf 139650057355316) (lf 12550758555) (lf 12550758555)) (node (lf 679963) (lf 7674692289463813898254) (lf 679963) (lf 679963))) (node (node (lf 9597722763) (lf 3195179) (lf 9597722763) (lf 9597722763)) (node (lf 97318121808009) (lf 9150593950447406153752) (lf 97318121808009) (lf 97318121808009)) (node (lf 7822338331541218279556) (lf 113263120072776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 1098975076840013872) (lf 1892515) (lf 1892515))) (node (node (lf 10035389090457605750792) (lf 3539291) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11879702671) (lf 16643981340) (lf 11879702671) (lf 11879702671)) (node (lf 112713566560397) (lf 1071972721200316458) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960523) (lf 7674692304856976687146) (lf 7449960523) (lf 7449960523))) (node (node (lf 10268893319) (lf 107214464319540) (lf 10268893319) (lf 10268893319)) (node (lf 7852171301) (lf 11677319212) (lf 7852171301) (lf 7852171301)) (node (lf 942163) (lf 9003083039456151584776) (lf 942163) (lf 942163)) (lf 1117027414004498612))) (node (node (node (lf 1543577607) (lf 3211529) (lf 1543577607) (lf 1543577607)) (node (lf 125906229436549) (lf 810731499300290584) (lf 125906229436549) (lf 125906229436549)) (node (lf 68723839311901) (lf 9150593966940080570422) (lf 68723839311901) (lf 68723839311901)) (node (lf 2056347) (lf 6936714443421567451156) (lf 2056347) (lf 2056347))) (node (node (lf 80999653353768227677749252) (lf 3178809) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622626) (lf 116553870049308) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535120437257) (lf 136353267253326) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 1098986071956291652) (lf 6778560549) (lf 6778560549))) (node (node (lf 114909770817677) (lf 3195245) (lf 114909770817677) (lf 114909770817677)) (node (lf 35737416622121) (lf 927828389891932190) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 6936606350433440595976) (lf 1695823) (lf 1695823)) (node (lf 13429720636300764741676) (lf 9002857882564526833714) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 119307817394325) (lf 136350381572160) (lf 119307817394325) (lf 119307817394325)) (node (lf 846776247694688404) (lf 1117004865827602476) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8117540287063797563540) (lf 1062937482385784844) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114783927))) (node (node (node (lf 40133315338247) (lf 3277077) (lf 40133315338247) (lf 40133315338247)) (node (lf 6715398561535624495238) (lf 10200907800) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12550791327) (lf 954865383906115642) (lf 12550791327) (lf 12550791327)) (node (lf 794719) (lf 882795697656070180) (lf 794719) (lf 794719))) (node (node (lf 43433863667727) (lf 3293509) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538124898317) (lf 900819985864507420) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107668971721) (lf 950352988990685192) (lf 128107668971721) (lf 128107668971721)) (node (lf 6912794663) (lf 6936768495413189017636) (lf 6912794663) (lf 6912794663))) (node (node (lf 12013756563) (lf 3187075) (lf 12013756563) (lf 12013756563)) (node (lf 97318457376912) (lf 1116979577328959518) (lf 97318457376912) (lf 97318457376912)) (node (lf 8191291231262545068174) (lf 936836692550746120) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203773452495)) (node (node (lf 12550660251) (lf 1597564) (lf 12550660251) (lf 12550660251)) (node (lf 4362526745) (lf 927837189072076846) (lf 4362526745) (lf 4362526745)) (node (lf 2023635) (lf 8707628891700623392780) (lf 2023635) (lf 2023635)) (lf 8523849851))))) (node (node (node (node (node (lf 548869) (lf 17114816747) (lf 548869) (lf 548869)) (node (lf 33537050976269) (lf 83572547584016) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362510377) (lf 11677958190) (lf 4362510377) (lf 4362510377)) (node (lf 2023575) (lf 6936777489418304241676) (lf 2023575) (lf 2023575))) (node (node (lf 79791760533807327459983364) (lf 3424537) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 7822230218754297856024) (lf 1384489) (lf 1384489)) (node (lf 17114259615) (lf 12483264570) (lf 17114259615) (lf 17114259615)) (node (lf 1827023) (lf 1098968479770247204) (lf 1827023) (lf 1827023))) (node (node (lf 96217938927759) (lf 3424585) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926672416805) (lf 12214255644) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560226109437932765320) (lf 950352989393338382) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577847527) (lf 8781451909986754379812) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190542357) (lf 3441021) (lf 46731190542357) (lf 46731190542357)) (node (lf 92484965266054652776169490) (lf 11274649640) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523156041) (lf 6493992579054663139336) (lf 44535523156041) (lf 44535523156041)) (lf 1076488969238724782))) (node (node (node (lf 1597579) (lf 17114816751) (lf 1597579) (lf 1597579)) (node (lf 10805829775) (lf 95667175669776) (lf 10805829775) (lf 10805829775)) (node (lf 11585104750433446215706) (lf 9150485879449511854132) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 15101272265) (lf 1098966279539032078) (lf 15101272265) (lf 15101272265))) (node (node (lf 7379382255801213173892) (lf 3227941) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 83571205734424) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 1008922871206674496) (lf 1663171) (lf 1663171)) (node (lf 942187) (lf 1044928582776586282) (lf 942187) (lf 942187))) (node (node (lf 26939175854093) (lf 3473749) (lf 26939175854093) (lf 26939175854093)) (node (lf 61026049810471) (lf 13422362652) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 1062972118612672548) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 7674692302657953431590) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 954862087049461892) (lf 819747502097350696) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7852171315) (lf 9150485872852442087464) (lf 7852171315) (lf 7852171315)) (node (lf 123709085573265) (lf 7674692286165279014920) (lf 123709085573265) (lf 123709085573265)) (lf 68727329169461))) (node (node (node (lf 10000343173) (lf 3227907) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 112159850332176) (lf 1368227) (lf 1368227)) (node (lf 35738222026797) (lf 9150422830154240180278) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810643) (lf 747685509006147604) (lf 1810643) (lf 1810643))) (node (node (lf 11476885643) (lf 3457327) (lf 11476885643) (lf 11476885643)) (node (lf 1044931881915957412) (lf 783713199668314140) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5302198343) (lf 139651399532616) (lf 5302198343) (lf 5302198343)) (node (lf 8929278100447367282850) (lf 1062947379332612146) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114908697059469) (lf 3473761) (lf 114908697059469) (lf 114908697059469)) (node (lf 11745452175) (lf 9150341752166807830558) (lf 11745452175) (lf 11745452175)) (node (lf 130306155323533) (lf 1062965522348212272) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 7231970450385677025328) (lf 15906726059) (lf 15906726059))) (node (node (lf 6715326495144419672198) (lf 13087719478) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 64324987297813) (lf 918833285130780716) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 720657313635139596) (lf 1728659) (lf 1728659)) (lf 2023543))) (node (node (node (lf 9597689991) (lf 3244301) (lf 9597689991) (lf 9597689991)) (node (lf 1026919682161262724) (lf 10200776728) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 95509714830349899919687708) (lf 1144014369366966326) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 8389402717) (lf 6936768486617095995412) (lf 8389402717) (lf 8389402717))) (node (node (lf 79174300680324) (lf 3506491) (lf 79174300680324) (lf 79174300680324)) (node (lf 1053944579064422562) (lf 927837185984806940) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99135754527527676485877828) (lf 9150593983432754987092) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 1099005863165591656) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844690577) (lf 3285391) (lf 114910844690577) (lf 114910844690577)) (node (lf 35737416572945) (lf 1144001175226941470) (lf 35737416572945) (lf 35737416572945)) (node (lf 100948774286038799349235726) (lf 7674485120582419595272) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906717900) (lf 8707800054874742849596) (lf 15906717900) (lf 15906717900))) (node (node (lf 972865490711134356) (lf 112163273277516) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 7986405415) (lf 16643981356) (lf 7986405415) (lf 7986405415)) (node (lf 680007) (lf 6936714439023520940044) (lf 680007) (lf 680007)) (lf 8121131113)))) (node (node (node (node (lf 548875) (lf 1144052310303654074) (lf 548875) (lf 548875)) (node (lf 10478164998020038606860) (lf 79169132396560) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8120606745) (lf 7822239241346715402292) (lf 8120606745) (lf 8120606745)) (node (lf 5973385289) (lf 8560136003903971360780) (lf 5973385289) (lf 5973385289))) (node (node (lf 79791760605869320014209028) (lf 3440925) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241189) (lf 100065759117336) (lf 57727112241189) (lf 57727112241189)) (node (lf 139650460467358) (lf 927851479636181056) (lf 139650460467358) (lf 139650460467358)) (node (lf 12986944728738600517712) (lf 846768000148668454) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 113810124955787) (lf 3391821) (lf 113810124955787) (lf 113810124955787)) (node (lf 33538124849165) (lf 12482723868) (lf 33538124849165) (lf 33538124849165)) (node (lf 1663051) (lf 116009483894820) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 8560136017098110894116) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840614172431630340) (lf 107212047613968) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816619602099) (lf 7379508369780556333096) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523123217) (lf 6494001586253917896712) (lf 44535523123217) (lf 44535523123217)) (lf 7852679219))) (node (node (node (lf 1089541) (lf 8523849825) (lf 1089541) (lf 1089541)) (node (lf 123705863954585) (lf 100065222246416) (lf 123705863954585) (lf 123705863954585)) (node (lf 16845873339) (lf 116560312827956) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 6936723447322287325198) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379454317793767399556) (lf 3162407) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 7046766601) (lf 112160387203096) (lf 7046766601) (lf 7046766601)) (node (lf 97926681079912863791333380) (lf 1117015860944044096) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 801737501433020464) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398543) (lf 3473751) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318524510375) (lf 954876376337989660) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344237589254090412032012) (lf 950356289807319082) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117020816129425576) (lf 9002857875967457067046) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 2080579607) (lf 13086752812) (lf 2080579607) (lf 2080579607)) (node (lf 29140480991253) (lf 123156577386536) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085524113) (lf 9002857859474782650376) (lf 123709085524113) (lf 123709085524113)) (lf 112434676557187076642734132))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 24741763391493) (lf 123154966773776) (lf 24741763391493) (lf 24741763391493)) (node (lf 68723570860085) (lf 1116992771199598646) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056415) (lf 846764700808478740) (lf 2056415) (lf 2056415))) (node (node (lf 15944059559947) (lf 3244337) (lf 15944059559947) (lf 15944059559947)) (node (lf 1044931881915941000) (lf 918821190502694940) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15503843527) (lf 123158993305676) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 1044938478381236284) (lf 7047258181) (lf 7047258181))) (node (node (lf 97317584773263) (lf 3195235) (lf 97317584773263) (lf 97317584773263)) (node (lf 16040452263) (lf 98966650126366) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629901) (lf 1062965523153518652) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250155) (lf 8781496952580097933360) (lf 16846250155) (lf 16846250155))) (node (node (lf 1677893641) (lf 116559171977280) (lf 1677893641) (lf 1677893641)) (node (lf 99517816152213) (lf 918834384642424876) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 765699906978791436) (lf 64327135043605) (lf 64327135043605)) (lf 8523800631))) (node (node (node (lf 10134610055) (lf 3375377) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120685952419553314) (lf 9150296712871999160344) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12685099188) (lf 1008908577555349562) (lf 12685099188) (lf 12685099188)) (node (lf 6241820701) (lf 8707709960891962720276) (lf 6241820701) (lf 6241820701))) (node (node (lf 112159649513604) (lf 3244349) (lf 112159649513604) (lf 112159649513604)) (node (lf 26941055131685) (lf 95665833492508) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 136354475212896) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 7674593222366639472676) (lf 16443547813) (lf 16443547813))) (node (node (lf 3422724115) (lf 3195253) (lf 3422724115) (lf 3422724115)) (node (lf 11215908654132681310224) (lf 116558836432926) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 131405666967755) (lf 738678308946083848) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826438324303) (lf 8781695117560772362300) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269787) (lf 14228676692) (lf 1269787) (lf 1269787)) (node (lf 12282290327) (lf 100067235512366) (lf 12282290327) (lf 12282290327)) (node (lf 974871) (lf 6494001588452941152268) (lf 974871) (lf 974871)) (lf 1121531563521933528)))) (node (node (node (node (lf 1204357) (lf 8389566525) (lf 1204357) (lf 1204357)) (node (lf 10551960965571011592206) (lf 711647910256951312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8120508441) (lf 837768491032854580) (lf 8120508441) (lf 8120508441)) (node (lf 6510288921) (lf 720657313769357326) (lf 6510288921) (lf 6510288921))) (node (node (lf 84122371432581) (lf 3359007) (lf 84122371432581) (lf 84122371432581)) (node (lf 2751782921) (lf 102264782405656) (lf 2751782921) (lf 2751782921)) (node (lf 4362575921) (lf 109959484866624) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976714764448) (lf 1062940782262845478) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 6420178585566483398790) (lf 3408207) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1433647) (lf 113254932676636) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 122606956314666) (lf 15772262603) (lf 15772262603)) (node (lf 13282196222757368004648) (lf 8707908128071660404772) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 117110136283283) (lf 13087473688) (lf 117110136283283) (lf 117110136283283)) (node (lf 8929061901273753084066) (lf 100066832859176) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53331750395921) (lf 6936741458422261956616) (lf 53331750395921) (lf 53331750395921)) (lf 16846315699))) (node (node (node (lf 4630585349) (lf 8389599329) (lf 4630585349) (lf 4630585349)) (node (lf 123156108132504) (lf 102264245534736) (lf 123156108132504) (lf 123156108132504)) (node (lf 12550824107) (lf 1008905280899776564) (lf 12550824107) (lf 12550824107)) (node (lf 761883) (lf 7674638246268285353998) (lf 761883) (lf 761883))) (node (node (lf 2885787659) (lf 3309863) (lf 2885787659) (lf 2885787659)) (node (lf 97318121824393) (lf 9150539907251877609496) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 17046683712) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 1044931881311469616) (lf 1925351) (lf 1925351))) (node (node (lf 44533509398537) (lf 3391835) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702695) (lf 116556554731548) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082885) (lf 950373881993625642) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 6936777505910978658346) (lf 1925227) (lf 1925227))) (node (node (lf 3691241495) (lf 13087653934) (lf 3691241495) (lf 3691241495)) (node (lf 4094074901) (lf 9372062974519473537064) (lf 4094074901) (lf 4094074901)) (node (lf 1008921229322158224) (lf 8707800026287440527368) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 136905641205941))) (node (node (node (lf 13221798021) (lf 3424519) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 1116971880747565072) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738221977629) (lf 113261912113206) (lf 35738221977629) (lf 35738221977629)) (node (lf 1728667) (lf 1062937482922655764) (lf 1728667) (lf 1728667))) (node (node (lf 42333143965709) (lf 3277107) (lf 42333143965709) (lf 42333143965709)) (node (lf 32438613270539) (lf 86869740339228) (lf 32438613270539) (lf 32438613270539)) (node (lf 57729259987013) (lf 1144026463994871884) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 936856485370658884) (lf 7315693605) (lf 7315693605))) (node (node (lf 97316510998665) (lf 3309929) (lf 97316510998665) (lf 97316510998665)) (node (lf 1450033) (lf 102265185058846) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 5239505895649074839560) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 8560136024794692288562) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84122774184073) (lf 1335360) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702859460773) (lf 524332) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705007206549) (lf 882793497290637324) (lf 134705007206549) (lf 134705007206549)) (lf 16712130743))) (node (node (node (lf 13356032135) (lf 3358995) (lf 13356032135) (lf 13356032135)) (node (lf 100617059377319) (lf 92369177608216) (lf 100617059377319) (lf 100617059377319)) (node (lf 12550856879) (lf 112162668904506) (lf 12550856879) (lf 12550856879)) (node (lf 15101305045) (lf 792723705108496420) (lf 15101305045) (lf 15101305045))) (node (node (lf 43432789811215) (lf 3195205) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538124898341) (lf 12080021532) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912455598217) (lf 139654620758136) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 6936741473815424745508) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013707411) (lf 3342709) (lf 12013707411) (lf 12013707411)) (node (lf 11879694504) (lf 136350046027806) (lf 11879694504) (lf 11879694504)) (node (lf 131405532717255) (lf 801728703729385480) (lf 131405532717255) (lf 131405532717255)) (lf 13503516619794991923246)) (node (node (lf 3959644179) (lf 123158389555296) (lf 3959644179) (lf 3959644179)) (node (lf 3691421721) (lf 112161863598126) (lf 3691421721) (lf 3691421721)) (node (lf 2023641) (lf 6567806579146423091212) (lf 2023641) (lf 2023641)) (lf 136905708339416)))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 1204359) (lf 1204359)) (node (lf 88521357615247) (lf 810727101253910544) (lf 88521357615247) (lf 88521357615247)) (node (lf 11511308769137906745368) (lf 12080119860) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 15101272277) (lf 792721504877281294) (lf 15101272277) (lf 15101272277))) (node (node (lf 110511187435657) (lf 3490079) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786647049) (lf 954846689523925016) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 954876376337989696) (lf 565315) (lf 565315)) (node (lf 876645) (lf 801734202898137130) (lf 876645) (lf 876645))) (node (node (lf 7600842271574581174406) (lf 3244369) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189316623) (lf 136347495432220) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 1004399484933111844) (lf 1679437) (lf 1679437)) (node (lf 13282196222757233557544) (lf 8560081975002093977638) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 810731505810817156) (lf 13087244316) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1482805) (lf 927833887450071080) (lf 1482805) (lf 1482805)) (node (lf 123709085573325) (lf 8560081958509419560968) (lf 123709085573325) (lf 123709085573325)) (lf 64329148440629))) (node (node (node (lf 2483200005) (lf 3162371) (lf 2483200005) (lf 2483200005)) (node (lf 319523) (lf 9664200720) (lf 319523) (lf 319523)) (node (lf 16845856939) (lf 1116991671956865076) (lf 16845856939) (lf 16845856939)) (node (lf 1007691) (lf 8560136005003482988558) (lf 1007691) (lf 1007691))) (node (node (lf 10403029131) (lf 3244331) (lf 10403029131) (lf 10403029131)) (node (lf 128104984289445) (lf 136349643374616) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412634141899923931268) (lf 116561655005256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 846774597218435122) (lf 1990891) (lf 1990891))) (node (node (lf 10035389090457605734408) (lf 3318163) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16040468655) (lf 1015836) (lf 16040468655) (lf 16040468655)) (node (lf 130305886871693) (lf 1098994318964588586) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960491) (lf 8560136020396645777450) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282175639) (lf 100066497396790) (lf 12282175639) (lf 12282175639)) (node (lf 7852171285) (lf 1116988373152940076) (lf 7852171285) (lf 7852171285)) (node (lf 679955) (lf 720654015100207116) (lf 679955) (lf 679955)) (lf 1117027414004367540))) (node (node (node (lf 2617319431) (lf 3227913) (lf 2617319431) (lf 2617319431)) (node (lf 810740302977712260) (lf 819738698689249304) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 68723570810909) (lf 136351656640566) (lf 68723570810909) (lf 68723570810909)) (node (lf 9224371956932425629850) (lf 9002749779680795328532) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81000834017446539126980612) (lf 3277113) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 360476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745221) (lf 13825441870) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 1044949473497514064) (lf 15906709733) (lf 15906709733))) (node (node (lf 114910844559501) (lf 3244397) (lf 114910844559501) (lf 114910844559501)) (node (lf 26941189333009) (lf 1008893184392560670) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535523139599) (lf 7674476113383164837896) (lf 44535523139599) (lf 44535523139599)) (node (lf 110016824868412175078228012) (lf 7674728343549600366652) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 119307280490633) (lf 136352529055808) (lf 119307280490633) (lf 119307280490633)) (node (lf 1098981675319459988) (lf 13825065004) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9003002018649834406036) (lf 1098966279404814348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577781943))) (node (node (node (lf 40133852274697) (lf 3293461) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707362447522) (lf 1116976278525018136) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17114292399) (lf 123157785346106) (lf 17114292399) (lf 17114292399)) (node (lf 778319) (lf 936838893184614436) (lf 778319) (lf 778319))) (node (node (lf 81605370723237347941498886) (lf 3342661) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 59927477723179) (lf 918834384642424860) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035209) (lf 846751502306869256) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 8560081973902582349860) (lf 16040927463) (lf 16040927463))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879645328) (lf 1144001175227432990) (lf 11879645328) (lf 11879645328)) (node (lf 8781650092566125297806) (lf 1044923083607834632) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203773452463)) (node (node (lf 12550627475) (lf 17046986878) (lf 12550627475) (lf 12550627475)) (node (lf 8120705079) (lf 116559910174766) (lf 8120705079) (lf 8120705079)) (node (lf 1728663) (lf 6936768482219049484300) (lf 1728663) (lf 1728663)) (lf 8389615675))))))
set_option maxRecDepth 524288 in
private def p31788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x53c08b487f88ce36ec3778d93047e156c6b6824510fe2f346cc82fd1abe013c1318267057e0f446da8da30dee05bc1f18423070e234c42288b1050e3f047bccf791acd3fb6468897d11b921fe22184671b763eec377887f17a736645e6c7470ec521fe2338dbb1b262f0c7bc83d11ace368c19283e308462eec5e6847717a5119e6c9855b1ada09147f68da310fe0f847e18da708ce36d415f86e51fb2098c6d8802f009e173c7f98d5e88cf3fb46d183e11f86369c40b84669ef30cf47bc4fc3848a0f247e144678fce1b3414c86f708ce1c5a7fcc4a300ae1bc425f4feb8b92173c6d888ed8946015c37884c088cf1f9c3668fed1b46156c6b6824512a62114476895d12de1ebc3d485c90b9e1a9c3c68db10946015c37884c304ce147c1e484670eb236da233cda707c215346af82071f76119c234842105fa0e746cc80251f9b1d1c175487f9b2621fc15f8db50dee1f9c143823f1f9a21044578fea9ef33de46be4ff78c4617827e6c6cd179521fe7ec8db10db23fdc6da87e70dee0a6460682990dee08fc137850d062e018c6b38fcd06f1213e427887e9fef156c6b68fd91b62173c0208fed1b460914372826304c2013c1e48d5f1b4e3fce1038ff29feb25f445d4ff39b4e1b6424f8fbb102e1f943d7897112e6212442588ef11f611a4259831505fa147c6db8d991fe31d1c3b24fed847e156c6b6816f0f1e0f8c1c588d1108225b47f68fd91b621b642e78fef8fca1eaa7f6c3e3047e1e3c2ad8d6d02de0e2c469884511620a1c15f8db50dee3fae286826f00c635f418b8d671ef3053c1bd455b848a014c2ad8db70dd6098c13382bf073e0f541e783db1b6a369c6d18dbb0d9a205c7bc4fe991622e0e4bf88d28ab7014c122855b1abe2e0c1cf83d5079e0f6c6d38da31b76206c121878f0da63de413186ad0d5e1b946da87e70f5225b442088af11a23f2c6c98fe9071210842118d9901820baa7f4c3e11fcf0cdc13f4fcb84860a641f18fe89ef31e3c1218fea9707156c6af8053048a099c12f86c90dca1bbc1588db51b262e0c6cc8dbb0fce0a1c7bc80e71f93056c6be4f798dee02f46b38c2b9f82303645788411797254438b4b83848a014c7bc825f0ab6357c06082e906e63e9a2adc75500a609140668bcb1b322e0c133825f0ab63f2c35886e50de21bbc15883151b6215546d3852b1f9236ec6da87e71856364c6d183e31fce30325c1cbcb1b32014c1cf83d5079e0f6c6d38da31b760c5440d82430f1e1b4c5c18fd91fd70a1c15882bf1b2636d41f187e70f5225b442088af11a23fa62868bcf80160e2a5c1cdbb1b4603343aa82451b6215542958b8304c60ac415f8d931b6a0f8c3f38bcf17ba3f9e3eb83f30bf21fd25c1c2450d5a1abc372825b1b6a2e0c14c8d93065e3f961408fe3803a0ba25e5c0b70602156c7f183d51b4d156e066875500a6091413386b10de21bbc6d88dbb0a562f2c6d38555178e0e9c6d1817708520e6a2aac55b0c9215525e5c81b07722f2a434c93f10d13f8e1cf873b04820f3c1ed8da31b76108c369881b0f1e0b8445d88bf10822124475896d11aa11943d483ff07113f8601e849f079e0f446b68dbb040e173c07084b310ce3f7e4bc88f89fbb1e4c1cd4fdb86620b9212ec0531ada013c6af802f002e005424f82450d5e1ac436486e50dd61bbc12e8db51b6e36ec29585cf096623d447c8841109222bc45d894d10ce3f6c6cc82410e7602dc18082e101c2108410384731b4d3f6e1748317066a0ccc1978db91ace364c39c86f500c608fc35582750f1e0f841cc8da29fb3091402b86f104c53f5e05b8d5f0176359c0a28fd5862e0dea7e9c95f1fa325e44534fcd829e35f27e5cfcb1f9a35b27e7c4311b4d3f361db83a5077e369c6d18dbb08621bbc3c9839b002e099a7e5c05304ce1ac43778dbb07720e9c6d38da31f9310c40bb839a9f8f1d341744fc58eba22ec4be895a9f8710a41ca8397002e1ac41334a219abe0d5c6b38169024e28823b3c7670d5e1daa7e0c24100c60c941384fbf90de3ef64c68896823f1b8c396411d823a007408f4fb796ee294407b8cdc997b32f47db8a470b0e292265eca451976162c65e4fbb8932369a7dcc82d107232da7dbc5950b1e332a7dac05f0dee09c27d9c0c50e8e0bb2484c96b12113ec66c98d9d0632366239ac6850c4e16bc34a47338e6a1ab43994faf86c22a027d6c6850b82187c3044d8d852a0a246c64fab8d0a18a434b4fa98d0a167c28a857c8b031a1c2c04fa78182039a7d2c74d0f0d3e8e21b839d0d7e0bb27d0c4411f3f203440586c68a1b1bdc13945078a1a17d42834f9d8946176437684c29f371d2c3a4865e9f3318bc0f44f978c5e07aa38fc98512451c7638f869d0e393e5633785d304163e4e492897b111d3e46446898512853e3e288852e9f1b189c34285a31f1219243494f8b8d0e132c28a859d0af9160626585809f13132c7c3c6850b4615f27c2c6850b5219e43494f8390121e5c1cd478b8e9a0bb23c4c78b0d6e1e227c0c63103d510d60f9844d084907b67c082eb086a197a0f1c1ed0bf2078a7c0c433018e0baa7bfc35105093086370872c98271a0c0f88f7c95232a446098c4f07ee3082548caa515220fd45454c1388120ff46094f7d836e08627bdc0bf0186197a7bcc6c30d5e014c1334f7782ee0e627bac23d04a9) (ReplayFast.packedGroup 6 0x357c027826707ae0f246dd8da3202e1dac28f854d1b621b644259012a03325bc4bf8952a02f17242e78db1202b128c261c54d0985404e24f86d90b9e12ca808c24500a60f54133476980b236741798bd28a931f9c38e453b8a9214ec32f455b908223441c5418d84ba01646ce8245031a3f646d8849f2026098c130802f009e014c6af8d6d05e60c341848d991b6e369c2ad874707ae368c6dd87690db2173c8085013831a3f646d8849f04ba01646ce86c90dd61bbc6db8dbb061a0bd41858d5f1b32369c027900301820f541e48d6d1b4603bc2e780412023147c42584b2911325f4468485590aa22224b8c84f12e906360c68dbb12e21b647ec8db0a01f357c6d38dbb04ba081c5c2c81708d125c65c28da7031a36ec40b8970971301cc304497192e22e225e3c4a3098525c65e38d5f00b236745c28da7092e06346dd825d00ae014c6d88d6d040e173c23488ef109225c43f287aea01b01dc304500b8dfe1cc2803c7e50f51401647d900192ce25ca5e3c04f171301646ce824504c61b946da82ab170d2e160c68dbb00b236741228d01178e0f546b69001009e098c7ec86e51b6236d42e782ab0fce2e147fb8b88a0032f1c1e48da307aa35b40c68dbb04ba357c01c8fd91b62127c36c85cf109612cc28f90010a5636dc3758ff0a003357c7ec8db1031a36ec36c8bc707aa35b401c849f0b9e09741e48da3109612cc0b7878f00b236741228d992002401c3758263002640144208879119625b40c781910f56035c20b841506d1401605b8bc707aa35b41e48da302de06346dd878f0486097412288bb11a20b7c1c5873f07c636e46c9870b069e0a02425c16f0f1e090c47a88fb1082212c468887d12e640141c55009880a1eaa803cdb11abe3f146db50058f5610140c74bc784ba3ff46d88b810dd636dc8018d5f0aaa14ac5e35003848a013c12f4fc58e76090405b852b1f892e061228260831b0914377818d1b4e0f5c1304a2180e20a0243dc97f1199119e18b80591b3a0914190831f1b72359c231c0c50f15063623386ef04ba01646ce82451fb2098413183db07a20054017804f1ada368c6af8207092e06346af8db100b23674122842105d60b943a383471b6e1554510418d848605bc23188eb11de210442488d110f614340c684011701119e377825d00b236741228d9904824004130826307b60f441eb804f1ada368c6d38d5f092e108c2334fc59f8a0b7a800cd9900b236747d8831b200201c46b350019b3201646ce8245062e3ec418e82810e1636e24b1c85312c53ffe4be88ae9ffb091402b86f104c928862958a209ff709143778260916721244594ff3809e099a12ec25d1b460e7c12283a5074e35b46dd80530dde099a7f2c4a500e615e438484d29f9f3f3c6cc425d84ba35b4122839f00a6099c35886ef1b7605dc1cd83b911ad3f8645d8fd79082232c1b54bcd8ec21d163a187450cbd235e2148da690ff0fa47d8486586d622bc4be88ca8ab7013c6af801500b236741228309061a369c6db843188623f321c7c2450dde1e4c1338017073109761db83bf1b4e36ec1cf824504b90166122855b1ada01641cf83a5076e0efc6d18da71b7609763778267002e10a47ee412192fe22f202cc55b1ada091409082b11fb236c412e838f179a366419b805904c6004c140827d0e0a0f841f48db51b461b3c0b788650846369c1eb8dbb0b9e1f9c3c788d7071521960908bcd1b320ac419b824500b2098c00982810e1636e439f827d07d2368c0278d5f016e0f841c7825d1fb236c42ad8d6d10ca14341eb88d51b4e212417e88bf05c101662ad8d6d0dde36ec09082b11fb21b942838feb1b6a1f9c36486ad179a36641c78db10082127c122827f050201640388d6701760fa46d1816f0f1e00443d5887f107d2f361588245065e3f5c13186ad0d5e3f921c7c2b104ba091412082431b32368c1978fd704c61ab4357827f071e2f327ebc013002a0a0435b82e8979b0cbc173425d9fb236c4122826104ba097a46bc7ab11a221fe4be896c90cb35b46dd85cf0db2010424f8da302de1e3c28688d1108221e447a896d0322063c25987ab01b6105c20a8b808a1b05bc1c3446d9096235a233c207016e0bf423182db1fea23aa090c4671b76364c11f855b1ada11b46db887f1b4e04846cc82ff0a1a00bc02780571abe36c42aa8207016e1b542958bc71fc203846d1886502de0f8c211884111a20e1a286c4671b7611b443f8da71b6e04846cc82ff0e761bbc6c9823f0ab635b4122826304ce0a1c15f83d11b6a368c37b816f07c6108c1c388d311aa211442488b1117e09bc7eb82e08243119c6dd846d10fe369c3778d93047e156c6b6824506622f341318267050e0afc1e88db51b4605bc1f18121016203140608d671abe018c01c850d1162211442188d300221aa41c541219ada368c0b786f7047e340468182e905ca1b043a8874d084210f46dc838711a62114458826f0a1a0cac02c8d67005a05fc30282290af604825e6cdb7009e015c6af8db10aaa14ac18a8bda90ff36dc377824507ae099c00a804f00ae357c6d885550a562f1c1808d99066210ac172446d88ce36ec3778d93047e156c6b6824510fe369c1eb826104ce11b414382bf00260054210842b085236d46cc8da30dee05bc1f1838711a62114458826f1f8235f418b8d67044e)) (q (ReplayFast.packedGroup 6 0x96c6d383d71b761f9c3f846a790a625da12dc0591b3a125c20d800f0d461a7c0c682b51b6a07b414380591b3a0dac46788490fd2255438b400f831a106c15a8db5001e1bd46dc87f91b4e1a9c42283d10f2a0fa4210846704b51fe65e9800f0d4a1a740c6841b056a36d42318d9904820a1c12e83c907aa0f5c6d18d6d1b7605bc3f387f908ce0f841c588d1108225444b68a1f0e391fe60c6841b056a36d41eb8dbb0fce003c37a8db903da1fc61a78bbf08d31fc42fb87f8801f23ac6d3841b00b236744d78da3001e119c1f0855b093a11a22adc4631b32090412e83d507ae35b46dd816f0f1e156c5c2400f883623ac6d389af1b4607b412e8bc9031a106c15a8db508c6366412081ed07aa0f5c6b68dbb0f1e1b345c288411176253416f800f0d552e160c6841b056a36d43f386cd050e09744a8896d0e36287e3d584d51fd526be1f48fc291d7063420d82b51b6a07b414380591b3a125c353884507a236ec36687e707d2119c1b58717119e234e4bc89548f2b106c1f48467031a0ad46da8dbb0fce07b4122834f0e162efc142801f073a1e543f844678836118c6cc80591b3a091423348458d4e01646ce84970886118c6cc8da30846096412dc18d00b2367424b84631b3209040f682871fc20b7212cc18d04b6096420d84631b3207b402c8d9d048a0c7418d8db91ace1c2c0388bd5135e3e84100c20103fe00b2353c0591b3a125c234c1ed04ba2f0a233c31d063636e46b3870b00e23dfa20dc46300b23ec46c98d99048207b40c6828704ba0b34372841b08ce368c1f1826f1162211445e88d308d2369c21183890d4e0b72234c4631b3209040f6825d048a40446b6816f07161a9c3c782df1b7602dc1eb8ff31abd119e0c68059059a1b942318fb103da09746ce8245170a119c24b8da707922ee41338353009e287a233c41b08ce118c02c8fb11b2636640f6818d050e09746ce8bbb1b4e2f0c12c83cf07a235b46dd8fd71b6e1cec40d8bc11082232c4758369201e11a27ebc18d00b20b343728b85179f1d043b14b859b7201646ce84631f6206345c281ed050e36646c9841b0e7e3f5c5e0c241115e22ec138800905bd2eee1e48bc2970b016424e8d9c8837364c37c8db9031a01642318fb103da097420d804f04b2287c1a98bb888371a940c68059059a1b942318fb11b263664120828704ba09141338b850836369c1e490111b4635b45e7816f00122f0220dcb85031a01646c986a308c63ec46cc824103da0a1c6ce849708360b7c004886504d9106e02c8d9d092e2e14122818d059a1b941338d9308c63ec46cc8241050e097445d88bd1082211446e88b1083609b40048bcf1b460f443f28dba970b118c02c8fb1031a0b3437286a31b261be46dc824504ce0f8c6d183c91b4e0f446dd8d99048207b45c2884111760b7c05d8d6706a62eea5c2c0591b3a09140c682cd0dca099c6c983e31b460f246d3849707a236ec7f48d6d08ce118c7d881ed050e232c4758369170a403e091820701ce357a233d01d08cd2e1602c8d9d092e07b412e8b8488cf01646ce90231b460054122818d059a1b9413383c91b4e125c23181ed050e119c45d884111d60f3c6b683d1204a364c6cc8fc11ace02f48074467a04a119c058846300b23ec46c98d99048207b40c6828705be1a8c39f8fc1204140968118da30162005423180591f62366412081ed04ba367412288af1162210442288eb12da22f416f869f0d4e1cec6db86eb04ce0f3c1e483d11ada369c6dd8497102e403c80b87aca04702c423180591f62364c6cc824103da097481188b1108a22f446982db05be108c353873b1b4e36dc37590111ada05bc1f1838aa04702c45e7846300b23ec48114bcf88c601647d88d931b3209040f6818d050e097435186a505be22f445f8845109222c446a83e3179e09b2811cd931b3209040c6828707c609ba459c8bf11663f02810cdb906a6359a80fc73f1b714076058846300b23ec46cc824103da1a8c16f88bb1082232c02c8d9d093a07b40c6828700b20dac6ce4fe9879e0f8c6d1446780b2118c7d8846697830e2c7f4826c9777205c5e0483f907e0042233c1ed00b2367424e8bba88c70634143825d00b236741228bd304b6407c24b8da7202210ac1eb83c91ada36ec6d1816f0f1e090c80e8d9308ce0f8c1c588d3108a22c4137826d0df2018c6dc8d670692118a80ec0591b3a407c24b8da7085607b4122834105ca0304062901d1abd407e0f68bd6a03b359c0b481271445287e6af81ed04ba01646ce8d6702d2049c50f4bd383da09745e44389847e0f8c1c44433862e018c21982709087210c008476b8dd61d8a3b4c2271af908a6114811685d708fc18b827100c60d1c6b341ed80b236740f686eb1b6e0c2c6d382f51b321abc122830d1abe030421582ea88671be41a48db883db07b46d380591b3a0c2c6db82f117a507b602c8d9d202235b4219802f007201046af8db10ed236dc17a81ed1b311da62a6876a83db09146808d03018207b40774433a02235b402c8d9d048a1da46db830d05ea357c6cc804f0182099c21980ee8a7b1d3c32f44338792368c1eb8dbb018209146808d030a7a173c219453d8a3e36dc36980c104ba09146808d031096404c219cdb103db152c29e81ed0e9e197c2198470a03725e44af4769a02235b412e82450ed2) (ReplayFast.packedGroup 6 0xb846d3800f1b1603c46ce829d2052156a170c00f1b1603c46ce829d076a119a16ec421001e362c0788d9d053a08f421b84291b32369c17783b508ce228c4be88bb05c236e418e873f05b90b860078d8b01e2367414e8da7076a36641778467114625f411e82e1062e0d3c16d8d9285c3003c6c58da7076a03c46ce8d9905de0a7423388a512fe254c451897d1176118c0788d9d001e362c6cc82ef049608f417082dd01763ec443f902688c7003c6c580f11b3a0a7439b869f0d461cec6db87630dce1b7c6dd8db508771f9c38b40f1801e362c07883b511ae4072078c00f1b1603c46af803b087608f42318421086e10a44d78d9904a202dc45188a712fa25e445d886711de23ac17087370e7636dc232851f01be048c1bd44659b4e25dc7dd846488c7092c2388da710a610ec23388a312fa22bc2318d99001e362c3af8d93117a3de23afc24b08e2369c429843b08ce228c4be88a512fe254c45784631b321d7c6dc88bb170a0fa47f38bba8ebf22ec5c2843b0496003c6c5823d0e7e2f047f58d931ace0fa47f38071050a36d437986d108d71fa438b44638876092c0078d8b047a0cc417282e7004a031435f874d073a2f0c6b38db907c2364c195806304d903c621d824b001e362c078901d1f863664231885305f6369c6db846b079a40a41e58dbb115635b449f803f11fa35f40ad80ed0a3e15348098db088c7092c0788fc31b32407421d800f1b16118c19b833d1b2622f46b34463849603c47e18d99203a10ec0078d8b08c636e43af80bd1ace22f46c983e90f29118e12580f11f86366480e843b001e362c2318d93117a3e8c6b34463849603c480e843b001e362c11e83e91fce1c2c6da82850da21fa400f8253108a0e744548d6d0d621e343c989671b7625cc3d487ab102a118c6db475f849603c47e18d990ebe369c80e843b001e362c11e87691ace3fac19488bf177225e445390288ed305143b4801301cd1da60a287689f8703047ed475f887603c480e8467114625f445d875f170b0cfc80f8b848ebf1d7c7d1c14506f51d7e3af8db7087603c480e8467114625f445d824b001e362c11e8d031ace02ec45e8d9307d23e8c7f58db90e160a143c3801f00ee0e742be86b10a7e1d923cac24b0f291d7e21d80f1203a119c451897d1176092c0078d8b047a1cec5c2875f003a02c405e8fc305bd2e160078d8b047a0c5c19e82df0176359a3afc75f170a1cec21d80f1203a119c451897d1176110c125800f1b1608f405d88bd05be364c19483e91fce36e45ddcdb50e160a1400f8fe88ebf1cec0078d8b0dae10ec078901d08ce229c4bc895f0ebd03c621d800f1b1608f42108437085236646d383b505ee119c45188a712fa25e445d895f11d603c46db86d70e760b8405880bb1ace2eec3afc51f0ebd2e165dd8d668877003c6c5828b170903c66818d01087610e42a780f09f87359c19483251b72364c3858fc2977705145dd80ea81e33f24076c0ed002a03c2817c6b70ec540b60d081c9083d40ae31881e88a771b7436b8db11b6e015429d8f9c8ab7003c6c5823d04a6094436d855b1b753f8e385874d1fc60a12814c00f1b1608f41e683cb1b7635b436d803f04ad409e3858d67204b01c41424853801e214c6c55023847a237446f897d12ce22bc454826f04da1a740008256a03b003c6c583bb077a35b47ee8dba9fcf092c1f4870505723f9a1f5c1bb07d6122a7eec24b1fb9405e37687bca01f1cfc5e04ff39b72359c7f5c73f065202ec16f4fe9801e362c6d383b504960e741ca879307be1fa44224fd786721c1415c8a209f9b206465a4467801e362c11e8466970b364c14382a51b6a1c147e648bd80c60c9411e88bd04e21a743518253170a3f5a45ec23d115e22c44be897f114622f4129869f1fad119e129846704a21b5c6dd84c31b6d21160bb824b001e362c1ce83950f1a1e4c1e58dbb1b4e1b6c42284669fbb05dc1e98fdc9faf02ec19282de97830c9c37c8bc09f9f1be43ba4fcd84960cdc1f4827e9f870fa41424fa38e6e003c6c5823d05be0c5c1f487f09eff19dc2ef4bd38c5a1cac3fa475f90321d7a5e1c24b07d20e747d186b9003a0a125dfc49f0a5612ca5ddc0130ed31da408b4b859fea228a50fc93f11f926be0078d8b05f20c3c7e749778ec21b9c40b8dba92ab3ffc45148eb801e362c11e8317067e407c16e454f8a7e153c32f48d18dee1c6a429c30f05ee0c446af8d991b6e21260608fcc88c7173c23148459152259c4b988170f51210624f85cf09611fe640f848c8fe3092c35b86bf050a007c1ce42d984960c5c16c8795803a009414286b907390b6618b824b0f2a0a1400f8071073a359c35f831b05b11e5618b86b70e160bb46dc831d1b3110c6125800f1b160c1417783071abe36646db80c10861156e0078d8b005e010c01f8db11ada17640bb81a689871b9c0078d8b005e010c01f803b1b6235b46af84a30bb2130a233c23d0db60f0c12944639b62014480b441b8166049c06e42db917622bc16e82db0d46002413842d985da366212ec6210c11096e14e8d9c84b31b8439841ed80aa17640d3418d80ee0a0a02cc0551f39003e0f6825d00b23674007849d1785003e00786a308c6366402c8d9d031a0b6423383e110fe368c2ad8da7092e09620c6c41b08c63664007873f1b72063415a8db503da))) (q (q (ReplayFast.packedGroup 6 0xb9234cc6850d311a5e34286968d2b1a1434a46938d0a1a4a140c247050109fe123827e84fb091c13e45e38b82178a2eec5c10bb917862e085e08a3b129c28e44bd894612f225fc4a3097d15f6343857c8d371a1434d44d3894a134a176c24905d90b9e12482e685d30924174457f8d0e15fa2bdc6870af5160e343858290571a244154d8b801e362a1cdc24b07350e76125839c8733092c1cc439584960e521cbc24b072d3dde1258f76a0b306fc7c0422b8d1608aa3ccc7d90f313f5e1238fd69f0b189c7c244cd899a182282bc2170c82159a82ac5150aad414e02280a48ed31f6c3b450518d0e132c304504f91ca226245dc68b117541362798608a0371f4c3fb48f9a03623e2825c67503e6115410650458f4e4112824c6e50e61411e0df81e89f77187433a8fbaa08b19d422f9028a08719e42cf8550a0831a0c0d78218a07f19bc0c3898a84c30914130490792f6241a2e9c5bb030e262c7c985d2912b23cc44a48d592f2235281ec7d70fed40ee2dd85d2a073035c1075037898e13aa81ac91510dd3f263398fc88fe319bc3f850338c621fca818c7f70e061822814c18b0fe1409e3e987f2a04b062c106484d802224fc4265021830208327bec6831ef9407e33980d7027e084c6dcc70f10e121d64798874922b263448a46438d0a08bc6dc46358c8618d410645db8b82176a80ec0d70b1604ea21dc5c10875403e2fc86070fe53fde1ae8bbc9fe73cac2948df0820306ec345822d045607ac0f38101032a025a464c8f31191231e4b588c69fd3061c10645df8b82177a7ddc5bb030e3eea7f3c19d032e00b27edc1f3089a06141064fc981ae082a7e3c5150cbd3f0e31281e69f771e842ea4fb18cea18743d088ee9f471a146dc4f9d8aea04727bfc09f1f2d025e04b809100593de631781e691cb26144724dbb8b7612ac2e84db98c561a5a495c98d125617c26dbc7d90fb61b1a48dc96b123510d61c184348bbf066c2ef4db58e0a1cc26d8cf7b0059368e3eb87f29b3b061422f820c9b3301fc0e942618dca098230ac6150b321a3a6c9c5c11efd228647988a09adb19e42d68694910f25ec4434d678faa1f4436348bd8be2220c4c6892a912f22f444b4d5f900e20143634d03809a067c01280ee8f33171440287989a0317047fb4bc386523d3a5e0c5c10cf6177a5ddc5c10bbd176e25a85da97731b7c3b14b85819a083a4d7c5c10bb5262e0f984490419260e10689778e1e22124b9c1f1035e1a7c10c40af835e21ea056c0ad002602ba492c7130fed1dfe3bd877f0d8d248e03f84e891fb1ecc3db86c691df061c3f8c5bb0fe123ae37087c2913f0e0c44f84351292239a46bc63103cd22f64c689408ebf18c43af48bb83f6040411548b3931a262a457c1250415229e0fa87ff0d0606dc1c1842511ca261444c8218911b132c285487f930a260a43dc68303ea0862433c4ed10a7248c4c28904909325ec49248459246261444247f99246261444c47f18baa1e56492897b111e08323b4c6ff10551d7e0df81e68e7f17043da8f9b0d8d1c3e4c2888c8e1b07c4609869f841a156e44b898d111515363e9853b8f72130e31187f288c7131c27442558086095221dc67b096a1772219c0c1068a3f1a218c70f0e1a1822175c74d0f090b86366843a831b091c387818c82fb1afc361817d07350b7602680ee85b71b7c39742d98dce1d8a12dc14501cd03c6078800f1b16096c078800f1b160cdc1458d9281e303c46d1800f1b1608f416c8d93066e0d041a7834d1b3a36646dc8d6705de3fac45f8979114e0b7216cc0f11b46003c6c582e11b320b646db82fb05d50b662188da705c2366418b800f1b1608f4238842105b20bbc6ce833d067e359c6dc80bb0e7e1be445982e285b310c46d38471085e10b421082e11b320c5c0788da3001e362c11e82d905b60ebc1d8897d1ada36ec451846309860952218c2e11b3203c46d1800f1b160ea417b82d885d70e8c16cc2e11b32003c6c582d9117a228c6b3897d06a6403c6dc42e1801e362c1248331069236746dc86f905d622bc4be88a305c20c1418183071abe369c6db842b10910b860788da3001e362c16ec3a305b3003c6c5823d04a2094c0178043007e00ec36b86db1b6235b46af8db71b7615347ce40f1801e362c11e80f11b3a0a7416e901d08620b84451897d115e0b646c9853b0ab636641a384331acd156e29d82d91b260b7480e843105c2228c4be800f1b1603c46ce829d201e22f4810453b801e362c0788d9d053a0b64162853b1f6212745c5453b8a76359c16c8d9305ba407421882e1114625f44b288af001e362c0788d9d053a092c11e80c505da1e2c39b8db906421be4137877507c21fe229dc2d91b260b7480e843105c2228c4be88af001e362c0788d9d053a092c11e831f117a018c6cc82710df236e43c580c11abe127429d42d985ba407421882e1114625f445d80f11b3a092c0078d8b047a340c1f482d90d3e1fc43ca855b05da359c6cc80bb1fd60b7c6dc873b0e1636dc142827f00ee0b3c3c386df0afa14543b0469f85ba407421882e1114625f445d800f1b1608f41a0834f069a3fcc6cc455b80e21194167827c886303c46ce800f1b160c0c2188da68a770b7480e800f1b1603c46ce829d060a049c170836908cf21ec45244658e0a4092231c00f1b163404681853a85c3) (ReplayFast.packedGroup 6 0x17e43028508a28325147ca48a7889e229a54dd0e3095d2a4e5498383153544fe38c8089227b21844ab513b818244e602280e8a26f14442b45135831229a2896c67922592b260d981af159144ce0229088a263189c2d7869aa0ff19fc263907ea25f07c4820512d8b5a1a6282bc4c720ad44ae07e9109a212085a833c66b0956419a84bc4c7212d4496892912d22563ccc1878df4a25b0bbc18283031bf144ae17b82f91bfd44968928efd1bc60bf47795125a24a37841848ef6a2530bbc18383031e81449e17b82fb1e99449617982f11bcd448e02991218dde099a878d0f11241425e03f9096a23f19ac2ea44fd89fa13c430447018e061c04304511d8cc6175288dc6eb04cd1256345868909294466255903aa1b712ac86d511783e619d422a820e9b7f36fc6b081311c3d44068808502a22b1c3c10749839306074a449c89311cd06a644b90fa834706a400b81a2a2271c1414251118e1e412a457c1af03e2184c0c3866f108a175449089291f7a22544578216a21f24b444550698c1e41a287cd0f91115443647f8010a217013c0735071a0e21c6a3b5c7470ed54426841856aa20f1924349510581820ba2881c06b20a544060258bc6a1ff24dc00850fd810204f287dc6630d1d43e67de909ea1ef1edc3918d5ea1eb1bfc37086c6a1e7357c41550f19f7a3df2877c1f5043543b60278266a1d71d0436350e986a21e1a873c72b0fed439607b8216a1c723fc45650e18efa1de436350d790561db486b856a83f700b4087c1fb021e08aa86fc1f1043143762698608a0cf17448338534a1b719ac7c790670ba143663ff892ca1af2474450821aa1ab222c7de89152143428410b50d38d721ef2868c6ed0975433e0de80a8a19b02f407350cb837e07aa864c4cb0af5431e0f8820ca18b024c0de902aa187014425e50c18c0e079a85fc6ed09812e165c28558a17b03dc10d50bb898e1592088c4c10dd2155a086c10d022200b285cc8970d1d42de04e81e2a16b1f4c41550b3813a07aa858c5f50c0a07a2857c7270d8d42b63788bc6a157028c7cc50a98c0e07aa853c1bb03d5428e85185d4a14b40ec851c71f12861a3a850c5ed0acd427e0fa8f7ca13b1d043b249798c3e25e284dc70f0415420606b9080a11713148454867895619ac433903aa133014425f5097835e03dc0e9888712cd425605e80ea908b21142ea50938c4e1a5a848c66d03121e9c2ea44ed8c361e6c2f184a90fce13b2847c6590ab142360668558a11701ec284508980ce029a843c0a7003e067a842c82b0eda08742b4908392362272840c6730e1e243c10586410a5d41fe2f8890909d541f645e81d2a0f7011c053507989da214e42985d092cf226c48c8966a0ef17b42745075808a03ac00e80a6a0e7131c2b350719266254a837c04b097941b637387f4a0d7145c32f5069895640ec29690679226249a832c22b03fa1232831c6ed097d41863aa881c8f8b14542bd47bf8f8a1ac43df505f8c521a6a233cf7508ce0dc282dc6410acd415e4958920a053189c3494ff78dc612fa422c84503a53f8e33b861f0d253f1602b86f104cd159628885649f6b0f3c15a83f29f2b19a482d4d9d935e2eec0ce84be9b1b1cac2344bbf8c061fda4c6c055097d261628a857c92ff18b439585090c061fd24bec6790d2525ee265850292f319dc34b4973808e012c2ee496f80da18224b5c4b7135d25a62968565122a243239fc7b10e7d259e33f905692cb19bc814495d8d0625ca477c66f11dd212e1d3884a92b316ec7ca494f8cea36724a6c3011f89185633e861486c70d8c7fb42558dba09524a4c6d5177d24fe1248fe2927b0a4c6c6450d84861432479c29b1f69086e341821a84db08fc136438b84860e2a1c6c24307190e1e121838684e308fc1384275847e09d2137c23f04dd0b7e12082de85c7090417144af893e12ba258c49f096112b624f84ac8967127c2594253847a094a2b3c67f0acd17562dd85d48ba316ec2e842178d06085a10ec6830439208e34088228adb19fc2b6456b8cfe15aa2b2c67f0ac915a633f856884af08f412b4251847a0942474c8f311d124be4a4892e90af252442b48939292224a423c979108d217e4bc885e926725fc499484392fe210a49dc97f12dd23de4bf88f6914b25fc452493992fe2572032c96b00c9244e4b5891290e725ac439485992f62162428c97b10a124064c28900921f2614487492d931a24b20b8c98d02e1238e4c688e291e323c44b4493791e2256247fc8f111fd132649f84c890db24fc4364861927e218246fc96711bd21f64b3887c8d5725f4355483f92fa20fa49ac97d12c921ae4be886a8d5725343554933929e1aaa322c93d0c8924c649c8644925f24ec322492d926a1912480c9370c8917c649785f090ef24cc2f84859925a17c242bc9310be1132648084c882e321dc0b8406590b20192428c85700c900464288010908f211c008505d8dee09ce11f827284331a0c10c505b8c2e1a3e33e868e8bb7188433d85da8ed31a243b44d6d8d0a35b281ec6312079404e020901288cb091c2324feb84823faa510c247144110ce12484329f6709247d9438f87a20e3a7c1c24b1f051e2e124878a84cf09141334265848a099225dc4a30975130625184c082ff171c0bf4263848a098a12fc24504bd0a0e1238282850b091c14242e58492)) (q (ReplayFast.packedGroup 6 0x5dc1cd427d84fa09fc03a8430a0c7187c6c99063215d12fe27b8973097d14d606482ec8a6314c43198534a4870b3c162870518413fde27a8ff6a48303dc2b3523f80ce02928f4c6ef23d148f672b81cf1b0148ee3768051178d48e63ff87fd191148de35886bf0ec148d62889084a1671a0c85952338dde0992918c10b0afd48be34384cb04b91286250915aa45b270c4e3802ca457085c07985828207132c081522980fe13b23d1c7a10f4630ba913c0f5043548961698426a447004c00a8116a443189c2d1888ca43f144407b8217243b420c2b3521b8fbe133c7d652199e0216fc79a4391894a170c304417f872206e40bf50c18bee430290bc24b048e0fca90ac5fd0b8a0e6c1f95209837e48240f551dd9e8e3d242928f4ca1b3142c28286e3178d214e03380450151139e2dd866b1201023e42984e6811b0234000808ea16707d486c43df837e42ca1eec3df07ba1e4c1ce5145837a02540f246958eae2d2232dc5a70d2a17d42fc857d0cb608aa88cc66b2231449e1509144a07319cc81c48678c1e219a863c16523b90e261d38388a147198c85145bf85de449a264c669218d05c62df817089431284264520b8d12482a6a4c6ed1a91440e15b9102a2db1c2c8b651678cf2459a8c3c075230d361e3a68d869b1f03046c74de580923792909c629204d4246309909084ab08f412a4949807a252249fc345127d42963068663214942be30f90aea2470f6c891425d8b8209722bbcfad0e1215dc3c349698a2225a2908c1fd0455483e11681bb03d622ec04b520d8a224622905c5c3094a18c43e98608a41317dc1f950438946129c82152078c3e19dc4d74d95894e1b0425286bb0b4e36542be52058cf21a5a8a1c7d31a89367e25186c50d6618942ee89af03361ef2407c80f0cbd365608587850af5361615e8262927b36146cf893d1de20a7c6ca4dfba2863e5a6f4cde91bf5480e1269165062245e221ec43d0cbd47e63ee91f89b3f36146cf8eff051a3c7a8b1c66322c643ea900c2bf23d547fe0f988eea3fb188c2ee51fb8c62170c25287d723f306fc30451f78376235a7c8cf951f223f6a0d4c1a904313c1e22b818b0cde1c3228dc51b07460e84789451b9e0e0ed47ad41038206146c2be51b5a13a1d843a1882aa15f19dc2ee4d498bb21302693c723215d23be30988ee8d4703143a686a29a4704ac8da4d1f9a46347c18183111a91347e68f830b1a4d405602886e9202947d6248827707e547ce3b88ca2a3df0b94173801523dd23ce3a986c6847f08fc479510382ae440a8f8c06b0149348e6a88d43060e348a8b8c04f22e147be3578262a3db030417251eb8dca47a6027826280f301e401651e7858a2e1a8f2c78f0719478e1988376a3c31b94160804904c5473e15d91cea3bf22ac43080848ecb1cc435b8764a3bb0b0c1bf51db99f220d467851d98ac229228ebc4ff015147563828282a3a701ac0338354a3a307cc7d8494d8daa25328e7c705239b01ac14150418e760b7a44bd041112e3e528e5c70b04fd4726038827c97e303dc5fc4a2597e203dc512475d8e721d728e3cd231a860a2469651c5808e02a28e1c06b05014706035827ca37f01ac8dec705050146ee0938370a373016c04451b7824a46d602d808492ab25548d351b38f1e1ea28d8c05f234546be3858280a35b017c13951ab81ea03e45b651458da21bd48a28252a3531bd438c51a780c60cac8d151a5996e32d44178cac90cb219413751a38df209c28d0c0c50f15467e4a090faa2f71ee48bd50fb8c1a43ea5d2c5251749467638c919b926e22e2510c70b1441466601d82509a8b18c43fb4d259a4a35141528d1e9a4b0a741558d24a32f03141a182e8a32b00d47ba519380ee01c42be51919fa61d72874c7410e1615d4874518f89ee3fe2351c34b05d11a7634e86a30eb94636044918b91fe218a6b6c62b046635b28c4c4c70b1a159a8c3c60710561c2c1a783ef050946163c98398a30701140a09094a30313ec371804b098145ee318819b178245ec2f050678c1e419a836c6df20d945fe6ff8efd06263d328bec7270fe90e263c78388a2f71f5c0df91058fea07a477ac04b0dc613ec25f4d8f809e03ba6c3c33505d136166c382a1052a0ab46c24d879b0e0a9c1478d8e9b0f3bd46c34ef98e9a44126f4cde91e1a0be47064de985fa0bdc6f44dfb9e7a37ec1878ef8a2cb45ec8b28df905f6379a8b2c30122c945ee7088f1105f23d028bcd17905fa0c3c77d51799bfa0bdc6f65177802a00940d051758026007c0d05173851e0a5477e51718dd6098a8b7c6cb0eb1428e30690a2a2db0d1413f41a98c1a06a28b5c44d12c945a606b813ea2cf167c349516586263bda88ad1151131458e7c8820ea2c30cd479c4f219e420bec7754f398e9a0b9a782c2fb1cad3bd614d8eea9c13083c6fbcdb90275379615e825e8c6f18dc6f282fb05f238226f2cf050602379231bcf391dea0c4c6fb4213804a069a104c2090c6e084a31dc63b10b1457e0289094a2bb0304074515b92ae1c628acc05300ae17728abc6af0f0d4556230820ea2a7227448d889b0d0603dc26388590c76159a84dd09b113145463de86ed0bb9453e00980e8a29b10c4142443b8c4210ea8a5c04d00a217728a4c6df0591446e027911aa28f02f408d51458e3224dc45644239d5e3ac42118e9ca287) (ReplayFast.packedGroup 6 0x43bc43d8427217600e4068816d01f63fac42688c29cd719dc4b990629cbf1b7c23448f38b861714329865511e50f1e36c83c69cb71b8c26049558a4a137425747df8c561a6a1e3c5cf108240143d743c58b9e210480287aa8787057c07643c191b61a9c1d9c8150f510ec60df862f0fbd0636382818d050601d430443af92aa095a1d6cdc70f5a374a1d5c01d002a02a21d4c3ab075e0ec41e183a91cd50eae1d683ab1e2a0ecc78143ab87560f1478443ad9cb639741d68e5e87630ebc73483b11ce10ebe1e383c1075e3d728bcc01d002a02928b2d16522f20c5417f8de0a62b05bc0c753138f1e0e2a436c0ff10da230a988c6d104ad4c3e1f19302a61b0a2c12b530ba2be460c2825309846244c210ec1b7043940a62d79028a52b08cc7d150cf922a3ef40f892948cb7169c32d497183ce433c0f147ad82de173c3c7818f12e21eb2953c18f254e12ca030c06101150d9e513836717e51d46009801f034e1d42983c17504054c1606282ec8e6b08c439a52e9859e0b1c0358284a5cf4b9c97453039ffe22248d686a507154c0636784e3011a462c25752ff8092099637282649d331dc474c42e5818a0b9297ec5c70b82069a922c3db24894bee02d8031024a022297cc6cb0dee139438c52f7826235e28bfc067014e005408d4e37a2fe38da97ac61b0bda073427545df8c4a177a979d2f31e120ed47ae52f387420e8c78a52f18cda117496c51518c4a19ec8a88bc0a5df09ac19647bd8f8647f43de52ed8166037a975c063063e09c2055c06b056602aa974ce7705563a028bfd2e922fe0c0c1828e10a2ff4ba4701830f22fd4ba61888313060e37fa71bd2e91c6e378c18a917e9c6f0c2c71b52e99e0237b41848f10a5cf0a741528eb6a5cb3a1c72285cf1cf94b8e21890dc8e9f1d3c17350a1830a25724bdc9151f7a42822cec59d12f540d6288858b01f215a481a901ca5c305d40cf52df8b824b7a917d051245e4b7e2e287c2a0cb08bc0dd9064a533166494c465b8212196c11886490c9a15f4302822aa5bb18f410b52db901220aa907c0310d9614ac8dfc4e3095d0e561ca8397003e1ae4142516ba37e0fca0fcc1f322d5040608081f9241d4b660c3895ca45706ac302922aa5af26fc96ac1bf0fae485a969d1810ab14b4639287211abd43f61b390fca54b349c3fb496b8f6a188c4b5465b8462196a88ec60d2239451630692a4a233183c88c48538282214a3a8c62f228914d63a88534a2a7163c8a950798c1e41e2422c613108949de93b85528ea7145c3a952c787a2467e3c987c2977f17d45df4bfb81ee03d45fd45918b224b1c8cf52cf8b0a428a966c80921694b2e15c837ca593020481b46eda302012c26086ed0fe94b1e2c892b0a58b10241fb8c50a5871bbc3e14e37861a379a406c7210fed12de89084b704cd202e405880d1a4e3e7c3ea87f49b8b37140988e36a583171c2e28398a57f1e0408552bd98ae03f45f752bb81fa0872417ccb7105e32d295ccce1105e337a95bd28f19254ad6626840117414ace3118bc0a56324547de80f720b7087410d85ed20b549661b08a2e8b4b03d492c41038b4a040a955d2ab19254abe0df91f4a55b024c82352ab8b3228fa04ac0951f31042e08585a1255314542bf52a790fa23ea952c6630ba14a8e1b28bd0a543164462b4fc780f607a2343c6871f8d12e625c85dc949703f4525453f8a8e14fc2bd529f91ee254a94ec1f5244d4a6e28a859d21914a6603f813ca52f01ec82352958a22428607b90a09b6317fc0de8db0a15317dc8545293830e1752014c0190052067a291c52309cd4a465dd85e30c423fe2947c58d19414a3617d8ea0a51700d436b8256a513014c0d34d4980aa3522943c38107e54a1637884c0a50723c445c417f832a05fa810d021177546c614991b0a5033ef443d527f8f0243225fec45b17f949f637486e7135d49ee02681a0a4f301ec81b52778dd21d8a4c2c5a11309413e8278426a4eb019c016527381ae12ac4ac41ff806a095a0bfc1ff02fd04460888552a4e3301c1b08a52a4df18cc1074099813206640f150c38a86430a5fec67301b6083a514cbfd01ee28a292ad255043549b61b0813c896f12dc2f1492f925e239a935c5150b42155a934c75717a142f60fa90bca4cf0354107526586760dda08bc071022d42ee2c390ba9f5f3ebc50342018402197a931c4b7240d498622b8b10a02f177480b8bbaa1ab03dc28890d5041d2e5649e8ad88827104c2058b94a4bf184433585d08fbf1f7c26644ef86ce2eba12ec689037e1f7412e84ef1f31497628884c70b0e03f42b350ab837e42aa929c62724a5496e3a8851c9f1f162c7c7525986c204ea2f3c0f70a2219c434181f50ffe086c2f388990bd22402706cf5f0a563832845c4a92115495e2c585669b2717f441547a58c3e364a3d1c7a50f4630ea910c6270996168c28249238b2a248a8a5c61f2296418a880c5a30996189c8809220a4ab3efc09d45e78d06179a90fc7dd1055179e28880f70b16487c10b85e712022262929c5a30d251cb636f872ca4a31444273435b98020d6c5f245818b4a16022b2c511122a24b42f38564a1a71ab486947a58f461e94675524f88620a0a407c6c50d82129c407524b817a492a926c2bd23d1492e0338116a493015c85652478a22131c498c85912614916029826484ff)))) (q (q (q (ReplayFast.packedGroup 6 0x270c4e381fd189a219c5cb82090c6a035c62a85db0c8a314c62b861b00fe163c26384e91206242c459885503a617bc240847d18c62fbc3b88822972f4844583486783fa313490384a90cee17043458a2f1386271c448891308c6315c3228c5510ce248e2c28fe290cf2c1c06b86730a5e143c32f880921b51a1e0328a8f098a132c629861b1245191633b85c124c619143438fa90e123e7a231c8911226223c4838065151e2c1c40f8c550bb6314c30d807f0b1e118a40fc67301ae3e3a405c6070f3628bc62c8c4d101631843d08c5f0cf231545838065151e061c630845d01ae082444788492232314c2088d8d172d202e3038c59189a1e6c517881f18be18a40328a8f0c262c1c0c3868b1386271c349858508221fcc2348b970bfa1f44389872b0e4e349c629807f10ce31542cf851718ae40dc482870f207e31140fe880b0cbd48a6104921188ba3182887c6810cde16ec0f9903f1002443a40fcc590f423182303d22918b228bc62d88c5103e31145838065151e061c33486170d1e251444389430e3e313411d92110356181c20a841118be4d8c5cb481f960e019454781870cd2185c347881f12854af60c0935689db13b40c081d30fce4bd2914d22918994a8e62a85db18a548a662d8a2f118a2c1c0328a8f0cd2185c3478945120e250c3879229188a12049b352298f362c1c0328a8f03e611244c59039030231542ed92b30cf6314c9148c5ea4ff3ef486f4065989a019486dd0db18c549a64188c62918b23142cc8c52a48318c408047df84661f7a86dc83118c13f3e0f190c109fe35127dfc6190f42436a704c7b90bbd23162cb92a11f16315240fd359160d16960c08fc880cb3134032937318b515fe37087010e61034603d902a80cb2c1c0688a2f00ca06ec1178481188a31843ef8fa30b0a193433c822b18aa122407980d724b237dc88b40d1960e01941178481188a07cc63087ff0fbe16146b68c550cb6315c288867f045e06ec94a89792262193462c8c530456139c26380f3122e159a032cb07138a27045a9937118b631347df8c45089201945178d6d046631543398c610ffe20e462f905f1f5625e489885850b4e192c62c8c5318ae42d42dd84c701a212ac3b6875712d101965a98fbf188a4dc462d862b160e01942c286930c9219e46308c5501ae162c2ca937518ae314c93f8bee80cb2c1c6268fbf188a11245a9937118b618ac0f880650b4a2fbc4be8c550ce6035c10790d51116315c7de8781043603cc883857e8b4b2c1c0f885a501ae4de2032cfbf00ca18fe18b848a80cb2c1c6268fbf188a11245a9937118b607c440f89c51382382406980d501ae033c62a85a90b3e314c62b84c701ee4ac4877888b11322274472891b0ad6490439e863f0c66109c212898b05be05bc45f88c5108e23c403e81b51f9e0192704c123160e31347df8c4508922d4c9b88c5b0c5607c463084710cea382407b8c5722ce3154076876724d238427dfd2a318c116969138fbf0b494a8e95e8b53189a4dc462d862b26c938265838bd12546035470450d583e2035c2c590d4a6cb2c1c22e8675145e07c49b28c5722ce315406b820f11163ef49b45365945e4d942c2858b26f31a4c33c8c54a6cb4d9451780f710122c1c0f887d3216a11fc86b876d17de4964263903518a64dde7c28c54a57b20245838b53189a4dc462d81f10466318441c8c5f0fa611fc3ef91310b0a169c6298c57257a131c86b5375a53a156c88b515581aa45529b9c83b18c14dc6630936f907631329b6c7b10f6a1dfa9b5c09d03d14da658381f108fe086c07a8beea6cf20d463153659072317a9b1c1d30baa01fc3cd8bd318a514763a5851ca6c320ec62d535f8c5a1fda9aec6e30fdd3d7635686ff1eb94d6e290881ca6b31c3c9abd04b18c14d56316850aa2bf150c8af53538aea1e22922c6ef248946fe36791bea6a3003400483e307161a941394c0d981a09c29a7c67b096a15427f6c3a71fd918ee44e891b11361a0c26380fd0c7615b29a6c0a31f2d4bbe1af92eea69706e40ca88d6a69332cc41b8cb48b6b16d42ed85b6a68f1ccc16181e2a68b06ec1155343a2a6085a9a0cc0506c2294292cd25917dd4cfe4fe883913f14cf66e881251ae94cee47f8863010d47e634491f892df06f44b75335a66a39da99cc3011de54cde356902ea66b3a7417c8dd083ff1b6c0ff5333848e09241aa47a38f4633d461c87a719d14cc60df81bb091536c60dc8db0a52f060494b532f8fae14ea996c89510ed0f7e315823307bd3ce623d874f1e7220aa995c15b028a08aa2dfd32b225216fc799532b9dfa3c4417a8ef6a653156c812532785460a5c7765325874e0ef47815323857e0982990c2bf0e6141e62ca84ab20f14426263858f01ee442298fc45703e2411481292818bca4a0444550258cde40927f2c6310fa606ec345822f1f46191c325864d0c1242d47f2822aa63b08bc3ef531b8c62439a7f6c41d1fda4c4a98cc0330d9a138c2e784b1262f4a7c38d52dd86421dda895c1bb045e4842802c61d0fd241fa7f5c75f20b2011c0d34f5d8f861fd278ac4c722553c260d381e891d31ffc22a81f30849230e69382c691431a0c48c891d10b2228496e487ba0d61b1a322c59f255105b603b828081f718a480d40d18a2219cc0f88683125a1914480888b114223a448b820f1316) (ReplayFast.packedGroup 6 0x404437286eb1109219e18088671d5a40443728844910b3ba43f38ee49107219c75482fd1da1219e18a83011d4121563f287e91dcd21163f38ea6903f207c6e782ef1b95207e18282f31ce9202e3b386868f234a7c38e46878c6a03b4310464587ae448231ac635061a0c0474e46359d520bcc75c46219ba2377417a8dce83f702747c0419581ee07c406a8365027621bc438897b0e1e49ba04cc83919ad024e0dd8099269a07ac0f385b3012606540fd4607888e48922f7c6270b46441c864459d922e226482d45978c5a1f5c873456b8dba12c487182548a6314c488c44b58cde061c224895c843f1f5c318903d04b21fca10bc1b70f9e4d0a0cbc4c70b1e15aa067c655216901960c3903a802331840678c61096a3134630819718b2087c325867918aa085c9348b0700ca2a3c0c38011216a44c482f876d18a6169c88c8c570a63248448a90ba842f2c1c0328a8f032e316463082170021087e630821f096b317c41c8c4c843f00440cb8c5918c201945478b070c521a5c10bc231189a4bc45a9419798c200440328a8f042e19dc8148fe30b5a3134418883918c6317c3e9821f0cee187c3dc920726ba3672067d36f18b500464e189c7145e065c2c280111fc6316c46285990b2e4a840678c5318aa1454265929b096a188421d867b269e167428285530dce1d0437f897300ce02f4363922d1fce1e440b9922e8023316410b8c61160e14c40328a8f0c260044583866f030e17544248987125222540cb8585145e18d4104881d019a035c3aa8c550cf23e142ab8c530a2a163c62b45b58cde4a4a298c45d1899065e6268065151e065c10fc4091821065e42a8c5f145e2c1c0cb8c5501ae313410b801100ca2a3c10f853118b2184c88f8929112a48a2298c21710aa317c31481970cee3f8c3dc8bbb135e0674411421f8c5201945478b070302061c62c86770f722eea0cbcc4d032e191462f41978c0e316410b867912d6187c8b38c570b8216d45178065151e3e14629807f0a62313434280111386271c2048c110a761ee423187d10fa61f542f7819d032e318c363821f021a3e6c5f7917f0ee236f2303ca2f00ca2a3c10b8f8518a601fc30d8c4d00222c1c33781872526211449385ed121213ac389841518be18a43fb8c610fa649a22dac065151e085c33c8c4d0d2e18a420a8c5e8a63085c0088a2f00ca2a3c5838b53046a22bc4bc8c5889a3035c33b861f2072223c44381d3030239ac8a58d5c88c71ee49594217a6e2316a078c01d01d100465838065151e28bc3cd801116a606bc0f885b501e201fc629846318b619a47ca894112863ef4387890f21ca085c62b80f3024a3e2c0d8820b041e315462c81810c4217842548c61103614c2231ca2f00ca2a3c078807f18a601ec2da801116a61e6c9bb8b0703e2019454780d708c631640c3861312b206c4254888b2442433c62b4463960e035c33981f100ca2a3c0d792070f4a12a40c090811f9222644488463042e244c62b80f30a5e143c7c440f18b6a2c1c0088b5303e2019454781af0f3628bc3038c5901e2315433980d709a2481c3d284a9030242047e48899120a22144488463042e074c4898c5701e6186c297868718a6143c7c344d1960e16d40088b5303e20194547889718b503c6517801116a616d43038c5900ca2a3c0d7879b160e176c629861b01e2074c0c087a510ce316c483914081e328bc0088b530b6a181c62c879b0bb62c1c0f88065151e06bc44188871f7a251487282171f2a315c07980f518b63ea42cf8bef0f4a134483d80f08c0f2c1c0f88065151e06bc33781870c26074c4418885110e3ef4387871f128a43940d88fc920763e5462b80cd18aa12a462d85150cf2167c2a945b5960e00445a981f100ca2a3c0d7879b145e16d43038c59030e184c0e98883110a3ef43878217025206c2303ca2f0f3616140678fe318b516d658381f100ca2a3c0d7807f026604b4629821711321c3c0d88c59019e176c62d8c550b4a1e920d8c66f030e082a069c72b26a90046626801118b21e6c63087a118be034c9b041ad8fa62f4a069d21324d1004630380f30f362c1c0328a8f145e202c62d86170b6a04540678f95128a252c6268907110e21d492c80110276035c62a40cf8b32165c95140118b921e6c5838065151e27144e0851f0bb6219c629818100fe04e40e980d3019e17b40d681b125ea004427486cd11fe12ca2dac065151e316c30b879b160e28bc4e289c118ae4a842da8f95128225144a58915120e221c43a88b30302207c62a85db0cf6314c03f9189098e40dc94c813903a613b4289856b05561b3437a871701a606b40d890fe903f01945478b071f2a252c43a8943121e250448a80d70a22207c92b920d027212a42628c5300f6188428248b380ca2a3c58392a11f2a251444389071286243c4a0891518ae185c3cd886718aa207c90684a918a618842f048678f36019454785db0cf64acc6298c5f00fe13b2405c80b172e3132405c79b240e1e940c084a90cee187c30380f3160e28bc40582091122118c4398c57022a313492c813b0b0a1a4a405ca2f160e03545e846078f36181c40585ef18be21566268645907231822f7ca2f0bde311490387a500aa12a433b861f0c8a118c62b91670d26208e7fb84688c8b2c1c95e87a48bdf1e940c0920709522c1c0328a8f145e)) (q (ReplayFast.packedGroup 6 0x212c74f43eb849e35cc0b98e750eaa18d474e86210616013c75083eb23d63f6412f8ea71d460f5427182ad1c92078c0e78a7287d705cc73a87550c6a18840278e9d06163a843228ead0da6093c6b9828707d640441ea86e50de23a9c75184e3096e287c4ab8548896f00dc27184b1237e172428f81a7004a0b721f5c28702e639d43aa86350c42013c74e830b1d42191475686d3049e35cc724803307d63a8c7fc92850a96172425b839f07923a7c0b7878f039e063c43c8881261e1a9c74487ab056a21121f5c033050e05cc73a87550c6a18840278e9d06163a843228ead0da6173c1f588ff10c6073c42589c51d3e138c1e48ea70dca43b21f5c03302e639d43aa86350c42013c74e830b1d42191475686d31082404c27187571d4e1b94133839f0792073c3d68e9e849f05cc73a87550092478475386cb049e18d474e862106163a843228ead07d60a1c1598e890dee1f9c38b89511ffe4bac70e84f3828243321f5c0490c8a3ab431a862123c23a9c7ec825f1d460e7c1e483d51d3e39243c780410b9e1f9c42583c52026136c28f8ea502b21a1a127c1731cea478475386cb00921d546f288b3057a1bbc3788ead1d46075c4418dcf07920f5448241d782ae2a3a0b9c30705f63a741898dcf02e635cc0ab80451a2e1d544c382f70a320e7c1f58005008600fc127897b1c920f641e580ed01ce270474f801d004a1e3c279894b0fce1bcc26a85db09f21c740d089510392075c0518fff11123fb47e583e1249e3a22379c01d0756029c15b81c91d1217661f18fec89e70b0c27d83aa87d714641cf830705f63a741898dcf02e635cc0ab80451a2e1b5c3aa898707d6392407680e7219a147c00e8e1d0bb23a9c16183ab22f2135428084ff09e622147c581d70e023a9450f8fdf1156247c9868e89239e0a048fc833b1d56158495c859a8bb31d5417b851905f60fac72483d913820f2c74f878f0626373c0b98d73008a0c1c74e815701ce0e7c36b82a50fce095c45188ad1ffe222449b8fcb1d120adc38e84d507550fae28c839f05f605cc6b983131b9e0c1c74e86d70eaa0bdc0c086f3114622b47ff8937118a252c15283eb09aa176438c43eb82ae011458383eb014e007407343eb856e3a2437b8157008a039c05f80bd1c3a018c82e827107c20f8c18b8e9f08520fac115848a960f055c0228a8f8756039a462c6d705f60c1c74e83131b9e05cc6b9824d0a320e7c37988ab143e055c02287550586231444289710c624d1a442c2fb02e635cc36b824d0eaa135427d84ff110a3a9429284ae918b0114056917909aa13ec07588850e67147c25746f382ae011412b930d050e0a947448ea7239e01ac88181bf015214040f345d98de61bdc37a8e891d5601ac15b85d786760a0228cc75508ea0bda0b9c2fb0626373c1838e9d0dae1d54126807b006a05cc44282a30e662314724804d151e3a944aa84dd143e176445580ed01ce095c0128519077a069c2a885d71d592a3e026815f01da039c28f8545004a069c0cf85c90c4a12cc0f589af143e06fc455918504ae0e8c74f4733849a0a8c3aa8173110a00d403d82fb0626373c1838e9d0dae0bdc1cf928b114622ac7ff8a1f12aa3a940af8959095e12cc8df84d50b923a9c5478e49009a0f641e580e7219a3a7c0128e1d0342016c854873305723a241f18fd504d91cce8198732951f0e7c8098ead0dc20f3474f816f261e3a24517c2b91b69256628f80ec8bb3048c0a2815f1c3a3a9402d918d12a905ce3aa82a3145e05cc0e7895882eb05bc8f241738eaa0bdc18382fb0626373c1518a2f00a200d403d8e9d0dae2d4c12b88a3115240040b98ead07b217620b9c88903922a3c1e58e9f0f1e2c1c2e481a1004a05ac0ba817301ce4c3c989838d26563a241f08421066e122a583c78f1fdd2a3e0e481a3033e17240b581771d3e1e3c8049312945f0bec1898dcf00a200d403d83071d3a1b5c3aa8b071c922a3c5a9825711562184517808496a70e7c2ec83bd1381176602885d91a92069c0d181b91f2d2c1e17d83131b9e0c1c74e86d7160e0e7c4624b0780a200d412b88ab10c228bc0428a8f8246014407690cd0a8638740968ea4945f016c70e825b817a096a4e2c08b011a016c09190cd1c3923160e783bb030201ec0f18a88910b25ec73e40b79ff6448c377912121da0a1c01780570092271431a88c526460ac45178ea91cae3b6c4428ee5247a3a5c12080b7093e1bdc02f808b10b63ffc41f91ad02de0f841c78ec6945f0c047248ea31d4e3a24271920f039e017c4e3c8ff10c6022a4e2c2871b8e18846ee8dd71ab24c8c15886d51bb6373427186f700be073c0458863126e1c62441c8831baa373c17f8ddc938739d474182ff1cf5270675682fb1dd1261e68a82fb1a3525ee76d82fb1d4525667828e4892973a9c17d8ee485ef0bdc188928c85ef3aa417b8ed0928b1bdc606490b8b921eaa482ce491d3e173c01e884b129123166c083011ae522ce0248d84915f1c6c89e808a90cf448c80883d50d921bac4334897a3361c6a433d3230062014c433825f050e0ac444883011dca3b6c4428e970dee017c38d895312ae23dc43084af01b20222448cea91d4e3a8c744920f09c61bdc98b48859dca138c76d486780a6219c44288830dd6098c15f88910fce3ab417e8ed491233a9c17e8ece910b) (ReplayFast.packedGroup 6 0x13c25086451d7a1f9c98c871b1c96254c1ea888080bb176c2908287096e1b54127830100ba0ac43c88dcd1c361c6c02780bd028a254c07588f70e6501760b985db0a421c5414386d5049e0c0439d82f50482372c70c8e73028a01c419c914700ba12bc030ca1f22b501762ae8dcb1c3202f46868d110daa127c28f852505ba39fc38c8e450aea25444a98957039e3a1449a86ab11ee218404680610ee612c4045813b0f96172c02e892b10dd176e14385bd0daa093c18081731f82176c4a9895711ee2184257851f0f9a1c5402d80890246210415880ed1b9521060768dcc8f9b0a1c12782f502e639dc745880b0566048c8dc8d748bb70a1c2ed4791856237343f3804f0c8a3a6a38ac6351ae20ac46b74635856e0af473945bd8daa4672290c2870a4213e4127830105ea05cc25084f3057a372c70c8569808a055c86644f39cee374470f804909e5148614386d5049e0c0439d82f5048205cc16a8325064e05c4250871912a623dc257851f0a4a14844058dd102b23ad2290c2bd1b9638640228157212912866b78d751ab235841c2c04f04b505c636a849f00be176c4a8895312ae3ffc355883f11ee21848d685bd12aa46fc258808b011206cc1c287cd0a42184c0c1813b10de21cc48a81710ad218e425085f08bb71b5438c44b78daa093c17a82ff02e61d544e188831d62013c25b8287057a0afc1588d791d9e3a3c01b84e300be1bdc27c83251c4202f40a280eb0a3e46fc47a8a1f11fe3ffc4ab8863235a1c6c202808a89f31bdc27186d5233a08fa25bc75502e6270c441804f049e0bfc17a8eb104be47ac8f48ecf096e393c76a839f0fce13e42ebc0410daa1bcc1e28a1f0d4a255c38a451985322eb225bc2ff05ea3ac48f48ed5009e098c35691eb1d9e097c1cf83cf1d7e12dc27cc4d509c6075c6bc44b78f1e1f9c17f82f51d621b541f58d79096e1c7438a82990dea3a3c769806b0bad12de3c787e70daa0ece4a9893b07650fae3f386d5006e0abc3c884af0eae1ea480c871c849f0fac75186d5049e13540b98e750eaa12dc2ed8ead0a3213e412f8b8100a601243728e491ae637ec75383bf055e073c53845198eaa05cc73a824f09aa0fac75186d5096e176c75688831d42013c8f583b91036098c12f8ea70d5a1f9c28c8e49079e3a7c3c787a912da25d47ff8889143e3f2c7448635095e001401b93131ae60f848e646358eaa0fac75188831d420c2c74e851f0a4a0f0c7524519a3d63a9c02085188bb702dc37784f904c6013c44144b787d63a8c12784d502e639d43aa8287096e3a841858e9d057a0ac46b98e89006e017c2ed80b722460f441cf89048bb705cc73a84b71d420c2c74e82bf1d4e0ac474486f707d63a8c15e8d73049e0a1c756897f0772221440d87e7187d12de14383eb1d461b5412784d502e639d43aa84f9096e02dc9918de505623ab47538d731d121f9c37b88910e364c646e789531c92013c44044b782e639d41f58ea30daa093c26a84f9050e1d5431a8621009e191475690ed0dca3a9c3f3871d12a623dc3798e49096e35cc05080a30d0e176c0d146f38082210227cc4f907aa010472443eb849e13540b98e750de2015c7ec8267050e0e7c1f58d7323c222cc1598ea71d3a3a2436586f706161c6475089510c8a0f247ff88891d5a3a7c3c78fca87d705cc73a80570de2099c1cf8fd9050e093c26a83eb1d5a448c32283d11c923a8474f8033039e0c2c0b78e9d05623a2402f88c487d705cc73a80570de23f64143824f09aa1d541f58e8905620ad431a8e9d1d4e188418587e71d421c7480889571c92218401981cf13890fae36981731cea015c3788267073e3f64143824f09aa017c1f58e490066073c045885b10c624dc2ec8e9f07923a841858e9d057e3a9c3f388d08bb305bc98743eb8da605cc73a8fd9050e015c3788267049e135480883cf1d423a7c18583e31d3a0afc75387e70dee225c82e424f82e639d43aa824f1ae60fac4228287057e0ac47538e890d961bdc3798ea30de2015c26082670b920e7c4338ead0fce176480883cf1d423a7c40d83e30f5e46b44a5cfff12d9176602b86f104ce219c75687e709823fe433d85df1c924acc0e78aad09ca3a942a1888307923a7c0b785d890cf0e7c02b86f1098217246a483d11c923a7c01981cf02de4c5498788788de70fac0b98e75108a0afc75382b11d121bdc1278d7300be1b2c1438755006e138c3798ea110ce0e7c4428ead22460f44482ce491d3e073c0b788c581164c3c42d4885873e138c36587e710364c6438d8e4912a60f3c49d91b31d3d219e3aa81731cea093c1f58845050e0afc75386cb05623a2437b86f31d4235cc27180b71d5a0ee43f38469184d1bce6b984e3006e12a427c80b71d5a1bcc3f3805310ce1c6c6e78953110323dc25b44f987aa0f5c7248ead09f22102422c3eb049e35cc0b98e750eaa3f6475186d5006e211475386e5264647ac13188831b9e014c1eb852b1c923ab427c9012908b093c6b981731cea3f6475184e3108a014c891825f1d5a0f54750881b055e2ea2422c24f1ae605cc73a8fd91d46138c01b86d50eaa392428c88831b9e483c27c8ffb1d5a1bce7248d7303c6073c1df8a8489f30f5c75685cf09f114667ec8ea30daa013c8f4825f1d5a0e7c2e7884111f6400427c8ea110361f9c3d744f98792))) (q (q (ReplayFast.packedGroup 6 0x37940ab8ee707aa0f2472a82751d8902de0b98d6f02e60174740824f05ea39dc1808dcb0586055c1bf405d896e1b54254849f049e0c0439d82f502e6017426a84e309b602dc12082d31cee372c6b78e7f02e2013407680e7219a151400e802501620eac70c80a7050e1c54192806303be1bdc13888b1024224cc171842106720f6423943399d0e26bc3c781a7079639e2169c05322460f541698dd11aea3ad40ac80ed01ce151400e8025014e069c0ef89ae85a70f5489180531bca35646be817103af03b40738545004a069c0cf80eb8c4a26ba05bc05d09c6135425b824f06020bd40b980b71c8a35a46e38e4b057a01246f2924d02ae02b4054897107923964860806b037a18c472687e71c8e0fcc14c83e3173102de02e84db09c6135425b84a9093e093c18082f502e6010405b8e771b9635bc0b8804501d6075c73c83cd1d0e4b941bc87e705a602b4054897100d618c428c8e7285a70c046e58d6f008a0bd473b82870e2a0e1437b86d51855075e0b78d6f008a090407390cd01620eac70c82870e2a018c37b884d116e3f0209fc8891ffe0a1c38a86f707c609bc169850c81d705cc1278301016e372c02e84e31ade011426d82f51cee05c402084d50e261b5425480eb0fd204fc1d28e790f26075c3df80ed0b9235bc28f9151096602b405388f5050e1c540338fff0dee3f0470c413f8602372c26d84e305ea39dc0b88d6f09aa1c4c39d813f0b921efc0ebc04501ce007405390c11a8904fe6e584e31ade011426d8e7702e2135c26f84d5027e075c056863112e104fe26d84e30daa12a46188a2d215e04fc61a8873128e1854333866522de23e425941d79cee372c0b884a903ae0ce48fe41d79cee1c5437b82871b9605c46b78d0d1a221c4c36a8a4d027e21d40eb8d4520ea1c5c28f895311ee12ca0ebc7c721821f5c43b8a870366303a075ce771b9605c43898e8725ca0faa05bc05d09b6138c36a84a9049e0c0417a875501d602dc0eb85cf07da37446ba8eb5200605643f3828705661a1c745851f0dee404c50f89570e2d0fb60eb87131bca35640b883eb8fce0efc1bc846918610de62f183398cf603b216aca8b1a022a1a0ebcebd1bca360a075c05d09c6135425b824f06020bd41eb80eb1d7a360c6ef82bd0092075a075c5cf096e0f241cf804100ba136c27184d50daa093c18080eb05aa35646ec8dd3057a059442580ad096607243ab83ac85ab1f9c2e7804f02e209d46bb82bd015202b44b8806b037a235c31285191d1909d62e780410daa08fe4258959096505c60ab815f1af903ae2e7804100ba136c27186d5049e0c0417a87551ba235d475a8eaf02b2212c343851f0965017625b824f06020bd40b9805d01d639dc6e8804f200619141cf83d51d7a05c472540eb80ba12dc127873b048203ac1bb8317047e013c80191e904c60e7c1ea83c90d5a0de42b482d505060ce437b806307d63b241f182990b7a09d21f5c6d5093e05c4726878f0fce0faa141c15700d6440c14180a9037e3de21f5c6f7053241c21bcc0eb096e017411f900307920f541cf91e907d60de46c143eb81d612dc02e823f20060f541cf91e906ee0c5c1f583ed06710fae02e833706ed08fe12784b700ba03ac1bb83170daa0c043aa83eb016e097c6f28ddf00a635646e386f311ea3ffc11f83371b990fb614d84f887d70e7c1ea83d71b8e05c46ef43798fce175c6b48e4d0f1e0faa19cce4702e23a6a16ace271c2e05c63f385d681d7017438984a9049e0c040b98dcb01d639cc0b8833706ea055c0af8d6f1cfe141c1578ba482e305cc0758e73066e147c127817300ba0c046e580eb1ce605c470c82d50246055c6b7803700b646fc47f8863055e022216ac05d06f105c60a2833906f103ae12783010e760bd412081730dee03ac1f68d6f053616f427c8fc105aa0c9c0b843ed82e6093c1808dcb02ae0c046e580450dee0a642de8fc1070b433470c40eb8dee05cc12783011b9612dc36a802f006e01046b78e4502ae03b407390cd0a3e009470c829907d9017625b86d5049e0c040b9828700ba00bc01b804101d61c5437b83851b9635bc722815701da039c866851f004a38641f6cfc1116222e447b8937095a1c6c2e487e7034e0f64743438581d61c5437b82870daa0c0417a82bd0c8a12846c18fc10fce225a075c2870daa0c0417a8e771aea191415984f31d7a3a2c3f386f7112e3f0202ec4b7049e0c0417a817300ba1a9437b80eb1cee3744745804f056619146ba8ebd07d60e7c1df83a721da392c75786b102ee3ddc1f681a7033e18940f540eb80ba1bdc35284b7049e0c040b986350e2a03ac1588dcd009e191474d83eb073e0efc1d390ed1c8e3a3435881771eee069c0cf8625219503ae0b9824f05ea1cec18084b700ba03ac37b871500b602ec35282870daa09046e58385095e25541e1c51f078639fa1c2c49f11ea23fc41f886302d6022c0e481cf1c8a01340cf839f07b20fac74340eb8dea1bdc14386d501d61c541c28dcb1c3239cc742814500e20ce48a3855d0aea39fc2928955143e3f7c4b08957123e1d6438e88370b350e1637b82b11b9a0e1470d40eb8dee1a9473b8dd11c3e13cc7458245009e02f403884a10c8a3af41f5839f077e0e9c8768e4b1d5e1acc0bb802c80bb0a1c25b86d5049e0c0417a81730bb6017473b8dd109e6) (ReplayFast.packedGroup 6 0x1994347424f80b6138c044913d0e3909061d3931283af10b4217854e82eb1d0416c417397e6300405bc83b180d00163aa8173016e270c002847480bb150c7fb400582e6093c18080b71b96017473e805105ea39dc3aa89c301d639fc0ba812302ae05146b78e1904ea00120b5c7e90e39021e3719098800b02ec02d873b010e3a1c13882831d0a00140b581d710b63fd41718317064a0904739416b852e05ac19d8e7283af00140428089039e075c7228e7307960e2473c4005873e00140198e450796479473c428381760ca42b0886d05c509060b581d70482022474088630fce24dc38e427181761cec46d846d126e23041718317064a39cc0b581d704821524740424185720dda0ebc4d509ca3a043718a2e82d70a1c1bb40878176016c1cf8241079a0f6473c8e4502de073c01981d7117e0b8c18b8329064a3a14739816b11b221844278085010e063c15784d50b92396c740416b80b60e1c1c683e10d52472c0b5828710b602120ebc8d5108e1aa41c6417582e6093c18080b71b96017473e80510eaa270c6898d0f01da039c2a582d282e31bdc14c8c2a827f0cec8d740b780ba093c18082f502e204fc7598dd7009e191476e92011db21f9c05b8ed702be05d472881d707923b040b7878f077e1b4c13883c1071509c61f18e9103bf0cdc158837483af013c3228edd02be05d472883bf24023b643f38de51af6078c0e78469151505d6027864507aa075a05bc2f51d660c046eb92011db2013c3228edd0da605d41ea825b2006379471182b11af63a4427280b682eb0bd475983011bae480476c804f0c8a3b743f386d31ca20efc0ef900304c60f243568ec10f1e05bc0ba8d7b05063a4437b829905a905d6157817483bf0c046eb804f0c8a3b7472883bf0b0a0bd475992011db20a1c15e82b11af6078c2838e9109ca073c54283c903bd04fe0b8824f06020bd40b986f100ae3f6480882670c8a0a1c1cf83c9027e374475e8e4b1d5e1b4c3c7816f04e23ad416b8eb705820ad46ba8e8b039e00cc2ec805f10b621e4045818f09aa172494242d782de1e3c36982870fce05d46ba82b31d161bdc16ac3e30e2e0e2c5c1895282eb1f9c272871d12a222240ba8275884211c2138c0570de2099c1cf8fd9050e150c7fb8ff9215a463c4058eb709aa17246ba81230fce1eac0e7808d10c225d209fc0570de2099c1e48fd9050e1914808830111660afc158813f04ea03ac6ac8ddb1bbe371c6e982711b9909d676f8ec31dc6362c7298e9304e30f8c3f381cf02de3fb209fcfd905620afc37888b300ae099c1e4839f050e1914808873b027e39547738ec51afe3a540e7803302de1b4c2ec805f07c6256c42d8879010a3fb4045818f0b2a1e843ac413f9fb20ac437888b300ae099c1e4839f050e191480883010d9604fc38a87911d363a34272871d0f1e0eca09fc6cb050e1bdc0ef8d691b0635dc3f3813f1795077e37b84e500be4be44a889571ffe218413983e3024239320b8c05d049e0bd417f875511063b2c75886f11fb222cc8768287057e0ac46bc8ecf1d1e1bdc02f80eb1d9a139497c895112ae3ffc430827307c63afc1e78e4f0243073c019808a81d7057c2a180ec816f1bdc14d871923363f0202ec0b700f6017425b824f06020bd40b980eb1cee372c74081211c8a078c0e781711ce60ae47eb8e1903be39fc0af837e83bf016c01b86d509ba2554096933a82e305c472281cf0602372c17a8e77006e1b54254849f00be0a5c0ef8e7f09ba271c4aa41df9c8a073c0af81df1cf209c474392e506f20efc54342718dc203b43c985450f79077e14b816f074a09c20b8ce450602372c17a8e77006e1b5424f839f02e20f343708e7902de077c47a89551cfe057c076851f095e13545178e73052e09c6120805f07c60dec18b826d11622e0c42182d7070d077e0b58e191fae39cc14b930e82e30c046e582f51cee12a4972817109524b94743839f1c8a073c1808dcb05ea39dc01b88fb11fe21f4431818f001609c40ef837884e3205455c412182e603ac12780b7096e11d41e583d91d0e0e7c17a8e770602372c026825b1c32016c0908d131a1e39e43c7827101da039c06182750a8a0b4e7bd842f08e109d602d80370daa12a43aa8e7f0aa2137409689550cf623fc0d088630392021a138c04d006e1b54091815f1cfe13744aa88fb11fe400443180870112072420b890b0341077e091815f010e137473f4171806e1b544aa83c3096505ae12080bb00b620fa090c0370daa127c120802502d6039c0a2815f1c3239fc05d805b221a2552075c0b7006e017425b86d5049e0c0417a81211d6e376c02786451dce05c480883d50d62400c14382b11d2a077c76283a707c603ac0d18d03033e172428f816b09664c0c47a40eb9d2a3b141f18ee7074e01ec2548dfb2412302c26e8edf02be03b40738545004a03ac0d341df885209fa0b8c04f0c8a3b9c01b807b095239540f181cf077e173c0b88ec50792215416a41718b9e1b540b84121816e00dc25b86d5049e0c0417a87550dca40440ef86211b8e4c8c0e7839f07ae0f246ef8dd30b9e0eb40b7812083bf1b9480880370daa013c8f590ed0c8a0afc1cf83c91c963af475781cf0b9e05c60b787ad02431d5c95340b780ba12dc127830105ea02dc0908d751ab248046bf4121a3c2012475b8ddb0c8a)) (q (ReplayFast.packedGroup 6 0x25866ca82188193032492d49598cf625aa4a9d0430431159633f856484bb066c12e49478bfe48524a0c66b20d1125624a828500ea403249dc7d50e0a35121d9c6ad0d721f5439183b30f8521163348844925707c48aa491f88b6499a486c0452199242e71b8282920b0114060815901cd23fe0e7808a84ab1b7454d8254827f01ac09f48fb86a2288247cc6d71ee902ee18d80bb208123d61fb8010897319ec25c48db8b6648142db48d991b20a2c14882991dfd236646c829d054a3c7a46cceeb05563bc246ac3e30021234636b919486970d2c8d0486d802209ac5d84219843221b44ed48c58f9222160db88591136304a421c58f212d21063e481b3125517764d783db0bb9124e71b8b86840b42ec48b890f0ce6144433f84ab0a62139c102852e8433276c10c849313991b06309866f11321c7c3d6929289272104249847b14011aee0f8821a892708644e6849308fe210a0cac45b0329124e462848b13f2231436086bb110a124a462c9db0432273442084811401230604f8f98912f06047e3489181fa086a442c8090f0e42d2440c585109f144442748798cd23fa243bc22d03763dfa436c83913f9086610c933f13b5041e083934490cf170c252862523f1159e2c38511098e42ec2b3832b06460ca478c4863a15e448c90342198432276a08dc35102352156141920322c90ee697983b92649211685c90de901f027404f87308f9b071c4e8421993fa08644cb85890d0a47ec0088589108a268c4f58855089610840158027040606dc3ff868503ea108425184a70b861f344cd89e521ca19d433c8899101e1c3c43f9117242603343cd90610ab121563ff81f50cfe144442a84e711323df242ac6710bce112c4f784a3215e19dc0c092950e1a263a427c6710b7612ac30790b3121a248429688150ba1211610c89970722210e5008841906227f23e6c9931ada27920fdc22d03f50e460dd920a843308641c8858993ea20ec4fe43918c520e44138c3fd002108664d18219107627d40e481c713de12d44cd42198392269410c81c7133e12d44f84219815e3ef44a081af13d627dc30b827113ce267c22484b50cd208644f890a10302118c4de42718b1209c23e5c8ef0f5b1e6c90941c78946006c01590af038e481a2b4c7b90ad11e4633b8d9e8ad318942b4477385824bfa17bc2f713850e463eb868b03860e4239dc1810ebd1cce30787a712c9193e32a864f0c111c5639c86d70eb63f4c8ca46d38f4212da358ca5516f603dc67046a988a2499a34ac6691f211a3e8ac82648d0f0574076466799ee199641c8cf88c6b014c1ea825e8c431bbc96345e3826a0dc2093c1271ab1178605e914f228d176e5718ae509562ba22ebc19b1f850a4e6c482931dd9172e1629113059d07ee0dd81fa8b7b246c85d459b8ae21e222b4c19b0bc115460cd84628a9f028c7c04385921a14ca141c385050620b45f44385870a2f9a10bc0f7042d152e8a988590c7a43921c2c38517ae20c45f445498c363662141c38505062f5a290c4050021141e2d387de89f34b8400a930689e719cc06b81f1222a3df21e0c49905a90e1656f8beb070a0f043148bdb0cf23e148b38fab0d2616142d68be90fa60f049098bd708ba2f645ef8a23098e13cc3d984f908e2202423f8481177a2d2407c81f121ad13e61e08a2317be484c31487d30fee1b845eb849d0a0e0dec27c4507936626c4242877f002242d41fd88071a4e2e1a27ccbbd01f238d4113811c89e70f045eb92130c521f4c3fb86e10d0a11d45e492df093a10241fa8a7d17a23f940df84851e72047428c8bbd06f60ce21c2cbeb17ae0f0431492130fa61fdc37084f317d226c44d984f90b4617bc7c687211fc6417c349877921c21a8c113864d11fa1e4c1c284751f4113e65eb83c109e62fa422e89b31362484c31487d30fee1b8428f8bd909f211d45e48507216a43843d8879321a22f84255818b1eaa39b41d191231e15141e1e089b3136218a43e987f7100e20146938407170d13e65ec83c109e626cc4d88bd717d2117428f8767242618a43e987f70dc21e6c33986850a9a1ecc8688be121c2183c25590b525b6174432586550cb2357c5ea847112423eac38081f31ec23ef4112922b0d2913ce28f84f309f2141a28cd00d25c5141e1e0921317d22f844bc8fe30f7216cc5e48233046229f416c8b4889f30f0490986290fa61fdc5eb872b170e2f843dc8407179113ce5ef83c1242618a43e987f70dc21c4c3cd867317ae17240478bd90e561c845c38be9136226cc6af90b50eda13cc3d9877f177a0ddc1b184f908f60fec00844f997ae2fa422e83c117aa11c40f988ef14fa3ac481a8233144513ce3e186bf0f0e11fc2448384811f183c2558587098e023a26fc0d726e912de0f888ee895b00640149062843307c4264855b0431128674a82a51ce511ce1eb8ffa88db25dc0e9442f808e421a1e0c3c117d10fb633481f121723df21f5c037237d0f0e04e823887832f9441d8bd6838f1ee40cf4023804600ac0e383908767188c3fb43ad8fa618b496887f68757183c2ea438da64e36421c2cbc915be2f545a4931f17c10de6387903886733c7471a83251e65033e34491cb019e09f2171c05509790b6633a845f21410b5e335907885ab19bc96c428385062fa2169c67321a90a0e41c8be684eb163c03f900484e3) (q (ReplayFast.packedGroup 6 0x34d428480b189c62e9a025c1c91a0a00bc69482470cae194c2e185c10b8e01ac05880dd1a6a012c01680cb0292422452684f7026a34da06ec6d11a0a00ec021829d060a09444558a1f0b8215ac25984db1a6e058c52680d715b902c60ed8d0b039607440e486d10076010c14e830504a222b449b88ab10d2228c4448475088600bc6948cfb0b72061c0c1841b1a0e0524058804b1a6a173c69f83cd1a62037469e86f5224e1c5c26b84ab080a1f8c07083870716215c05a880311ce109a06ec351044e488a058c03b00860a741828251115621a420d8d07005e34a403582470b86171c01690890162135406e80e1224e04d469e8d3709ee43a469a852b1a750b8669c826f8fd2127420f426da6221bd4456893708d5095669c85fd0be634fc3fa87e71725090619b828083db17040288e5b00ba1354071cd37026e0232021c39f07760ef41d18d0b1a7e34c40218d39054a064468285c703da090469a80e319f9064602692fc81c7273469d80431a72138c189825480871b8496f402f84d200bc1cf83b5074629c44a38d33085234c2017c28b0b8200bc455886100861b7436b86db0da234d469d8d3f1a7240548c08d0519fa00ec02f83950112021426a81cf1a92342a021c04301c604464d98d1481c70a2c0718d0503220f8c698824b008628b42e283e10b8e0e742148d3304d2093469782c506062e1a021c0e31a0a09b402181551a29010e145802f1a0e06441f18d310b8a0f842e3839d085234cc45288cd008634bc24b8303063e0daa021c28b005e044469a80431a0e0ebc69e833f06f509b6145802f022234d40218d0700c6038c68288ab10c2228c7ff8cfd04da09bc0958d151a5e292c1bd426f8516288446a808484db0a2c2e085c7024628840428d0b039249ea0c8c0e31a0a00bc0888d35008622ac43088a311123ffc1458269049a06441a9826f19fa017c8d6826d0df234f41ba8d07063e34bc1bd812302be0b821baccfd1a6a0e241ba837b1a5d0dd61ab82c5097a0dd47ce44bd99fa34d42fd85f31a6e141426e813714350e26091814705c3022426e8d3684df0d4c1708d2f071209bc13686a50016018c1c58d071a62092c5164389863e341c4b58375844e34521a9c31704de09b437c80631a7a0d4c68342e182ae0b0c1ba8317067e09bc37c8d3c832309a42fe85ff1a721bdc82e91ad04de018c67e83171a0e28b40a09217134e0dec16340e3851600bc4518fff111222ac0888d350086038c11e88a910fa0644187849917ad09062e085c7008e0f4c0d34193808e4bf20c8cd331a2a01ec24f8a1f19f617142dc85c703b6342c170842904820e7469f83e12026173c0fb80d70a4e064c0c881cb03a2002c139905d0dfa1bec2f8890909d61bca170c2690bfa17fc1f98d3107c64d440b7850d109a0e2c21080630d4a341c13782270c7d09062e285c708520f341cd41f78b82404c2e78527149a058c69b41db8b82171c02381da81c700bc0888d35008622ac43088691152400445188891ffe0a2c1348cfb0b72170467e805f072a288404280891a16072430d81cd09b23454071844303460f641e58d3f1a620f8c120878f071209cc0fb86fb10ae239c21387ff200d038e67e84dd1a6e0e54021824d0b8234cc18791e702ce26cc5268d0709564bb205ccd370b82037407180b3017214ac4a08d0702a22932088c8ab10c21b2468284bd115a24dc14585c102221c6467e918109ee34e485f86f705c234fa38cc03b051617042e3805f072a28840428d0b039206821cac125072912f6145804b00aa33f4685805f039e28844bf83958262341c68a89b31a5d04463648d0500760a2c69b81110096015467e8d0b00be04cc51041119a6e341445689371156218432985c10c8e0e5469c86f70e32135408884bc872b17048c08e5b19fa135402f83948d9322b449b88ab10c20a2c2e080510d9234e48c08e5b19fa135401a805f011623fc46ac1c91446342a364c5c100a21bdc38c871709aa1f9c85f8d3e805f00bc14582690b8217f42ff86c90dba1b5c36d8d351a7634fc80a8d0523320c3c69992df079a0fcc46a8d30805f4c340178035007e33f46858a291a2929c61cf83a3258234c2525c9b3067e341c8d38d3c945b01142e185c7017a49d2514c5c10b8e076e0ed81a0944717042e3927a94430a3401a83bb039e477c98647778df2469c941877693f3176442d49f785e2384217ec2fd13ee37d417f8dfe93ef0c541808f3285fb380c79a82fd1e9927c64f88305061a0bcc77d49f193e237b41778dfc93e30bd41838de093df3fe492289ae93d70ac41f949e78c1e17424e6c6e725bd1e1635686af0f09271e3078dba938b33dc4e1c83119e9223631780a3111920a61fa80108c07180c414857a938307c492a49bd90722cf24d9c14f067a0dea4d8cc39183e20e461d443f8916487c24842558a56095221ec43f08790e560998088827f0adc09f434d87d20d341ca49a5949e0d84600481f903e4cd24c7ca2901ea292a2bac4bb21a24d7208dc0bd028e15d4038811a878f01041e34987806e4c0212ac04304a925fe01891b6811f19ac04748438c36210a2b5c0430ad50196309806492f7187c73549778fba3ce24aac6d512a9251e2e3894681770bd405d49758e822ee24b8c14722bd25ae0a0924a8b6b184c2da46f38db21bca055c0490155) (ReplayFast.packedGroup 6 0xe842e285c7073634c405c8d05019633f40048d1d009e022469782a901c2099405940e19a66032c0048d1d223634ec06f82b51a520f8c40c8c1481bf33f40448d2f0012347488d8d3b061634e401d8bc501bb17042fd85f30a12142c2a19248819702246978d330012347488d8d3b0616013c1228773145a34e468383a1092e0aac06582b31a521bdc18f83e310c9032e0448d2f1a720aac0048d1d2466095205cc5c50b8e0e6c6988d330012347405c8cfd0092097c1598d2907c60e8469981931a16081c57840b98b8a171c1cd8d311a660e8405ac07b1a66002468e85ff0be602d468581e9040e073c52e40b58b82171c94440b39a7201ec0048d1d0bf617cc7fe8d350a12138c5c7408b89aa23b2044c08919fa002468e86570caa17fc2f9808b2246342c059847323d23fec6998d0507a2081c22081e9039e296c530844714c502ce0448cfd0012347404591231a1600cc14382b1057e34a469c805f0dee02cc69a84e311fe216c7ff827307c20f8c1c78d308167017c0048d1d2246342c01985c111da3f1426a839f07a223fc4fc8d30811702240048d1d0b8217ec2fe85f31a7e02cc058828705620afc6948d390fea1b343f3808b249223b4378850b202215042a18d331a76341418a8282811734e437b8cfd00be002468e85fb0be634d4284803709c61c6c4a889571ffe2184139808b07ee0f8c61383cf1a6102c60048d1d00a634fc67e85fb0bfa17cc7ec82631a6a1b9469c87f50a121f9c15780b08167022467e8d0b0066002468e85c10bfe17cc0e781e901660a1c15882bf1a5234e402f86f70d9a1f9c98c8d3511da135445740b3811233f40e780091a3a17047ec8d350b9e2ad2044c0091a3a0af432b86550bfa17cc04492451a7e22cc6f291e10c6a1bac1e78d390fea34cc69d84410fce206c6458283088e32e2044cd0b0012347415e85c10bfa17cc45991e11fb21ab43778d391a6a34fc3fa85cf0fce2eb414c8d29066e470a025c6f725d5010e19091b0805f1bfc017403b8b820222017c5c50b861b7c875400b892e2f5a004c00b1a5e00246998303050500360e4826e801700246998499005e34a40058d3d027e33f438582470b8a170c2fd85fd0be600343a086c70dbe1b9c3748d391a7e1fd469a85090fce138c64a400d801234ec7e68d328017003401d876d001600bc69486550bfa17cc415804323861c1469c87f7054a1fa45db40438eda19542fe882b19fa0a8c5d9403b808600bc6948287056e0ae467e8d39006a1b44136400d80160024699802f1a521264006803b0e0a0ae48e18cfd05462e2c3b88b9e807717f42f98d390fee1fa48f98bf4801b1db432985fb0222160a005c02f066e34a2004cd15001200bc69483370012002c0ad837a801700240218d050076002c67e82a3001a34e498888ab10c2012c68581cf12fe02ca025cd3919fa012c059c1111a0d012e2e085c725f625fc27181c91a6a01540d0400d801633f41518d050076002423a8043005e34a42e0870505723f5c683805b016600344bf81c9039e342c8ba8240801b08f442d885d114a095c0ff86a11a7e20fc1e683d91a6205bc685400b801200bc6948d1502c20adc1bf40099a2a34bc14e8043005e34a42e08009001601ac0ed804502aa342c01f800d060e03b469d851f0a8e405469b8d350dba095c4558a1f095e135426d80a9057634e2006c1db1a1600fc0178d29053a010c12888ad126e003402580cb1a71012e14e816a801b076c685803f00860a7412888a911be00bc694806b008a055426a80a9014e0aec0e482e080170024697829d008609342e08cfd001a002c69c82cf0096022626a84e309ca34d48618d36809700d4021829d04a222ac430802f1a52449c0258d3d11f6341a006c0350b820c1c69d9015001a34d469b86dd09ba095c4558a1f10c212bc025851f1a0e050c076400b99fa00d414e8043005e34a412385c30b8e09444558a1f10c2002c0258d0700e202f4016804d1a1602240e780e28113170c2e3824700e202f4016804d1a161c140068d3b0dae25c408d8d3511e612c437085cf1a7d012e02d812b0111002e67e803500860a7412888ab10c211d40178d290b8213540058d0b07b2288c0268d3f0392396c69a84dd1a6e003469d804b1a7a046c6918d068097205438a400b99fa00d4021829d04a222ac430802f1a521c1412385ff0be606040e781e903da34d426e8d37001604ac683811b1a7a003469d88f30dc21c5440a8d3e801b151c343400b89ba34dc0ae8a04801334bc14e8475008600bc69485c11a0a00ec1828251114622ac452888910d22184466804b01ba33f409880e109aa002c69a86e31cb612ec02a851f1a16037c0e780090109002e0178d290e0a00ec02182511156218450f88691152400443e88a3111211d436e800d039e0214004800b01be12ac0c7400d89ba13542218cfb0b72342c05c83d9079634fc698878f001a1eac4a487e10e5a34ea006c4d909c2173425580df0012003405a8085262608340e683e52659038609892fb011a022468381cf0016342c1ec83cb1a7e34c498983e107fa119418b836881bb34bc682830501970aec5c3404b9a0a00ec0218d2f053a0c1412888a911be34e41378d391a5e0a7423a824d0b82171c2fd85fd0be607240258cfd059e073c68583d9034234fc3fa80550fce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf64188b40807717142e190f480670b1c46c8b86801b19546c9400b8e160d3c14240098012347400691e100123474005800d009634fc02080331a6a00ec682803d1a721b3c044805307aa0f246858d310b9e212c0fb8d148113002468e800b009634fc69c87e7011234bc2f985fd0fea00ec68280331a6a194c32386eb1a761564186852b17b9014e0048d1d001a0124133404b8b8a17042fe85f30dde0f5c0294041801234742e285c10bfa17cc020804b1a7e1bbc029c7f70f81012e0198d35001a34540ed8d0b0b9e1e6c0208d390b8217f42f987f500950106006800b0076341468a81db1a1600cc69a803d1a721b3c0048d1d0b8217f42f983d7079234fc3fa8d310b9e1f9c425901301b22f8a01dcd39006634d436780091a3a0034024800b0c8a34fc02983d5079200ec6858d310246173c020823e80a7002468e800d0092002c3228d3f006634d469c85c10bfa17cc0c88d0b0fea173c025c3bf0fce30c201dc0091a3a0034024800b0c8a34fc69c80331a6a1b3c2e0839f07aa0f246858d310fce173c020878f149a0f140ac84db1a6d00ce69c80091a3a0034024800b011234bc12285c10bfa17fc2f988ed0de213dc69b803b145a43b413186451a0e0f2415980a11a7e1fd40978032807717040048d1d11da003427b8d370de234e4024800b011234bc2fe85ff0be6341409a8fc504c619141e482b3014234fc3fa80339a620fcc69487e707c628c2017c52b130d003667e800b001234742ff85f30066342c0f481cf001a34e4017804b1a0a013c06e803b0c8a2a141df8d3e8097003467e80091a3a002c0198d0b039e17cc2ff81e9011234bc2e085fb0262012c92488ed0a1616ac503404b811234bc67e8131005e003469c80091a3a002c0198d0b039e17cc2ff81e9055217ec69a8509130e138c2958a851a760efc4e68d3e805f003469c8cfd0012347400580331a16073c2f985ff03d2022469785c10bf617f41eb8d3f0fea1f9c55b85cf1a6a29fc92488ed01ba142c6828541061a34ea006ccfd0012347400580331a16073c2f985ff03d2022469782a90b820034682802f056a29d402583d71a7e173c7ec8d34809700241308d1c806717042e3805307aa069a017cd2900be00c40448d2f02620aa400581cf010a216c01780331a620e942ec40338b8a171c214839a805f022469782a90016002468e839f07921764698400d801234743728cfd011234bc154800b0bfa17fc2f9804f23d6099c80882b5073e0f2468581e91a520fcc6988033039e176402f83e310b6237453d808506ca1062005c0091a3a02cc00683db1a7e1f9400580b1009634cc141845108a62d0a005cd330162012c141845300123474059800d07b634fc00585c1016a405469a86d9093e0f3c698878f04860e7c12285c50b8617f42f987e10fea349c3d482b5005e1cdc4b68d291a7a1be435540b59a6602240718d2e8163002468e80b3001a0f6c0058d33011234bc8b880b11a760c2c05a404b8096002468e80b3001a0f3c69886550cae11042fe85ff01720ad47da8d2907c6312205cc2871a66022469780091a3a02cc006849707b634fc1e78d310f1e002c027839f0b82171c69c86cd0fce1ea435388e12059012e0048d1d016600341ed80de801b34cc0448d2f092e34cc07080091a3a02cc5eb84531a16195c32a85ff0be6003469c91e119fa07a40e780cb02362a52006c00b0b8202246978d3317ae0c2c69d90150bf617cc3898111001a140c2a38766801b02e414380891a5e002468e8245001628b468382b31a52012c45a88df116223dc2e08d3301662f5c1858d3b202a34d41cf813f09b634dc0ac8547001a41d209fc00b0b8202246978d33001234740598bd7061634ec80a8d3501c2114c68586570caa31a4379811b88820f4469f41118e26342c0048d1d0bfe17cc67e81e901ba073c01d8a9c817302e4070cd33011234bc071800b001234748b880b31a66022469785fd0bfe125c07083d11a6204441598d2907e60f8c62841119a1634cc0448d2f092e17fc2f98cfd03d2073c55340e19a66022469784970016170480a8d35001234748b88d0b0bfe17cc69f80e10b9e1b6454f81e9050e002c059839f011234bc0048d1d048a28b48f082b31a0e34e469487e70096252c3d740e19a7e002c0448d2f0012347412285c10bfa17cc0e78cfd1a2a28b40aa8d0701c234d4476918109ee34e43fa8d370fce04bc52b40e19a7e34cc0448d2f01c2038e69d830b050503860448d2f00123474122800b039e33f45168d071a2a05542e085cf149a04bc69b81c901660e7c2a391e120ea34e426a87e7078d037e69f80cb902e34ca05ccd33001234740059171103234ea05ac0891a5e002468e91e1170e0aac69c400b9a0a02246978d330612002a059c0091a3a17042e392891a66171c2e286550cae02cc220839907c20fa469480b51a0a022469784971a160edc1038af4816b022469784970522002468e8245223634ec18580b50ee628b469c8d070dee0c7c43240b58012347402780891a5e125c2e085c719fa02d40d28d0b039e0edc54140b58b82171c2ff85f31e1102ce2e285c7073602cc05c8d051a6234cc0048d1d0bfa17fc1d083f3016a33f402482b304bd02e66988d33001234742fe85ff009e032c1f983a101be0ad413240b38b8a171c1cd8d311a66) (ReplayFast.packedGroup 6 0x307a125c18b030a2a7a121c2f917ad068600d81a102f6090c9a48cae848720dc65641a183ba05ec120801b0c96090c3158643252a1a4c4d8824b0b52167c22a81f3100a202432a864b0d122d8464988a70e66004465487dd037e0682125cc9916c228fc45380d700224dd42428bf2848726c400d8aa3081e32ca0d0c519034209fc1f9424180362024638423f8c46081e0c987b50fdd07de243823683bb006c58e41d1914e00420e1c7810bdd07060c48b18833f17e40fb900e83271b8c37089ae83231974325862309861fdc37f873e831f07cc339856511163f6a0bdc01b1969038e1d68cc4805719a430a401b803630ec00d864b01c600ac41d8643186500ae00d8b4f1012006c01580e301722bdc41d80111826226444e887318661c3c0f88805100e192c31592950d2616144d88a2b137226ec3e990391852459c7c28c2d184a03dc87e81911721038e015801b00220ff4544402b8056006c4d8402b8056202400d846f0ff6192c2438485049a08d411b86290d26169c2d6815117da02e45a78af718322a246168c290d0602bc33a81f101fa144444c8d09120100ae00d864b1f5620ec61940238862125200dc80901c6063c0e887d3100a201c32a86890036092c1cb8f83005605ec24382370326077431487010d8d006e071818f03a220a400d848703b9006e00d8829101211bc071818f03a21f4c40288070caa192c3448023034600a431184c30d8e1fdc1d98701248a07040e18485033e08dc11a8015009a1a4c17681670291008e3e98805100e192c01183a90f86101c20486230fee265440288071a4e29da011c2450d8e008c1d981a6804711a4807870507e5006e011818f03a2201432586b30056006c251819f0f7a484c41d89f483ff1f4c314921303ef1b843fb41dd8fa608dc0c986e1242507461268828831f008c0c78b3d03a220241df83a7034a32120e8c0231076063c071845903a21efc0ee8b3d07ea07dc4458fbd048607b41198b7714a200440f8821b01ea121460241d18046063c0e881dd83ba2a442438b7683bb2cf416c8abe83a32024237802308b2209c7b981ff104a063c07188050c961a2459e8675047e07740d081d083bb07c46aa8d530ff619540c0827f03ba0754386820d0772193c4458407093a3ef4471892d1ea2086c39e82070ac6109c19487771e5e01dc21882b1048108fe41d88050c96094411f81a084a3339c1178b70847f209441d8459100a202413f81d507720fd4203849d047e3d420ffc825004620ec0c780e308b2202423788050b921e9c3df81ff167a062c738827f03aa0ee41fa8407093a3d44103931f047f08fc121c487045e317211fcb5513d62d1a103cc4713d62e720ffc5c9034639c40c5913483ef19d440288090c9606840c0820d209607c4623848716b10696825889311d1063e41c802281c7008c071818f090e192c41d883915223e8c1fa8c5c831f008c41c880908de008c07181ff031e116441d8b75034a29bc4bc81a303ed063e22c883b0cea20143fd864b107207c416c88271da6081c98f88a7047e2af46738c5d034212140c08c03041a222c7de88e3031e43ba11fc1a512f22ada103c8091902069454c41ff81c626f401140e38046081c071864b1f5607fc41d8ad3114e2c14126840914c907fe40481fe81c7192c7d58023047e2024011846f01c5081e011883b0c963eac121820705b2229c0088abb049b1a2496a80dfa3f6037a121c83b0c963eac4048c7e847f121c404883b07ea310a06ec0dd1e51081e011880908de081c071c809100a121c1cb845901c5081e011864b1f5620ec5b941ff90762c320fbc1851c9d07b641d883919dd076e30f901683a311643df87a31ce220e459e818b19d1073638484d283971ed43d241a18c4a405a08dc02b0036128c0cf91fc819740a411a40238396046c40480cb08de2014242802308122a4c1cb8ebe80472024237816b023606840e58827090a1f4c40288070cba19543258689046e08d40c9862924261a4c01186e102ce05742d681510f862f349998d270d1e242a0e5c1a10c621f4c08d8407090a0fd43fb89c91736201440384851a4e0fd44e541a79ffa1bbc3de41a1823605ac59f88090ff606840d38c8b090a319444f8c12834f046c24283f9002106963258fa28343102c5be411b980e209c08d41938fee351431482368323349c6a2411b901211bc065816b093a046c4038191260a06844d98ed31d420c9c74782b1069a064a0d0cf4f1e660c9c78e834d1e8a0e9c1d283a31ea2399c8918efc83232024237880703223d3c71a832905ce3cca0c9ce7b07463afa0c8c809091611bc0c98e4303223d0c0c182b107d2146a0c9c809091611bc4038193034238bc19382e71c61068615883e91c560e8c71d41939012122c194832b03223c6c15883e91dee0e8c79b41919012201c173411b87ea101c204811b135a26ac5cd80df14f1063e194842683070c941948f2c82d7121c4144149a24a0a0a09fc6eb229104c62df82828237101c2098bb4822349dc3b340e39d7e0e0c00840e186560c9c71d93051e6d037e40288070caa1a240df8631207a0eb46938701043d03761538eec8197111493040b988ba112c57940b58c62368a059c233216d02c63ff81f3125e109a044c22702a208e2029c34305c9012e65b8cb5105a32ca020c8331385)) (q (ReplayFast.packedGroup 6 0x3f431d83e7065912ee2448b7308fe31fc25d8c33097b4c7c67844bb89122dcc23f8c7f089207c418b89f313ea18c43e9866f19e21ffc24287f30fee00443cd87b70f66304c1a6877f113220ac387871f10fe4b44107881d198225344f344b188ae02e2257c64d0455111605a879b02f5104e998817b030207a440783798ed21954380417b83e219bc10692810fe1008e0bd84450826281c1bc8faf1502008c11a8a6d1f56417c0f880f50cf2161492a80d7155d008e2098379140e120424384af155e19e47d58227044a008c56044af890e00442408a97089207cc31487d30cde40e444783fb1092484c3fb8a770f361cac4e38aaa80473ebc0088a971502281c4cb89950c521f4c34491671f0a2acc55580f909421db44158655100e201401192a515020df453b826b1c59128607c8197122e247447288c911d20f8c19643798826281c23f8485152e00440f98449091208d45368fab1efa19e444c8379155d104e2498412892f1174643446b83e61f2a222c46b088a124c41d83c116f1111624983c116e505ee0bd8497090218a4118865b2612119434d8fab0b0a192c85a876d088a2a5c5598aab15822abc3ff8204888b3eac32590b50eda061c2228c7918ea14c463b449987b2484a24bc17b092610d42498aba892b1afc3c3449387fa11462438010821304244c2417b82f61144314846516d618a423283c1155d1146228801107fa11aa228c45108e7107c5b9445188f61144235c4351575114625a841908a111962d6897c88a34bc4678444788ae117461b417b882629b42098435157618a40f8845102f62a5c4ca8ac1132e4c7c3ff8a8908b62acc2d386930c96111c85a445b9122114e184889882f7104c22881f10d0610d455d866f0b762a042428a97158200443ff8c1311320c244808ab30a1e1e040bd445183e211ec0088c1311321c3c5fe8282888f1df43bc88fd242510d641d8ac08827104c20f8b73086a2d5c222c1f308921f2a21ac47b04e1107e41d8b7888270ff4209841b88f60042209c4b50826106641d8c86882744bc25a92f10d82320a125c78102f6196485a411388ae092a087c10f022600b2207d1691b7240e21fcc0f9032d0fbe22483ee87e307cc224820e87df117463e43e988b60a0a065c0cb21250f866548ce9107233aa078c01301e10e1606b86730a22433c1c243d18b461a6a1e7c7d320da46d21e4d0f9222d0f1e07b84c70b1e435a1e2c74f21690efe34592d523f64902172c80f05c90ef65b7929d17fd0ee60f986a8876f1a3410a84c904721cea1dac6e50dde1fd21cdc58304310c56675883b19510c461d1839a861f0c3c1888f0f062a37aa188c3110626383a187ce151e2e0c3c7b643a98ece124a1d3c0c908790e961f783f10a310e8e7fc85dc873745644f7923325210796315822f037607921ccc019004218c431680a681730e6405c8af90892306a125ca8d08ba29720e0c24b0382298a1cccc171846115457a43979b9239bc1808e62872b1934220438f80be1bdc89f438b9e860c8c718424f806e093a1c4c4a5094e15ec10c4387850616fc1c3838905e20c2c77d43899e020bfc77943878b7e44a4188921885e70bcc14143839ace1fda1bacaff15fa2c040478b0286d319ac4e343658f3607e2184c67f24a10bf617e83b7074a3d1217ece6707423992179c2fd06ca0c2417989f686130d947a083091bf90d96185830d05ea37e21abc31f1e350d4e139828285df00141a982ef1d710d4e0028ea885df0bbc741427393e209cc1a9831326710d4e6f182fb1be90d46318879b1b450096012801701cd084e00a8212869b07d4827909e860b1bbc87643038956164c852417986ae04dc0958dc4803f007c0bc90dc85f31f4c9af42e589420a641458e8085c31e243c29100812b06f404a42b780361da2153c71f0b6909fe339870c84e727c47808f3505f2380a137c51907e509b6903898d0f49098e11791f684c33e4c88c4255800a377475482f91d0509463118608848319ec82a42298dca4c82103c60903ef01bc11441dd8dca0afc39741d18c5a14120d3c0b717e5069622a91d083431eec5dd417b8b4e48c208dd0cd0026451a070c88b0bca49fa06fc1f30d3e4a72014d1111131006e0d080290036038496b80df1899038608d8251034200a431887d3101211bc0ee817b0482115440288070caa1a241f08383072e06940dd882709123d6c0118f2301c205ca0d2c17b0482094400d88a716c1064692281a6823709440d0802902f6090400d864b0c86275c5b081d101bf1a2406f40dd81ba3642014c25100362a8c0d087d303ba05ec12081f30036192c4a78029111e2124848823f195100a600d81dd02f609540d280291896121c16c8b5e805305ec0ee824103e6253c44788492122006c22a880908de09540d2818500522014403864b0342046c36387d30cb21a2434a85851952188c3fb83ad03221c0c2bd92b68237274c08d8617208a2742014c9bf005207dc72741a58342202423781dd02f6090422a81f3003620144038261030a253c44788492122069413187cd24261f0c10386c7048a00a473483a31cb9081e3258fab0d7a081c132c2d916c1098e0ff81a0834b0e040d2426180362a8a12fc511125e10d212ac25100360fdc5514207900a201c32586230fa6081c36386550d12089481842518036) (ReplayFast.packedGroup 6 0x4ec0fc824d03e21f4c00d882b0eda18c43378c131e0e226444e8bed0e3e231c07a92ef17224c6c9098c250f360f1c4e38c2d22ce30a2126c1f10fa6006c415847f090a1e040088f07183230b422482d3078e30a47c28c2483f31f4c09d80e3169e0fd4008840708f602d45a28b570f364c6c0fc860f16d104ee1a680e30c6219bc90981ff0f6604ec0f884bd09420fb412684d922ce130c81c888b1f7a489c4db89b521c113663e986310fee038c25e866f069a04ec250824d0dfe0fb40f88787100e1d043a5848b2662136426d888b1f7a489c5f886ba89b707c43e99039041a31dc6698bf71996060494e83c72056226465d88e5263623a48e1928689b307c4318867912fa161426b888b1f7a4ac49138bf889af19bc2e4820d041e060406692d32055128623d84a10021130e4f289e321c112860f884a0897b04ec0f8834d0cde121425dc0110943304c24cc8990e1e247c14143e78c1e0f948a9435b8eda0edc3c089e913c644247c289e082771f4c31887f70e26484c3d9879b03fe0d3407189a113462de422e813b16ae07cc1ad8b4d049a4cc41b0876d21c22db48d5903516d63e144be8b690b0a183c0cb87f112320604483927920550d6e07189a313421f4c31887f724261ecc0ff84850efe004485a88071a4e0fec5a2413b934626843d9879b0fa619bc404847f25b61da45a6876d21c223f41b08b6d0e821d2c07c903516d619e47c2897d16d2161409d434d8b92038c3e9834d003620ac3b6835b0022121405a81ff0f360f9c50c8a2b08ae03821adc35b1ada08cc28391310932304c783889d185230b42de8c2489332d3c5b58b6d16d2062c298434d8b92038c31887d30cde040490981ff0fee28644c8899314a61e6c3d981f108ba0d345138499146e093499887ff02f61bfc870818111fa292481587410e96224422d91811132291c38786791709126607181011432294c90987b30fa618c44c881ff13260d3451381f10f3619bc23d92db00221db48708c13036e292444c871f07f6287498d8a45138e3c540b58a46869b11740f892130f36264c4c881ff0cde0c5c23f84850efe28dc00890b50ffe304c1d6834d11322914387871f10fe183c107881d129a1742070c1f101c1125e15a849585ce04c220fc7d324261fdc3e182b70929038681280e112c90f9e31887d324261fdc15b8507092a1f0a1e9c6b90929093685a824d09150ede3c082190efd0de612690b48277183c0cb8917123a1c7c43a85d1027612a4846416b8b0a25f2080c7d30c621fdc0ff921304661f7c94a91310b4e192c326882b0ed2203c398905903c607ac24c83d307b6461c162837309163e9422040e38c621f4c34481bb1fca4c7432186470c1213f45df40b7804604040b580e3016d0d6e50c8f07145502de1f3835b08e60de41f6819f03e200441db888b1f7a121491380b687cf0d6c23d801106f30de423940e38202008c0b5835b0472183433783e707da067c071841f034e106406f818108271d7c24540e38c621f4c20f883b090a1fcc4fe89fb00221edc3d981b70efe211485a859901c50fc66af90b487cf18c40cf87d3083e20ec96d87f30b2227f44fd87b70f66438466f435b86b620ec2438391905230ea172c3f505c90d6e1c881bb0c1a18c43e985c9033e12041f6883b08321fcc3fb81f30f361edc3d987f10302121c0f4801100f646041ad83fb17610d6e38989fb0fa64c6c3918d27198a357c2cc82d71056458c66990e10e8203342db8554833f20ec529416b8202008c527819f1866115c1ad8c0102d62dcc1b2c1f12652489a0b5c19f02d630ca1adc19f186612245b9847f097a31fa0cfca4f0cde33c40cf8c0106b62dcc0f8922711321c3c4958be486b726946008a4f090e00442408c7f06b60fec5d7435b93e627d431887d306b61fcc3fb90f721690d6e67889f313ea18c43e9876d0fe64c6c3db87b3198243842508cda833f33c422e8a4f13e627d431887d30cde17242dd848904722dcc34181f108fe31fc3ff848500221c3460981811132235c0f187f30fee1c3c43f8901033e46043cd87b307e240e4287881d0efe03346678755216a192c2ac432d8ef623f4819410180460cb4080835b07ce18342398379002220ec20c80b506ca30ea1f3c47b0022107c1bcc83b1e0e30ea1adc63103f6120411684890d1211bc25884871a3209f474781a7107621b2172c3fb1721040601186310fa61a241ad83e707da040420f84190fe61fdc3cd817b03024cc4245936b11820de410f41018c6207ec11683910202429c35a86bd048e091417289a887db112424b43e786b618c43e9866f0912107c41d8419090a1fcc0f889fd13f600443cd87b70f66304c0db877f113206a4415870f0e3e1614325865907e2451406685270952154c669435b8c1a18c43e98481101211ec008841f10764b6c3f987f70ed2304c1f689fd13f61e6c3db87b31132161440790e10e3e337c88e91450b1a06042548cc521620742196c02306b630cc1968c7f19e24c7c5b981fb080e2eba1adc023065a31fc22484bb13e627d431887d30d1204045b987f30fee1e6c3db8412865b12045b9832d18663c1c20d432d897630042408b7313e627d431887d30cde11ec678801108ba304c38681b7113a060446383fb175e4dac1ad92db0fe64c6c0cf876d0f663304870860f19b6))) (q (q (ReplayFast.packedGroup 6 0xf9c00887d7037e40f405a87130f3603840bd818103d201ec13b828704f6226487790bd01e6337c7c69167198a0b5c669427b837e1f5c0f9870f11ca40e42128cd307023e141f9827b043d09de61d8ac1002206fc18b8bb1058609dc8fa82c1079a3bf413e8f1c87cf1f3c60981b709e6334c8b38f8519be1074662438583e60d92086c10f069a00cc01183fb10620432137c2bb07e504361f6810d03e618a41c2923914aa30242228b7b0d064a741f38899002206fc81e80b50f3609ba222c6290d0a06ec117848d0c864c7482c87d7207a191c326867909fe182411585730b650fee011810f069a00cc1fd883107da04340f992390c52295450089ff093a011c5bd868307ce00440df903d016a1c4c3cd817b030207a403d826f113243bc07986b11f1a459c66382d719a909be33785bb0e1e21fc4809039103a143c66a875504dd0f9e60981b709e6226466a88e522ce3e144748ce107ce331a20ec60f22a5011e0dd822f008e190c237864d1d620cf411543fb8046043c1f6834d0c520e16086883103e62b0c1b2c8ef0f360ff41a8cda3002104364188c88808f18a40dd822f04c6190c853934b008e1934086822a84fb408c20e413d8b0a04f20bbcf8111ae01ec0c0813d1b720832087c34d0066008c0bb835114a6043c61d845704fa301c1c2836516f109f622b847d16f23c1c13e80e0821f294c337810f16f207c41fd8c070932489a1fdc1f10cde11dc25d425f817a0d52087c17f13f627f467c847d225606ec117826324e2301c0cc810f19be1e243b8825e87d303dc87e43bf8b3e1f121a8c02300660d340bb883106a10e1623c882886a30d44337838516f607c41f4847718120efc91343e996f6004460983bf91321c3c4958bea870b0d4422e862908fa08bc1318c09214e06041b0807b0d2e1a6c33c8585203e33521a8c83114a909be33c84d682db1824218816c84bf0dec75d4177804605dc12f826f158109c62048c3a84df061c337847916f20fa44ae425f90622b0c23c92f116f505de0bb825984e22b020bbc0230167004441883fd158500ce01185c9016609641a6823304de00cc3af817703022de46438449088900ce2478d6d0cde16ec32d803319f21a046438c3b19a6337c00881f31002097a0bbc2330d0a05da019c1bb0cb608cc6b689610c62490485386bd048e1b0c019878320ca08ac999864d02ca1a620bbc65b02ed09be4188023016609641a6826f046635b428387df226232245bd8cd5198e2204670426f9062172434282330cb60e140bbc1bb0c621f5c1df875f1fd621dc2e3817704dd09f61a8801084b309644188ac1069a0964418862904fa12d4887846516f2334c32d851119bd09f605982591062321a12cc34d0c5202cc011866f08ca32245618cd5096a184c5bd85d3261212ac66341eb8fe609643fb403383f618c49208877214e1ad435e824504921b0c0a588530ec21cc41398032816717241a6862901661f5c13e83fb037e35b411983df03d63dfc376847719a62ec46038cc506ba12ac1bb8eb287f709f41fd84bd87822b021fdc0b308f22de413ec34d016611e4011827d037e35b4119875f1efe0604418845d0cde2dec66a8cc703e21e5488c427d90621174059847900462b0c16a8b7a81670d343148685004616ec059801107f608cc28392952262191c67c8cdf198a183c26384bd16f211f40fd878904fa301c4368e98897b1f3c340888487f70ff456043e587fa2b12059c34d004619bc22e883100220e145bd870d07fa060456180b307f62eca1c2c01113fe25841fe8ac303f64904172434d804607368ed883b106233ca011c34d07ca0e1424387dd08f606fc011866f01220734242821ba68232145bb821b19ea334426f8c04843707cc315897d22ce16145fd821b1132227438788731316225c09e41cd869a0f940df87dd070a136c048c62b0d1208cc7bf92950a0e07ac323864b012218240e6882a83db07b467a43e580460f9422e8cf487cb00440118cf5070a130c26c84bd07ca136c01184f316ed136e0118a5087cb0e141f2802319a10f96011834d0c563e144be916714a232145bb8cc30b0a3edc66e8c13036e183c2ce915311ca0f9447444bd8046294467a834d037608bc321864d045603cc98e85850912008c26d80d7190a445c25e8df689b7190c33c8cd089b30e141a680231ada08cc28392950fbe44c4326858509922ddc6428cf519a233744278cc2899308cc31581bb0456053485344c3870a0044240802316ee008c1a684c30cde18ac40481f1182606dc44c870f041e132466880d714a113267c2916714a2330c66e860f078e1f1c8a944c3869a1204011866f1ada08cc28387df226216145bb8cf519a23374661868303e2304c28884ab1132139c48788110a5912f601193408943183c939441f889211746454385870a008c67a4385804607b21a6c023157e0e141a6802308f6107c5bb44978992156c448441f896a32121c2c487069b008c15bc01107fa2afa126ce3517863cca0fcc58b070904ee0f883c6816f1b04897403b893a3ac2011c7d30d12008c31880b7069a048c09d801b105607e412684a1002206fc96a91fb08f640f405a81ff056e107c8b3877921c200ec3c9923720a211bc1f683f3043e4b2c24b441f827607fc1a681f9049a1f4c00d882b0b9218c420f44a1869a) (ReplayFast.packedGroup 6 0x45ec00b8019031e20c461d819d22f620c461d8457180e044c3eb81bf1f5a07c431483df14a6489c07a8899113a3f8c38788730b0a166c81c926d19a601ec02a9167208e05f40398cdf1fba10a43b88e42831f044c8bd813d0c5209dc6048cf9187a19d40c781f107be295491380f5113222747f1870f10e61614106929724d9006601480910016004c00b917b016606444188c3b08ee00640cec4071761006608980188323044c8bd8c3d08ee00640c7c407176500660df87d70c524abc7ee9047255a42ac02a897a802f002c05a8013816600a4048800b027a19dc2e086290d0a004c3dc87b10f6a06740c780191f56006c00b847b1fc6032c21f8235032211bc0ae81510b5a169c84e816707520e9471b897707da0d8c19c8bbc803330f400c81851585067641882711581063e24280130f72112200ccac319f2117433a895c802f1ee40e386770d0a3eac00d80171fc6032c23d83b3087e08d42d684ad20c613e439f4017802e006400a87b90cee1a1400d847b076610fc101873e82fb071413c83f2827b2de40c7817d027a044e3da87b1090a044a0c7cb7902fa1ee409e8b4f14da1f5c33b8fab00363f8c23d8235105616142d38b570b5a1db45b687ff031e2daa0bed213027b20c45bd41138fae06fc7d6868523f64b548bd86770b8218a423d801b10563f8c81e903121c21e1c278851902fa0fca02ac6290d0a459c1f240138fae18a43d2920700aa25e47f187ef046a16b47fb400b8052024433b80b3001638240098011096a004433b8e091062044c1fa8c3c822700440ce81810f4a1ec485784a303961174609889d123606dc0f886771c12170431486850fa6006c4158fe3252a161408984f306b6122c1fa89b918520b9425c8537218a0802089c76d0f6226449b690e1144e292407e8f15226e291421d8a46820319dc94a40138cee382400883f5169d002e0148091016604f408080110016004c1a88ac0802720c456182d91879002e0088c13113a246c0e386770b8218a434287d300363eac11f8fe3019620ac11a85a702ba059c23291b504da12b49b6848b074e002c0c0819d0225002e85790631ff2004c139800b17b62f645ef85671779044e1fe811304fe2ac20cec45d092d04f60598101002229b41fb8b4e8203024401480b30f721e940ce92070c5225e47f1823508ca208a048c0290c5202cc01181010fae09ec0df8b6f069a121423d809107de31ec5268ceb01c619d45ff83bd01ea4dd406f889d01ae06044398ccd03d225f403d813c84f72dbc0f88ab5069a121423d8c7b015e22644728ceb0ffe2ffc3038282820300a4059802307860d3413d810100220fd4617410196de1f4c0808a4d242635140ff87b3002207c431481b7182613cc44e8ccd10e6459c7c2897d043216144f6836509160edc85a88071a4e2eac66c83e9197d0d963e9847f25b61db45ff8cd91e2a32fa1a6c45119d509ee22e8cea80530d34059802904720d9413d8669039a11cc41d819f08f630ec24284b1083242840d384350e76037a13dc1cd004602cc014834d06ca09ec31184470fae08e4239847b090a11bc4d28eb106fa1fdc1619059157612ec2048c36869b0d941c883650699125e33a870c8923161c839427d8f7209f2014c1cd016612441b28499005211cc0f886230b821a243e9801b09860e4443381bf25aa11ec258883b034e20ac05a903d20621ec43da880f21c207a466f8181092d130e242836500520e4641d8390805312641b284910c46170405981cd08e61f4c00d81f1105630cc67889f313ea20a40df91f908f602d481e84850e0631fc3d887b51802203c87081e919b606040148890893302cc1b2849908e619a441d84351876115c85044bb95760b64619449999e22dcc2238675157642846194365892215340e6427da01e0d92071c36117fd02ce13e8023016608bc4bc8ceb01c61142059c49901660964560932f04e1064e0c98d9c816709f424c84bb098602cc41884c3265e11262248ac2898719dc2e0868b0fa63eac2a6801b105608841128f9b0aee197a25dc483091202ca24cc02319d6008c1e1848708a320c467643c380460f0a0c9c19308d111262048c3c86cb1ee4224427d8922073413e84510fa60d940dd8499107612d61fa8c3a86cb121c008854d06c909f613e845082fb05f47cd427d896a06ec3e9827d0933188c3dc819b093215a225ac3fd157512662a891048923008c13d44498aa2066c2b4902b1dea11a2222c5c112b219ec7cf887a883b1f546b38f9f20d50fee118897887cf19340f7902087cb188c2e087d70c12165c81884d2844f089c71a43c380220ff455a4385999e20ec6694365886a20ec1a8c3f718750d36008827d87ea30ca13dc31519c909de22b845d188100ce3a287628047008c01989c2804700cc0118cf6820b488c5e34097820a08cc0dd88bb0cb6086404b4199813a429a04bc097005a06640f2426183e207cc5ac422b8ebe0f0c823417b8c1e4b220bbc3131ba9023638e913d0119043e1308208821b3d94786828f1e4d011e1f28c668067008c3378033069a18a408783ed021a321c52981f3008e49c40bd8ac1092206ec1178643263a19342c2822b01e605da0bdcc8703e60fb41b240e18f360d42023c033021a294c0878c87004633e440089fb13fa0fb41a68629070a2b0424e804716f2)) (q (ReplayFast.packedGroup 6 0xdba042c40b0261016e141890b0a86147c01a830707fe3d8402d812b0dba03bc7958043075e22c445b839f11ee218425980850b9207240c481a31cdd03be4858283060e101c191812b02620d0450540538506347c098890b0182051c08b8d2100a603bc77641178506347c098890b01820c1c6a780531e5603be130855d068e046a029c053232e03bc0fe853c81df0d0c08b405d80ba01ec1678ad880bb242c02e813101820dac7a48f4d01de2cb402885251e8d102e715832306822baa1fcc137025638f21ddc1431d1d0dae24e8b1c85d320c458e42dd9ee20c1c7894261850604c416e8f7104c21cdc1a382e885bb0c1c789873904c1095e3ad877510620daa02ec05d07f20eec09880c104ae3c2c7898e2b006e0b7212bc28304ae0ffa1f7c3ef1dd90d865098aeb06c22c7216ec05b02560c8c24e836f119e217c04281cf05ba3972203c15d1da10eee3438eb084af00d4141812b060e3dc47b0849d06461b741b788cf1fa2095c1dd82dd1cdd0ffe71a83071c810fe60a380ec87df3c741838f2a87db457409843e9866a3be2030c06107d50f0e27f83c287cb0a2418386d70eba0c844ad895f1ffe3f448d1800111f10f461f5929f23510f2e022815923ad0986021928304c10f0e37f82c120910f062b08b30877b2b9459580fd159d0ea62558b3486bb0d741b343a78e3e0da21d2ca4f09de32b21c8c62707a102460dd809086cb0d9451280f501fa28f21b2ca1716ba03e45a5436386b6284407e8a0a86b703d407b8ae686a32b3c56684ab15a10d3631883ce85cb2b7c5968757167d0b8e3658944856f0f5c1ea929084ff002c3398675193902ce03f861b120e221c059427b800a3b420bbced102ee39ea039c0730c3e19dc7f1897908ca05740b381e484f3036c708421f9276087a13bc26b1bdd09661698c9e840b32d43ab8c9883cf324c2558c9881ab002c06a80db1475079671b912524fa3fc20cac42b04e505fe3ab906682d74bdc6ea40df99421dc45f940b3a0ee152202ac83d00a9025e76983271d41004e3cd87a10bbe0f82005c2050016004c02ac83919e1011e1b08b8c803341bc17181e48017004c4198013001616ec3088055008e02cc3418cf90032025c11985072262337c6628485098e2314008401980aa011c05981f10032025a04cd2950fbe1934264404780aa002c25e8055008e02642438b788133015412c4047808e015406f800b002629645bf8ac5191a08c40c3903f111e2124984912d1992446404c404780aa33e423f8046812f037c02a8a52808f0154023809703e205ac00ccd6d0466301c66985072262337c00c8cc482d7004c06f805519f211ec1ff8a32812f015404b847d16f1025e13b8055008e05fc06f816b012d05fe23c847b16fd025e52c8b7f1406310404b9064808f015400584bd00aa011c0b5c48116f1011e02a8b7f08f20154023409782fe025a06fc0df04f2004c1ff81e681bf02cc00582790782004c41c81f10cde09ec0ca8c8707da301c560929d01ea037c3158899113a06043878873208e40e403d8cd302d649b20cac195002509ee009847b032902ce00580b304f1079e24280108167004c41c8b79090202cc3158487037608bc1f68013107218441ff87e503ce31240c081f30fe109e63328012812312bc321400b8122002c1f042778816004a00cc89101fa006444e4271861a178a136d3411965098637c92dc84bb1edc8be41cd839a4692116c58b219d041e1168106847f050448640658cde019210dc03712a90176028805c840b20f4009400b8fc2002a0ccc51f09a1024e0cc80928403186427641cb8c0236c20e3c61d108107162c38204833b161c7df41918cea24aa048c09112f1049e6df933d0256049a0c7c56106561dda00cc91b00310246009818f0122004c7dc818f816608bc009805516f207c40c8818f032b0ffc008418f9fc616140cd90af095219dc2ef87bb045e2de41198a5313f61f843c8861f0b8247e40df825d031e13148588cc51abe01ec30c921b09d2337c9588902832302cc117805516f207c4119861f0b82006c61d8fe31052063e2c287dd23f2487c2628571090a337c4c790d68167004c0598415002502ce41c8ac0812320cc67c40739f8a218a02ac8390025008e30f84648027004c011800b07c1004e02a800b00e6004c4bc8091045e0984119841f1fc6161430f801114a22ddc2798cd122ce01cc0088c1311321c3c059867522aa0a0a059c00b19c606541414091801601cc15b4055816611fc04884810016004c091934116ee01540f88fe30b0a187c8b38bfb24aa044e06a82828123044c009897904660242089c00b002611fc7f189790cee063c240823501962ddc2d381131826227448d8c0519a2337492e8cc2831f25e47f185ad090208d20bec3cb079a1e9209ec7bb24c5044e03980108167002c4e24073801601cc24289c480e7002c01183e100e6002c0594073801633d403980130c3e002c33a89c512f2119423d823514a206fc10d40738016301400580730167121c4e2407380163344005807326820154048c00b14a101ce00986770c3e002c5bb869320524a542c285a719862afc66e84c7225e03f4288921c80ab002c0098923180a33445bb80f501ae2702014c77107f100662888490802f1294253839a802707b4005c02901660244005813d0026) (q (ReplayFast.packedGroup 6 0x3c421cfc39f1ed90fb673d8e8f051e3b3a130c15b04c10f966b283251b2d0d9e6c48dab05f6365a14cc29907390a961b38f6685470a8c78782af1b110a8e15182a51b510e6e0c180979366025a1b6c36d1ece0e6c708429b9ec2382c1808f3a81bb0a6c06e43d19ede0cac71f438b9c82370c1898e2a86df0dbc1c583131ee20cac7204177936605da1e2d2cd07890f061c28f2a877f0c74795439f9e1e0bec79f429b873e0a3c14d8d88875f0e9472043a9865239021d2ce2b05f638c21cfcf0f1b520a3479442518b82094204bc0971d1d0e7679482a51dd90e6e2938f6087173c4c1958e2a870b37c41898eec86df384c1958dc286db383429485251c15060e0c18f2d1e360ca4717418386da060c1938e4286db3d0c1958e3086d73c2c17d8f3a86cf3cf417d8f0c86bb3da41958e3c863b3bb417d8f1a8003046418e862900020d9c59f400182320db433c831d0c521a5c8b3846512fa3e144a9835d06d635046a1824500021bfc372900b056a0dbc3e9835f1abe0bcc7bd85390cbe007c110820308fe047408dce350672046a1b7c36b06ba000408c836d0dfe19e418e862922ce11946a08d430f061d343a482f3009e3dec073431d82320db47c2836b1e9a000418e86ff06dd0d9e58e883120362d021aec11906d63d340008131121603041b6835d06ce0214314846501cd0d767c2874d0dfe0dbc314916706b90dbe6108f51102a1f945a1436d86d60b947a64367808a10cc1648b9486bf1d3437f835d86921e1a1adc2a30516366c8e18f1c848309042aa4357825643821a1c38519310c8e63f841918e10c860c4817304d6004218ecf4b0fd22cf218dc28d1b350c4614c8f4a860f04b471a42e983c207643044245848a092409841038e9a3e9408182ec85430ba45a0403d963a00f459f42419ff20904476429595c22bb441c8aee85130a8414482951e1d0a8677682a11e510c0e2398b60834f1bfc38387f6808f011c1ae836706be28fa023ca1d008e2e820cfc3a5034e06241af819e85bb1ae47ae419f949e067c51f429f8d120b142e5918720190a4e5f98839180d098613d828284af25dc49f425384a638c418c8e2e84a70c6c1ab423d87f2369c0978d6483ef0b1c38592e880a71e5c1ce4001967e2c7408c81f700020dac7a688151ea2021437789531f0a19e4122805310621fac5a0882b07e2196400d87230a7623b48f5855883ef0dac7a68001010a2cfc08c88150c523d4458e86ef13362cb4122805310622d0485a83f1075a192c3918b271ff20c441d48f4682332ce408c8b1c83db2a8c4188ac0834701248f8418997422ebc41d8bb0825716244ed4055808601540f6411b958e0d6c505411990762cfa08bc3bf0bea459a01fc119007e2e2207fc3f7183d02b651f8a551062294a025c5f50bee1c4487940418096010433340a5993232a46498303195902461178090810b2c7459e8839167d01be58a8b13162e023c58c405d818a0d1c0fb405b96422c7c4168b2280b302a4056863112dd014e418883b10722d0459c80fb1679010e9a48cac807f01bc08c403b85560aa46d4400387160c7418d8e428003000401d8efd007e000c1458f1c807f00fc01d80071215000e01f806b0006242c022803b1a82350c00082870262030412480a5015218bc94d8219005a06e42188042800700fc01d890b000e242c001803f80763bf400082a31b3500ee000890b050600fc01d83ef0512016448580451f4e04c201dc03f0076000402982ab1e1d01660aa8e7a80a7000414381310e0a010e1a091c2807f000401d82a91b1100ee14e8000806b0a4c14f82891b21000601a80011e9e366c01f80431e9200ec029404392162414098403f92160114098915d000f05547584001806a0214000800705060b7401f8f0d00764aa41e08e2a807f0a0c16e8035010a000400383071ece00ec95483c107fd00ee11f890a800f016c1414001806a04c4485800100ba016c0aa8e7b060e3b42000c035121604c40008d89007644ea000c0011216001c01dc15500762c72003c90b000701141f64001810a00d46d38dab1b5a001c6b28323025e15841b688cf11963f4443588f90002000c07f4007806a242c00381431af1001e01a80851b4e36ac6d680071b2204c41a18360800f1b5c39c823d0df20c841f280430a4a23e41298da50002001c01f91a31ad622c402c8939126636bc3ce875a810b242c01a8131050602144828d88810b242c0988307120a36aa02ec28322ba011402dcd89060e36aa021c739114622b4452893512c6233412b40359216017401a836b1e923d3c0218eb10286014e71a92a90781010e28f8efd1e9a3d3c7a4873900a6242c021805b219a046c028929b1e8e1374593405b868e04c2021cf4f1e9238d409683ff2552476201ac05d0a3e242c2a180431dfa3d347a78f470dae00d47a584e307a100d6021890b00ba14e42a28f4f0a3e3bf47a68739010a38d42a18f47093e1b5c01a823d00b63c7437c91a7075e22c41cf88f7126612cc3c6879f0b9223ac7a8405b8262242c02e85390a8a010c6a18d410682016a077c4a5073502166a08d430262242c1a3805b887a47b2029c6d723222342021c05d1216151429c85430a3e0a0c16e805300b63c447858e2b0e721b540958323010a3bb437c8043116222e47ff893911e2232c3ac87751062) (ReplayFast.packedGroup 6 0xfc402b81430d4609ea02bc3f100ae1b1c47e8799204e403c1c985f500f1015e3a6877b00c100de02a8059002a0b3439582c50116048c6c780370b62051c06e818f06aa1e040e640378002002c64c838d13b6091414387230e4e1cac0438c9323ba164c6d38f671ebe1b540f38037195207341028cb507e20dc42338815119e3c347b58fdf1b1e4db402b8319031d022e02a80cd002a000402c8253059a018e1c6866900161cac649802b12861c3c10781f103e62d8463884810399018606e818e80af3cec10d8f3c809b00541668058806320ac3a98db6805f0c1c7a44015809a00547948f2b00b20a1c02b8df10062048c1418385057a364401291230fd2398402981cf005e023479284d51f8a1ee44764057802a05dc018c04d002a3ca4747823b0fd2014c013cd450fa60732012c46900a9005602b8059004a0dcc0268015029e1a8c05f8ece802b0164012805700c20dcc0c78249024601341438063057a00547b68e411b560cac3f48f7100a6093c3a68d8708d23d8401386ef06da0e0a00ac059009a0094091837300ae018403182bd050e030c6c39161002a039c00880eb0d96048421b87e907c6014c1558e3b08d200c41279121071e3d543dc808a824310dc15240eb87c610dc7ab40e792ee0732061c18f07a202fe3f48053078a0732031c283050e0a5c187406186e6063c0ab814502be056c1f4835d1af20a44710405780b20094141837302460134143818f04c2215415e843105060fe442a83e50fd2014c23486ef22460e5c0e7808d09aa138c14d8fc500ae1ee42604053810a01460058cb2804b0a74028825b00b2009442a82bd009a0a1c141805300be027a028c059004a215415e825300a2384472081251b55014602c802510aa0af4026828700a2017c029c28306f60fe43f4831705c500960268025017a442c0308282804b013402c80251c820a1c7a08f6d0dee3f0445888f700a60af46d580ed0a3e0fac7b080eb1ece04b412940539e823db4192806307ee04840c74025809a016415f82bd06f6014402f80250d960482012c2bd00a203b41bd804f01ce02fc06180251c7e35346a58253025a3b3c7b282390a8a11f4241865f00220f8c0298f56857f013415f805882430a1c18b812112890afe15f837b0d960a1c18b8283074a018c3f48944857f0e7c14142ab886e381a152c3e31b410a5e141838b00c60fdc37b87e9128a1c5c1b7895122c23ffc21b905d07c6102a04fcd5d0602365a028cda91b2e027c6b2404d80b20afc026805105060f040bbc15b1d1d014602c804d053a0afc795831d050501361418059057e0144026829706e605dc0a78ed082ef21540c7817706dd0a5e02c8051057e0a7442a405180a20a0a12dc9b31da10146026805102b63b42026c04d0505063e575800b17e505c61cd8172809b016402682bf10aa05c419a81778dfe0bac8b0897700220f8c21b840a82e30afc0bb82bf10aa0cc41b7817282431f8402a404d809a057c028c29d00b20afc17b837b047212240e6404d80b20b0c15f8287031e017c14b814504b601440268171054a0dac17d84dd0436462c090429780b20a1c15f82c3031e0a5c1f482a5075e04b417b815b04a50a5e02c8287057e0b0c0c7829705560d74198817285570a44710815b053b0cc41bd4291825a0a4418b832b06f6056c7694297854a0ebc0c1812d052305cc1b982539426002c51f418f9b4e0d9c1f48dad0e72063c6b2814502e30ccc1bd40dd84a60ce204fc6cb02e101660c480dd05223c7402c82ab1e51016614b829d009201543b986e501ba0a4478e8f2b1a5a34ac1228001001607344ed8cb50a9a20548c08ca91e5e3c9492287b31cc2061c5518059013e101c40781e706861da202cc1cd0fa6067c02c83b725a242d2148c0dd06360a44188431b852e478418d42a98fd61fb48268058852f037414b82a8880f055474742a99e3a0aa46c8429781ba0a4414b8d9a853b037418d8f1d053a3bb218dc0dd05160a4477e428f806a0c6c77e40dd81ba3f64147436d8c4618b4476428f851e01540e6841906860ddc19fc33f21690d0e325908e851f10641a1811904f30a0c005820504f107060e08a82847f002c533410d86da10ea06ec43f06fa03740b2823e81bb04340e680550fa610fc1be8189083221542aa828f01ba0df437186ff20163e9427d84351f150a3e96d882b0a6a192c2ab410d887e0df40c48419082a0432146c167080d0436146810d051e0d0a146c28d068510fe20c833110a910ee59683ed8016326206ec0dd02c20fb221ac14f080d0a361b68ef507fe3fcc21a828d1e2214a46f344359b5614a46ae4431829e220a20cd1e30831107e5d0800b15b11066130837e871b32b40058b38847f0e340c4406181da147c11f90cd01ba0d9c0288060882b059c0b28406803b1c2c8b68281003a11ec3c5440b9eb2381c1898f0281df1c9c20586c5094e0edc077440b8e461c9c19f83f085f7398c72e82fb1cdd0ffe1ff8da6880f3a3c6bc828d1cf50e361c69327051636221dfcf2d1e260a346d6439d93f627cc41d89d681a72efc0694061873e0efc1b583f70dee138c0304299873a0a641458f0e87ff3c341468f2682e31fa40b8436b86d63d821fccf6d1e7e0c04707428f87fe3fcc1fc828f0a523c421ffcf6d0a52383a1fccde7051e383a1fbc6cb0da2))))) (q (q (q (ReplayFast.packedGroup 6 0x20e33b8e0880f328d40058a0c80ef285c0058a0880eb2d6c0058acc80c7308c9628aa680b3148455140578c26061c236904a80271f84009404d88560bba025d207059e0b1427a8705023d01165b180151549010e1bd8eb8802b08bc00a403b8ce2333201ac12f026a355a015c1331b81005631590a6800720e4535400180aa00040e68003002a40ba001c001002a000c1238bcf025600aa019ccb700162d02015c01507e1000e02a800100061d040154031873a0d5a00ec5c5002f1a2441380868007000c000876b039a00040018017068e3ecc40490b500a9005e0e680310002000c3a38249002e007402a90b5100a230a00ec0310002000c3a3818917720072018c003039a0cc4026402b802a1d8a001c055000600040e686eb0d12003485a864b0cba00ca012c57b0c06133c8794003806200940a48003005605041624031839a015485a880500021d0c0128149000600ac1ce80310a8e0e2446140318fa60f3c1a691b50c5a44cc09f4025800600941b98170804b05c419e8055002e000c00081cd073a03bc3e982cb002a1fdc1cc804a802b1b9c72f40038312000c0a4802b017a00048e38015003a1b7c022802507960e240a08853247e14041ce81cd145a00b40dc870107e20b6a015c0dd06aa05ca012c06723a603740b9401d85123c748b98f4a802b0a3c01a8f1c8007000c00a809702e5005619e8003830605cc0c480031c5e0a2c71540038006001e005811880070a64001812306fd000e51f8003077e3c4c7a181570486384a001c001147e001c1418003002a431c146401587fe055c6f440078dbe042c2c0876480071584650400180560054000800b000e32b40e6803b00aa1f4c00182b505f200945df8d450fee1e6c55186231952061c25b90a3014a2d8408492b68007073402a87d3002a001c00182f3003a20ac96d880706820b9a001c055039a001c001801d06820f12001c0150002002c02a8cb5019a07343e98689195a19a433e802b000e000c385803123960a0423d848700ee01d46388b6104a207cc3ff91171952222c2dd91631f7a24b42c290ef0a1e157c8c98ca08063001c00a80010056002c0e68055196a010c001c0cd00162e843e992db18e2015c5f9800300e20504018405780161214244801107922d8201dc1cd002a001c485813100aa10cc3e98131216a4b6c1a08807092900ae0e680550fa60054015890b0002002c0038a3f00760ad41598d45047605ac758403b802a073401582f3000e00ec00ec345003900ee00a81cd00aa1f4c015890b05e6001c96d834123dd00c68de803a8057005401580308007000c1264031800e00c400a8057239607342438239033e3ac202bc03100870d3c003403b80763d2c1578d9a8063010c01b80150062011c0b98f4f1e663ac41948227047100c600a80010086001c00589db00622e8412380250dde01540e683f1090a24ec0088401154500c601b86e500620732021c0150002002c4ed8ba102620304003824700ae0a8c9738d2500d6011482981d9005a07842e3924f207a010a02bc0150002002c5d08131000e1c141a0804706b63bf2017c23d005e366a018c705048e357c018921f01e2475200ac007002a0cbc02b870b04ae0baa02bc007002a0cbc0e6804d878a015200ac007002a21541588057009a016419d91cb00aa073481e8487046e3b4202cc057009a3db400a8f41000e2154158833700b236ac157818880b33dc46a78d51056247048e1805902960ea40b94059809201ac0d183b10151013602b8d4f1aa2001c00a885505621c140ee82290c5a013419d91cb237a1f5c03a816c80af001c00a885505624994003801510aa0ac402b804d031201540e681190fa6002c3fb86310c5a2a8c0418c9280af015c003801510aa0ac41418fd9013e05942aa810c80af001c00a81df10a9013612387050dca3f5c00b81dd07e20732013c07f15450056130837b066e001e02a87e1000e3cac00a8f1d0002002c02c8287004e242c6f8830d009a3ca402b827123763c9c71780891d1d015e36580a0809b001c0138df1002a242c17980551e560004005824500b21cac03c808b1931009e02a80071e560054000800b00b20a1c02b804d058e018c04681411d1e009c11d4063880e00da026c04d00af001c00a805900ae0b041f7828280af001c02c80150002015402b83bb019a018c129405780b200540008055000e3cac162804f0016276c3938723048a0a1c04680c121da015c0e640a1919e233446989390e3a1c5c26a808b0d39023678e8f1b05ea38bc06e8fe10175022e28f852b1ff23c92030c155227100de060910a800f0054000800b00b2001c485805500c20b04012838d0f3600dc0e687d30fee35141b68623154615546548187259d021e32f843d018e1e2a030c00700aa005448582f30002091402c8061059a01e600589db0e461c9c395807904a607341f883491f4a168412040798226018a030c007002a000401bc00b04f23262003c037002a00040058059071a0184050814102b205540038c931c423b3418f92b70b26063c64c92bf0399018602c80150057000402a838d0016094c03080250f36073417c87d319261fdc6a2802b0c462a8c4a182a71951018612980cd00c6000201bc08b00aa0054000800b048a01644ed82c5059a013c3918727006e039414190ed039a) (ReplayFast.packedGroup 6 0x2b406b8083263a02440dd8643045e11f42c2867726a632a404d818b196a1e9c0f38c9306d2249c4948913112a14bc32082108137002c2d1854f0ea2037c1be9147008e3812041c00b08de03740f6406b81fe0042033c003007a09fc005804100d6026c0418067015608cc28391311932022e5b08ca903e21a040058cb50ffa00443e781b70b76324c0458ca0815700f4035809b00ce000c13f844307da02ac06a80e783e2083c4458fbd1826004206ac00b16c1022e307924680cf00f4005804100064c74048801504c6022c8c18067029a0f641ea85b3238a11a408a82c3091a10ac5eb876704e5026e0f68041007a026c00580d501d632a43dc80e681d7002c81486771951035601e80d50886002c16a8b6081ab01ac01e80030136196c984823112f207b4068c00b1952184c2dd8681001600440f38c9319421f3c0d9905700c9026e0f68003007a002c02080d501a2026c65480e78c52000c33b81928137000c020803d01aa03442218187013602ac005810f19250356005879b0f7201f465440d180d600f4020800b08d21cac95a40ab81ae02b204dc03d0016000c64c407d8b6a24a444a81870016110c10480d517ad01ae02086290d0a1f5c3fb87f3079a0f6405580b5037e411c13183f3057601ac49d828108ee01f427f809b0d26191c15440ab83da010401e80ab0fae18a43f9879b265e002c2218ca9001612dc5b040ab808218a401e844303da4cbc00580ab195102fe05f8a5d07ea297a05ad2950c8e08cc89886290d0a40f405a81bf07be15fa063c0b5037e031c1ec80d081174c7400a808b04c503960fa8452818f1f5c3fb87f30e261e6c16b40bf87fa1024578408b87b213fc234407581b605fa02bc1b71261012e2e4800b030e070201cd2430095004e2638968800719e4001929504a600e402b800b0026000c3159167043219e434985850c863e146598b6113ae324c650807525622014403801b120603ec70487131a4e32a40bd8ba080eb002c6598b61192632843e9813a8073000c33c929504a601d402b80130cf2000c31586930b0a459c3218f85088600e203ec0b50fae06fc1e683f323ea087a01cc00b196632dc5b089d513b2324c6508c7103e2131c07b8801217a4ac405f859d1136227444588e51236022c212819720e60e043b786330a260ee4106820f05be00e40b788bf108e01f40da885104d2123c061c7d7037e0fca03ac67900064a5412980030c56459c02b800b194201d402b81f10016004c0018f85196632dc64980bf031e11dc00882170c1e32a413e8474817f00a4841889080eb02fc02bcb1d000619e494a8253000618ac8b38b3100ae03dc03a803d0026000c3159167043219e434985851f0a014c4cc8b27161e1f4c0fa92b1078e21bc402880721fa03ec6938ad880eb19e4001929504a6000c3159167166200f402b80130cf2000c31586930b0a3e1407b880908f6014c59380110fa606dc1e386412109015e33c80030c862b52009c057018607c403a800b0fc219e4001862b0d2616148b392951f0a1a1422182531926328465a861901ee19d402d8011037e1f7423d92b1078e11bc638888b1242260432a87fb0026445c28c881d019a0fcc3aa834302fa12a42e883e08187015c05fc00b000619e43218b6080eb1f84020405b898e186434181b70f92152c4b34057813e2c72001c05708ca18a402d800314d2002c552400380b6000c0058aa28007000c531405b80ae1194314805300ae11942fa912d0b5a19e402d80bf08e2016c03c805708ca18a430585f70be644b411885ad1fc619e47c28685088611ec404847f25b610b43b6865f0a1e0f842dd883901860b547dd8fb100ea2d745a889210c72131c0e340c395920a5458b8acb15f62c4c07e84c70f9222842b6405b80f2015c2328629225a08c42d68fe308860f843d080c3096e20e402d40c3907220b45b340bf822e14543bc8fa90286044493540979666002c6524079812e32d203bcb6500162b5a02bc67900ee18a434b8235017e031c5518481088611bc2a68057149a283c235807880af120423784871f0a039403f8b1d196a31c400886750366015c06140e588de18a42218b1318d207cc813854d0f3623bc64840c78016299c03b80bf0cf218a434b8493046902fe06380bf08de19e403b86290d2e08d401e800b01bb307c23c88f4817f02fc063c0c7001607b455440c7854229aa05fc67900ee18a434b8235007a02ec12986750c52459c7c280bf0187002c33c86290d2616148b38f85088632a46498ca108c61ee4997861b00fe060429d846900221f1c38981b320fe18f44c140bf8886061c30985bb001632dc6498ca10d0201fc26380ab002206cc3e7907c8157002c3eb84790fe602ac63840bb801632d2055c79b23fd01de33c804100ee167c34c823501531204238407781423e1422180a9017608d44bc83e115462c740c3807714823254651884316c501de05580770da6290a055c1870156329464b884316c902ee0508aa3014232cc02084870a4102ae0d28c7081530284020844308f602a411a897907c22c7455182d50a422d8a054c481008102962028c508143014c04fc839012f002c59f403b8cda00ea034c61f12e601a4053408d81560fca045c801084d01b61eb91e10fe901a6034806d1f590226309818703a5021e0dd822f0bad)) (q (ReplayFast.packedGroup 6 0xc02c823906f601b403e92e9266e013203ec0310fa601b423f837b17ae02a434480030e564aac03e842b10160bbc40f8975010101b631883d500da078a040c1d70bf614fa03ec5b706ca04747124059806201143e98d45006201143e9805907ae40ca02cc0450e5611c42158429006202743e9863104ba11fc4048bd7259a25d481987b307b243849b590c5256e461c2e590b702ce056c02c863707c6313203ad143006101667778f31062637ca028c3d9206500c6001805100b22a8c0188003189a10040c44031800632b4018805988f6000c9a4932f06460c542438aa30006110c08c805911163ef40578b60806300c4001805180a232bc2a68ca71542110c0548b5f05aa2c6a018c07d00ea4d243e98003189a0c8c23f92db050608dc214842b000a020423482f90f661edc1eb803103ee4adc1bd81751dc2057c12a4081800a25d476383e31d2e0ae415a82ee80fb01d42408c7080eb4d24551854d000601d43cd8119088607cc477831480eb185c2a68003088606b46268315023206cc331818700b207cc4c1888f0e1e21244a1806521f61374649405983e621e202ac07f040101463f08044808f06cc3e48274808b000c02a4043a1f20642001c00308e900f60058c231956062c0424039983a0b6465540038072010c01e8047000608cc94a80670c96014407d90b5242607fc80583d9216d000e023862b0072010c005803d00061a142218045042a07c402887d30a9a484c0ff87b307da021c02c8a4d010227444e7903921c2222c00690b507e23ef432c922b20610166909879b03e2002c1298083192501160238043001600f4022921307b2098c5b040458c56072401c8043001600f40018c9b13ba29045b189df008a035c1178489090e4c740488093238209b45fa837d189e460c13b8ba2808f010c005803d008e01642a68ca880b3010c01c8050808f010c0238039001600f4221805915461eb425b405980160b5455240478086002c0738b608073010c3f0805907c225e47f1867700060adc0058047046640a40b3816300722a8c20b8ba0808f010c3f0805907c225e433b861f1fc6011c10a8003088608d40cd90af034212fc0f481ab00fa07c4129903924fe222a02cc0590086002c03e808f00ce1f7c2c280790f42324c03a8bd6811f01f402380430006110c03c87a1011e07c4005825303ce40e47c9925e811f010c0238443010f07c4005825305a640e4650888b1f1a3ef407986ba80b3010c023800b0886016400582d5154d01663d084b71545011e3f080430016011c1f08b61007a121c043805880fb000c1f68042808f010c005804716c2026401e848700b3010c0058058808f010c0058b61008600f4001807d002a122498e8091090e0fb402380d704a5011e8c1822f0c56002c4ed89d7012647241be8011031e2e84023827680fb00f42438043001601f4551408b8ab61aea042c00b012e14c464b407d8086002c001807d0f420292040cb6f0016023a021c04301022bdc1fa8b1c810300f4021841b08dd004e255866b0025010e0408043226200f404280fb20be169c7d5864b216a1da40018629079e11c4172847f08561e1c357873124260f5c1ec90b714ce48f40ac816506a5010e58e8043010203ac10a808b007a000c05086290fa63eac07d905f0c9642d404a80ad206616cc1ec87810825025682f862912f202541c892130f36037204ac8db0e5603bc535841115b5010e00182e50ece00f4040847f06c2010a040c0eb042a022c01e8081046602142a68095018e122c59f824b14ce2c3c59a80e51661031e01e854d01d6022c90987b3167e484c3cd80c701bb299c5878b35164e02bc3fc8368818f07fc24290290c9642d4587899913362cd40c787ff03ea438422d8b30812b00f4040823308f60372040c09501d60854045803d046a18ac04287d301f6153481981ff0f361ecc1e683d901fe031c04090b520160424245933104de411a084c78101dd020640387131332266c59a8b271426349c16b808115b1031e50a8b2916222cdc063836903ea43c458440ff81d6085411a803d010a1f4c81983d7000618ac1e78108812b189c0758215011600f40018685046a02143e980fb0a9a4c6c1e787210e4a40cc1eb83d9012a03fc085810d06c20df48de810f24a63e3426585a30c8e488c17490d8821f085408e83631c5a38a41458ad8821b070c077410b807a000c084c47f01da0dec0ca828281ff00f43e99033079a03ec0758215133a267c47e83f10ef21dec07f91bd09164cc41f940ff81d6085401e800308fe0b941bd811d06c20d8c71c40ef961e2cc42f38a1281cb02bc3ff80e481d72b54073c0a90079037658e801107fa299a068c83900a502b67e783d908d21fcc27f90a881571ffc0f9892c8137299c47a8af68117000c596408386d23e4c81c40678b5e1f7a01ec03d001632dc001803d04fe002c020844300ce11bc0418c99183e026c05580b5252a1f7c28386770b5e022a055c00b03da099405d409b8016326413f80ad01ae2d840f880e7207211dc4458bf31f7a489a047c2591499020e01e806708de002c02080031932307c041865b261208c423c847d01be1e2482f8979195203440f68cb5012207ec00c87a702a605345d081e7192632840478f53055a36ca041c03d0016019c2218c1f00063264237827f0082) (ReplayFast.packedGroup 6 0x1f4c001869102ba242c17986ef019200743d987f70e260204069872300de104420f401da4264b0c00d801d216901463148465079e18a407e905f0d260584325833f00be01441bb405f8fa603f47f1862908ca15d4349864b067e42d482f815b02c21f7c0919213018e000c0ff87f7034e28bc114828310aa25dc6c3874d22ee042c04d808f00c611841028f2b1cde36ac7888f610dba017a07ec7d30c52000c0af81670b5e169c7d5864b216a0cfc1e980e50fee069c040822910a900ae0058ad515d62cb459881af257603f4288802a81c3002c59340df8e9a1d041c340d98d12122411280ad0e021b94069401380262c82067c00b077a0d442ed80fd0075032e227845f161502960528b1480272c5c58a8b1900262c4a05fc0cf195102ce9388cb4800b001491e408983e202fa01dc00b011200ea034c67700d101c6403807080b7163c02d40ad85ce0e1a040c249010101f633a807c813b1c1c16e408989562cba02cc64b072900ee647800b16490026004803b05e20bfc6a3403b9a820bd46a740359652002c64b402ba10615b2007c02b001e00d402c8d62805700ec0154035806a05e4007403582f200d2040c6ff022501ee2b7851c80e31a247cd90b480cb293451c84ab1475016609781291ab500ee096803a8057371409b802a80af01c48a6404980920ed41334013a176004c48b8815074d0106579800b182d00ee0bc8dc5024a3802019c03316762c6c2258b0c8067002c63784551961005600a8b1d013a010200ac033002a20d401d4015806620d400a838c80830e3401d80158066000c02b8b1d00f2032c020862900f200540198057163a459c4be8ca10b0a4ac4445802983220a0a00ac03300ae2d840208b1d005219bc00180591546190c98e8091045e19e42c280f300f2326406b801500f6460c09c8dd510e22064387890f0a66098c32085a480b318a458e80290cde17242dd80330d02048c309818700b2324c7c28c99010232842c58511015a1cac2cb80110f9e06cc059888710922164044908b00c902ce06b80b2815b14442c58b1d01ae061c337841f015a02ce447891104123f3429940ad8c26212420080e10ba902067c2862900061a142d19253072217bc7c684cb0c8e0454111930b0f0a0b84056909d0e560bac1be82f280b3061c314866f09aa016465091671932079c06b84a10b2a02cc32089110a5d016603f81870c2616ec2c784c700b200443eb87f30f3616d44938909124a40da02cc6810f9e06cc45e854880532c7401980c70d0a046433b804100f20364014895908aa117c63880dd03fa020429d40298cee190c0228fe30b52324c58e80c700f219d42c2861f0d0a00a49038bc10952060405987f3111e1f443ea904b07ce044463840298cee190c0228fe30b52324c2cf8ca1018e01e458e86850f721ec406e81850052412c4a78c7103de044402c840d083d00a658e888b122a00a4035848317e5036603c8b1d0006032e64c812301b20a0a01dc38d0076094c019805701962d841fd81188197015c5b080412612324c307865b1942131c118912d1932144458e866f0d0216ec314869700f219343fe81c51042037c23e8483020e31c4008804503e606cc4984057906201e201dc0330d06094c0658119008218a423280790ffa20c401d8b1d193207c402b8045017f02fc44c912e80af18a42328c990b761a0c2838067016a328464980110a22131c30787cf00ad032e0208677252a3f8c4bc816702ba085406580030c52119408e8ff910c504760f2828282332cd40058ca881b3118406c4117845a07e416980f710de0c2c80e41138e9a03aa069c0d307e1020606980808223034c222409381a6024a087c0d30395043606990e08217034c47e410981a636da07fc0d31abd03be0698fa081d7034c363402d81a600b2073c0d3266e1d8c361874107e10396356915681c7034c95240dd983e002c57b40d98a3e03643ab876701da3842069c9db0016266a067c0e31499031e4eb800b133102ae0558508817f1c7c38781b10a46019205dc1f1213644ba058c67503161e9c1d540af8faa18b4406405b81ee016a012c02509020272012c025010b002c63840258d1a1084042868d004a000422a80ba815b1f5426640ab82c6140a042c00b010a000405c845f089a31ca035c00b00d502a60058cab08aa31b2052c00b193a115463540a188aa32d204ec00b105d026633a80aa802f0d2400b401f8ca2007a04ac02507b9023e00580be8027161c0094073800601ca043c02508e90216012846e8107000c0cc40818bfa107203ec4550161007e2e3801e80eb1f54818406d8cee076a02fc05f144101661d990d280a31cac069403188c20002012c025006101360058ad4808b08fc551403180060732012c0250016000c08c4025800632b49a48031004a06fc3ee80a9008a01d4242903307b20f348b5902a808b1f7400180510c6208aa012c003195a00945eb8031269201143e98631000606246a2903308fe4b6c067818f06420f5c1bb842b12ea0d647908f18804b000c1ce89db26921f4c0188d450152122c01286ff26921f4c1968030804b4d243e980310c6202a43448003206609f485a800d0f6e19641d68d5f206206ac08c8323062a07cc649830303521614012928e808b000c6568003073a276c02287d3006211c423f8bd70152))) (q (q (ReplayFast.packedGroup 6 0x9c003802512f2001422a8033004200b44d9802b000e25e41188253005e187c8b3801f1fc500860038979046219dc30f85c1000601a44b987d9014e008401d813d085e01b201dc7db0d12042407f85170442197a019c007001e25e4118848700062a8c244852104d90096007800712f208c41298fe30b0a19dc00284550cea1ffc0f9800300721224551861b00fe326481c8083081e222c44788950bd617a42f6826d0132241c443898900aa4d6c274400f813e003a002c0790902009463f8003000a3212012c025090220ec585400f80a61204001803b107600cc007403d8006001a01dc00b00762d0c0058003167500ee346800680730384649401b830e1a0c33a912f12ba022444c8813054d005e30f867712f208d401183a30c3e19dc7f189790036059c01c40078506001c58e801700f100e6043811c806f021c6f84035810e3d8a018c0871e4900be0438cfe805b021c6cd402b810e359200fc5a901e600540018053013e328464980f716c202442438045008e0042000c0870d36000200ec00b1661006e349815d0d2d005e04380308027002c0508c70801f021c000400d871a009458e400980060052002c83918e1000e0068003000a031c314833f00120dfa006c00506f6000a004c7d3100a201c0714003800a484c06387d30c52000c00e80090c9619e485a800d0f661edc08687f706be03b4179400da42600347fd86290fa6003402480090cee007432590b5013a191c00280030d12004c17983491f4a005c129800f0d22049a00bc3490af2031410340138c521f4c3fb80090cf20014006804f01d202f490986770c42192c001864d006e110492490b50eda1e6c3898773056a1cac00b8781090a16cc65e801b00262bdc1fa83748037002c00d802f00ca3d7a00dc00b014a02e4065803c802f002433b8679000a003402780e90426484c310864b0006193401b8441019a198400b8fe5090e006c17e80dc80370d840358044802f122c0618235002e0d8405f800b0096011405d8b60802f108c17e8040801b0074004864b216a19dc314809d0cf20014909800312160e1c06f80c1247644e40788349015a3e9423d9221050a003437082c52015003649e82c9083d002600e862900061a4c004800d12160e1c060801b003e01ec00b401f80360074001800d070e242c00486290d2614e400b401b803a000c0068387121603040048fab0c52001490980c70fa64b6c85a880705da122440387d325b61a2400d810b005601d2006c6290fa61fdc90986ef00123eac3148693003a001406387d300061a2400680390e460ad439580d301fe00ec17980cd009e3dec02885b30a72197c0f78221003e00fc11a802d0406431423f84390302016400580dd06c200d422c811a806b00d404b8077078e285202cc36500b238e471a8e3310320e84611405981660d845b086750116082a028d16701d100ee1af856f002d00e60068ffb2425003690986ef018e002431486931f56007400280030d121ee43d983db001a03ac3b486ff0e061c04057865911da00e402e85830b6600dc2ac4039a426031c37787b3000618a4002801d1f561a4c00483db001a03ac3b488090dfe036434487010e0a0bcc0278235037a06e4998825f0059003635b880700e2034c11083c301020bcc0278235021e07a2004c01d2426000c2e2800d01f61b840408009050500ae00d823506f206e40ea8094803b18a43e9906d01cd001600292130f7201cc14140058c5211941e7805124261f4c001801d09024c247f282310912196c7d5869b0c9642d41e980e50f8600ac1ed87f706be0f0c1418005008900ae06f80ac803b18a423283cf00a2000c00e802b12160e1c01c864b069242d201cc6291f560574349402b803a121423f824b0c521194909879b018e1f4c34486ef00720b441a490b5001a034c32587fb20524a543fb80750e2606ac01d800b01aa437c02281f1005500ee037837507fa08fa01cd2130dde0074242862908ca0f3c02880c70fa6000c34482f300721ecc1db87f7216a00340698723031a192c1aa8fab02a21a4a01cc305242500763148465079e014490980c70fa6000c00e85070b4e1a4c324864b216a1df43bc810b0072122c056862100760c14179403b815a040c8f6834b02d215f4302808c807311ec063801d0c52169c349864b216a1df490987790216191c82f8465079e01443e9800303fe467c02c8039121603040308143053e3e340f54039a426031c00e86290b4e1a4c32590b50efa1de408587d30fee141c323846500a21a249248d8f0ee648840b485790c1206ac04d801d0a0e031c31485a70d26192c85a877d24261de4085800b16c2002c86f88990e3e00ec36080388077002c55a8a9d150602c4553401d8c5211941e780512426031c3e98003003a02d494a848b0c9a4b6c1e980e50fee069c04083870c4203ba015c8990d82239463680a9084d007600e800b16c2011405b8118803b0114314846500a2484c3cd8003003a417c349864b0cc242d458e876d00762b5407283d30eda0f3c0d78119031e2cc401586132576131444c871f0ba212a40e880ab02aa0204179403b96622c9c263802a803b014431484650fa6000c2c285af0aea00747d5864b163a2b540d7805f019e2cb491a803a80bf3acc24d8eca803b16bc3148465079e0144909879b018e) (ReplayFast.packedGroup 4 0x120498e86431f0a02444bc8c710026161403c8647087617841f081f30ffe015c28880d70b760c2401b807d122e0c9c89b4017801e002c00b80391942001c2d1931d000e00540078017007218bc0058ca10b46000c0298011000a0c5c201841f0146223491087291f1a459c7f18104802f005426a8001001a004401180f5043a2264387807909aa000401180290019003e00a80070006004400e80448013027c0048052801b094c002c015000a008c000807926120e3441d800c800b005c03c80150032011400d8b1d000a10ec003850700ce040400780390232067406d8282802f005c03c801b803e034200bc079163a005c16c80dc802f006c08c81c9042a005c003401f807a005200dcb1d00f2001400d843a802f19dc8148016800b00540038d6d000619e40228053000a008c00f802100f21e8441c8b1d002612da011c04d16c100860118118803f005420d80071ada011400a8003003b1014029400f803a3282002c7350003003c58e800f196a00040038003003e0f84002845503e6003c5518fb10033001c00180528003001c001801f07c2001422a800f0d1200e431581bb045e121c4eb864301221224323867900ae006464c84ab0062014c00087a1052600d4008826b0f7e024c20f401f800e19dc3218007001e00e44bc823104a6)) (q (ReplayFast.packedGroup 2 0x12141498005963a0006000800500162d84006929d11321c3c014807880030004042847b002900160008487002900060038011001a005400b800300a6001401c800100b6008a002c017000a003c7c2843a801f003408b8282800b0054001800f0c56005c00680f90d12001433f855d062e002c5b081bb045e) (q (ReplayFast.packedGroup 1 0x27c00a8005163a00042448bf2800b001c004800d001600145f9400b996a0054005801100462c74007847f18e1003e02182828017005400180091966) (ReplayFast.packedGroup 0 0x1c00a800300a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31788 : (runProg 6 (evenMask 217) (s31788,get4 s31788 0) p31788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h16 h28 h56 h64 h78 h86 h92 h95 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 Z3121 45),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 Z664 109),(R (R Z4720 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u28 Z1421 28),(R (R Z5577 u56 56) u120 120),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u107 Z2237 107),Z6976,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z160,Z3420,Z160,Z160⟩,⟨Z985,(R (R Z4975 u56 56) u120 120),Z985,Z985⟩,⟨(R u95 Z1614 95),Z5744,(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7302 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z328,Z3649,Z328,Z328⟩,⟨Z1105,(R Z5131 u78 78),Z1105,Z1105⟩,⟨Z1883,Z6006,Z1883,Z1883⟩,⟨(R u113 Z2603 113),Z7430,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨Z1254,(R (R Z5317 u86 86) u96 96),Z1254,Z1254⟩,⟨Z2047,(R Z6775 u16 16),Z2047,Z2047⟩,Z2833⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 Z3216 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u95 Z753 95),(R Z4805 u86 86),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨Z1466,(R Z5614 u96 96),Z1466,Z1466⟩,⟨(R u107 Z2270 107),(R Z7059 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z186,Z3467,Z186,Z186⟩,⟨Z1002,(R Z5016 u96 96),Z1002,Z1002⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5770 u56 56) u96 96) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2493 49),(R Z7323 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z352,Z3707,Z352,Z352⟩,⟨Z1155,(R (R (R Z5155 u78 78) u96 96) u126 126),Z1155,Z1155⟩,⟨Z1949,Z6314,Z1949,Z1949⟩,⟨Z2662,Z7508,Z2662,Z2662⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4238 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u28 Z1308 28),(R (R (R Z5378 u56 56) u96 96) u120 120),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z2079,Z6830,Z2079,Z2079⟩,Z2958⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4865 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1517,(R Z5652 u126 126),Z1517,Z1517⟩,⟨(R u45 Z2310 45),Z7141,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3522,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1031,(R (R (R Z5052 u56 56) u120 120) u126 126),Z1031,Z1031⟩,⟨Z1781,(R (R Z5807 u56 56) u120 120),Z1781,Z1781⟩,⟨(R u113 Z2516 113),(R Z7346 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z380,Z3758,Z380,Z380⟩,⟨(R u95 Z1185 95),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z1981,Z6458,Z1981,Z1981⟩,⟨(R u113 Z2708 113),Z7601,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4497 u56 56) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1324,(R (R Z5429 u86 86) u126 126),Z1324,Z1324⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6889,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2996⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z931 u86 86),(R Z4910 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1539,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1539,Z1539⟩,⟨Z2329,Z7206,Z2329,Z2329⟩⟩,⟨⟨Z272,Z3587,Z272,Z272⟩,⟨Z1067,(R (R Z5105 u78 78) u96 96),Z1067,Z1067⟩,⟨Z1852,(R (R Z5849 u56 56) u120 120),Z1852,Z1852⟩,⟨(R u113 Z2550 113),(R Z7384 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z396,Z3816,Z396,Z396⟩,⟨Z1209,(R (R (R Z5273 u56 56) u96 96) u120 120),Z1209,Z1209⟩,⟨Z2006,(R Z6732 u16 16),Z2006,Z2006⟩,⟨(R (R Z2781 u120 120) u126 126),Z7778,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z609,(R (R Z4606 u56 56) u120 120),Z609,Z609⟩,⟨Z1360,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1360,Z1360⟩,⟨Z2205,Z6933,Z2205,Z2205⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3147 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z692 u16 16),(R Z4751 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u28 Z1425 28),(R (R Z5583 u56 56) u120 120),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u107 Z2241 107),Z6988,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z164,Z3439,Z164,Z164⟩,⟨Z990,(R (R Z4987 u56 56) u120 120),Z990,Z990⟩,⟨(R u95 Z1618 95),(R (R Z5749 u56 56) u120 120),(R u95 Z1618 95),(R u95 Z1618 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7307 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z335,Z3656,Z335,Z335⟩,⟨Z1109,(R (R Z5136 u78 78) u126 126),Z1109,Z1109⟩,⟨Z1887,Z6133,Z1887,Z1887⟩,⟨(R u113 Z2613 113),Z7442,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z475,Z3879,Z475,Z475⟩,⟨Z1276,(R Z5324 u86 86),Z1276,Z1276⟩,⟨Z2051,Z6784,Z2051,Z2051⟩,(R Z2837 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u95 Z3255 95),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u95 Z767 95),(R Z4824 u126 126),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨(R u95 Z1493 95),(R (R Z5628 u56 56) u120 120),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨(R u107 Z2274 107),Z7070,(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z190,Z3493,Z190,Z190⟩,⟨(R u28 Z1006 28),(R Z5020 u96 96),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1731,(R (R (R Z5775 u56 56) u96 96) u120 120),Z1731,Z1731⟩,⟨(R u49 Z2502 49),(R Z7328 u16 16),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z357,Z3715,Z357,Z357⟩,⟨Z1164,(R (R Z5163 u78 78) u126 126),Z1164,Z1164⟩,⟨Z1959,Z6350,Z1959,Z1959⟩,⟨Z2670,Z7534,Z2670,Z2670⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4298 u56 56) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1312,(R Z5388 u126 126),Z1312,Z1312⟩,⟨Z2086,Z6851,Z2086,Z2086⟩,Z2968⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3322,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4885 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1522,(R Z5661 u126 126),Z1522,Z1522⟩,⟨(R u109 Z2315 109),(R Z7175 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3543,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1038,(R Z5061 u78 78),Z1038,Z1038⟩,⟨Z1807,(R Z5816 u126 126),Z1807,Z1807⟩,⟨Z2522,(R Z7351 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z384,Z3763,Z384,Z384⟩,⟨(R u95 Z1189 95),(R (R (R Z5218 u56 56) u86 86) u120 120),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z1986,Z6480,Z1986,Z1986⟩,⟨(R u113 Z2718 113),Z7654,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z565,(R Z4506 u126 126),Z565,Z565⟩,⟨Z1338,(R (R (R Z5439 u56 56) u86 86) u120 120),Z1338,Z1338⟩,⟨Z2155,Z6908,Z2155,Z2155⟩,(R u43 Z3009 43)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3378,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R Z4918 u78 78),Z936,Z936⟩,⟨Z1545,(R Z5708 u96 96),Z1545,Z1545⟩,⟨(R u45 Z2333 45),Z7239,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3596,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1091 u86 86),(R Z5109 u78 78),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1859,(R (R Z5857 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2554 113),(R Z7393 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z402,Z3825,Z402,Z402⟩,⟨Z1222,(R (R Z5281 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2020,(R Z6748 u16 16),Z2020,Z2020⟩,⟨(R (R Z2785 u86 86) u126 126),Z7784,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4658 u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u95 Z1397 95),(R (R (R (R Z5504 u56 56) u86 86) u120 120) u126 126),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u43 Z2218 43),Z6940,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u64 (R u28 Z3070 28) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3160 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z696,(R Z4761 u78 78),Z696,Z696⟩,⟨(R u28 Z1430 28),(R (R Z5594 u56 56) u120 120),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2245 43),Z7005,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z172,Z3455,Z172,Z172⟩,⟨(R u28 Z994 28),Z4999,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R (R u95 Z1622 95) u96 96),(R Z5755 u96 96),(R (R u95 Z1622 95) u96 96),(R (R u95 Z1622 95) u96 96)⟩,⟨Z2476,(R Z7313 u16 16),Z2476,Z2476⟩⟩,⟨⟨Z343,Z3674,Z343,Z343⟩,⟨Z1113,(R (R Z5146 u78 78) u126 126),Z1113,Z1113⟩,⟨(R u45 Z1892 45),(R Z6235 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,Z7457,Z2626,Z2626⟩⟩,⟨⟨Z484,(R (R Z4034 u56 56) u120 120),Z484,Z484⟩,⟨Z1286,(R (R Z5348 u56 56) u120 120),Z1286,Z1286⟩,⟨Z2058,Z6797,Z2058,Z2058⟩,(R u113 Z2921 113)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3268 64),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z812,Z4846,Z812,Z812⟩,⟨Z1497,Z5640,Z1497,Z1497⟩,⟨(R u107 Z2278 107),Z7098,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z194,Z3500,Z194,Z194⟩,⟨Z1016,(R Z5034 u126 126),Z1016,Z1016⟩,⟨Z1755,(R (R Z5781 u96 96) u126 126),Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R Z7334 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z365,Z3722,Z365,Z365⟩,⟨(R u95 Z1176 95),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u95 Z1176 95),(R u95 Z1176 95)⟩,⟨Z1966,Z6406,Z1966,Z1966⟩,⟨(R Z2677 u120 120),Z7553,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4354 u56 56) u86 86) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1316,(R (R (R Z5413 u56 56) u120 120) u126 126),Z1316,Z1316⟩,⟨(R Z2096 u120 120),Z6863,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2975⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3327,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z904,(R (R Z4898 u56 56) u120 120),Z904,Z904⟩,⟨Z1527,(R (R Z5670 u96 96) u126 126),Z1527,Z1527⟩,⟨(R u109 Z2321 109),(R Z7181 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z256,Z3553,Z256,Z256⟩,⟨Z1042,(R Z5067 u78 78),Z1042,Z1042⟩,⟨(R u107 Z1828 107),(R (R Z5832 u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),(R Z7366 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z388,Z3793,Z388,Z388⟩,⟨Z1193,(R Z5248 u96 96),Z1193,Z1193⟩,⟨Z1990,Z6588,Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z7658,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u28 Z581 28),(R Z4568 u96 96),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1342,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1342,Z1342⟩,⟨Z2176,(R Z6920 u16 16),Z2176,Z2176⟩,(R u107 Z3028 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3393,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z959,Z4939,Z959,Z959⟩,⟨(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126),(R (R (R Z5713 u56 56) u96 96) u120 120),(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1569 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R u45 Z2337 45),Z7263,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3613,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1097,(R Z5115 u78 78),Z1097,Z1097⟩,⟨Z1869,(R (R (R Z5864 u56 56) u120 120) u126 126),Z1869,Z1869⟩,⟨(R u113 Z2558 113),Z7406,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z429,Z3845,Z429,Z429⟩,⟨(R Z1227 u56 56),Z5300,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2028,(R Z6765 u16 16),Z2028,Z2028⟩,⟨Z2807,Z7791,Z2807,Z2807⟩⟩,⟨⟨(R u45 Z622 45),(R Z4688 u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u95 Z1404 95),(R Z5544 u96 96),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨(R u43 Z2225 43),Z6950,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3173 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z4780 u56 56) u120 120),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u28 Z1434 28),(R (R Z5604 u56 56) u120 120),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨(R u43 Z2250 43),(R Z7053 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z181,Z3462,Z181,Z181⟩,⟨(R u28 Z998 28),Z5009,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u64 (R u28 Z1638 28) 64),(R (R (R Z5764 u56 56) u96 96) u120 120),(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,⟨(R Z2485 u128 128),(R Z7317 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z348,Z3683,Z348,Z348⟩,⟨Z1149,(R (R Z5151 u78 78) u96 96),Z1149,Z1149⟩,⟨(R u109 Z1925 109),(R Z6258 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2651 u56 56),Z7489,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z499,(R (R (R Z4174 u56 56) u78 78) u120 120),Z499,Z499⟩,⟨Z1304,Z5360,Z1304,Z1304⟩,⟨Z2067,Z6812,Z2067,Z2067⟩,Z2942⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3277 64),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z827 u78 78) u96 96),(R Z4859 u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u95 Z1504 95),(R (R Z5647 u56 56) u120 120),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u45 Z2305 45),Z7114,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3506,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1022,(R Z5045 u126 126),Z1022,Z1022⟩,⟨Z1775,(R (R Z5786 u96 96) u126 126),Z1775,Z1775⟩,⟨(R u113 Z2512 113),(R Z7339 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3737,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1180,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1180,Z1180⟩,⟨Z1973,Z6430,Z1973,Z1973⟩,⟨(R u49 Z2682 49),Z7584,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4454 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 Z1320 28),(R Z5418 u86 86),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨Z2102,Z6871,Z2102,Z2102⟩,Z2988⟩⟩,⟨⟨⟨Z88,Z3345,Z88,Z88⟩,⟨Z923,(R Z4903 u126 126),Z923,Z923⟩,⟨Z1532,(R (R Z5694 u56 56) u120 120),Z1532,Z1532⟩,⟨(R u109 Z2325 109),(R Z7186 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z263,Z3560,Z263,Z263⟩,⟨Z1057,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1057,Z1057⟩,⟨Z1841,(R (R Z5839 u56 56) u120 120),Z1841,Z1841⟩,⟨(R u49 Z2530 49),(R Z7378 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z392,Z3800,Z392,Z392⟩,⟨Z1202,Z5265,Z1202,Z1202⟩,⟨Z1994,(R Z6715 u16 16),Z1994,Z1994⟩,⟨(R Z2755 u56 56),Z7701,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z596,(R (R (R Z4575 u56 56) u96 96) u120 120),Z596,Z596⟩,⟨Z1352,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1352,Z1352⟩,⟨Z2201,(R Z6926 u16 16),Z2201,Z2201⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨Z139,Z3412,Z139,Z139⟩,⟨Z970,(R Z4950 u126 126),Z970,Z970⟩,⟨(R u95 Z1610 95),(R (R Z5734 u56 56) u120 120),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 Z2357 109),(R Z7296 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z310,Z3635,Z310,Z310⟩,⟨Z1101,(R (R Z5125 u78 78) u126 126),Z1101,Z1101⟩,⟨Z1878,(R (R (R Z5871 u56 56) u120 120) u126 126),Z1878,Z1878⟩,⟨(R u49 Z2588 49),Z7417,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z443 65),Z3854,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1250 u86 86) u120 120),(R (R (R Z5308 u56 56) u120 120) u126 126),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2041,(R Z6770 u16 16),Z2041,Z2041⟩,Z2827⟩,⟨⟨(R u109 Z657 109),(R (R Z4712 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u28 Z1417 28),(R (R Z5568 u56 56) u120 120),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u107 Z2230 107),Z6962,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3104 u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 Z3124 45),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z665 u78 78),(R Z4730 u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u28 Z1422 28),Z5578,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u107 Z2238 107),Z6978,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z161,Z3432,Z161,Z161⟩,⟨Z986,(R Z4981 u96 96),Z986,Z986⟩,⟨(R u95 Z1615 95),(R Z5745 u126 126),(R u95 Z1615 95),(R u95 Z1615 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7303 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z330,Z3652,Z330,Z330⟩,⟨Z1106,(R Z5132 u78 78),Z1106,Z1106⟩,⟨Z1884,Z6008,Z1884,Z1884⟩,⟨(R u113 Z2604 113),Z7435,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z463,Z3874,Z463,Z463⟩,⟨Z1255,(R Z5319 u86 86),Z1255,Z1255⟩,⟨Z2048,(R Z6777 u16 16),Z2048,Z2048⟩,(R Z2834 u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3237 u31 31),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z755,(R (R (R Z4809 u56 56) u86 86) u120 120),Z755,Z755⟩,⟨Z1471,(R (R Z5615 u96 96) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2271 107),(R Z7061 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z187,Z3488,Z187,Z187⟩,⟨(R u28 Z1003 28),(R (R (R Z5017 u56 56) u96 96) u120 120),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5771 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),(R Z7325 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z353,Z3708,Z353,Z353⟩,⟨Z1158,(R (R Z5156 u78 78) u96 96),Z1158,Z1158⟩,⟨Z1950,Z6316,Z1950,Z1950⟩,⟨Z2663,Z7513,Z2663,Z2663⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4240 u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u28 Z1309 28),(R Z5379 u96 96),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2080,Z6833,Z2080,Z2080⟩,Z2959⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3319,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4866 u96 96) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1519,Z5658,Z1519,Z1519⟩,⟨(R u45 Z2311 45),Z7142,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3524,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1034,(R (R Z5053 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1782,(R (R Z5811 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2517 113),(R Z7347 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z381,Z3759,Z381,Z381⟩,⟨Z1186,(R (R Z5190 u78 78) u126 126),Z1186,Z1186⟩,⟨Z1982,Z6460,Z1982,Z1982⟩,⟨(R u113 Z2712 113),Z7602,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4498 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1325,(R (R Z5433 u86 86) u96 96),Z1325,Z1325⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6892,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2997 u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3359,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z932 u86 86),(R (R Z4911 u78 78) u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1540,(R (R Z5704 u56 56) u120 120),Z1540,Z1540⟩,⟨(R u45 Z2330 45),Z7218,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z273,Z3589,Z273,Z273⟩,⟨Z1068,(R Z5106 u78 78),Z1068,Z1068⟩,⟨Z1853,(R Z5850 u126 126),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z7386 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z397,Z3817,Z397,Z397⟩,⟨Z1212,(R Z5274 u96 96),Z1212,Z1212⟩,⟨Z2012,Z6736,Z2012,Z2012⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),Z7780,(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4634 u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u28 Z1362 28),(R Z5496 u86 86),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2206,Z6934,Z2206,Z2206⟩,(R u28 Z3061 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u109 Z3150 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z693 u16 16),(R Z4754 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u28 Z1426 28),Z5589,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨Z2242,Z7002,Z2242,Z2242⟩⟩,⟨⟨Z165,Z3451,Z165,Z165⟩,⟨(R u28 Z991 28),Z4988,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R (R u95 Z1619 95) u96 96),(R Z5750 u126 126),(R (R u95 Z1619 95) u96 96),(R (R u95 Z1619 95) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7308 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z336,Z3660,Z336,Z336⟩,⟨Z1110,(R (R Z5138 u78 78) u96 96),Z1110,Z1110⟩,⟨Z1888,Z6182,Z1888,Z1888⟩,⟨(R u113 Z2614 113),Z7454,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z478,Z3880,Z478,Z478⟩,⟨Z1278,(R Z5330 u96 96),Z1278,Z1278⟩,⟨Z2053,Z6787,Z2053,Z2053⟩,(R Z2838 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3258 u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z772,(R (R Z4834 u56 56) u120 120),Z772,Z772⟩,⟨(R u95 Z1494 95),Z5629,(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u107 Z2275 107),Z7073,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z191,Z3495,Z191,Z191⟩,⟨(R u28 Z1007 28),(R (R Z5025 u56 56) u120 120),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1742,(R (R Z5777 u96 96) u126 126),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(R Z7329 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z359,Z3716,Z359,Z359⟩,⟨Z1167,(R Z5165 u78 78),Z1167,Z1167⟩,⟨Z1962,Z6366,Z1962,Z1962⟩,⟨Z2674,Z7535,Z2674,Z2674⟩⟩,⟨⟨Z512,(R Z4306 u126 126),Z512,Z512⟩,⟨Z1313,(R (R Z5404 u56 56) u120 120),Z1313,Z1313⟩,⟨Z2088,Z6852,Z2088,Z2088⟩,Z2970⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3324,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4887 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1523,(R Z5667 u96 96),Z1523,Z1523⟩,⟨(R u109 Z2316 109),(R Z7176 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z244,Z3545,Z244,Z244⟩,⟨(R Z1039 u92 92),(R (R Z5063 u78 78) u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u107 Z1815 107),(R (R Z5819 u56 56) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),(R Z7363 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z385,Z3764,Z385,Z385⟩,⟨Z1190,(R Z5225 u96 96),Z1190,Z1190⟩,⟨Z1987,Z6582,Z1987,Z1987⟩,⟨(R u113 Z2719 113),Z7655,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u28 Z568 28),(R Z4508 u126 126),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1339,(R (R Z5441 u86 86) u126 126),Z1339,Z1339⟩,⟨Z2170,(R Z6917 u16 16),Z2170,Z2170⟩,(R u43 Z3011 43)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3382,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z941,(R (R Z4919 u78 78) u126 126),Z941,Z941⟩,⟨(R (R (R Z1566 u78 78) u86 86) u96 96),(R Z5709 u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96),(R (R (R Z1566 u78 78) u86 86) u96 96)⟩,⟨(R u45 Z2334 45),Z7246,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z296 u86 86),Z3598,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1093 u86 86),(R (R (R Z5111 u56 56) u78 78) u120 120),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1862,(R (R (R Z5858 u56 56) u120 120) u126 126),Z1862,Z1862⟩,⟨(R u113 Z2555 113),Z7399,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z406,Z3830,Z406,Z406⟩,⟨(R Z1223 u56 56),(R (R Z5288 u56 56) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2021,Z6755,Z2021,Z2021⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),Z7785,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4660 u56 56) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u95 Z1398 95),(R (R (R Z5505 u56 56) u86 86) u120 120),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u43 Z2221 43),Z6941,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3165,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z697 u16 16),(R (R (R Z4764 u56 56) u78 78) u120 120),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u28 Z1431 28),Z5595,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u43 Z2246 43),Z7006,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z175,Z3456,Z175,Z175⟩,⟨Z995,(R Z5000 u126 126),Z995,Z995⟩,⟨(R (R u95 Z1623 95) u96 96),(R (R (R Z5757 u56 56) u96 96) u120 120),(R (R u95 Z1623 95) u96 96),(R (R u95 Z1623 95) u96 96)⟩,⟨(R Z2482 u128 128),(R Z7314 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z344,Z3675,Z344,Z344⟩,⟨Z1114,(R (R Z5148 u78 78) u96 96),Z1114,Z1114⟩,⟨(R u45 Z1905 45),(R Z6236 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2628,Z7458,Z2628,Z2628⟩⟩,⟨⟨Z485,(R (R Z4036 u56 56) u120 120),Z485,Z485⟩,⟨Z1290,Z5349,Z1290,Z1290⟩,⟨Z2060,Z6800,Z2060,Z2060⟩,(R u113 Z2928 113)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3271 64),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z821,(R Z4847 u126 126),Z821,Z821⟩,⟨Z1500,(R (R Z5643 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2299 45),Z7107,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3501,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1018,(R (R Z5038 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1756,(R (R (R Z5783 u56 56) u96 96) u120 120),Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R Z7336 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z366,Z3724,Z366,Z366⟩,⟨Z1177,(R (R Z5176 u78 78) u126 126),Z1177,Z1177⟩,⟨Z1967,Z6414,Z1967,Z1967⟩,⟨(R Z2679 u120 120),Z7569,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4356 u56 56) u86 86) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1317,(R (R Z5414 u56 56) u120 120),Z1317,Z1317⟩,⟨(R Z2098 u120 120),Z6866,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z2976⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3328,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z905,(R (R (R Z4899 u56 56) u120 120) u126 126),Z905,Z905⟩,⟨Z1528,(R (R Z5676 u56 56) u120 120),Z1528,Z1528⟩,⟨(R u109 Z2322 109),(R Z7182 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z258,Z3555,Z258,Z258⟩,⟨Z1044,(R Z5068 u78 78),Z1044,Z1044⟩,⟨Z1833,(R (R (R Z5833 u56 56) u120 120) u126 126),Z1833,Z1833⟩,⟨(R u49 Z2527 49),(R Z7367 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z389,Z3794,Z389,Z389⟩,⟨(R u95 Z1194 95),(R (R Z5254 u56 56) u120 120),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z1991,Z6593,Z1991,Z1991⟩,⟨Z2731,Z7670,Z2731,Z2731⟩⟩,⟨⟨(R Z587 u16 16),(R Z4572 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1343,(R (R Z5454 u86 86) u96 96),Z1343,Z1343⟩,⟨Z2177,(R Z6921 u16 16),Z2177,Z2177⟩,(R u107 Z3031 107)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3395,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,Z4943,Z960,Z960⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R Z5715 u96 96) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u45 Z2338 45),(R Z7293 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z300,Z3620,Z300,Z300⟩,⟨Z1098,(R Z5116 u78 78),Z1098,Z1098⟩,⟨Z1873,(R (R Z5865 u56 56) u120 120),Z1873,Z1873⟩,⟨Z2575,Z7411,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z434 65),Z3847,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1233,(R (R Z5303 u56 56) u120 120),Z1233,Z1233⟩,⟨Z2029,(R Z6766 u16 16),Z2029,Z2029⟩,⟨(R Z2808 u56 56),Z7794,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4694 u56 56) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1410 u92 92),(R (R (R Z5547 u56 56) u96 96) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2226 107),Z6953,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3176,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z748 u16 16) u31 31),Z4790,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u28 Z1435 28),(R Z5606 u126 126),(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨(R u43 Z2251 43),(R Z7054 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z182,Z3463,Z182,Z182⟩,⟨Z999,(R Z5010 u126 126),Z999,Z999⟩,⟨(R u64 Z1640 64),(R Z5765 u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2486 u128 128),(R Z7318 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z349,Z3684,Z349,Z349⟩,⟨Z1151,(R (R Z5152 u78 78) u96 96),Z1151,Z1151⟩,⟨(R u109 Z1931 109),(R Z6278 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2652,Z7492,Z2652,Z2652⟩⟩,⟨⟨Z501,(R (R (R Z4176 u56 56) u78 78) u120 120),Z501,Z501⟩,⟨Z1305,(R Z5361 u126 126),Z1305,Z1305⟩,⟨(R Z2070 u56 56),Z6820,(R Z2070 u56 56),(R Z2070 u56 56)⟩,Z2946⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 Z3280 64),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z4860 u96 96),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u95 Z1505 95),(R (R (R Z5648 u56 56) u120 120) u126 126),(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u45 Z2306 45),Z7119,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3517,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1025,(R (R Z5047 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1778,(R (R Z5792 u56 56) u120 120),Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R Z7340 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3739,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1181,(R (R Z5185 u78 78) u126 126),Z1181,Z1181⟩,⟨Z1975,Z6434,Z1975,Z1975⟩,⟨(R u49 Z2688 49),Z7598,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4456 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 Z1321 28),(R (R Z5421 u86 86) u96 96),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6872,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2992⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3351,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z924,(R (R Z4906 u78 78) u86 86),Z924,Z924⟩,⟨Z1533,(R (R Z5698 u56 56) u120 120),Z1533,Z1533⟩,⟨(R u109 Z2326 109),Z7191,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z267,Z3561,Z267,Z267⟩,⟨Z1063,(R (R Z5086 u78 78) u126 126),Z1063,Z1063⟩,⟨Z1849,(R (R Z5843 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2531 49),(R Z7379 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z393,Z3810,Z393,Z393⟩,⟨Z1203,(R Z5268 u96 96),Z1203,Z1203⟩,⟨Z1995,Z6719,Z1995,Z1995⟩,⟨(R Z2756 u56 56),Z7702,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z602,(R (R (R Z4576 u56 56) u96 96) u120 120),Z602,Z602⟩,⟨Z1353,(R (R (R Z5484 u56 56) u86 86) u120 120),Z1353,Z1353⟩,⟨Z2202,(R Z6927 u16 16),Z2202,Z2202⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨Z141,Z3415,Z141,Z141⟩,⟨Z980,(R Z4954 u86 86),Z980,Z980⟩,⟨(R u95 Z1611 95),(R (R Z5739 u56 56) u120 120),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 Z2360 109),(R Z7298 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z318,Z3637,Z318,Z318⟩,⟨Z1102,(R (R Z5128 u78 78) u96 96),Z1102,Z1102⟩,⟨Z1879,Z5903,Z1879,Z1879⟩,⟨(R u49 Z2590 49),Z7419,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3861,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1251 u86 86) u96 96) u120 120),(R (R Z5309 u56 56) u120 120),(R (R (R Z1251 u86 86) u96 96) u120 120),(R (R (R Z1251 u86 86) u96 96) u120 120)⟩,⟨Z2043,(R Z6772 u16 16),Z2043,Z2043⟩,Z2828⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4714 u56 56) u120 120) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u28 Z1418 28),Z5569,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u107 Z2232 107),Z6965,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 Z3143 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z676,(R Z4736 u86 86),Z676,Z676⟩,⟨(R u28 Z1423 28),(R (R Z5581 u56 56) u120 120),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u107 Z2239 107),Z6979,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z162,Z3433,Z162,Z162⟩,⟨Z988,Z4982,Z988,Z988⟩,⟨(R u95 Z1616 95),(R (R Z5747 u56 56) u120 120),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7304 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z331,Z3653,Z331,Z331⟩,⟨Z1107,(R Z5133 u78 78),Z1107,Z1107⟩,⟨Z1885,Z6050,Z1885,Z1885⟩,⟨(R u113 Z2605 113),Z7440,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z471,Z3875,Z471,Z471⟩,⟨Z1270,(R Z5321 u86 86),Z1270,Z1270⟩,⟨Z2049,Z6779,Z2049,Z2049⟩,(R Z2835 u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u95 Z3250 95),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u95 Z756 95),(R Z4816 u96 96),(R u95 Z756 95),(R u95 Z756 95)⟩,⟨(R Z1489 u31 31),(R (R Z5621 u56 56) u120 120),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u107 Z2272 107),(R Z7062 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z188,Z3489,Z188,Z188⟩,⟨(R u28 Z1004 28),(R Z5018 u96 96),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5772 u96 96) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),(R Z7326 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z354,Z3710,Z354,Z354⟩,⟨Z1160,(R Z5158 u78 78),Z1160,Z1160⟩,⟨Z1955,Z6332,Z1955,Z1955⟩,⟨Z2668,Z7532,Z2668,Z2668⟩⟩,⟨⟨Z509,(R Z4248 u126 126),Z509,Z509⟩,⟨(R u28 Z1310 28),Z5382,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2082,Z6849,Z2082,Z2082⟩,Z2962⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3320,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4872 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1520,(R (R Z5659 u56 56) u120 120),Z1520,Z1520⟩,⟨(R u45 Z2312 45),(R Z7173 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3525,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1036 u92 92),(R Z5056 u126 126),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1784,(R (R (R Z5812 u56 56) u120 120) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2518 113),(R Z7348 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z382,Z3760,Z382,Z382⟩,⟨Z1187,(R (R Z5204 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1984,Z6476,Z1984,Z1984⟩,⟨(R u113 Z2713 113),Z7634,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4499 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1326,(R Z5434 u86 86),Z1326,Z1326⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6895,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2998 u126 126)⟩⟩,⟨⟨⟨Z113,Z3372,Z113,Z113⟩,⟨Z933,(R Z4916 u78 78),Z933,Z933⟩,⟨Z1541,(R Z5705 u126 126),Z1541,Z1541⟩,⟨(R u45 Z2331 45),Z7227,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z277,Z3591,Z277,Z277⟩,⟨(R Z1089 u86 86),(R Z5107 u78 78),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1856,(R (R Z5853 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z7388 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z398,Z3818,Z398,Z398⟩,⟨Z1215,(R (R Z5275 u96 96) u126 126),Z1215,Z1215⟩,⟨Z2017,Z6739,Z2017,Z2017⟩,⟨(R (R Z2783 u86 86) u120 120),Z7782,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z613,(R (R Z4636 u56 56) u120 120),Z613,Z613⟩,⟨(R u28 Z1364 28),(R (R (R Z5499 u56 56) u86 86) u120 120),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u43 Z2214 43),Z6935,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u64 (R u28 Z3065 28) 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u109 Z3151 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z694 u16 16),(R Z4757 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u28 Z1427 28),Z5590,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u43 Z2243 43),Z7003,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z166,Z3452,Z166,Z166⟩,⟨Z992,(R Z4989 u126 126),Z992,Z992⟩,⟨(R (R u95 Z1620 95) u96 96),(R Z5752 u126 126),(R (R u95 Z1620 95) u96 96),(R (R u95 Z1620 95) u96 96)⟩,⟨Z2435,(R Z7309 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z340,Z3671,Z340,Z340⟩,⟨Z1111,(R Z5143 u78 78),Z1111,Z1111⟩,⟨Z1889,(R Z6233 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2616 113),Z7455,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,⟨Z1279,(R (R Z5336 u56 56) u120 120),Z1279,Z1279⟩,⟨Z2054,Z6788,Z2054,Z2054⟩,Z2893⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3265 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z808,Z4835,Z808,Z808⟩,⟨(R u95 Z1495 95),(R (R Z5634 u56 56) u120 120),(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u107 Z2276 107),Z7083,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z192,Z3496,Z192,Z192⟩,⟨Z1008,Z5026,Z1008,Z1008⟩,⟨Z1752,(R (R (R Z5779 u56 56) u96 96) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2506 113),(R Z7330 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z360,Z3719,Z360,Z360⟩,⟨(R Z1173 u31 31),(R (R (R Z5168 u56 56) u78 78) u120 120),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1964,Z6368,Z1964,Z1964⟩,⟨(R Z2675 u120 120),Z7536,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4308 u126 126),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1314,Z5405,Z1314,Z1314⟩,⟨Z2090,Z6853,Z2090,Z2090⟩,Z2971⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3325,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,(R (R Z4890 u56 56) u120 120),Z883,Z883⟩,⟨Z1525,(R (R (R Z5668 u56 56) u96 96) u120 120),Z1525,Z1525⟩,⟨(R u109 Z2317 109),(R Z7177 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z247,Z3546,Z247,Z247⟩,⟨(R Z1040 u92 92),(R Z5064 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u107 Z1818 107),(R (R Z5824 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),(R Z7364 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z386,Z3765,Z386,Z386⟩,⟨(R u95 Z1191 95),(R (R Z5231 u56 56) u120 120),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z1988,Z6584,Z1988,Z1988⟩,⟨(R u113 Z2720 113),Z7656,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u28 Z573 28),(R (R Z4540 u56 56) u120 120),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1340,(R (R Z5444 u86 86) u96 96),Z1340,Z1340⟩,⟨Z2172,(R Z6918 u16 16),Z2172,Z2172⟩,(R u43 Z3015 43)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3388,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z957,(R (R Z4933 u56 56) u120 120),Z957,Z957⟩,⟨(R (R (R Z1567 u86 86) u96 96) u126 126),(R Z5711 u96 96),(R (R (R Z1567 u86 86) u96 96) u126 126),(R (R (R Z1567 u86 86) u96 96) u126 126)⟩,⟨(R u45 Z2335 45),Z7258,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3599,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1094,(R Z5112 u78 78),Z1094,Z1094⟩,⟨Z1863,(R (R Z5859 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z7402,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3842,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1224 u56 56),(R (R Z5294 u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2022,Z6758,Z2022,Z2022⟩,⟨Z2787,Z7787,Z2787,Z2787⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4678 u56 56) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1400,(R (R Z5517 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u43 Z2223 43),Z6942,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3169 64),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,(R (R Z4766 u78 78) u126 126),Z724,Z724⟩,⟨(R u28 Z1432 28),(R Z5596 u126 126),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u43 Z2247 43),Z7027,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z176,Z3458,Z176,Z176⟩,⟨Z996,(R Z5002 u96 96),Z996,Z996⟩,⟨(R u95 Z1624 95),(R Z5758 u96 96),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨Z2483,(R Z7315 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z346,Z3680,Z346,Z346⟩,⟨Z1115,(R (R Z5149 u78 78) u96 96),Z1115,Z1115⟩,⟨(R u109 Z1918 109),(R Z6242 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2649 u56 56),Z7459,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z488,(R (R Z4106 u56 56) u120 120),Z488,Z488⟩,⟨Z1301,(R Z5350 u126 126),Z1301,Z1301⟩,⟨Z2062,Z6801,Z2062,Z2062⟩,(R u113 Z2934 113)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3274 64),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4849 u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1501,Z5644,Z1501,Z1501⟩,⟨(R u45 Z2300 45),Z7109,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z199 1),Z3503,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1019,(R (R Z5043 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1768,(R (R (R (R Z5784 u56 56) u96 96) u120 120) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2510 113),(R Z7337 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z369,Z3733,Z369,Z369⟩,⟨Z1178,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1178,Z1178⟩,⟨Z1969,Z6422,Z1969,Z1969⟩,⟨(R Z2680 u120 120),Z7574,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4406 u56 56) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 Z1318 28),(R Z5415 u126 126),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R Z2099 u120 120),Z6869,(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z2986⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z906,(R (R Z4900 u56 56) u120 120),Z906,Z906⟩,⟨Z1529,(R (R Z5683 u56 56) u120 120),Z1529,Z1529⟩,⟨(R u109 Z2323 109),(R Z7183 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z261,Z3557,Z261,Z261⟩,⟨Z1045,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1045,Z1045⟩,⟨Z1837,(R (R Z5834 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u49 Z2528 49),(R Z7368 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z390,Z3795,Z390,Z390⟩,⟨Z1197,Z5255,Z1197,Z1197⟩,⟨Z1992,Z6595,Z1992,Z1992⟩,⟨Z2734,Z7698,Z2734,Z2734⟩⟩,⟨⟨Z592,(R (R (R Z4573 u56 56) u96 96) u120 120),Z592,Z592⟩,⟨Z1350,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1350,Z1350⟩,⟨Z2178,(R Z6923 u16 16),Z2178,Z2178⟩,(R u107 Z3033 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3399,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z962,Z4946,Z962,Z962⟩,⟨(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R Z5721 u56 56) u120 120),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126),(R (R (R (R Z1571 u78 78) u86 86) u96 96) u126 126)⟩,⟨(R u45 Z2339 45),(R Z7294 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z308,Z3632,Z308,Z308⟩,⟨Z1099,(R (R Z5117 u78 78) u96 96),Z1099,Z1099⟩,⟨Z1875,(R (R (R Z5869 u56 56) u120 120) u126 126),Z1875,Z1875⟩,⟨(R u49 Z2576 49),Z7412,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3848,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1248 u86 86) u96 96),Z5304,(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨Z2032,(R Z6767 u16 16),Z2032,Z2032⟩,(R Z2809 u56 56)⟩,⟨⟨(R u45 Z634 45),(R (R Z4696 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u28 Z1414 28),(R Z5548 u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u107 Z2228 107),Z6959,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3183,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z749 u16 16) u31 31),(R (R Z4795 u56 56) u120 120),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u28 Z1437 28),(R Z5611 u96 96),(R u28 Z1437 28),(R u28 Z1437 28)⟩,⟨(R u43 Z2252 43),(R Z7055 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z184,Z3464,Z184,Z184⟩,⟨(R u28 Z1000 28),(R Z5012 u96 96),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u64 (R u28 Z1643 28) 64),(R (R Z5766 u96 96) u126 126),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨(R u49 Z2490 49),(R Z7320 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z350,Z3688,Z350,Z350⟩,⟨Z1152,(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),Z1152,Z1152⟩,⟨Z1939,Z6298,Z1939,Z1939⟩,⟨(R Z2653 u56 56),Z7503,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z505,(R (R Z4182 u78 78) u126 126),Z505,Z505⟩,⟨Z1306,Z5370,Z1306,Z1306⟩,⟨Z2076,Z6823,Z2076,Z2076⟩,Z2953⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3283 64),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4861 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u95 Z1506 95),(R (R Z5649 u56 56) u120 120),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u45 Z2308 45),Z7139,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3519,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1027,Z5048,Z1027,Z1027⟩,⟨Z1779,(R (R Z5798 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u113 Z2514 113),(R Z7341 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3741,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u95 Z1182 95),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u95 Z1182 95),(R u95 Z1182 95)⟩,⟨Z1976,Z6438,Z1976,Z1976⟩,⟨(R u49 Z2693 49),Z7599,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4464 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 Z1322 28),(R (R (R Z5427 u56 56) u86 86) u120 120),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6881,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2994 u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3352,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z929,(R Z4908 u78 78),Z929,Z929⟩,⟨Z1535,Z5699,Z1535,Z1535⟩,⟨(R u109 Z2327 109),Z7193,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z268,Z3581,Z268,Z268⟩,⟨Z1064,(R (R Z5096 u78 78) u86 86),Z1064,Z1064⟩,⟨Z1850,(R (R Z5847 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2532 49),(R Z7381 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z394,Z3811,Z394,Z394⟩,⟨Z1206,(R Z5270 u96 96),Z1206,Z1206⟩,⟨Z1996,Z6722,Z1996,Z1996⟩,⟨(R Z2757 u56 56),Z7703,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z604,(R Z4578 u96 96),Z604,Z604⟩,⟨(R Z1354 u92 92),(R Z5485 u86 86),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2203,(R Z6928 u16 16),Z2203,Z2203⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨Z148,Z3417,Z148,Z148⟩,⟨Z983,(R (R (R Z4962 u56 56) u86 86) u120 120),Z983,Z983⟩,⟨(R u95 Z1612 95),(R Z5741 u126 126),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7300 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z320,Z3639,Z320,Z320⟩,⟨Z1103,(R Z5129 u78 78),Z1103,Z1103⟩,⟨Z1880,Z5978,Z1880,Z1880⟩,⟨(R u49 Z2591 49),Z7425,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3866,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1252 u96 96) u120 120),(R Z5310 u126 126),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2044,(R Z6773 u16 16),Z2044,Z2044⟩,Z2830⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4716 u56 56) u120 120) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u28 Z1419 28),(R Z5570 u126 126),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2233 107),Z6967,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u109 Z3145 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z688,(R (R Z4747 u56 56) u120 120),Z688,Z688⟩,⟨(R u28 Z1424 28),(R (R (R Z5582 u56 56) u120 120) u126 126),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u107 Z2240 107),Z6983,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z163,Z3434,Z163,Z163⟩,⟨Z989,Z4985,Z989,Z989⟩,⟨(R u95 Z1617 95),(R (R (R Z5748 u56 56) u120 120) u126 126),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7305 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z334,Z3654,Z334,Z334⟩,⟨Z1108,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1108,Z1108⟩,⟨Z1886,Z6118,Z1886,Z1886⟩,⟨(R u113 Z2612 113),Z7441,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z472,Z3876,Z472,Z472⟩,⟨Z1275,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1275,Z1275⟩,⟨Z2050,Z6781,Z2050,Z2050⟩,(R Z2836 u120 120)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u95 Z3252 95),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u95 Z758 95),(R (R Z4822 u56 56) u120 120),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R Z1490 u31 31),Z5622,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u107 Z2273 107),(R Z7066 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z189,Z3491,Z189,Z189⟩,⟨Z1005,(R (R Z5019 u96 96) u126 126),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5774 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2499 49),(R Z7327 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z356,Z3712,Z356,Z356⟩,⟨Z1161,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1161,Z1161⟩,⟨Z1956,Z6336,Z1956,Z1956⟩,⟨Z2669,Z7533,Z2669,Z2669⟩⟩,⟨⟨(R Z510 u78 78),Z4266,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u28 Z1311 28),Z5387,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2084,Z6850,Z2084,Z2084⟩,Z2965⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3321,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4879 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1521,Z5660,Z1521,Z1521⟩,⟨(R u109 Z2314 109),(R Z7174 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3540,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1037 u92 92),(R Z5059 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u43 Z1789 43),(R (R Z5813 u56 56) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2521 113),(R Z7349 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z383,Z3761,Z383,Z383⟩,⟨(R u95 Z1188 95),Z5205,(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z1985,Z6478,Z1985,Z1985⟩,⟨(R u113 Z2714 113),Z7653,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z559,(R (R Z4500 u56 56) u120 120),Z559,Z559⟩,⟨Z1327,(R Z5435 u86 86),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6901 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2999⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3375,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z934 u86 86),(R (R (R Z4917 u56 56) u78 78) u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1542,(R Z5707 u126 126),Z1542,Z1542⟩,⟨(R u45 Z2332 45),Z7229,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3595,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1090 u86 86),(R Z5108 u78 78),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1858,Z5854,Z1858,Z1858⟩,⟨(R u113 Z2553 113),(R Z7390 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z399,Z3823,Z399,Z399⟩,⟨Z1218,(R Z5276 u96 96),Z1218,Z1218⟩,⟨Z2018,Z6742,Z2018,Z2018⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),Z7783,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4644 u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u28 Z1369 28),(R (R (R Z5503 u56 56) u86 86) u120 120),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u43 Z2216 43),Z6937,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u28 Z3067 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3153 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z695 u16 16),(R (R Z4758 u78 78) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u28 Z1429 28),Z5592,(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u43 Z2244 43),Z7004,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z167,Z3454,Z167,Z167⟩,⟨Z993,(R (R Z4998 u56 56) u120 120),Z993,Z993⟩,⟨(R (R u95 Z1621 95) u96 96),(R Z5754 u96 96),(R (R u95 Z1621 95) u96 96),(R (R u95 Z1621 95) u96 96)⟩,⟨(R Z2457 u16 16),(R Z7311 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z341,Z3672,Z341,Z341⟩,⟨Z1112,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1112,Z1112⟩,⟨Z1890,(R Z6234 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2617 113),Z7456,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z483,(R Z3980 u78 78),Z483,Z483⟩,⟨Z1281,Z5343,Z1281,Z1281⟩,⟨Z2056,Z6794,Z2056,Z2056⟩,(R u49 Z2902 49)⟩⟩,⟨⟨⟨Z35,(R u64 Z3267 64),Z35,Z35⟩,⟨Z810,(R (R Z4845 u56 56) u120 120),Z810,Z810⟩,⟨(R u95 Z1496 95),(R (R Z5639 u56 56) u120 120),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u107 Z2277 107),Z7086,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z193,Z3498,Z193,Z193⟩,⟨(R u28 Z1009 28),(R (R Z5032 u56 56) u120 120),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1754,(R Z5780 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R Z7332 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z363,Z3721,Z363,Z363⟩,⟨Z1175,(R Z5172 u78 78),Z1175,Z1175⟩,⟨Z1965,Z6402,Z1965,Z1965⟩,⟨(R Z2676 u120 120),Z7537,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4332 u86 86) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1315,(R (R Z5408 u56 56) u120 120),Z1315,Z1315⟩,⟨Z2093,Z6854,Z2093,Z2093⟩,Z2972⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3326,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z895,(R (R Z4894 u56 56) u120 120),Z895,Z895⟩,⟨Z1526,(R Z5669 u96 96),Z1526,Z1526⟩,⟨(R u109 Z2320 109),(R Z7179 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z249,Z3547,Z249,Z249⟩,⟨(R Z1041 u92 92),(R Z5065 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u107 Z1827 107),(R (R Z5828 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),(R Z7365 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z387,Z3767,Z387,Z387⟩,⟨(R u95 Z1192 95),(R (R Z5243 u56 56) u120 120),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z1989,Z6586,Z1989,Z1989⟩,⟨(R u113 Z2725 113),Z7657,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u28 Z579 28),(R Z4566 u96 96),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1341,(R Z5446 u86 86),Z1341,Z1341⟩,⟨Z2175,(R Z6919 u16 16),Z2175,Z2175⟩,(R u43 Z3018 43)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3392,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z958,Z4934,Z958,Z958⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5712 u96 96),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2336 45),Z7261,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3601,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1096,(R (R Z5113 u78 78) u126 126),Z1096,Z1096⟩,⟨Z1867,(R (R Z5863 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2557 113),Z7405,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3843,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1226 u56 56),(R (R Z5299 u56 56) u120 120),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2025,(R Z6764 u16 16),Z2025,Z2025⟩,⟨Z2801,Z7788,Z2801,Z2801⟩⟩,⟨⟨Z618,(R (R Z4680 u56 56) u120 120),Z618,Z618⟩,⟨(R u95 Z1403 95),(R (R Z5528 u56 56) u120 120),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u43 Z2224 43),Z6947,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3171 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z746 u16 16),(R Z4774 u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u28 Z1433 28),(R Z5598 u96 96),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u43 Z2249 43),(R Z7037 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z178,Z3460,Z178,Z178⟩,⟨(R u28 Z997 28),(R (R Z5008 u56 56) u120 120),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u28 Z1636 28),(R (R Z5759 u96 96) u126 126),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R Z2484 u128 128),(R Z7316 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z347,Z3682,Z347,Z347⟩,⟨Z1148,(R (R Z5150 u78 78) u96 96),Z1148,Z1148⟩,⟨(R u109 Z1924 109),(R Z6244 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2650 u56 56),Z7479,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z495,(R (R Z4108 u56 56) u120 120),Z495,Z495⟩,⟨Z1302,(R (R Z5359 u56 56) u120 120),Z1302,Z1302⟩,⟨Z2064,Z6809,Z2064,Z2064⟩,(R u113 Z2937 113)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3276 64),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R (R Z4855 u56 56) u120 120),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u95 Z1503 95),(R Z5645 u126 126),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 Z2301 45),Z7112,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3505,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1021,Z5044,Z1021,Z1021⟩,⟨Z1774,(R (R (R Z5785 u56 56) u96 96) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2511 113),(R Z7338 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z372,Z3735,Z372,Z372⟩,⟨(R u95 Z1179 95),(R (R Z5181 u78 78) u126 126),(R u95 Z1179 95),(R u95 Z1179 95)⟩,⟨Z1970,Z6426,Z1970,Z1970⟩,⟨Z2681,Z7579,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4408 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1319 28),Z5416,(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨(R Z2100 u120 120),Z6870,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z2987⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3343,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,(R Z4901 u126 126),Z907,Z907⟩,⟨Z1531,(R (R Z5689 u56 56) u120 120),Z1531,Z1531⟩,⟨(R u109 Z2324 109),(R Z7184 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z262,Z3559,Z262,Z262⟩,⟨Z1050,(R (R Z5071 u78 78) u126 126),Z1050,Z1050⟩,⟨Z1840,(R Z5837 u126 126),Z1840,Z1840⟩,⟨(R u49 Z2529 49),(R Z7377 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z391,Z3799,Z391,Z391⟩,⟨Z1201,(R (R Z5264 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1993,Z6713,Z1993,Z1993⟩,⟨Z2754,Z7700,Z2754,Z2754⟩⟩,⟨⟨Z593,(R (R (R Z4574 u56 56) u96 96) u120 120),Z593,Z593⟩,⟨Z1351,(R (R (R (R Z5469 u56 56) u86 86) u96 96) u120 120),Z1351,Z1351⟩,⟨Z2200,(R Z6925 u16 16),Z2200,Z2200⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3401,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z967,(R (R Z4948 u56 56) u120 120),Z967,Z967⟩,⟨(R u95 Z1609 95),(R (R Z5728 u56 56) u120 120),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u109 Z2356 109),(R Z7295 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z309,Z3633,Z309,Z309⟩,⟨Z1100,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1100,Z1100⟩,⟨Z1876,(R (R Z5870 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z7414,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3849,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R Z5307 u56 56) u120 120),(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R (R Z1249 u86 86) u96 96) u120 120)⟩,⟨Z2034,(R Z6768 u16 16),Z2034,Z2034⟩,(R Z2810 u56 56)⟩,⟨⟨(R u45 Z637 45),(R Z4704 u126 126),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u28 Z1416 28),(R (R Z5562 u56 56) u120 120),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u107 Z2229 107),Z6960,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z752,(R Z4800 u86 86),Z752,Z752⟩,⟨(R u28 Z1439 28),(R (R (R Z5613 u56 56) u96 96) u120 120),(R u28 Z1439 28),(R u28 Z1439 28)⟩,⟨(R u107 Z2269 107),(R Z7056 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z185,Z3465,Z185,Z185⟩,⟨Z1001,(R Z5015 u96 96),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5768 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),(R Z7321 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z351,Z3691,Z351,Z351⟩,⟨Z1154,(R (R Z5154 u78 78) u96 96),Z1154,Z1154⟩,⟨Z1943,Z6304,Z1943,Z1943⟩,⟨(R Z2654 u56 56),Z7507,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4184 u78 78) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1307,(R Z5375 u96 96),Z1307,Z1307⟩,⟨Z2077,Z6824,Z2077,Z2077⟩,Z2956⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4864 u56 56) u96 96) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u95 Z1507 95),(R Z5650 u126 126),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u45 Z2309 45),Z7140,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3521,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1028,(R (R Z5051 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1780,(R (R Z5803 u56 56) u120 120),Z1780,Z1780⟩,⟨(R u113 Z2515 113),(R Z7344 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3756,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u95 Z1183 95),(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),(R u95 Z1183 95),(R u95 Z1183 95)⟩,⟨Z1979,Z6442,Z1979,Z1979⟩,⟨(R u49 Z2694 49),Z7600,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4474 u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 Z1323 28),(R Z5428 u86 86),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6885 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z2995 u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3353,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z930 u86 86),(R Z4909 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1538,(R (R Z5702 u56 56) u120 120),Z1538,Z1538⟩,⟨(R u109 Z2328 109),Z7200,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z270,Z3585,Z270,Z270⟩,⟨Z1065,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z1065,Z1065⟩,⟨Z1851,(R (R (R Z5848 u56 56) u120 120) u126 126),Z1851,Z1851⟩,⟨(R u113 Z2549 113),(R Z7383 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z395,Z3813,Z395,Z395⟩,⟨Z1207,(R Z5272 u96 96),Z1207,Z1207⟩,⟨Z2000,Z6725,Z2000,Z2000⟩,⟨Z2759,Z7776,Z2759,Z2759⟩⟩,⟨⟨Z606,(R Z4580 u96 96),Z606,Z606⟩,⟨(R Z1359 u92 92),(R (R (R Z5490 u56 56) u86 86) u120 120),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2204,(R Z6930 u16 16),Z2204,Z2204⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨Z159,Z3418,Z159,Z159⟩,⟨Z984,(R Z4963 u86 86),Z984,Z984⟩,⟨(R u95 Z1613 95),(R (R Z5743 u56 56) u120 120),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7301 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z323,Z3641,Z323,Z323⟩,⟨Z1104,(R Z5130 u78 78),Z1104,Z1104⟩,⟨Z1882,Z5993,Z1882,Z1882⟩,⟨(R u113 Z2602 113),Z7429,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z455,Z3868,Z455,Z455⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R Z5312 u126 126),(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,⟨Z2046,(R Z6774 u16 16),Z2046,Z2046⟩,Z2831⟩,⟨⟨(R u109 Z663 109),(R (R Z4718 u56 56) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u28 Z1420 28),(R (R Z5573 u56 56) u120 120),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u107 Z2234 107),Z6973,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3115 45)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31788 ok31788)
