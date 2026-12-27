import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s35007 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 57349) (lf 57349)) (node (lf 90068884532267569981440010) (lf 783713200071098398) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259987013) (lf 1004406082942500914) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960214593576) (lf 7231952429390097743908) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11745353871) (lf 3375437) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715651750) (lf 9372026945722454507560) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434569) (lf 6494019600652427411464) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735727) (lf 9445579733737291612198) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 972861642219094152) (lf 3391869) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772796967) (lf 139650191573046) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 6936723447322287325198) (lf 6510288969) (lf 6510288969)) (node (lf 8255348851) (lf 9445579739234849751088) (lf 8255348851) (lf 8255348851))) (node (node (lf 96218610196615) (lf 16107724912) (lf 96218610196615) (lf 96218610196615)) (node (lf 9224218816401005428890) (lf 936823494854443016) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 942181) (lf 8707691946493453205524) (lf 942181) (lf 942181)) (node (lf 70926889607229) (lf 9445615774628938547260) (lf 70926889607229) (lf 70926889607229)))) (node (node (node (lf 2483101701) (lf 3162411) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723173) (lf 10604216350) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147913) (lf 1062952873400885308) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 8707718976887310499876) (lf 7449976939) (lf 7449976939))) (node (node (lf 14027202697) (lf 3473749) (lf 14027202697) (lf 14027202697)) (node (lf 11879702697) (lf 16107044908) (lf 11879702697) (lf 11879702697)) (node (lf 16174948553) (lf 7674647250169005228040) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946225) (lf 8707655929791062081578) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1548443) (lf 10939990040) (lf 1548443) (lf 1548443)) (node (lf 135802505339063) (lf 13422395464) (lf 135802505339063) (lf 135802505339063)) (node (lf 1007699) (lf 7231979438893234110478) (lf 1007699) (lf 1007699)) (node (lf 16443662549) (lf 9003083061446384140336) (lf 16443662549) (lf 16443662549))) (node (node (lf 26940786663433) (lf 86871619387416) (lf 26940786663433) (lf 26940786663433)) (node (lf 34638576082975) (lf 1004396186398179364) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925283) (lf 9003074038853966594068) (lf 1925283) (lf 1925283)) (node (lf 115457138711704186097745982) (lf 7674728344649111994430) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13355835527) (lf 3227955) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 783718702461075496) (lf 25841409253391) (lf 25841409253391)) (node (lf 128656686538946) (lf 1153049062921994344) (lf 128656686538946) (lf 128656686538946)) (node (lf 68727060930605) (lf 9445777891021384646692) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108257235091) (lf 3514795) (lf 117108257235091) (lf 117108257235091)) (node (lf 133602945163411) (lf 116559910174766) (lf 133602945163411) (lf 133602945163411)) (node (lf 134705007206597) (lf 7674701293364533772296) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926083956785) (lf 9002857878166480322602) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 19327598616) (lf 131954482479148) (lf 19327598616) (lf 19327598616)) (node (lf 1405154423445291048) (lf 13825441870) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1663131) (lf 8707601874500905631764) (lf 1663131) (lf 1663131)) (node (lf 17249001717) (lf 9002947954557074407474) (lf 17249001717) (lf 17249001717))) (node (node (lf 101716168335525) (lf 954846689523826712) (lf 101716168335525) (lf 101716168335525)) (node (lf 105015642808479) (lf 1098994318561935396) (lf 105015642808479) (lf 105015642808479)) (node (lf 16443580645) (lf 6789167521225479897124) (lf 16443580645) (lf 16443580645)) (node (lf 70926889525345) (lf 9445831951809099235396) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 110512261111943) (lf 3162431) (lf 110512261111943) (lf 110512261111943)) (node (lf 97318524477583) (lf 11275305000) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 6789140484234552836104) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 9445525690541763067942) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12282159239) (lf 3285391) (lf 12282159239) (lf 12282159239)) (node (lf 64324987412501) (lf 13825065012) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777863) (lf 9445795890026731372552) (lf 1777863) (lf 1777863)) (node (lf 132507057856721) (lf 8707664940288851722288) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88255274378863047984037892) (lf 954863187500105782) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105016045559979) (lf 8855365006862502707272) (lf 105016045559979) (lf 105016045559979)) (node (lf 778271) (lf 6936768486617095995412) (lf 778271) (lf 778271)) (node (lf 1153056760913527000) (lf 9002947957855609290808) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 128105521225897) (lf 83571205832728) (lf 128105521225897) (lf 128105521225897)) (node (lf 97926681115941660810297348) (lf 950367284923760682) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 8560081973902582349860) (lf 16040927463) (lf 16040927463)) (lf 3211529)))) (node (node (node (node (lf 90119) (lf 3178789) (lf 90119) (lf 90119)) (node (lf 128654538793122) (lf 86866519293982) (lf 128654538793122) (lf 128654538793122)) (node (lf 57730333745221) (lf 1153044112099770418) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257833) (lf 8781478931584518651940) (lf 15638257833) (lf 15638257833))) (node (node (lf 113811198697607) (lf 3490125) (lf 113811198697607) (lf 113811198697607)) (node (lf 8781505959233624260750) (lf 426028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192781) (lf 7674611221371986198536) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 8560226090190170095654) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972878684850651272) (lf 3506557) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 34638307680295) (lf 12482871354) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368585) (lf 8707628892800135020558) (lf 14564368585) (lf 14564368585)) (node (lf 16577880243) (lf 7674728336952530599984) (lf 16577880243) (lf 16577880243))) (node (node (lf 127005875364007) (lf 17047249022) (lf 127005875364007) (lf 127005875364007)) (node (lf 68723570860085) (lf 1044957718224109576) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 8707709960891962720276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889361469) (lf 9002947960054632546364) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 4630814725) (lf 3309867) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 8855364983772758523934) (lf 1433647) (lf 1433647)) (node (lf 119310502109321) (lf 1099000917242314812) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 8560172045895129923620) (lf 16846266603) (lf 16846266603))) (node (node (lf 82814444134824463330082835) (lf 3408215) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131953275027624) (lf 1080973869248479276) (lf 131953275027624) (lf 131953275027624)) (node (lf 679955) (lf 7674674271766769500168) (lf 679955) (lf 679955)) (node (lf 70926084202577) (lf 8707664936990316838954) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1810621) (lf 1080971123154092056) (lf 1810621) (lf 1810621)) (node (lf 105015642742935) (lf 131954818023496) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 8781695092272004923406) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800679) (lf 8707691962986127622194) (lf 8523800679) (lf 8523800679))) (node (node (lf 57727112241161) (lf 7379454317788934766616) (lf 57727112241161) (lf 57727112241161)) (node (lf 69823216672815) (lf 1004400584444756004) (lf 69823216672815) (lf 69823216672815)) (node (lf 8929278100447367282850) (lf 6272640672762163413028) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304358985919) (lf 8781713133058793504830) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1122313) (lf 3522869) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 900812289283096616) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124497688531386436) (lf 1153055659991761012) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 110016382146554406048989228) (lf 9003083054849314373668) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (node (lf 1089971177395601554) (lf 139649654702126) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8117540287063797563540) (lf 8707745983091911983112) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 111225898279994892218925104) (lf 9445588743135569625130) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 319523) (lf 11677491246) (lf 319523) (lf 319523)) (node (lf 12416639129) (lf 14228095060) (lf 12416639129) (lf 12416639129)) (node (lf 6510321749) (lf 6936723450620822208532) (lf 6510321749) (lf 6510321749)) (node (lf 17249001657) (lf 7010609525898806263864) (lf 17249001657) (lf 17249001657))) (node (node (lf 97318121824393) (lf 109961363914776) (lf 97318121824393) (lf 97318121824393)) (node (lf 860289795624386718) (lf 950352991003951142) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15906676933) (lf 7674611236765148987428) (lf 15906676933) (lf 15906676933)) (node (lf 17248952545) (lf 9445777915210640457808) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 110512261243017) (lf 3350935) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221903) (lf 8265042157312772997160) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532717199) (lf 8560027915313891016712) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826438094895) (lf 6936804525309719674918) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1677893641) (lf 3408241) (lf 1677893641) (lf 1677893641)) (node (lf 31339638464533) (lf 1015860) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023635) (lf 8707529813608332689422) (lf 2023635) (lf 2023635)) (node (lf 132507057660081) (lf 8560118009296671146032) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 125355601207458) (lf 13423108168) (lf 125355601207458) (lf 125355601207458)) (node (lf 138001394393267) (lf 1008919572671742028) (lf 138001394393267) (lf 138001394393267)) (node (lf 1826975) (lf 9445525680646158417940) (lf 1826975) (lf 1826975)) (node (lf 1153056760108089528) (lf 9445795916415010439224) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 8560118009301034123428) (lf 6420223629252828135454) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1026937276696404162) (lf 1071972721200316458) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577847527) (lf 9445525689442251440164) (lf 16577847527) (lf 16577847527)) (lf 3326217)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309861) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538393350187) (lf 102265185058846) (lf 33538393350187) (lf 33538393350187)) (node (lf 57730333745161) (lf 1062972119954849848) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 7231970443788607258660) (lf 15638241481) (lf 15638241481))) (node (node (lf 1450127) (lf 3457359) (lf 1450127) (lf 1450127)) (node (lf 62125695688745) (lf 8321925164) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573321) (lf 7010555456314998652936) (lf 123709085573321) (lf 123709085573321)) (node (lf 8855513644349823500462) (lf 9003074048749571244070) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1302683) (lf 3408255) (lf 1302683) (lf 1302683)) (node (lf 93696104730989123407855638) (lf 131953878499386) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843417) (lf 8707691943194918322190) (lf 1843417) (lf 1843417)) (node (lf 68727329415253) (lf 8707800048277673082928) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8486322021408760414342) (lf 113262784528460) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11658900734477227950124) (lf 950349691261059092) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1876163) (lf 9002866873271107174420) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672658288700) (lf 9003056046445689634876) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2617368583) (lf 3440943) (lf 2617368583) (lf 2617368583)) (node (lf 61026184060971) (lf 11274649640) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443769540) (lf 1153037515835310142) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 8560226089090658467876) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013756563) (lf 3359067) (lf 12013756563) (lf 12013756563)) (node (lf 32439284424723) (lf 1080987063388209196) (lf 32439284424723) (lf 32439284424723)) (node (lf 1728659) (lf 7231970428395444469768) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 9002839863767970807850) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86441664369572064459407374) (lf 11275624488) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9076626847213796245654) (lf 14227767372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 6125057704176870785044) (lf 2056413) (lf 2056413)) (node (lf 2089207) (lf 8707709977384637136946) (lf 2089207) (lf 2089207))) (node (node (lf 31338833158153) (lf 9371702677753190219800) (lf 31338833158153) (lf 31338833158153)) (node (lf 11732696719070832541742) (lf 1004406082002976804) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 7047258181) (lf 6936723459416915230756) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099733975230) (lf 9445804926912800079934) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9740205152082650513412) (lf 3178809) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61027123585039) (lf 9371765736944066543656) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523106831) (lf 6936642379230459625480) (lf 44535523106831) (lf 44535523106831)) (node (lf 16108069098) (lf 6936741474914936373286) (lf 16108069098) (lf 16108069098))) (node (node (lf 10268893331) (lf 3260777) (lf 10268893331) (lf 10268893331)) (node (lf 31339638579237) (lf 8265069182209072152622) (lf 31339638579237) (lf 31339638579237)) (node (lf 729159) (lf 8707800026287440527368) (lf 729159) (lf 729159)) (node (lf 132507192107185) (lf 8707908131370195288106) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1368227) (lf 1080971124630487086) (lf 1368227) (lf 1368227)) (node (lf 34638710399027) (lf 139653010145376) (lf 34638710399027) (lf 34638710399027)) (node (lf 8389369941) (lf 6567806583544469602324) (lf 8389369941) (lf 8389369941)) (node (lf 17248985273) (lf 8707709980683172020280) (lf 17248985273) (lf 17248985273))) (node (node (lf 128104447402121) (lf 123155503644696) (lf 128104447402121) (lf 128104447402121)) (node (lf 1144019320927797406) (lf 950356289807319082) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15369543845) (lf 9002776810074652622884) (lf 15369543845) (lf 15369543845)) (node (lf 3219847) (lf 9445831958406169002064) (lf 3219847) (lf 3219847)))) (node (node (node (lf 43433863667727) (lf 3227973) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904783) (lf 1008898681950797864) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297806) (lf 6494001586253917896712) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110621361578709332299202606) (lf 9445561719338782097446) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 84628054252196339615170568) (lf 3178869) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 64325524299813) (lf 8264979114614571089974) (lf 64325524299813) (lf 64325524299813)) (node (lf 1826967) (lf 6789140487533087719438) (lf 1826967) (lf 1826967)) (node (lf 141303419117745) (lf 9445561724836340236336) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1368103) (lf 13825761358) (lf 1368103) (lf 1368103)) (node (lf 105015911211163) (lf 8855446074954330406990) (lf 105015911211163) (lf 105015911211163)) (node (lf 106390194929471084095537232) (lf 7674647256766074994708) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8389615675) (lf 8560145037491505184828) (lf 8389615675) (lf 8389615675))) (node (node (lf 8560118009301034107016) (lf 7600815249972386922526) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 13893181639) (lf 950362887279837232) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 7231925407792333471780) (lf 15503777959) (lf 15503777959)) (lf 3293455)))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (node (lf 59927477723179) (lf 113260301500446) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485861384) (lf 950373883201585212) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789159081) (lf 8781496945983028166692) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14027202703) (lf 3342673) (lf 14027202703) (lf 14027202703)) (node (lf 11216124826914795126824) (lf 622636) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 15101206735) (lf 8707655911099364409352) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 6936768498711723900970) (lf 1974385) (lf 1974385))) (node (node (lf 12550660251) (lf 3539327) (lf 12550660251) (lf 12550660251)) (node (lf 101717107957911) (lf 1080966172667117626) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777817) (lf 8707709957593427836942) (lf 1777817) (lf 1777817)) (node (lf 68727329169461) (lf 8781695110963702595632) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31338833174565) (lf 139651063988300) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564735) (lf 1153037513016737812) (lf 1564735) (lf 1564735)) (node (lf 1892547) (lf 9445669795834234535956) (lf 1892547) (lf 1892547)) (node (lf 2089087) (lf 9445795918614033694780) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11208302727) (lf 3244337) (lf 11208302727) (lf 11208302727)) (node (lf 34637904994319) (lf 7379481348182792060968) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560262142083443769480) (lf 1062965524495695952) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9224444023324234301610) (lf 9445669804630327558180) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182836929063844724740) (lf 3408225) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 92487031301390908245950482) (lf 8264979110216524578862) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762089264516544363790356) (lf 8781496930589865377800) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722499121) (lf 7674692304856976687146) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 999903581552459918) (lf 1335340) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 31339772813353) (lf 17046683724) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 6789140490831622602772) (lf 1728715) (lf 1728715)) (node (lf 16577880247) (lf 9002866889763781591090) (lf 16577880247) (lf 16577880247))) (node (node (lf 57728186064937) (lf 95667712540696) (lf 57728186064937) (lf 57728186064937)) (node (lf 140200551866551) (lf 1044957720103157796) (lf 140200551866551) (lf 140200551866551)) (node (lf 7852564549) (lf 9002758795676143108132) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 9445669822222513602628) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10268778631) (lf 3391803) (lf 10268778631) (lf 10268778631)) (node (lf 105015240155307) (lf 113260972589096) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929465358) (lf 6125057697579801018376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856929871) (lf 6936768496512700645414) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10671546515) (lf 3309933) (lf 10671546515) (lf 10671546515)) (node (lf 33538661834773) (lf 12214255668) (lf 33538661834773) (lf 33538661834773)) (node (lf 974871) (lf 8707908112678497615880) (lf 974871) (lf 974871)) (node (lf 141303419363537) (lf 9003083058147849257002) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 29140078370853) (lf 1597492) (lf 29140078370853) (lf 29140078370853)) (node (lf 94902964506261946789871642) (lf 927851479636213832) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810645) (lf 9002776801278559600660) (lf 1810645) (lf 1810645)) (node (lf 17248887001) (lf 8707718987882426777656) (lf 17248887001) (lf 17248887001))) (node (node (lf 101716168319113) (lf 900803493458673688) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663171) (lf 1004403883382341674) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 6936768495413189017636) (lf 7047274535) (lf 7047274535)) (node (lf 3318163) (lf 9445831971600308535400) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9961593105864873598982) (lf 3375433) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 131404458746023) (lf 927833890537193512) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523156041) (lf 7674593206973476683784) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735783) (lf 8560136018197622521894) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 101715094446217) (lf 3449251) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568025198314593337380) (lf 116560447045686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002143725928598) (lf 8707601871202370748430) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445818464107209818288) (lf 8560136023695180660784) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 88859811084653856798556166) (lf 14228676692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7010609527555859234970) (lf 1004393985495842824) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564942032) (lf 9445534687845413175316) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 17114816699) (lf 8560172059089269456956) (lf 17114816699) (lf 17114816699))) (node (node (lf 90067113590792198824411146) (lf 9371702681051725103134) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893165191) (lf 1062972119417978928) (lf 13893165191) (lf 13893165191)) (node (lf 13282160193960349040680) (lf 9002812838871671652388) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277077))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 90117) (lf 90117)) (node (lf 129205167055019) (lf 95668115193886) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259986953) (lf 1098994319501459506) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175145191) (lf 7674674287159932289060) (lf 16175145191) (lf 16175145191))) (node (node (lf 13892837519) (lf 3391821) (lf 13892837519) (lf 13892837519)) (node (lf 8781442908838841073806) (lf 95661001654316) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192783) (lf 6936741458422261956616) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507191861423) (lf 7231979452087373643814) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 972878684850667668) (lf 3416479) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638441930791) (lf 100063880249398) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288921) (lf 8707610878401625505806) (lf 6510288921) (lf 6510288921)) (node (lf 7852679219) (lf 8707718983484380266544) (lf 7852679219) (lf 7852679219))) (node (node (lf 127005338443943) (lf 1335420) (lf 127005338443943) (lf 127005338443943)) (node (lf 9224227823600260169882) (lf 950373879711924232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 9002839851673342902292) (lf 876647) (lf 876647)) (node (lf 70926889558125) (lf 8560226102284798001212) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 139648580960286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035269) (lf 1062965523153518652) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 9002866882067200196644) (lf 7315742763) (lf 7315742763))) (node (node (lf 114361021612168) (lf 3490133) (lf 114361021612168) (lf 114361021612168)) (node (lf 132503030849705) (lf 1015852) (lf 132503030849705) (lf 132503030849705)) (node (lf 16175079633) (lf 8560090965708674318344) (lf 16175079633) (lf 16175079633)) (node (lf 70926084202601) (lf 9002803834970951778346) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1548437) (lf 13087473688) (lf 1548437) (lf 1548437)) (node (lf 101717107859607) (lf 113263120072776) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007691) (lf 7674728318260832927758) (lf 1007691) (lf 1007691)) (node (lf 16443547861) (lf 9445831940813982957616) (lf 16443547861) (lf 16443547861))) (node (node (lf 57727649128487) (lf 7822131139562495524888) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705583) (lf 950356289404665892) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990851) (lf 9445795896623801139220) (lf 1990851) (lf 1990851)) (node (lf 115457138711701987074490430) (lf 8560172060188781084734) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 9371729708147047514152) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 1153051261139943532) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 8781713118765142343716) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295408787) (lf 3162467) (lf 14295408787) (lf 14295408787)) (node (lf 133603213598867) (lf 123156980039726) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330671253) (lf 8560145008904202862600) (lf 121510330671253) (lf 121510330671253)) (node (lf 111225898279995991999184976) (lf 9445579735936314867754) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 19328139294) (lf 13087244332) (lf 19328139294) (lf 19328139294)) (node (lf 11511025036863824265240) (lf 139651802185806) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 2056347) (lf 9002749779680795328532) (lf 2056347) (lf 2056347)) (node (lf 16577896681) (lf 9003074055346641010738) (lf 16577896681) (lf 16577896681))) (node (node (lf 92919941079177) (lf 1008889885857579032) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551833775) (lf 1099000915631702052) (lf 140200551833775) (lf 140200551833775)) (node (lf 15638241477) (lf 6936741473815424745508) (lf 15638241477) (lf 15638241477)) (node (lf 17249067249) (lf 8707908152260916215888) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 11342651529) (lf 3211583) (lf 11342651529) (lf 11342651529)) (node (lf 131403519221927) (lf 139649252048936) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 6936714436824497684488) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438324303) (lf 6936777503711955402790) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6715326495144419672198) (lf 3309935) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538930286629) (lf 14227767348) (lf 33538930286629) (lf 33538930286629)) (node (lf 2023641) (lf 9445831918823750402056) (lf 2023641) (lf 2023641)) (node (lf 132507057856689) (lf 9002812845468741419056) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 88255274414891845003001860) (lf 12483584058) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 138001528627387) (lf 8855392028460266979400) (lf 138001528627387) (lf 138001528627387)) (node (lf 1843423) (lf 7674638249566820237332) (lf 1843423) (lf 1843423)) (node (lf 1153056760913526968) (lf 9445669815625443835960) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 128104984289417) (lf 8265069170114444247064) (lf 128104984289417) (lf 128104984289417)) (node (lf 97926681115943859833552900) (lf 950373881993625642) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 8707655926492527198244) (lf 16577798375) (lf 16577798375)) (lf 3227913)))) (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (node (lf 128655344099490) (lf 1008893184392462366) (lf 128655344099490) (lf 128655344099490)) (node (lf 48933166948361) (lf 936849883133509688) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175145189) (lf 9002839860469435924516) (lf 16175145189) (lf 16175145189))) (node (node (lf 113811198828687) (lf 3359055) (lf 113811198828687) (lf 113811198828687)) (node (lf 1450033) (lf 109955995041836) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 8707628889501600137224) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773255855) (lf 9445669805729839185958) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 2080595987) (lf 3539325) (lf 2080595987) (lf 2080595987)) (node (lf 65424633258023) (lf 113262180548666) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777877) (lf 9445498655749859262478) (lf 1777877) (lf 1777877)) (node (lf 16846315699) (lf 8560172052492199690288) (lf 16846315699) (lf 16846315699))) (node (node (lf 6715398561535624495238) (lf 109964249628744) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 68723570860077) (lf 1153037512211431432) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892581) (lf 9002857866071852417044) (lf 1892581) (lf 1892581)) (node (lf 68727329366077) (lf 9445669817824467091516) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1105927) (lf 3391789) (lf 1105927) (lf 1105927)) (node (lf 26941189349415) (lf 9371954882630858309662) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595131529) (lf 1153024867290472508) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 8707745998485074772004) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 123151745384492) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 8707691939896383438856) (lf 1745107) (lf 1745107)) (node (lf 70926084202545) (lf 6936804527508742930474) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 120958896783508) (lf 10940039198) (lf 120958896783508) (lf 120958896783508)) (node (lf 7010591510958326464662) (lf 13422788680) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 8781713106670514438158) (lf 1827037) (lf 1827037)) (node (lf 8523800631) (lf 9002839868166017318962) (lf 8523800631) (lf 8523800631))) (node (node (lf 31339370061861) (lf 756688305382555672) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216672799) (lf 950360687451242532) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 6494001601647080685604) (lf 1876069) (lf 1876069)) (node (lf 141304358887615) (lf 9003074061943710777406) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770711055) (lf 927833887449972776) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285802504266) (lf 6936615357632695353352) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 131957302051044) (lf 9445804912619148918820) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 2080579607) (lf 3178857) (lf 2080579607) (lf 2080579607)) (node (lf 1089973376418857106) (lf 7600959373956556062766) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9003002018649834406036) (lf 8781532959386884407304) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 7674728333653995716650) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 352291) (lf 13087653934) (lf 352291) (lf 352291)) (node (lf 12416524441) (lf 139652204838996) (lf 12416524441) (lf 12416524441)) (node (lf 6510321741) (lf 8707610881700160389140) (lf 6510321741) (lf 6510321741)) (node (lf 16577798329) (lf 7231970454783723536440) (lf 16577798329) (lf 16577798329))) (node (node (lf 128104984289447) (lf 10201169944) (lf 128104984289447) (lf 128104984289447)) (node (lf 1144019321196298414) (lf 1004399485067329574) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15906676901) (lf 8560054952304818077732) (lf 15906676901) (lf 15906676901)) (node (lf 141304291786976) (lf 8781713142954398154832) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 900812294652502150) (lf 3547567) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105015105904807) (lf 8855337967672552390696) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405532684431) (lf 8707601867903835865096) (lf 131405532684431) (lf 131405532684431)) (node (lf 110621361578709332567834670) (lf 7674674288259443916838) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3825410069) (lf 3457393) (lf 3825410069) (lf 3825410069)) (node (lf 64325255864357) (lf 17046683700) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728663) (lf 6125057700878335901710) (lf 1728663) (lf 1728663)) (node (lf 141303419314385) (lf 8707691961886615994416) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 125355601207458) (lf 13423370312) (lf 125355601207458) (lf 125355601207458)) (node (lf 103916399583387) (lf 1080977167783411788) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 6789203541226405904404) (lf 1843297) (lf 1843297)) (node (lf 1153055660596461752) (lf 9445831945212029468728) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 8560081976655523119240) (lf 756691602306826270) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 125358554259650) (lf 1098994318964588586) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040911047) (lf 6789203550022498926628) (lf 16040911047) (lf 16040911047)) (lf 3162383)))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (node (lf 59926672416811) (lf 8264979101420431556638) (lf 59926672416811) (lf 59926672416811)) (node (lf 99135754527527676485877828) (lf 1098994319904112696) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241449) (lf 7674692301558441803812) (lf 15638241449) (lf 15638241449))) (node (node (lf 1712271) (lf 3490127) (lf 1712271) (lf 1712271)) (node (lf 62125695672361) (lf 12214255660) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178595529) (lf 7231916385199915925512) (lf 132505178595529) (lf 132505178595529)) (node (lf 9372026984762365821102) (lf 9445795906519405789222) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269907) (lf 3441023) (lf 1269907) (lf 1269907)) (node (lf 93696104730989123407757334) (lf 12483264570) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272217) (lf 7231970431693979353102) (lf 15101272217) (lf 15101272217)) (node (lf 68727329415221) (lf 8781587024572645507120) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 8486322024707295297670) (lf 123156241842252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1423205656064114732) (lf 1004392886789505044) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1876131) (lf 9445588731040941719572) (lf 1876131) (lf 1876131)) (node (lf 114852675792889672121417788) (lf 9445777904215524180028) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4765048839) (lf 3506479) (lf 4765048839) (lf 4765048839)) (node (lf 34637904994343) (lf 783718697629237288) (lf 34637904994343) (lf 34637904994343)) (node (lf 7969930299079227113608) (lf 1153044112905076798) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 8707800041680603316260) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 63225878470707) (lf 11677368366) (lf 63225878470707) (lf 63225878470707)) (node (lf 1744981) (lf 7674692286165279014920) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 9445561721537805353002) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 105014032031887) (lf 13087604776) (lf 105014032031887) (lf 105014032031887)) (node (lf 9076653869361651826838) (lf 15033172044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 6272631656766815633428) (lf 1810587) (lf 1810587)) (node (lf 2023655) (lf 9002857882564526833714) (lf 2023655) (lf 2023655))) (node (node (lf 57728185999397) (lf 83566373732376) (lf 57728185999397) (lf 57728185999397)) (node (lf 11732696719070832476190) (lf 1004407181514620964) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 7047258149) (lf 7674593222366639472676) (lf 7047258149) (lf 7047258149)) (node (lf 9445881521099197104318) (lf 9445831948510564352062) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 79791760605869319544422404) (lf 3211577) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 91277957943850287122169894) (lf 102265856147496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028331806735) (lf 7674512142180183867400) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906717924) (lf 7231889380094826070054) (lf 15906717924) (lf 15906717924))) (node (node (lf 10671562903) (lf 3309929) (lf 10671562903) (lf 10671562903)) (node (lf 31339638579221) (lf 8855446057362144362542) (lf 31339638579221) (lf 31339638579221)) (node (lf 974937) (lf 8781587002582412951560) (lf 974937) (lf 974937)) (node (lf 141303419363561) (lf 8781713122063677227050) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1400995) (lf 426019) (lf 1400995) (lf 1400995)) (node (lf 34638710399019) (lf 16107143280) (lf 34638710399019) (lf 34638710399019)) (node (lf 8389369933) (lf 6789167512429386874900) (lf 8389369933) (lf 8389369933)) (node (lf 16443580633) (lf 8781496956978144444472) (lf 16443580633) (lf 16443580633))) (node (node (lf 101716705222821) (lf 131951596797976) (lf 101716705222821) (lf 101716705222821)) (node (lf 565315) (lf 1004399485335765034) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 9445498667844487168036) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3252619) (lf 8781713156148537688168) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9961448981879698046982) (lf 3260741) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 131404458746027) (lf 1080956277062467624) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092566125265038) (lf 6567788562548890320904) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110621361574202983892762670) (lf 7010609516003201613862) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 84122774184073) (lf 3195253) (lf 84122774184073) (lf 84122774184073)) (node (lf 64325524299797) (lf 109963377180726) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023623) (lf 6936714440123032567822) (lf 2023623) (lf 2023623)) (node (lf 9445818464107210014928) (lf 7010609521500759752752) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 30239724216359) (lf 13825065027) (lf 30239724216359) (lf 30239724216359)) (node (lf 138001528610987) (lf 1008919574550937678) (lf 138001528610987) (lf 138001528610987)) (node (lf 9445746397716005191888) (lf 8560090972305744085012) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 8523833403) (lf 8707718990081450033212) (lf 8523833403) (lf 8523833403))) (node (node (lf 1400875) (lf 8264898036627138740254) (lf 1400875) (lf 1400875)) (node (lf 15503794375) (lf 1004406082808283184) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 7674647265562168016932) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326223)))) (node (node (node (node (lf 1597587) (lf 3260711) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 116558836432926) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912455614661) (lf 1004417078730031164) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638012073) (lf 9002857874867945439268) (lf 15638012073) (lf 15638012073))) (node (node (lf 1450121) (lf 3375445) (lf 1450121) (lf 1450121)) (node (lf 1369155862660497452) (lf 13825065004) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 16174948559) (lf 8781442887394336833544) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 7010555475006696325162) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12550627475) (lf 1335363) (lf 12550627475) (lf 12550627475)) (node (lf 135802102669491) (lf 102262903504954) (lf 135802102669491) (lf 135802102669491)) (node (lf 761931) (lf 8781496933888400261134) (lf 761931) (lf 761931)) (node (lf 13724936101522781798452) (lf 8781713125362212110384) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 22542605918217) (lf 123158389555296) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576148527) (lf 1153044110086504468) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892515) (lf 8707908119275567382548) (lf 1892515) (lf 1892515)) (node (lf 70927023726655) (lf 9003083068043453907004) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 13355786375) (lf 3326257) (lf 13355786375) (lf 13355786375)) (node (lf 61027123601455) (lf 783718699239850024) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262142083443753096) (lf 1062972121565462608) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 8707908128071660404772) (lf 1941613) (lf 1941613))) (node (node (lf 83418980840614172431630340) (lf 3440993) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92487031319405306755432466) (lf 109962840309806) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632852) (lf 9002857859474782650376) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 70926084153425) (lf 8560136020396645777450) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 999903581552427150) (lf 1597484) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 31339772813337) (lf 116562057658446) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056403) (lf 6936714443421567451156) (lf 2056403) (lf 2056403)) (node (lf 17114783975) (lf 9445588747533616136242) (lf 17114783975) (lf 17114783975))) (node (node (lf 57727649128457) (lf 10200973336) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911243935) (lf 1062965521542905892) (lf 105015911243935) (lf 105015911243935)) (node (lf 7852564517) (lf 9445480653445977653284) (lf 7852564517) (lf 7852564517)) (node (lf 70927023841393) (lf 8707908145663846449220) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11342520455) (lf 3522875) (lf 11342520455) (lf 11342520455)) (node (lf 97318524510351) (lf 116559507521576) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929432590) (lf 6272631650169745866760) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856929839) (lf 7674638259462424887334) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12282159251) (lf 3162479) (lf 12282159251) (lf 12282159251)) (node (lf 64325524299827) (lf 12482723892) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038938879508502) (lf 9445777875628221857800) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419363505) (lf 9445831937515448074282) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 55528894308389) (lf 12215148598) (lf 55528894308389) (lf 55528894308389)) (node (lf 94905178124558541550665770) (lf 1008916274136842312) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 9445498659048394145812) (lf 794719) (lf 794719)) (node (lf 17248886969) (lf 9002866893062316474424) (lf 17248886969) (lf 17248886969))) (node (node (lf 128105521160357) (lf 8265042148516679974936) (lf 128105521160357) (lf 128105521160357)) (node (lf 1613893) (lf 950362886877184042) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 7010555471708161441828) (lf 7449927719) (lf 7449927719)) (node (lf 3449251) (lf 9445804952201567518828) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10671480967) (lf 3408201) (lf 10671480967) (lf 10671480967)) (node (lf 131403384938639) (lf 9371873823335123632168) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 8560036922513145774088) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058063) (lf 8707709970787567370278) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 119309428007061) (lf 3187075) (lf 119309428007061) (lf 119309428007061)) (node (lf 93091568025198314593337364) (lf 123157516910646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288981) (lf 9002749776382260445198) (lf 6510288981) (lf 6510288981)) (node (lf 9445818464106941382832) (lf 8707709976285125509168) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 88859811120682653817520134) (lf 15033720928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9224227824150620029098) (lf 950352988990685192) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564909264) (lf 6936804515414115024916) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 16846315707) (lf 8707746011679214305340) (lf 16846315707) (lf 16846315707))) (node (node (lf 90068884532267570048622626) (lf 86864908615710) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15503777927) (lf 1153044111965552688) (lf 15503777927) (lf 15503777927)) (node (lf 108807456308923179341512744) (lf 9445534696641506197540) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293461))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 155653) (lf 155653)) (node (lf 102266259726498) (lf 8264925058224903012382) (lf 102266259726498) (lf 102266259726498)) (node (lf 57729796874309) (lf 1099000916571226162) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404873) (lf 8560118002699601379364) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892968591) (lf 3440973) (lf 13892968591) (lf 13892968591)) (node (lf 8781505959783715651726) (lf 11677319212) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750395977) (lf 7010528434717234380808) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485231) (lf 9445588740936546369574) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7969822186296669536392) (lf 3441021) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772698647) (lf 9371954895824997842998) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973286937) (lf 9445480641351349747726) (lf 5973286937) (lf 5973286937)) (node (lf 16846332147) (lf 9002866888664269963312) (lf 16846332147) (lf 16846332147))) (node (node (lf 100616656707719) (lf 1597564) (lf 100616656707719) (lf 100616656707719)) (node (lf 1548349) (lf 936823495659749384) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 9445561709443177447444) (lf 942183) (lf 942183)) (node (lf 70926889558077) (lf 8707800054874742849596) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856059428) (lf 1080950779504328734) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455598217) (lf 1062952873400983612) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 9445588739837034741796) (lf 7449960491) (lf 7449960491))) (node (node (lf 1204243) (lf 3539285) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 17046683692) (lf 16174686383) (lf 16174686383)) (node (lf 1080987069898670280) (lf 9002812823478508863496) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856913489) (lf 9445525692740786323498) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1810581) (lf 900827138058944536) (lf 1810581) (lf 1810581)) (node (lf 135802102669479) (lf 116561655005256) (lf 135802102669479) (lf 135802102669479)) (node (lf 614427) (lf 8781532962685419290638) (lf 614427) (lf 614427)) (node (lf 134706416615636) (lf 6936804531906789441586) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 31338833174537) (lf 756688303771942936) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823216705567) (lf 1004399484933111844) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990819) (lf 9445804903823055896596) (lf 1990819) (lf 1990819)) (node (lf 115457101795695841518534718) (lf 8560226103384309628990) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13356032135) (lf 3375413) (lf 13356032135) (lf 13356032135)) (node (lf 34637770743823) (lf 837761893560385576) (lf 34637770743823) (lf 34637770743823)) (node (lf 100344827939109294114947140) (lf 1153051261945249900) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 9003074047650059616292) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295441557) (lf 3195235) (lf 14295441557) (lf 14295441557)) (node (lf 837769598262853778) (lf 131953073193006) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704470204565) (lf 8781505937789120135176) (lf 134704470204565) (lf 134704470204565)) (node (lf 111225898279995991999184944) (lf 8707718980185845383210) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1335331) (lf 878301994572759086) (lf 1335331) (lf 1335331)) (node (lf 101717107875993) (lf 123159530176596) (lf 101717107875993) (lf 101717107875993)) (node (lf 9224371956932425629850) (lf 9445471637450629873684) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16577896633) (lf 9445795913116475555890) (lf 16577896633) (lf 16577896633))) (node (node (lf 128104447402149) (lf 100065759117336) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551833759) (lf 1153037514090479652) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638241445) (lf 7010528450110397169700) (lf 15638241445) (lf 15638241445)) (node (lf 17249067233) (lf 8781695128555888640080) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13490135177) (lf 3244351) (lf 13490135177) (lf 13490135177)) (node (lf 105015240155279) (lf 900812289551695912) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405532717255) (lf 7231862342004387381256) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438324271) (lf 8560090982201348735014) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253401) (lf 3342703) (lf 1253401) (lf 1253401)) (node (lf 33538930286613) (lf 15033172020) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777815) (lf 6124985643284297842702) (lf 1777815) (lf 1777815)) (node (lf 141303419347153) (lf 6936804530807277813808) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 88255274414894044026257412) (lf 13087752250) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 103916399648939) (lf 8855446071655795523656) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 8707655917696434176020) (lf 1827023) (lf 1827023)) (node (lf 1153056760913395896) (lf 8781713129760258621496) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 128105521160329) (lf 8265096191712208519192) (lf 128105521160329) (lf 128105521160329)) (node (lf 116561655931074) (lf 1044951123436044330) (lf 116561655931074) (lf 116561655931074)) (node (lf 15638257863) (lf 8781442902787499622436) (lf 15638257863) (lf 15638257863)) (lf 3260681)))) (node (node (node (node (lf 548875) (lf 3227941) (lf 548875) (lf 548875)) (node (lf 1053944579064422562) (lf 100066161770526) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 57729259970569) (lf 1044957721445335096) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388489) (lf 9445561718239270469668) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927837191354310790) (lf 3408207) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 26941189365801) (lf 5100699692) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396716465226540220488) (lf 8781415865796572561416) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9372026984762366017742) (lf 9445777892120896274470) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3959676955) (lf 3359103) (lf 3959676955) (lf 3959676955)) (node (lf 93694038668630720082395158) (lf 116560715481146) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368537) (lf 6936768483318561112078) (lf 14564368537) (lf 14564368537)) (node (lf 9224480056519836713138) (lf 8707746005082144538672) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8486322024707362447522) (lf 927851487487967304) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 68723570810925) (lf 1153044109281198088) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 9445579723841686962196) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658419804) (lf 8707908141265799938108) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1006706695) (lf 3457325) (lf 1006706695) (lf 1006706695)) (node (lf 34637904994347) (lf 1080950780309930014) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035209) (lf 1153037515701092412) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 9002893903664964468772) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 3473751) (lf 12013707411) (lf 12013707411)) (node (lf 32439284441139) (lf 131948912148524) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728707) (lf 9445561702846107680776) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 7010591503803715354666) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302559) (lf 13087522846) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925158) (lf 139651399532616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 9003074035555431710734) (lf 1810643) (lf 1810643)) (node (lf 7986798647) (lf 9445561725935851864114) (lf 7986798647) (lf 7986798647))) (node (node (lf 26940786647049) (lf 7822176175558769311768) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216607263) (lf 1004403882979688484) (lf 69823216607263) (lf 69823216607263)) (node (lf 7315726437) (lf 6567788577942053109796) (lf 7315726437) (lf 7315726437)) (node (lf 140204310388927) (lf 9445795919713545322558) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9740061028098481635332) (lf 3424567) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61027123585063) (lf 1144006672784982056) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249124504285802504260) (lf 7674485120582419595272) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 131957302051044) (lf 9445831934216913190948) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3691192343) (lf 3211625) (lf 3691192343) (lf 3691192343)) (node (lf 8929061901273685835922) (lf 8265042160611307880494) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9002984002601856041108) (lf 9002893888271801679880) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 141303419363565) (lf 8707800044979138199594) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 417827) (lf 900827139535339566) (lf 417827) (lf 417827)) (node (lf 101717040758936) (lf 131956428636256) (lf 101717040758936) (lf 101717040758936)) (node (lf 8389402717) (lf 9002758786880050085908) (lf 8389402717) (lf 8389402717)) (node (lf 17248985321) (lf 7674692312553558081592) (lf 17248985321) (lf 17248985321))) (node (node (lf 101716168335497) (lf 113259898847256) (lf 101716168335497) (lf 101716168335497)) (node (lf 1144019321196298398) (lf 1004403883113906214) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443547845) (lf 8707628904894762926116) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 9445795929609149972560) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2885804043) (lf 3178821) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 900812292772921384) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 9002749773083725561864) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110620845065368920025317422) (lf 8560118003799113007142) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 31337759285257) (lf 3482023) (lf 31337759285257) (lf 31337759285257)) (node (lf 64325255864341) (lf 116556554731572) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827015) (lf 6272631653468280750094) (lf 1827015) (lf 1827015)) (node (lf 141303419314353) (lf 8781478938181588418608) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 125355601207458) (lf 1335372) (lf 125355601207458) (lf 125355601207458)) (node (lf 138001394393259) (lf 1080987063388209228) (lf 138001394393259) (lf 138001394393259)) (node (lf 8657838173) (lf 6936777493816350752788) (lf 8657838173) (lf 8657838173)) (node (lf 2056315) (lf 7231979464182001549372) (lf 2056315) (lf 2056315))) (node (node (lf 8560118005452542083208) (lf 6715371534432717832222) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1630279) (lf 1153037514493132842) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 6936777502612443775012) (lf 16040911015) (lf 16040911015)) (lf 3244303)))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 1335431) (lf 1335431)) (node (lf 33538124898341) (lf 109961766567966) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135164195684672269221896) (lf 1099000916973879352) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145161) (lf 8560136017098110894116) (lf 16175145161) (lf 16175145161))) (node (node (lf 11879440521) (lf 3244369) (lf 11879440521) (lf 11879440521)) (node (lf 1369121227842879528) (lf 12482723884) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14027448521) (lf 7674638242969750470664) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762097385646) (lf 6567833617236861780010) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1532059) (lf 3473791) (lf 1532059) (lf 1532059)) (node (lf 105015777091763) (lf 139650460008506) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777865) (lf 7674692289463813898254) (lf 1777865) (lf 1777865)) (node (lf 68727329300565) (lf 9002947953457562779696) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1384489) (lf 131954482479180) (lf 1384489) (lf 1384489)) (node (lf 11658900734477227950124) (lf 950352989795991572) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1925351) (lf 8707800032884510294036) (lf 1925351) (lf 1925351)) (node (lf 114852565098911132447113276) (lf 8781713131959281877052) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9597689991) (lf 3178801) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 6715398561528040243240) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560226109437932765320) (lf 1153037516237963332) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16846250155) (lf 8781587017975575740452) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (node (lf 92484965266054652776169490) (lf 100067235512366) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135043605) (lf 8560136001704948105224) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084186193) (lf 7010609518202224869418) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 999886538786652302) (lf 927833893154439208) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9076653868811560468630) (lf 16107044940) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 6493992585651732906004) (lf 1827019) (lf 1827019)) (node (lf 2023607) (lf 9445579740334361378866) (lf 2023607) (lf 2023607))) (node (node (lf 57727112224777) (lf 837753097467297816) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015911309487) (lf 950373881590972452) (lf 105015911309487) (lf 105015911309487)) (node (lf 7315693637) (lf 8560036937906308562980) (lf 7315693637) (lf 7315693637)) (node (lf 9445881518900173848766) (lf 8707800059272789360708) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740205152083657170950) (lf 3277113) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 91277957943850287122137102) (lf 109962437656616) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465414) (lf 8707529810309797806088) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16108069092) (lf 9445498668943998795814) (lf 16108069092) (lf 16108069092))) (node (node (lf 10268893319) (lf 3342697) (lf 10268893319) (lf 10268893319)) (node (lf 64325255864371) (lf 9371954891426951331886) (lf 64325255864371) (lf 64325255864371)) (node (lf 729111) (lf 9002947931467330224136) (lf 729111) (lf 729111)) (node (lf 132507192074449) (lf 9003074050948594499626) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1466531) (lf 1335348) (lf 1466531) (lf 1466531)) (node (lf 33539064487979) (lf 139654083887216) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305045) (lf 7674611227969055965204) (lf 15101305045) (lf 15101305045)) (node (lf 16443580601) (lf 9002857885863061717048) (lf 16443580601) (lf 16443580601))) (node (node (lf 97318121808009) (lf 10201563160) (lf 97318121808009) (lf 97318121808009)) (node (lf 1614019) (lf 950357389318963242) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 6567833613938326896676) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 9003074085033454960744) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9961593105863866925062) (lf 3293509) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403384971407) (lf 8265069178910537269288) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092016033906830) (lf 6789149491433807593480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 7231970444888118886438) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 101715094462613) (lf 3277173) (lf 101715094462613) (lf 101715094462613)) (node (lf 64324987297813) (lf 12214435894) (lf 64324987297813) (lf 64324987297813)) (node (lf 1630359) (lf 7674584203072756809742) (lf 1630359) (lf 1630359)) (node (lf 9445818464107210014896) (lf 7231970450385677025328) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 88858040197222780681601030) (lf 13826023502) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102816351084699) (lf 1080987064193646688) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013431976714764496) (lf 8707664924895688933396) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 17114816755) (lf 9445588753031174275132) (lf 17114816755) (lf 17114816755))) (node (node (lf 32438747504683) (lf 8855193846986918133790) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490512007) (lf 1044957720908464176) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 8560090981101837107236) (lf 1908841) (lf 1908841)) (lf 3424531)))) (node (node (node (node (lf 106663500726406) (lf 3309863) (lf 106663500726406) (lf 106663500726406)) (node (lf 59926672416805) (lf 123155906297886) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147973) (lf 1044938474622967868) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855486620552901755048) (lf 9445579732637779984420) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1712265) (lf 3391829) (lf 1712265) (lf 1712265)) (node (lf 1369155862660497448) (lf 14227767340) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 132506252353737) (lf 9445525674049088651272) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202605) (lf 7674638261661448142890) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1269909) (lf 878297595049787416) (lf 1269909) (lf 1269909)) (node (lf 105015777091751) (lf 9371954898024021098554) (lf 105015777091751) (lf 105015777091751)) (node (lf 1007709) (lf 9002857862773317533710) (lf 1007709) (lf 1007709)) (node (lf 13724904574675183108148) (lf 9003074054247129382960) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 57727112241189) (lf 131954482577520) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148511) (lf 1004393987374891044) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 9445777882225291624468) (lf 1990891) (lf 1990891)) (node (lf 115457138711704186634747998) (lf 9445804925813288452156) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 10134610055) (lf 3162419) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 7600842277067709333544) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663051) (lf 1153037517043269712) (lf 1663051) (lf 1663051)) (node (lf 68727060930667) (lf 8781695104366632828964) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182981059645083369476) (lf 3473761) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 102816619585683) (lf 11677564974) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726246480931749908) (lf 9445579717244617195528) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 70926084153393) (lf 8707709972986590625834) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 8191210140077751713934) (lf 13086851116) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 31339772715033) (lf 123159127523406) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728667) (lf 7010501419716539875348) (lf 1728667) (lf 1728667)) (node (lf 17114783927) (lf 8781532982476628590642) (lf 17114783927) (lf 17114783927))) (node (node (lf 57728185999369) (lf 900803493190074392) (lf 57728185999369) (lf 57728185999369)) (node (lf 140200551866543) (lf 1062972118612672548) (lf 140200551866543) (lf 140200551866543)) (node (lf 6778560549) (lf 6494019616045590200356) (lf 6778560549) (lf 6778560549)) (node (lf 70927023841377) (lf 9003074065242245660740) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13490004103) (lf 3195197) (lf 13490004103) (lf 13490004103)) (node (lf 131403519221931) (lf 123156577386536) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644899552838074382) (lf 6493992579054663139336) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574799) (lf 8560081975002093977638) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546503) (lf 3211631) (lf 10671546503) (lf 10671546503)) (node (lf 29140480991253) (lf 13422362676) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777875) (lf 8781713103371979554824) (lf 1777875) (lf 1777875)) (node (lf 132507191877809) (lf 6789203556619568693296) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88253503491431971867082756) (lf 13087719478) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94905178124558541550665754) (lf 1080973869248512072) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 6567833605142233874452) (lf 778319) (lf 778319)) (node (lf 17248755897) (lf 8707746009480191049784) (lf 17248755897) (lf 17248755897))) (node (node (lf 128104447385737) (lf 1008889885857775640) (lf 128104447385737) (lf 128104447385737)) (node (lf 46734412161093) (lf 1004406082405629994) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 7231916400593078714404) (lf 7986798631) (lf 7986798631)) (node (lf 3514795) (lf 9445831973799331790956) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11745222791) (lf 3424585) (lf 11745222791) (lf 11745222791)) (node (lf 131404458745999) (lf 1008898683830009896) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434573) (lf 8707610875103090622472) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058031) (lf 8781496947082539794470) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 119309428007049) (lf 3219847) (lf 119309428007049) (lf 119309428007049)) (node (lf 1499191) (lf 131953610063926) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 9445471634152094990350) (lf 5973385289) (lf 5973385289)) (node (lf 9445818463007429755056) (lf 8781496952580097933360) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 88859811120685952352403462) (lf 15033983072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9224227824150620029082) (lf 1004399483054063624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 7010591491709087449108) (lf 843877) (lf 843877)) (node (lf 16846250171) (lf 8781532987974186729532) (lf 16846250171) (lf 16846250171))) (node (node (lf 90068884478223274941366282) (lf 10603560990) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 950360688390766642) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282128667113555558440) (lf 6936804524210208047140) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408153))))) (node (node (node (node (node (lf 548869) (lf 3277089) (lf 548869) (lf 548869)) (node (lf 1053944579064422562) (lf 10603626526) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535120437257) (lf 1153037515030003762) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 8707691955289546227748) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911367) (lf 3457357) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715618958) (lf 100059182432300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418185) (lf 7231889363602151653384) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452495) (lf 7674728331454972461094) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 972878684850667656) (lf 3473789) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 65424767508519) (lf 109963645616186) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272277) (lf 6936741461720796839950) (lf 15101272277) (lf 15101272277)) (node (lf 16443662515) (lf 9445588746434104508464) (lf 16443662515) (lf 16443662515))) (node (node (lf 100617059360903) (lf 17046986878) (lf 100617059360903) (lf 100617059360903)) (node (lf 33539064504365) (lf 1004417075240370184) (lf 33539064504365) (lf 33539064504365)) (node (lf 942187) (lf 8560136008302017871892) (lf 942187) (lf 942187)) (node (lf 70926889492541) (lf 8781587031169715273788) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4630683653) (lf 3260715) (lf 4630683653) (lf 4630683653)) (node (lf 11068532865974057410596) (lf 86869740716062) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 128107668906181) (lf 1062972120223285308) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 7674728330355460833316) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422724115) (lf 3359063) (lf 3422724115) (lf 3422724115)) (node (lf 16174686377) (lf 109956263641132) (lf 16174686377) (lf 16174686377)) (node (lf 696403) (lf 6936804508817045258248) (lf 696403) (lf 696403)) (node (lf 62129856913457) (lf 6789203553321033809962) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14832607381) (lf 107212584878104) (lf 14832607381) (lf 14832607381)) (node (lf 105015642841255) (lf 123158724870216) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007643) (lf 8560226076996030562318) (lf 1007643) (lf 1007643)) (node (lf 2023543) (lf 7674674294856513683506) (lf 2023543) (lf 2023543))) (node (node (lf 57728185999399) (lf 92369177608216) (lf 57728185999399) (lf 57728185999399)) (node (lf 34638307647519) (lf 950357388916310052) (lf 34638307647519) (lf 34638307647519)) (node (lf 1597603) (lf 9445831925420820168724) (lf 1597603) (lf 1597603)) (node (lf 141304358985967) (lf 9445669818923978719294) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 11274715176) (lf 61027123585067) (lf 61027123585067)) (node (lf 12249052440094493458500) (lf 1153055659186454644) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 110016824881924623630630956) (lf 9445795905419894161444) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 116558434312338) (lf 3228003) (lf 116558434312338) (lf 116558434312338)) (node (lf 1089973376620322978) (lf 11677958190) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9003002018649834406084) (lf 7674728314962298044424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 111225898279995991998988336) (lf 9002866885365735079978) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 303139) (lf 11678277678) (lf 303139) (lf 303139)) (node (lf 12416639145) (lf 131955623329876) (lf 12416639145) (lf 12416639145)) (node (lf 1810525) (lf 6567788569145960087572) (lf 1810525) (lf 1810525)) (node (lf 17249001705) (lf 9445831941913494585394) (lf 17249001705) (lf 17249001705))) (node (node (lf 101716705222823) (lf 102264782405656) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200551768223) (lf 1153044111160246308) (lf 140200551768223) (lf 140200551768223)) (node (lf 16443613413) (lf 7231889378995314442276) (lf 16443613413) (lf 16443613413)) (node (lf 141304358904033) (lf 9003056057440805912656) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13490266249) (lf 3277119) (lf 13490266249) (lf 13490266249)) (node (lf 131404458762415) (lf 7822320299542938452008) (lf 131404458762415) (lf 131404458762415)) (node (lf 113813078204559) (lf 7674584199774221926408) (lf 113813078204559) (lf 113813078204559)) (node (lf 61029808201775) (lf 9002812839971183280166) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1677910025) (lf 3375473) (lf 1677910025) (lf 1677910025)) (node (lf 64325524332597) (lf 16107044916) (lf 64325524332597) (lf 64325524332597)) (node (lf 1728711) (lf 6567707501054132387854) (lf 1728711) (lf 1728711)) (node (lf 141303419347121) (lf 7674674293757002055728) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11275640994) (lf 107214866579514) (lf 11275640994) (lf 11275640994)) (node (lf 103916399648923) (lf 1080973870054113352) (lf 103916399648923) (lf 103916399648923)) (node (lf 2089183) (lf 9002803822876323872788) (lf 2089183) (lf 2089183)) (node (lf 1108019664322756792) (lf 9003074058645175894072) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 6789194545579406164104) (lf 1080947481775046680) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 125357748953282) (lf 1062965521945559082) (lf 125357748953282) (lf 125357748953282)) (node (lf 15638257831) (lf 9002803831672416895012) (lf 15638257831) (lf 15638257831)) (lf 3293449)))) (node (node (node (node (lf 548883) (lf 3260709) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 8264961087021922041886) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 1062965522885083192) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388457) (lf 7010609514903689986084) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171593) (lf 3440975) (lf 1171593) (lf 1171593)) (node (lf 62125695688749) (lf 116553870114860) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078771784) (lf 6936768480020026228744) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9372026984762366017710) (lf 8781713119864653971494) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3959644179) (lf 3383707) (lf 3959644179) (lf 3959644179)) (node (lf 93696104730989123407855654) (lf 123157785346106) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 6936804512115580141582) (lf 15101272265) (lf 15101272265)) (node (lf 2007157) (lf 8560226095687728234544) (lf 2007157) (lf 2007157))) (node (node (lf 8486285992611741450374) (lf 109964250021960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1423171021246464044) (lf 950352989393338382) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1990885) (lf 8707718968091217477652) (lf 1990885) (lf 1990885)) (node (lf 114852675792889672658419772) (lf 8781695117560772362300) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 2617319431) (lf 2617319431)) (node (lf 26941189349391) (lf 837761893560320040) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107668906121) (lf 1153044112770859068) (lf 128107668906121) (lf 128107668906121)) (node (lf 16846282987) (lf 9445615761434799013924) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013723795) (lf 3490135) (lf 12013723795) (lf 12013723795)) (node (lf 63225878454323) (lf 1080977167783411756) (lf 63225878454323) (lf 63225878454323)) (node (lf 1990867) (lf 7010609499510527197192) (lf 1990867) (lf 1990867)) (node (lf 70926084186217) (lf 8707691958588081111082) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 4228112399) (lf 92363473453096) (lf 4228112399) (lf 4228112399)) (node (lf 9076653869361651925142) (lf 13825065036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 9445795893325266255886) (lf 1810635) (lf 1810635)) (node (lf 2023667) (lf 8560136024794692288562) (lf 2023667) (lf 2023667))) (node (node (lf 57727649128485) (lf 756688308603781144) (lf 57727649128485) (lf 57727649128485)) (node (lf 11732412989545260630046) (lf 950362886474530852) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7852597349) (lf 6789149506826970382372) (lf 7852597349) (lf 7852597349)) (node (lf 9445881521099734106334) (lf 9003083069142965534782) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 9740205143286557491204) (lf 3522871) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61026049777679) (lf 100066832859176) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 8781289765007005958152) (lf 1695823) (lf 1695823)) (node (lf 131957302051044) (lf 6494019617145101828134) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 3691241495) (lf 3228009) (lf 3691241495) (lf 3691241495)) (node (lf 33538930286643) (lf 1008901980485681198) (lf 33538930286643) (lf 33538930286643)) (node (lf 9003002017000365523092) (lf 8560226073697495678984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107217) (lf 9002947950159027896362) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1351843) (lf 107214061273134) (lf 1351843) (lf 1351843)) (node (lf 1531963) (lf 15033401440) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 6494019607249497178132) (lf 6241820749) (lf 6241820749)) (node (lf 17248985305) (lf 8560136028093227171896) (lf 17248985305) (lf 17248985305))) (node (node (lf 128105521160359) (lf 116558433779736) (lf 128105521160359) (lf 128105521160359)) (node (lf 1144019321196232862) (lf 1044957720237375526) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 16443547813) (lf 8781415881189735350308) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 9445804936808404729936) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1171471) (lf 3195205) (lf 1171471) (lf 1171471)) (node (lf 131403384971431) (lf 9371846801737359360040) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191291231262545068174) (lf 9445471630853560107016) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110621361578709332567638062) (lf 8707691956389057855526) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 3825410057) (lf 3506545) (lf 3825410057) (lf 3825410057)) (node (lf 33538661720085) (lf 102266795671606) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023647) (lf 6493992582353198022670) (lf 2023647) (lf 2023647)) (node (lf 132506789224625) (lf 9002839867066505691184) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15302172834) (lf 1597516) (lf 15302172834) (lf 15302172834)) (node (lf 105015911276715) (lf 123153624596556) (lf 105015911276715) (lf 105015911276715)) (node (lf 8657838161) (lf 7010564470111323176980) (lf 8657838161) (lf 8657838161)) (node (lf 8523849851) (lf 7674701321951836094524) (lf 8523849851) (lf 8523849851))) (node (node (lf 8560118009301034123400) (lf 92369580261406) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302198343) (lf 1004403883784994864) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 7010564478907416199204) (lf 16577781927) (lf 16577781927)) (lf 3260687)))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 10603823134) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485877768) (lf 950367286131720252) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175145129) (lf 8707709969688055742500) (lf 16175145129) (lf 16175145129))) (node (node (lf 14026924169) (lf 3293521) (lf 14026924169) (lf 14026924169)) (node (lf 11216124826914795126824) (lf 13422362668) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132506252353743) (lf 8560081958509419560968) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372022478413690945710) (lf 6789194546121779052586) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671579283) (lf 3506559) (lf 10671579283) (lf 10671579283)) (node (lf 101717107957927) (lf 8265042167208377647162) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564270233) (lf 8560136005003482988558) (lf 14564270233) (lf 14564270233)) (node (lf 68727329300533) (lf 8707908134668730171440) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 26940786663461) (lf 13087244364) (lf 26940786663461) (lf 26940786663461)) (node (lf 1548474) (lf 950357387842568212) (lf 1548474) (lf 1548474)) (node (lf 1990887) (lf 9002947938064399990804) (lf 1990887) (lf 1990887)) (node (lf 114852675792886373586534460) (lf 9003074060844199149628) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 95668786282536) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 1153044113307729988) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15772246187) (lf 9002947946860493013028) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801155093) (lf 3375457) (lf 46732801155093) (lf 46732801155093)) (node (lf 92487031319406406334308386) (lf 102266258800686) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102762974726248130400632900) (lf 8707709954294892953608) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 70926084186161) (lf 7231970447087142141994) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 999903581552459926) (lf 107213659013160) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1515577) (lf 1015884) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 6567779561946705330196) (lf 2056415) (lf 2056415)) (node (lf 17114783987) (lf 8707718984583891894322) (lf 17114783987) (lf 17114783987))) (node (node (lf 31339370061833) (lf 10200907800) (lf 31339370061833) (lf 31339370061833)) (node (lf 105015911309471) (lf 1004417077119418404) (lf 105015911309471) (lf 105015911309471)) (node (lf 7315693605) (lf 8707610890496253411364) (lf 7315693605) (lf 7315693605)) (node (lf 9408965512754617893054) (lf 9002947964452679057476) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205152083657170948) (lf 3359035) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 97318524510375) (lf 11274911784) (lf 97318524510375) (lf 97318524510375)) (node (lf 100948774286038799349235726) (lf 9445399573259522048008) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1957999) (lf 6789194543922755797030) (lf 1957999) (lf 1957999))) (node (node (lf 12282175639) (lf 3195245) (lf 12282175639) (lf 12282175639)) (node (lf 33538661834789) (lf 837769590141796404) (lf 33538661834789) (lf 33538661834789)) (node (lf 974919) (lf 9445669789237164769288) (lf 974919) (lf 974919)) (node (lf 132507192074417) (lf 9445795908718429044778) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1351717) (lf 548916) (lf 1351717) (lf 1351717)) (node (lf 34638576115755) (lf 17046683772) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843421) (lf 8707628896098669903892) (lf 1843421) (lf 1843421)) (node (lf 16443449529) (lf 9445579743632896262200) (lf 16443449529) (lf 16443449529))) (node (node (lf 128104984289445) (lf 139648178307096) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 950360687853895722) (lf 1630403) (lf 1630403)) (node (lf 7449944167) (lf 6789194542823244169252) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 9445795942803289505896) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9961593105864873598986) (lf 3342661) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 105015105872015) (lf 8855364989270316662824) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 6936723444023752441864) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 7674692302657953431590) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 101715094462601) (lf 3252619) (lf 101715094462601) (lf 101715094462601)) (node (lf 93089501971846011145191444) (lf 113261912113206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2023575) (lf 8560027918612425900046) (lf 2023575) (lf 2023575)) (node (lf 8892402629997261095088) (lf 7674692308155511570480) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88859811120685952419553314) (lf 14228414548) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 138001260109995) (lf 1004392885984198664) (lf 138001260109995) (lf 138001260109995)) (node (lf 1153045214564942040) (lf 9002812830075578630164) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17114816747) (lf 7674728343549600366652) (lf 17114816747) (lf 17114816747))) (node (node (lf 32438747488267) (lf 756691607138664478) (lf 32438747488267) (lf 32438747488267)) (node (lf 15503843527) (lf 1062965522348212272) (lf 15503843527) (lf 15503843527)) (node (lf 62129453998121) (lf 8707664933691781955620) (lf 62129453998121) (lf 62129453998121)) (lf 3195157)))) (node (node (node (node (lf 1409359877) (lf 3326247) (lf 1409359877) (lf 1409359877)) (node (lf 59927477755949) (lf 131951999451166) (lf 59927477755949) (lf 59927477755949)) (node (lf 110514274869385) (lf 1044938474623066172) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 7231979450987862016036) (lf 1925227) (lf 1925227))) (node (node (lf 1712305) (lf 3424597) (lf 1712305) (lf 1712305)) (node (lf 1369155862660481064) (lf 15033172012) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 15101206729) (lf 6936777487219280986120) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946257) (lf 8560081977201117233194) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12684845205) (lf 878301993096364056) (lf 12684845205) (lf 12684845205)) (node (lf 105015777091735) (lf 1080966173472718906) (lf 105015777091735) (lf 105015777091735)) (node (lf 680011) (lf 9445579720543152078862) (lf 680011) (lf 680011)) (node (lf 13724936101521842143284) (lf 9445795912016963928112) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 31339370061863) (lf 139651063988348) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216705591) (lf 950352990869733412) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925315) (lf 8781713109969049321492) (lf 1925315) (lf 1925315)) (node (lf 115457138711704186634616894) (lf 9445831947411052724284) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11208351879) (lf 3195187) (lf 11208351879) (lf 11208351879)) (node (lf 34637770743847) (lf 8855220874082240544808) (lf 34637770743847) (lf 34637770743847)) (node (lf 5302231115) (lf 1153049062116687976) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 9003056033251550101540) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268876947) (lf 3490145) (lf 10268876947) (lf 10268876947)) (node (lf 133603213631667) (lf 113261375242286) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311307415701) (lf 7231979435594699227144) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 8781496949281563050026) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6509813785) (lf 123156241842220) (lf 6509813785) (lf 6509813785)) (node (lf 31339638497305) (lf 131955220676686) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056395) (lf 7674584206371291693076) (lf 2056395) (lf 2056395)) (node (lf 16577781943) (lf 8707800049377184710706) (lf 16577781943) (lf 16577781943))) (node (node (lf 97318121824421) (lf 83567984410648) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551866527) (lf 1071979317867429924) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906709733) (lf 6567806592340562624548) (lf 15906709733) (lf 15906709733)) (node (lf 70927023743073) (lf 9445795923012080205892) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 110511187370119) (lf 3244349) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015240155303) (lf 131952670539816) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967755) (lf 6567779555349635563528) (lf 131405666967755) (lf 131405666967755)) (node (lf 69826572574767) (lf 8781442903887011250214) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12282224791) (lf 3244399) (lf 12282224791) (lf 12282224791)) (node (lf 64324987412517) (lf 622644) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827033) (lf 9003074032256896827400) (lf 1827033) (lf 1827033)) (node (lf 141303419347177) (lf 6936777509209513541680) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88255274414894044227608610) (lf 107214598144054) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 105016045559987) (lf 8265069196502723313736) (lf 105016045559987) (lf 105016045559987)) (node (lf 1040479) (lf 6789194534027151147028) (lf 1040479) (lf 1040479)) (node (lf 15638143161) (lf 8707800052675719594040) (lf 15638143161) (lf 15638143161))) (node (node (lf 101716705222793) (lf 1080947480969445400) (lf 101716705222793) (lf 101716705222793)) (node (lf 97926681079912863791333380) (lf 950363986388828202) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 7674638258362913259556) (lf 6912794663) (lf 6912794663)) (lf 3178761))) (node (node (node (lf 13892706439) (lf 3457353) (lf 13892706439) (lf 13892706439)) (node (lf 7010555477762724118670) (lf 1080956277868068904) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750412361) (lf 9445480638052814864392) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 9002857875967457067046) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 828746454143238280) (lf 3375485) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638441930803) (lf 12214829110) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385241) (lf 6567788565847425204238) (lf 5973385241) (lf 5973385241)) (node (lf 1990771) (lf 9002857881465015205936) (lf 1990771) (lf 1990771))) (node (node (lf 100617059377319) (lf 16107462768) (lf 100617059377319) (lf 100617059377319)) (node (lf 9224227824150619963546) (lf 1004403881100640264) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 7674674278363839266836) (lf 876645) (lf 876645)) (node (lf 1144052310303654074) (lf 9002893916859104002108) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 90068884532266470469812234) (lf 1008893184392396830) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 1004403883919212594) (lf 1646665) (lf 1646665)) (node (lf 13282160193960348811304) (lf 7010591500505180471332) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3424537))))))
set_option maxRecDepth 524288 in
private def p35007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x314c056816f0b1e0b2a806c7d507260d3c1cb4c87829e40aa5c2c34f06a6330418a82c7058a1c1c0568cd505e6314a5c0c0ad20912a3e47d88148fab052463c9043038232a40a68ca1029632240a787d518a602b40b7858f0b9e0b2c66a836505ce32ca479c755199d0e4e1c9904291e3053c2e7816c91a305e40188c4c82cf059c40a4393872632840a7816f0b9e335416d82e110e732cc42ec12318a51f4e3e98818900f053c16a90388e3b23844034393817632540a7871d18a602b47f2816f0b1e17142e585cf1fc20b2c6678cd119aa1acc3e883930452082442847d18426087c3e7d03d19110e4e0ca8297106a20dc3e787d1104221744368c8906ca32cc3c5839290db188c0fd48558c5218ac2a2485199123254814822d064e33023fdc1270a891fde40a88fb10691f6e07083328e3b1c7464487d5829e0c142c685cf19aa0bcc659836504151c7e1b283428e3b02ec64a814f0e3a084c829471d860e33541768ca903b6333c0f980bb038240a40ca8c95060a172c66886230d6607ec339c8210f9e16e641a829882cf1f3c46585f88177053c8228ca902ce314c81d80ba881323f441140bb817606fc82142b5814e0ad21f1c23f07c63222200c11506f90f8e114824d206102ee05d8cd5060f173c182c14f02dd05a61a0883d11f6214205dcc79029e02ec1828ccf03ae05a2182c71d19420bf48228ca9060633041838cb3029217640d383050f161e146688cd70b961b9c326861f0c4e18b46698c8904860244626806d198a205c3e8882304020e2c0fe4305a08a32a40d385d90b5e059c62985b90bfa0ffc3fb871f11e21f3c40a8304860f053c8164305a08a32a42d7816718a6069c2ec85b90bfa0ffc3fb871f11ea1f5443985f9060e0c14181870f170a2e045c18701198e0f4c013840908020f8c26d88ab0fb6223c48990570ce62a3c3218cd08e030f542e883e68ce7236c46186990bb216bc0a48b850b96193c30f86270c5a16246698c89190e1c043518cc50f3e19cc21f84568fef12cc25a8cc707aa17441f445b98b5e059c629814f119a1f44479871f096a1fda1a1c62d041502ee63c816718a6411405d819503ae333c2d785d90b7212cc25a8cc707aa17441f483ff0bfa23443ea8855068516e663c814f0b721fde8068cc68b7302ec0eb8ccf0bb216bc0ca814902ce314c01385b90d3217e446588cd0f9e1f4440a87f70876002c05e45b982ce314c01383db07a602ec0eb8ccf0bb241142d78195029216e43e7881502ee0d0c42988550fa21f5443788f311a20f8438f87fb0bf10d0e1a18ca88ff71c3c0b38b830ff633443209057151d1fee2e5864d0c4e18b464345b987a616bc43688cb11e20f8c2fc87fb0e3d02ee0b38c53208a32a40b58cc707a616e401384b520b2333c2ec81a720ba1c7c05d88150f9e21b446583e30bf21a643fdc63f0ca2334205dcca9034e17640a48c5302ee10ec114800b05521a642fc88cd0fa21fdc7f480ba8fb31f643fd505d834e17640a488f111e61f3c3e88815119a05dc2fc822920b71a641545059829e05a62e28168a0af1564267505591f6208238ec14902ce314c8228ca9014e1c0c18082b9107a1f3c478905502d6331c2dc84b50e3941568228ca906020524381816718a6029c15c883d0f9e21440ca83439fd20d0a0b3c14f02ce414e66885cb02dd41460bb82b7206f205c47e883e82cf4114654814f02de173c66a8167191240dc17382a2a06f33540918cb30f16086454842a3824632ca0b3c14f02de17146678fe502ce40dc104825d0546334c34d8ae6a09f004c1fa80c70a2e10e2826c50920971564265487191ee21c2824c7070595411e12c8204a08b074c821c14f02cd05ae0a785d102d541062db802502c940fe31b820aa06f40dc629903b1952074c0b3503d86ca32ca81dc2ed207333542e7816ea06f059c0b781d30b1e173c6548cd505ce0b546598ca106ca02b4165503598a6319c64d82dd19420d941cb50338c5a194a818ccd3205f18cc104502d86be40ae163858f02dd19562aa85070ae91946328858d0ca933160a58031048205e2400c90f1001326e6338cb305de314a648c155022604541654c8d805e17640bc4c85990a3234648824719353236118822d198932166408c8d0476321243fc8ed10fd40a663c8c9504563222813c5630a1e127c2ba4ccb80f64082643cc870486334c2028cca990f32242028c86a04b068c0cb8c68a047158c28887c90aed40860888134a0071594801501f9bc6110c6ef501d84de406280dc427083a13e280cc6330d21405e31a8208a02b18bc34650138efa1dec2d4443b8bb205ea21ac43b09c210d2808c3d5098a17341f5500f829e40362e8816e8c5f18c43178544a017044c00e50098a2e041a803c8b90c03240c44e45ff8c0215f42ff5005920622e2449c43f088d1f763ee8892a0070fc423950018ef21eca7ffcc8f18ee08cc65746958c660832349c6950b2a1a4a7fec3491ff714640834ff9900a230448b437b840a082408a8635021318dc2a240ff8212139407f437986f6150c1bc4ff78bae18943364ff584f6064a7f9c119026d3fc606680b701e13fbe1e9848b09120f7a7f6c6a50d3e3e327f5c111026d3fa662980eb19513f9e6698cd10d4232527f2c5a10b1a05ba7f1c14b048e0d4c0fd4fe1815a0b227efc14702c1) (ReplayFast.packedGroup 6 0x42bc6298cd3004a09ec0b08c4d101201b447d882103f142b605d8c670b2e17b42f38cd3199e16cc85744c5869e00fc8568c4d0e0e131466a5099992a0ec484e837504520c5c0aa80bb18ce2e0c5c3826f06ca334c659821b21321a9c3558ccf19ae073c5c24375869e0c5c0aa80bb18ce0dd4856818b0326073c2f68ccf19a616cc35390af19120d941b78cb31982086c11d9098a15f055405d8c67028e083c118862503f6209447b880d02c200947f08c52a15b0c5c855c15500260b22854c06d14890dd61a7831702aa2e1c2cb870703263354021803f189a1314644836506de0dd43b58cc1027a08e4853c12f1401131605d8c670b76051c117820f00da07e441288f7101a13140af90a59966428e17a885ca11342240c950a182aa16542ce819300260b3284ecc9507620c5c84381550176319c0a3909d1912083c16382c50e0e02b466a8c53004a0bd40ae909f901623f441b8294801b18942eb800ca01b02ec633820f062e0554262880911f62084806806d189a3fd413b8cd319823f8e3128fe2a13b0ec418b909b82aa0b1c2ce820aa133131484bc80b07260a5a806c0bb18ce086c0a381fd148a18941a9900d19a5421e1148155210e064c009803f059a31342ce822f2121421e11485950bda0834669823119110ec664a815518f20ec41149029046e08cc6698cc10c660dbc10643b1992a02ec6338147076223ec40484c519661c7c849908702c1424e05d8c670b76424c66a471f82aa02ec633820f043a322438f8cd0a12702ec633908f8b6623ca845c0bb18ce421e012885c898b055405d8c67028e0e1410d89eb19aa1c1c843908b19a216dc0af8161193600a47f080ad198e13147fe80c6a117055438390870176319c0a38b83170e171c4fd815d02c2326c2de85b31fc2331c667831b07aa131480d83e893f7171c05d8c67005200946638c5307aa13141f549eb828e16ec178815e876331e464a89eb10c2208440a81550176319c0a382fd21160c540ba85d50afa160c2ed8cc1000200240188cd3189a27ec0b081fd1016322447e863304ea20dc106834f052e0ec434c87990d1d27ee0aa80bb18ce086c1078cb319120d9413a820493d731e464a81550176319c4f582c50592163c2ce870719aa423c05d8c670b760d3c4108147211a32241b28cb305e2057c405880d11fa23dc41b885f052e27ec34c864d19a14236410881503f607e42c1800902f127ee1a780bb18ce051c436839599120d941ca8cb293d7208463c8c9502aa02c405780ad18a627ac84682c70b3a1c1c66a9093041602ec633814705ea208440a8c8920d207ec0fe85db001201b4669817513f6313284ac75b19ad27ee5c38a8304fa33041ce813713f5424e05d8c67041e082c644508d8176319c846908f8436083c3e7508d869e02ec6338c53004a051c0fd8c8906ca32cc64d838f02b927ae05d8c67015a314c0128821102a31e464a81470afe160c0bb8179001200c462689eb069e291464483651966326c10d8163071f203447b885f071d29160a3820f03f127ae30f80bb18ce02b462980af016232540aa8b87058e165c384870719aa0bd48468cd1211e07ac5198a45041632243128cd304fa33041ce813713d5423630f8623211a42461068c88a11f02ec63382f50c3e2e0c5c3908f041a32243128cd30d961a44235907ea11f02ec63381470c3e2e1c1058c890c4a083c66981f904fa33041ce8feb140d42363118621191209d4669508b8176319c0a382fd062e31e40cb8176a113004c1625087863202bc1645085833241ea841c50909f14206384907f8ebe13e283ec5c10c3941ee3aa8ca8a0f31d5466a5077808a064283ac31702a21c1c3a282c9002602bc0c890738be213e23b5c1510176319c6598c9b05ae0bc46508cd5062e1c1c7f047638ec6138c3b550718b960c12006c1fd001a1622837c839119f23dc467506d8c4e193208dc11b003941ae2e28304a0d3052c40a882102f2419e00481fca0cb0d7c1cb506399a609f46265061904a1f4c662505f8c4a334a3e6c7cd00214176136803f041216540c9416f8c5a193205dc0bb02de2a2282bc14906020ada829c229208a00c4660905302f141463838cd4a073172c32647d199aa0e563c5839482d30524114817702f20c240188cc104e2313205dd043032a05bc05d8c95029e0c142c685c50b96173c6678cd119aa084c10f8c89196608241058229069e1f441b08ca11982053438181691952070463c85d9061241420b4c0bb192a0c142e58cd1043e32cc1098c890b1a053c105836119821f44650834f0412173c66a9043032a05bc81c82ff02d1414e2ed827319a541161148149060605dc0ba85db0062334c13a8c4ca07b175c81dc6a70bf140e60a68703056e0bfc1808cc104d631e2818c6350a8940b63fb829ca05723ec41e500d84f233025c2c5e70322010c02287590e8e13e246bc3d507d5201e02284f88c8f191c14b839311ad1f5601f818e872723f441b42af8d2a334a0b6c14f02d905be82187d507260d3c0a7816f1952201c650830719aa0bb4815416f860e1f541c9814f19aa05bc650900d19662e148168c8882df076c66785af038231e42ec81950faa0e4c05d814f055e0ab40b785cb0ba2334466383d3205a3224814862302ee162440b88fd118940b67f287d507260d3c0a7820aa057)) (q (ReplayFast.packedGroup 6 0x131631284c49523334c62689eb8c4a092403681fc91a309842f381cb0fa9214e05d8c67028e214a3e7c0310482051c46881790afa160c0af901b0f9d23460a38815102e23ec47e88091046057c2bf87ce90a7057c4f5815d0b6e33544fd8cd0901f055416243418682202c47e88528f9f01b412081fc898b090c2ed90688967187c05d8c67028e07fc0fe83530452330419390a087c7155426543958a2a186c3b3420d8e9a333a052c045031d003605d8c6704ae096463c8cc103324112001c4b3072a32cc05d8c671522331c8408c89042a0034106839509662a44663908119120554052831718f20c5466083e319660bf41a780bb18ce051c46888fb1012000c40784c50b761f3a001c0bb18ce051c00181f9104623f443183eaa1031724819480f872a203a548c3951966029418b8c79062a330417e80bb18ce051c2de80291522322410a880f101223ec468c81510422342407ccb30176203c6334fe38176319c10a81471fc607e4669806d04d23132548c155014a0c5c63c831519820f8c259820d05fa0d3c00680bb18ce051c31683eb04122194048825d11ee31346698819210112ce2598cd091eb160c0be480f828e203a259c395014a083418a831909660032407c165098a0bc43e7d079199d12ce65980bb18ce08846608b8701223fcc626812f13f90fae0488c4d075f04bc1d74395814a0c5c63c83151982083415f834f001a02ec633814721260d941b48367191208fc1ca83eb19a221b441288f7101a048c05d8c67028e314c012904105ea058466a819d11e50fae09180bb18ce2e0c5c38c5311ea009466a82f509650e56052831519820c5c63c820d06ca322411f800d06ce0da415f83190176319c5c18b87042e33440918c5311ea335417a8cc1170e02443288ff3189a0a9485340a5841a02ec63383eb19a2029411082170f9d02961f58cd1014a326c66a80bb18ce0e540128c53024632cc407878b15210e560528c9b19aa02ec6338395101e42921cac3eb19a202ec63380a5193633542dd820d069e051c0b2880d11ee217c1ca880911f620841f58cd10176319c106834f001a051c848c62303fe41d603690518122313280dd0551011326e0aa8707059121d645a88749403096c104480f82aa02ec63382f120a20b221d8c64b0b16171c3478cd50f560ec23fcc5bf0c951f4654788088ed7071c12f82a8898b02ec63385b3028e05940b0876b15050fae0528155059202f62c7859d0ca50296106800d02aa02ec6338b83170e004c05880af015a0b0c62980a5017a32cc1b2835f06d232246608217098a334447a8cd5012219447f98c4d054a04bc17a8a00817b00340aa80bb18ce08541108c8919a218b410482a50ca1029605d80ad18a6083416180a50036406c64d87d119a202f466a85c70176319c0128147216902f605d8c67004a051c2dd8165101e23843fc83eb01791f4605680bb2036326c6598c53041a0d3c63381472082203447b885f0fa202b405d901b1936319c0a38c532082203447b885f196608341a7875119ae1e1c1c8501b8176319c0568c53004a083416180b100260d3c0068155028e2e0c5c3909306ca0d7c1b48c891982131425982f519aa23d4668886d104a23dc4068161032a1d543ab8ccf20ea2a0e0ce8c7891eb171c39285590a8a18ac32944b38176319c0a38165101223ec41081fb03f218940368cd3189a09a454143eb896612d466385c907d51316114823f18f2071c0c542af838e0642106d0af02aa02ec633814721620bf418a8317198231e410684c511ea333c2d985d9033a058440488fb102a05dc114823f049a0abc64448f5a0f2083405d8c6705e24292262c1550176319c0128c53015a048c8248cb305e23352106d0b1062e31e418a8cc106360c6417e90af02aa02ec633814717062e1c10682cb2092163c2d18cd50b7613140b2815f005206746638ccf20360f9a262c59d0176319c0a3880911f620542628ccf0bb206740bb8229047e4242262c80f11c223d426290a2841b42c418b8c79062a330417e90af001a02ec63381470036029405682c118a600948598cd5041a42d639284b3017a1fe4470880f21260592106c0bb18ce051c2c685ab0b82059466788090bb2067447d8815041942ce05d8c67004a051c2dd81651012203c47d88e1102a1fe405e84b3096a331c1f5858d0b86333c2ec819d041b08340bb823f191142c6857800d02aa02ec6338147058e0b142c785a30e0e02940568cd518a616ec01282f502ca202c40788fd11c223343fc80bd017212cc25a80e5198e0d341f4819503c2071c1ff8ccf18f217642fe50af82aa42b605d8c672132322410a90a2a1334264851c3971965426605d8c670442426284ec2150442322484cc34319a142062ed900d806205f2468c23f06a607ec0fc8583001205f2106c155041a02ec63381470452096c468471b87ea0072262c6ff0176319c2dd875b0e360ec63c28cd686eb0f4c25a83e0801b325405d8c67001a065c63c8195062e05540d78ccf0bce0644021804500262e0c5c390810591003664a81550176319c0a383b1062e42741a7837504524264644820f098a42b480681911966073c8498ccf215e1bfc3838cd52146202447d882111862914006806d19a609ec62650a38176319c0a390a302bd42be05d8c67041e08a40aa81471fc2) (ReplayFast.packedGroup 6 0x319c2dd86ff19a900360018ca10176319c0a3800d18f2097c135827904ee32546448cd3189a083c4f5882511ee20340ae82df05a23354654908f0006328405d8c6702ba0b7c66a82dd18a6051c0b080290cc500360018ca10176319c0068c89068232cc0b48cd1042e0b121c7c147101a20640b0800102e905a61a08cb3001a322411480bb18ce051c1cb834f02d2083c64a826504ce3134669806d0c4a176c830820082d30d046598397069e003464482290006328405d8c67028e05a484682dd05be23ec6298cd510120ebc4fd8160868300346448003194202ec63382d7042a05a2162c16903ff0b7442e4169801a322405d8c6702ba1f3c4048c4d11f609f42628cd2800f001c2c4400d8006328405d8c6702a609641398c9519a6176c0b4881511f62024006821b043a32cc6688361068500360018ca10176319c0ae82d719660d841cb40038176319c0a380031952003464a81ab03fe41a41c78391101223ec40a834118f20b141c98cc10e3e3224138905318991c7e1c98cc1058a0d0463c81ff20d20e3c1c8880911f6000c65480bb18ce003464a81ab098a1f3c8314393858a08a41a08c7903fe41a41c78391101223ec4108815000632a405d8c67001a32540d58147060641140bb81751912160c83342c5800632a405d8c67001a32540d5834103ce0b1481481ff20d228ca1a0c003195202ec633800d192a06ac0ff834105fa421c1c79069213e0e421c7c00d192a02ec633821b0e3e32ca1a0c0031952003464a81ff20d202ec63381ab02aa051c1c7822906823224137834319a23f9c2db821d052e09140af4341800632a40068c9503fe41a405d8c6703560d021c7c0031952003464a81ff20d202ec63381ab058a32241a0c20f06820e42162c1ff058909161c9880a83ff000c65480bb18ce003464a834f03fe32241b28cb305c6086c1c7824483ff000c654800d192a07fc66080bb18ce06ac107822d10a232cc84f824490a307fc660800d192a08b405d8c67041e000c654834f0356051c42883911012202c47d88fd104220dc436829719a2214e34c865090a3003464a80bb18ce083c0018ca90356051c17482eb18a6335484583af02c2202447d882110da07ec668861f0763171c32943af81761bfc6334391800632a405d8c67001a32540d5815c848b000c65480bb18ce003464a81ab05c6214a0ffc34f000632a405d8c67001a32540d5814706de0d7c6448cb3041e0b8c429880911f620840ff8cd3046218940fd41ff800632a405d8c67001a32540d58cb305c632241078853101223ec0a381ff045209e48468c7883ff000c65480bb18ce32cc171800d192a322410781ab10a6203447b885f0722202c47e88cd101223ec41081ff0c3e15fc2c1862319a20ec40018ca90176319c0068c9503561a6436585f9199d07fe0068c950176319c644820f02aa051c0ff81fb00da40a442890a483f31a8c2fc400d82aa07e4856800d02aa07e48238c8921460ebc0fc906910a6202447d8821001a0914259c26720be2192122c091048a33441d781f920d2214c40488fb104200340aa80bb18ce051c626806d0f9e31e419384b313d6334c2f686d10326004c166858f0c9d09161d781f920d2214c40488fb10420034311824510cb02ec6338147045209940fe806d189909168288623075e07e48348853101223ec410800d02aa02ec633814700da1f3c0fe8c7904920c9c66985ed211107e61d7800d000632a405d8c67028e0d3c1b7835f191232cc171821510a6202447d882103f2424466841f9801a0dbc64480bb18ce0d7c6598215069e000c65482e3075e214c40488fb1042051c122907503f10ebe0068003195202ec6338199036631e480d8cce848b00341b78c89012231341248cd30da21942006c1550176319c1d7800d045209146598221042a334464483eb8c5a0822122c0031369003612283af069e33040018ca902aa02ec63389b51966088410a8cd1191218b41048257001a31e440c830311ee21941f549b5995202ec63381231fd203fc62982e9137521ce11482571fc63222431c51509f11bfe2de8663a022331a0aec0bb18ce051c429815d211632ca1d7c0bb18ce000c6548a8905d20b8c43942459982000c654815520d209140ca839719664274429880911f6205454a83530dfe3222162c155040909161628cc1000632a40aa80bb18ce051c33181990366420463c8ccf19122344626824500da292c659909d06a626d40fc833d104623f443183ae9497000c65480bb18ce06cc6679041145f3344497c6e30ca1198e16290691982000c0aa8663191224bc65989a502463fa2497d09d06a628ba331c0031952055433186ff801a0812331c155207e0b1483480030176319c40b88fd118a26947f480ad17020b2c66a859d0dfe1c2c38485bb040e24bc05d8c67028e2e1c12b825b04ba31e466984710bb6292c3db85890cc62932840c0031952055405d8c670332420463c50a58bda313401f8192a13b02ec84e8c66858b000c0aa80ff015a0b147fec0d71ff9424e28c87310ecd410605d8c6720d2000c6548155028e066463c88d1189a424c8408c890c4601b412281fd104a23dc406904110b9424e05d8c67042e3224840c257040941a60018ca90176319c17482eb18a62e0466a501b82aa0c9c2f381cb04be06325c0c1551701))) (q (q (ReplayFast.packedGroup 6 0xebe44e89030ff90e4e069810287234014480438f8e62159c30185a90eee19d43d7434181ae040a15dc4ab0e4618bc2d442b791822012157c76f0f210a8e0698ff28537158c32a420d8a161d920b0c02902c1082e137902e83ff01440fdc81511f61f7a0bec77902bb1cf43d8415b8b5e17e2053c1510be241da052c151014e0c9427c85f10149029e0a8818d001b1ccc83940058006328405d8c67028e003464a817d000a083c10e821b19123344659862d0246314c01282dd014e056c0ae8163101223ec41e82bb0e060ec466a415d801a325405d8c67000a0874668820f191218b42d5865282b7003464a80bb18ce001410e8cd1035e333c1078c89000f18b42df8652800b05f40068c95000e33041148003194202ec633814703fe32a40028c4d02b631e413d826d19a6322431281fb104623f441b8295053606bc3559095199d056e1848197052a20e447b815b071d00160068c95000e33041148003194202ec6338147000a31e4184819700620a543fb8174800b07fc6548003194202ec633800519ae082c47b815d05be1d4466a420b83fe32a40028cd7001a325411480bb18ce20e4105829482bb003464a80bb18ce20340ae820b835e1d6c66741ff801a32541148003194202ec63382d103560a54122815c800b05f40068c95000e33041148003194202ec633800505be33540ff883511f6208443090a9191209bc669879b025e0eca002c17d001a32540038cc10452000c65080bb18ce051c1058cd304de32240368a45104a208c47b88fd101a210441b81ff19aa16ec3818165000a0aea105c1470d561e6c14d8839106a23dc47d880d1082236c1058165000a0aec2c385850cd5082e2be857f0cd507fe0068c95045202ec6338295035e23ca0bec0071982000c1c88ca082d318cc007c153041500360038cc10452000c65080bb18ce051c0b48cd505be16ec381800d069e0d5c644815304b6095c12e8c4d18f2334c01883090bb605f440a881711f623f4404883f0572001484c8164801b000c650816919aa1c0c05d8c670b760b7c0038cc10452051c5c18b87041a32240068c7902a2098c13081ff19a631340368201104a23dc42088c7056e0aec17e82ff001e32a42c485d50bae0abc667804500861d2c83f400d841a32240018ca102d2335438180bb18ce0b7c0038cc10452051c18482b71086238440d8827054631341348cd30c4a176c00642a380da00c447a8200841b000c650816919aa1c0c05d8c6705be001c6608229028e096c12b825d189a31e466983090062176c15b903702f905a605d8c67041a05a42d98ccf0b6e28ba0adc5810afa051c40c884102ee056c15b420d8c3e160c1068cd3054633442e382b58da21932106c0031942001c6608391045202ec633814703fe31e42c180031942001c66083090c4a322412d8c4d006205f440b88fd107e161c15b82d7072632ca0ffc25704c6417c6444169800e33040018ca103fe05a418482ff18f232a41318cd30bae23ca0b4c007198208a40018ca10176319c0a3816919a609741318269191231e462683570bb200c40368ccf0402209447b8819210a05d20b4c585000e33041148003194202ec63381470bb6175c63c8ccf04ae09846448c4d06ae01b4100882511ee21040b482b683ff07fc66882a3041a334a151c007198208a40018ca10176319c0a3825d04c609a46448c79189a0d041848031104a1f4c0be420d83fe33440038cc10452000c65080bb18ce051c10688fd1016208c41f83411912096c12b8c4d18f200c4184817d103223dc46f82a319ae0ad41c8c34f06a2428a15ac0031942001c660825718f20c2405d8c67028e0e441108cb307260ad442e43938176048c81a439184ae31e41d78003194202ec63382d1033205721a0c14706ae085c436420d83fe33440038cc1045223741068cd705471e6c34e866a841b083446681ff19a21a6c05d8c670ea217e40d98ca883ff001c66082290006328405d8c67028e27ec2e3892f199e0a8c659834119120d5c1c88c7904c609846698c4d00da0804412882311ee23f440688dd0726335c0ff81b3075f1d4465443938f361a8c33541ff8006328405d8c67028e07fa1c8c0071982000c650892f199e27ec1518cb3045202ec6338147061206740bb881511f620240ffc1ff02c50d060038cc10452000c65080bb18ce051c12d825704ba18b46268c7919a619340188309033a1a64373843b19ae0b1640c879b11ee237c33542a3800e33040018ca10176319c0a382d705460854644825b04ae313463c80310612067421d87d102c50a8e0018ca10176319c16b800719820d44114814702ca202447d8815104207ec4398c8918f2096c184900d189905a6168907a801b05f40048200800f02ec633800d02d23224003820f042e3254668825f18f206744978cce82d3003405d8c6704b209ac64a819718f1001e00680bb18ce051c00388f7104a12cc64a819718f209e413b8a90800f00340018ca10176319c40688c702d20a8c12f826718f2334c0cc819d0c4a176c6548ccf20f2051c16f8703000e0592151c1691082203400680bb18ce32540d581af1952333c0018ca10176319c0a3875519aa0b7c3818165000a009415d8c5306aa0a8a0b4c841001a000c65080bb18ce051c2c0815b02d2314c05382bb069e0d5485141698176) (ReplayFast.packedGroup 6 0x62c0b98e6b012e31d21d7caa30f72140c3de9079154a2a7439884a70eca2a243878ff1016e0eba09cc07b136e2a7c09f89fd146204e42b48827136e28c4425889d10422a5c025842c913b15a44138a31127213dc39a873320422a4c0c880811ce205cc542484b8ad22a7c281855b0f862a8c552854d0ede227454980df1fd640841cc83c101062a1454d86690f42243448788b7109615c244ec7c3154a2a8c3b78a9f0a9a0444281855b113a243c45b8571117e3e2454b48bf927224ec30a909d0a2a423454f484b88f62a6203dca9f154201ec3e08aa280f726dc518807b02730cfc544407b953e26dc09f89fd0ad2209c518807b152e012c09c842d80d632b203dca9f027e27f47768a93019a2a843eb8569104e0444281855b146224e428a807b1ec62a642a58571116e22fc48788c1109624344778b85154a1cc43b485f50c0e10b40c88cad215e2a8a03dca3100f604e2776caa10ad228c484580df1fd640841e08083150a0aa43498a9b052219847764139953e04fc4fe8aa3153e2a843eb81110ad21f2c54c86510c7e3d7c65580a1012e3bac09c8291078e2a1203dca9f027e27f455087d70a06156c54c854b0ae222e445f89031182220c477807b15452e162b4872b20a2403454a8a8501020eec09c407b953e012454c854b0a2a2a843eb81110ad228c449c863f0f961944607908b00f613d485185f5170a42be5508a990ca218fc36481a11cdd04f62b4813ca15b1ee428a86150ed21cc443ecaa50f7a2a8a427c5691fd505f654f89b7154605f43de8aa5027e27f4845834c82fb2a7c4db8939127604fc4fe884f153a05f454b887d1f13121454c487d946226dc551854d127624e44278a9d215a2a8402585030ab615c445d88f910fa3e2424d8a9b15320fbc1ee8414a15b012c281855b091617dc51788bb11f221f420c90a987ba2a62427c569104e044425590870246007406c80b3069a0c547f5417d953e26dc09f89fd02fa24e449d884f0c2a12847c4909d211b2a64852908ca13b15a4413808f003a03648104f8982222a8c2a689b70a06156c5188571116e243c7c4834d076e2a2454a839707123e2a7c4caa3066e1d443e18aa50ede227454983b715122a541cb871907123e2244ec90d109615a4066872b0f3e40341cc909d1509213e25389b7153e2a8c2a685030ab62a843eb85711172240c44e8a890e32213a853c4890c7e3f32851d0a5153610dc1ed90a3153142961f884950871428e31f843f08894276040813882fb2a8c4db8a3109be142c28a875d0eae2a7454b804b213a1ef45528a89069a1c6405b817d152a0e5c1c48d8b197601ac84fc013018d42764db8a310a2a2a5c025850b153a1d5c3ae84df15462a2438c8ce3027e27f4413806aa13304fc4fe50958c2a1d82848c08102320eec847c5690271422e2b3908aa11b11ec54d508b81be0f147f55089816e2a22843c55902564216061801ca10313dc081507f8aca0fc427c507b85da0bd46fe50798a1624e449d87bd0f822a9455087310eca1da4390838ea0970fbc21f865d082e412c22a40c18206041c0608ca8a0ef108427c48899182222283ac8a3121112ce1f78893082a12cc441507382e63a02834c7191511419e2628412a0c71284032810120c313d421c42a38ac60a8a82fc8f910f9414e487855f121a1e7a828c7730abe0e7c395879ea09b1cd41a487689cbf12c427c4a458ac6291203dcaa10ad224e45188137026a0f141e387ab00f6020c5498a850552062c54d82910cc205cc72f415d8ad20f140ae504b911621e225cc4a7097141162b18576a0830fbc20b50378e621d9281ac3dd08251f5e2448a988023004445a87d6a053159c0be501b89ea0402451c8c11145222e487888a87d7054c1f5500d87520cb2463c80d11cd13563b088c7071d0c4e26a84d3062523ae47688eaa00b1ccc30187609fe713e43b0861507f93fa62b482a29fcf15a47f94fe3952222da196c17306250cae19584f706591e461c4879099ab14c4299837c876f15a41db4cd380fa028a0bec3b902f9332e03290089953016400e4c958ad2044409a8827012e198c0804c798956413242cc90310b12e1e25383dd096d2e0e3b787ce9523243c42547fd8ab21ff2342c6850e6d229e48788a709b51cde39b873b0b512936255904a94972454448c8ed112129162518578946715a41df8ff28e3f404c38f483f8abe0eb441f4a2f8a02122c2b849fb895e151238fc3b506fa0dfc15f871e936b016433146558ac6144432a4901893611ca1f1c4ab07c523d61788dfa909b23e442647ff91f21ffa479c7330e5e16a246fc7770eea16a2463c4af0eea1c3244fc2491df921ce2b38779077e1eda265c4ab0995131e25584c690db230445f48658c4e1b2c3fc485f8ace0f1c34087b4871f182c1c7485d855a3cd2428c6850d1216a2427c0b70975210e047810090831464081483f8cbe1e8241ec33b06210d0628c8340904f037466548258aae04aa1d7c3af0975208e435884e9043145430a87689033034406a801c902b22dc406c90f1219201606c801c8ffb031409547cf8abe1cac1d5879e8e3f080c2d44703869a1da237fc6150df5198e05f801c8cab155c2bb45f187e210e22c3c9031201160644f879111f224122bfc2ad05f5131644e84b3920621ea21dc8f9113d0ede1db80df1fe5)) (q (ReplayFast.packedGroup 6 0x10d482784f509e6139c27683f107e6404454d8ff308f61ee42b850c98942000c28b810109ea185421c4139953a04e454f50c78a46112a851c0d50ad932560698c94827304e45508aa30f82000c03285170a9213ec2b888b91106180480b810101fe2a6432884f50c7e428c54487550eb61c647ee5017816a405a862c3c5026d430e44889150f4503c6066833b01e143061f384c8a17f1c2c42550bda0ea1e3285dc55f019a1cac45489170f39292e22a8a4b0f39105e82f8416a173112c291878ca16f154405b8719097542d639a8768a1671cf41e287b69ec7186c7b150b1877e42be3bc87b0a15b13cc3b4487f8a461e7226dc4db10fe105a47cc50711f1426608c813c898b131425b44698c5e11a422048af8bf222bc466507b8b8e1d9a03dc5c70c99000e03d800308ee41ec846c5110f9215ea83dc07b00062a645508487152e41362ab9026936f189c32940db81c2036a03dc00308ee01ec4db8a9f20f60a9c54c848508f62a5c54d8067209a028a844d007096d41ee54f8139000541360419098a097019c28a861b2149000e001904b1532126454d849f152e128c550904d154541e65258454a0cf0f7425c9063888a417644388a0a09b18fc2a98511087e0fbc2ab90450f721f14552876f0cba115444688830b0e11143c683db07ba1c3c2638a9ca093412425c504b936e2a7c09f89fd000624e449d902ea093180445c8570a05f209c817503f8a9e0f7483384b8a05f024c402890c9fe31dbc3cf4e7189ca2432001d01d1fe226dc49c893b153e39c454e80ef027e27f44139085000540962ac90218992132c7f5c5cd07cd39c68108a9f136e140c03d813f13fa39c449c893b213939c62a48e711fd615c2810cff101d626da7f8cff1203b1444800c5570ae909167ef8245053d3fc654f89b7027e27f44138111200224e449d8ff1153a421c09180038222209c84e801d0006403606c80b29fe32a7c4db813f13fa140c03d89391276403484e8ff0a02f41a425d500da11226da800c049136e2a7c281807b01d204fc7f889fc9feb17b40c94ff1904e044454f893912762a8c2a68feb0ae239c454e85590a16421c0918d7f1b321d442654feb9546209c3dc87c10f7a2a845528617054e422c05186fd0df619e433a82b90ca6172c0f54e719172180425c8e711531004600888b09fc3170c1f347db830a1f6a7c4c43f08a93d8e30983e69ddb197c1d487a29ce30f6c1ee8c8d152d32b632e8454991b186c21a490f8ede20fa481c5c307d1240639a876691fb0fc4218403b807613e247dc5c70b921d84279843091f315542b940db81b6007247bc47d0c7e23b6222845511cb222c44042bb8e420aea060c50d01810dee0a9837a91c3145c83148db8e5640321c7c7c3071d2356179907a9193159448041618b7a0582462c15320b9230e0a9902e91830684812486b835232320bac14902e90ae60a88ff4829b053415c4179829205e20bbc14902ed07f60a581fc8403052c10043df87a60f7a1f0c3d307c1057e0a3815e82cb051c0b244578aba115a25dc4a7097512de25384b6897b129c25e45718ab615c23cfc55f0f3d04c62b081308f43157c3d0479d8abe1e723d2c55f0f4911762ae845c88b7157422d44558aba115222cc55d08b1058e0a3816290b721ac42d484990d62122454c8c111511f8e47b87e2915f23f4457486f91fa21ba405c8fd1015221e4768886905b23b441648ab91f222aa054c8f90151211e47c8846915b240c45648839206220a415c903105514a6487852890af243c42b486990d2239245ac86911a92266434889890ef21a443b4897916a225a3f8c8b50fe11f9e45a87e690cf2384433458991f616223e6c8fb0f9922ce47d88da90c323ec43047eb91f61faa2c4c8c30b1122c64648588915f23142c44529916214a2456c8b30a51136e45684da915722ac26d48a9915e136a3fac8a909b502a63fa80a8994317640bdc14902f528be2ad8a2e98eb1c1c05783190591319e0888b8581a604da3d1c55f0f45291628c904c86830d241a049eb829627aa500c15314011f560a887d48417054c10548278ad2209a486c569204123be0aa904891a317b480e48bf82a6405a44ec56720011a560a9869487d30f541f4470d895e1c32059c4b1016506460a88190832705440c9420582a608122bcc5630af115d62b185748ae7158c2b9418f82a2063a0c6c1510319062e0a8818a899f12ac26744c989561322266c4ab099911061ec844087cb0f541f243e787aa0f9a237c56508dd15ee2b1857a87fb0f5c1fe420782a6081a104c153041111c62b2847088db159423644738aca11ca23ac56508e91ede2b387b68f5f159c3d747b38ace1eca05dc0bb18cd21f60018ca08597055416542cd82aa0b32164c15505910b1e0aa82c6909705547f0413b8ad204ea09ac569026904de2b481368f63159c3d847b58ace1ed21a1c15306851f5e0a888d08aef054c81f456d803a198c068810082731f5c550407b827201ea216c55714890ebe3dc865482fb158c28885768273155c8118aa10a22155c2b189b7146215dc3e28aa50abe158c2ba8477204e126454c8a971536141402585f7209501ee4db8a31153e05f409f89fd00f604e42b7856d085a2a4c19e83ae885b422c43e43af946242b454b804b0ad2209c49c8a93075e13948108081150a) (q (ReplayFast.packedGroup 6 0xf9c0329068a31714042459052a313184c3b351878b8610ac1f3518584ba082274ac0c50991399647588bc98e310145ae4c5998e206bc0d181bb18b131c673281b5033a31c2732ce9518b9328e6518ebb1c2a083c77c4ca39946084410d8dca9947378410a8e9e98e7328c0da819d18e5328e732819b1945460e0ce81a31bb146068c091831c42087c7075183843608747b951819bb63c0c1108ef29f5b374472282131bcd3c1e16f8da69dc33b24783820f042638948388fac9d2b06a46d541d583aa410a6dfcdbf1d2a3b841078df69d2b084c10b8dd49b7f3aa474a821d1b7d45fe8bf91811bf20bb469b518185d60ba46bb517f9e5635ac17a8deaa2fb172c0b642b98bda0ae28bdc7b30f6a1cec46f51798a9615c28bbc54b091215c28bac54b090a15c28b9c151029e07aa8b8c5990b3e1a428b7c58d0d2145b62ac84c6a2d719fc24d86faa29b453409851698a4611528b3c5310a660dfa8b2c4a10c3210e28b1c1830be545863158440a2bf142421c515d841218cc31686f8a2b70ea483cc66907de10fc83c87a4a17f0dfc85f8378a2b316fc0f55087a016421a06ed13701ba04ea8abc7370f69455603e801c81bb037400e51538226454602d801ca29f209c89b801c8d0b1ec434287b2a29b149422c514ba01e07aa84ed09d0145452603380a2a28f22d440951458906414a8a1c77320a5450605184a107c944fe08c908ea27b139427a8436a2770fe403f846ea27308746e2511980ce446289bc11701b204da89ac2db062104e609c83dea01b045c8065133822204aa898c5fb225f0144896c7e711a544ae21f8458900b03744024cad890e10fc1f78caca25302048474579893215e2893c6810de94496287849f0af5136e2ae83ef09b5448e3b8863f0f251276287849d0af54486089911f8882151282ec54f07ba417288ec205001e09d43bb87b6a23719143c951198c32128421a5117841e087410d8ebca22b085410b8efa81c702ac071511380ce10d2888c0850145419e2a7843f207e1abc833510f8f4620542b845e58a9e12ea2f1c5e50bc613e2886c68d0505442e2a484baa213052c10781609233085410d8ea491eb246488488f51e69442616d82df1c39246672689191f3d441e3959053a0a615c225cc3dd097141d683a82ae8e131c244254c298e0e212a600d10718522ec416f8c00a20f441c60282f11751441e16d82d7178544165e38c2f05ae302248cc2d71e8d208e4118918a207102441b510187e2124c21c4a99822a2a6287fc6810f69414e82988b6a1fb145430a8430a1f70afc39250f989fa419a2b9c6e90ae51e7e3b983a30f3d43de23b86fca1eb0f642a250f38d022272878c67f08d943be38c8790a1db0f747bb50c18bc2237a3edc17f0fb60cac15e801c992b061c00e4aa38bc217042d44aa191be1eba54ec17f03d12a6e2e386270b511e463b8879095331de41be4a978c361da2444c20306fd04e643b8812800704e444487b900062a4e28988a09513185c3b149fd8b920f9a444c0031112031400181391112155428984c909961734822829b2182109449dc75101fd24e61fe84f89113000c09c8513111222862ab90449113000c09c8513111227f42ab8939127632542ba488995462a6454e8889016a153c00181390a26155c54485750e3211dc4508a9b0922125c54b8aa109fa18fc25d90670876148c482878c914304e42ab87190a9e228425e83dd1525228621f80030272144c2ab8575114218fc2518aa09143228444380030272144c2ab857508ee112a444ca9d0272155c44484fd15272a4c54b4889800604e428985570aea11dc5518a9d15121c6454c854f11122a6c2488497152e2a841ee863f20bb12dc82e844c911304e42ab8aa3153a2a642a7843f11112a962a7889320ba12da549d02702712396472844a9113000c09c85130aea11dc81183410f8a2a845498aa50c7e2e0c2258889122d43ae3b88528a1ab033c5c1872b1156244a854c5cd07d1216e1ae885b121504e6854813900064096062850d204942a600180650272000c28680c5127224ec834d0a3020140663bc87b6953f0fc42364a9584ea4062542c06501fd04e609c8aa2914b10fc294457f8e5e1c3209cd0eb016a43543dc90a902722a5c54f8a9d0a9213ec3de8aa50e6241a425d889b114a222c424857f0f5e19fc542847f153515fe001893b12722a2428c87790eea2a541c78389148a437c54983370afd2a1600189391276195c33f868115362a141f7845b00e243644fe50eba1aa1ee48548139152e2a7c54e854909f62a8c3de8aa50e6241a454c848507ba12dc44d888b21d61ebc29885430ef20e5c09550eb8cae19fc54d90e987de3e22873c5190c2e0d2c3b450498a9213ec24283dd2091439630b834b0ec5438e043801c857300fc15c50d582722a5c54f8a9d0a9213ec5518a99090a0f742b888b90c024352870c4f70ed1437e3e187310ed143761a590db80c603fa86cc8270cc5435e39887aea1532a7c09c8a9715422a8c3e08a9d0a9228bc45c860109f642a486ad069096d434e15f870ca1a31cac7f850cf8c2616a2866c3dd1f69432e2e888d69fe7034c486413980062a7c09c80651fe5432627b8106a09f224445e501781a6041a7f9ca9d0a9213ec55190c9202e180445c84a11532000c28b8a9d0a9213ec49d86150872) (ReplayFast.packedGroup 6 0x43ae08690eaa49b035c0318345020d492e06a805f020149262898557013a15d2923c0c5149949161dd8fe6a48702143458472a483037c1e0884ea29312848a4523f893215d427084e508de48f62a081348973153c25c51af834646ba8c7c7bf231d448e2a9912288d314bc234503f89fa40fa47dc5bf11f52fbe1d68beea3a347948e84b6196b22d828cec48323393bb63958eeca367036409a5115835a46ca76cc2ed1db1243e107911489531eec48740a9895202a291ac567246915e62ab8578a19f152486740e3806e038a8c2c6332309431606f90c4a16f13fc85b4161828e0582823c153208d2f4e2838bd2a2d319748b487a0a47711cc1fc801ca47328bc24588bd11d61b22841c4ab2105115623f83ef08a923b621f88ec91ef10fc2a988f6a46f046409a51a5887e469291ac4ad07ae146439884f8a2530444894516d88ea12924cececd1e2208447c24943a2da250c17382f11c0d250e7a88f9705d6385a49ec93d1286265c321899ca2db3d9c72282e31f2d160638c8581097542e62a990b89283142c8b6493d927a18fc3228940927b2654320893c9d2b156474a45558a0e1554263468f87b2167c1eb859909321a3c23752338efe1512918c3dd1f753f167e18f0f0d423f12347c0850d1e11b2912d17f1b060b446a14c7b8d1e11d262cc4a12451230662c9225118236d40d68c7aa45f0b5c639522d87aa0f5c28b8436a45744f4804437186e215124c8c98d1d5e087474b498d841e085c775498b931611ec242898c9317264423f898a9d2b143474a522987aa0f5c03285170865489e24d9226a1db11e487651978a2e465a913c3d907ae43c2912cc59192e37840cd8e5ca1fb0f541eb90fca447075c82c5219a4321f044c285a8a443142c2ac84c8a43f142c264521d8a3212b41eb873501ae13e290dc13f125948664be85a8a42f1cd43da5215851e3a82901c96f07ba25e28d8c7c321ad3a1e836864b0c521eba663cf091d0e06840cb8cc723f6389a867c4fb0ae142f62a890bd097523f624988fc97bb195c2fa86f497a71554264452782fe0ed4199435b877a42ba1acc35b0a4e0d623cbc609219d1e3e3c7851d0f2d2ec631991b0974b2e945d88bdd04362e825d8c21117612e965f98ba5042a2f4a5fcd203242a086c1108bf8a42b2e9410f8bbca427298c4f783ab149d48462e488d6a41f2f1c617821b17f5483633e86770b51482e1e7817f0661478e0978a22a35b2d3c510813f13a9311609f89a6979f06c45dcc0ef134d2e266228c2f04422f1a5bcc15502a60e02386c70d0b5118e631c85a890d700c48d64149829221aa5bbcb79173a2ee40d48b7696f32f3c5bc819d17112f3e0cd81b5179d2df68f18b7ca41316541045207a28e17e2902c153001e167c00e4bb1841e2ec2901cc2717e608745d852018b1a05b28ffc31d23fb179c0c651fb8b8a07740b651e783a2479a8fcc8b3119547de3f38810a3eb165432751e3a3c62e240d68bb8a3c706bc8f151f38bda06425fac13f12452df65d28b7d036a2fd28f8c5e7032147be01c8035050547b650d83dd142947ae8e68a22a3d30e9457749eb901241544f551e78bce188e01c819083fb188c0fe51e58ad247941d683a3142147962b3856914460e8458a51e383762dda8f0cb570cd22d028efc5ed0319476601f818a8c9318843244bef87562ad25e6c4531fed2f2e56187bd15912dfe6068bcd16fe2fbc0cc81b117952f366068195174a2eb40cf81b7173a47645bb4b7f832a065c0d581ad179a47645bf4bcb832a30345e591d916f9477601c818ea3b700e40c551d9807229462f3818e947f28fc5288b9d035e2f3a528c1a3032e2ee251fcba517ea06745e549f393e601c453a4a3d8cbe197451e49f9947e19a453b49ed93da27e41d38a5093db0eb41d489eca3af0ffc25247d18fa2470a8eac5011649474e1d5839f142147462b38569156e280c1d28ac8a39f00bc8df51cd873a2c528e5c5ed031d4726017817aa38f1a9c8e2c5d70bf5470e018824f237d4706077804ca37f176c0bc510380da440a8dec6d90d2546ee52e8a5908f6295a8dcc7e3107146de0bc8faf8bf63c8645a881e9d8f17b43ea4c0d9d8e30345f781af17593c1628c87689db30b941748e1a9d8f3b1c5fa81b317493b1e0d581b9177108ee11d8f051d46091c790430f86be0c9c163423b84763ebc1188ec6847708b411d8ed8861b0c3c26c830c81e7145428c806a81c703cc07151b584da08228d9c20f1fbf00847ef4a018c5a2802881c62504620a6488181fca35f00c48d751b184ea08228d7c5d9235b08d414c87f702f146ae02891a990ee1fa26b5d1a91ad60bbc6f551a985b20b5c69c51a78cd21e828d2c3ef08fe115a8d0c13f139d2dae8d08d7f1c060b747934b6196c22d7423f8b6aa3470ba41698dd4a34346846b882e91be5468616882d31a7d467e8cf82e905a637da8cfce0705ba3ca25acc48916b1467623e848116b52d66241848b16b12d8623d848516c1429e3e090a6a337365471982e91ebd466601b80f300d510ae2158902a32f019447081010c1a13d446b8432a0bb13f482e51958b7e171c3b051938a0211fc2b851918a0215342b8518f890619748c6879d09a6135c2b8904f08a9463648a8917112221b422a84d10ae1430e32e8cad0e56430a834c0c50ab2143426484cb0b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc0e0818a9b0700f402084f901f6142c84f4d7b9af6360c1788d38a6eb128c84653738a221f1482253718e621f0c873536f8c6e0822951c5110f8a228239cc32b0b2e1ce4951536d96961efc5a3536b958e1f04562536995fa1f0457f536792b6495606b873506924952308c6110c0e237a9b2cb150cba2c429b1cb490f7a2d2a9b0cb2b0f7a2cb2978c54d0f824bc2234c54108d123ee28a88faa21713ec885532f89f64cba869c73921a512e627e84b8a497145c92551b3822e46ca9afc637040d4286193826b06de428410347db876a1f6a833c48120cd462e3df918aa0f311e483c515b8e56456a86ac55f21a912ce23c84b2a6bb1c1c39250ad89c242b29adcbef16020e9c5645359877a40629abc68123614d562e78724a47317dc91c533d871a4cf29a9c7190f1d4d462a684fb0b014d3e1af8332a69b171c392534b8f1a0b9c3c953498ede1e4a9a3c4b1095e0b228b4c7a309ae45a29a2c61706994d0e9a18b570f822d529a1c7bf0f7a2d4a9a0c7bd13a94cfe51b807114b14cf63208792a677185421a48b18e221c5445852cd88f64b32996c3b5265a1c7a921c495248518362448f368c0b1834302533989ca0cd299bc3a115dd181630285a8a1eb12b487a53358a9a1e4a760cf971d82084c77f5333870e2c4a998c54d055d4cbe2a484b6a5e31dc432092f0a65b0624143532b90de23324fdc5a9202627ea878c49b21e1449e1529126a6530fdc464532787e24bea992c2bd0165333e6678e3103363a22669c2a119a54c8e1e1925d06653fe67fc8130a50f152c9435321818a03fa93ac48924e9432627190c8a63f223c82f92f8a63b0eb4561531b890e32b432e843f07de223c525852111554c6609f8ae4a62f122c2448b20a62b121455d5313827e2722988c11516f147368f491cd16014c3e4d3815913754c3601085b702c527961ee89e4830b0614023530b90d2207a984c36505094c1e88c8619054e484437e530582aa054419a53038342473a980d08518f145261539148a5ff0614927524387e2490a97ec15502a60de297dc0850d06232297cc3ef08f2105297bc28525eb00fc0c8432d819e0e9c19652f3827e272a3c7c38d0f1d4bc61c58792a58b154496252ef88f62732932c71b24c94bb63738650a5d700d400e52e984920802973c02102c548069008208a417482c19752e58b22007285cc8830b0e42e2971c26305511e3e320878ea58f1114963878ca1d311e487452e18c823c7296fc1d92085118623084f8a5bb154c3c9852308894b6e25086fca3d30eac8f452d3a5a61512569cad30cfe1a045684ad396e21a2c56952d98e7a0ee480c52d78b920fa2834ce9507aa41a296ac3f1092a216279dcf3b1b260b7471248ad887a22b2969c77925a30dfc967c637088143ce1de90f287c7141c1f152cd89ae3e2238dc3d70e354b2e2e485bf086143fe39e83c321fd4b26321844a900722b440152c787b61c3c2aa52c5816e1602961c20f1c394b063b7877116291f1e3e3842ca57f10fc209511b8aa6446a95cd2b900394af60c081eaa5771254801510d88fa01c488652b981b6061402d807f07f2011a95bcb0f074a2d4295ace4d1b4e0b747a352b39eaa0bbc7054d6b9ad637f479282dd1af5216e42d8790a56300340c851f58b1647d21aac15106a948ce2d1859f07b248ca957c3d90cc531ee2cc83d70b3e0f6463d52ad86660cac39c82caa5572f1c5cd82dd181148560fa864324294aa61fc84f8a54f062c0c6804300194a967cb8f1d043639125e9c50707c63fac5e952a3831e010c1974425884a0f9a775c11d0a89146e10d8e46889b3d44775821b1c0d1126224851b08994a660ac82931bc54a2694c92888847108c7f052a1822a1de41bf529f8b9218ac325526d8a8a18bc936529d8932110294dcda101d2337a94cc0eb01de315294bc5cd11ad4a568cf8d811a824a4e1688d74a523137c2a2528f83060a1a946c5670aee15143bb800ea517171c2e484cea51336040748caaa1d715848755287887e11ec3349285a31a1e8a64ac3f50871290623d9178926f054c520893719294a0e322838d0f1d2ae694183a5075a2ae2941cb1d07422b52935c55918f249aa940cec31d4a086c6e9527f8ab2151293ec683010a11c2044c089003949ee47f880d170549e60fa8ec2a2371dc41c5911aa4ef1914225527588f62cfa939c083121949c63b79052a287152c2429142a11312141ee90890ae149be1bc8317050149b63458440a4d71c04267526980ca145c925856ca48f1434923526787ea2162932c05d0871450e206844ca2570e948a1510d8cc244aa863c80d0f9d3cde28e90c6963f190c3228b1e9d53031c0954ea19bc6243c7504d099daa3e5c10a8e4486af346467c82151a110d562cd81530b4244321a9c3531d8a3cdc1aa8f7286a70d4c75e83511d510d4e1ab83531e61498e7f2800ea4c30f5c25684f8a24312c4890525f8c861b1a92ec26304be1eda851c4e521453eb67d6925d043a083c76a525d9e3a085c751525b81a202ca786cef51bba0884786410389ba13ac081508189c6420292cd07103e1495e152849b222149560aa81510661494e27484af05960cc2928cf731eda110c7b7501b89c2406a927c3f5008d216621c84330b86235a262c91110b20d72209c4a70a9e22b202bc4c50825015602a800100ad) (ReplayFast.packedGroup 6 0x2932a34d3e511fd519e04083caa48b034c922539f9102112a9c4c3c7225141e639583a920f1200e0868803273d201e403938880af13f41ee847907de015a47cc8f908461552a32c73509f1518e3979394821304241c1545b8aa2516aa30c7330c061da2773d4611dce39ac0cb8e02a8c351846ef819f1b6551860cc81ab1cb5517e37e8a9b0df5332e2cb873f05960cba02fcccb00be034400e545d8b824302694c0231a5143de31d90f69cdb142c3b446118e62145430887689caf39b40d78e56a8b713f425d54598c02442a860c731278643043d84f058e624f5478254579cb234341208e9889670f7425954558ace477c95394538a76435aa28c4b1095614f4754544f863a477aa26c3c3069950860699420a89703ec07a84f8a89346543295447805a1034028912d0bfd51161af82c6a88709040188cc500e61fc440e42b58c4e0ad2a20c6b1081e06f42ff482980da0924229882904013c8613191ca8fe717640d485fb1e4233123e6c69f0bb6114c03a866d10d21fca027c02d004616d4203804f277d052e0a5806d005a1f321bac1a906e94e6e45a85fc86eb176420680230b6a4e6c0a486431f5d009e0138374a87f00bc2ec81a902f546de0ce85d9006246daa1ec263031d50ee2ec8166a87316742e383970e4a156408a8854a86f13cc3b054358ec21cd439782c8a867074c3b15431a65617faa14c063285150be413801ca85b40941f24a978a2a1cd41a38a96a83f507c25c507d8e6a1464522907d0ec950a628c9428a20f1dcc883542b92aa464c4ac90d8a8530d2c08344d58e621352a13cae9284b1ef457554238a321cc43e193d50ec15086080808f12194e66300932ea327034c4868519108521fe0888569095a4e641b1923285470eec1514455a32619a445b888b101a21fc22a541f9136222c874541d8e6242baa0dc7610eca1e5c1a654198e6242c2a0bc61b280d505639887c5216116062a884fd0b0118c63188440a8270d2ca0654118b1617843928760a81f145483f53db8a9611ec9ed540d8a32502402c8ca90cc6502e0688840a813428c08354078a2a10e29bdc7870f0a3b52765c15502a20caa694c5b126f5349e08c8779077e0dfa692cebb1cf2090468b4d239a4636cc0d48cce9a47055c0da8cce82cf059c0bc4c4d989a349a627cd291a4a10346274c4d989a10346914c899d9610346445405836a500e2068e26a8034f5437953ff8e6a0d2428c8a450eca17049ae5235a46a262242dc39d10b549de2a99276809f21dc3f4804ea7fb0444496892b20154fee06a803aa7f3064407b800ca5cf16ec97353f782a2054c14153f5956e280c1ce8ab4a4db035c06983c88f4f159c3d3926ca7e718bc22f8440a7e317d43b053efa0524e1c34a87ae90c7187439a88629fdb4fbc7f68f830d363e129f7cf871f1e1ac47ca52b3812204d2487d2b3222e243c74c52b39bb2385c1098dc29af71b5c9ea48d59af623549594deb85e237aa9f6c2db1e553c9679282d505d637b2792cdfd05be3c929f5c05900ca03dc49c53e98daa4f529f3c1cf23e102969538323014948de0699236a7cb222c4068f8909ae1e729f1c0d7065d4f862c585e70e4a1d9a196c33906594f7e0e58a50a7bb0e448bc44c5855a13148284c3198624a9c74253db8cd210fc8c691a6a7b305742a190c4a7af01140c753d5871e1dd48d8485b8ee20ab41c4885aa7a71f1454953d18a2640029e7c0df109d017e06a805f20114f367cc8e1d042e3b0a9e5c5bf0ec54f2606f8136a70b11ec8bc9385116d4f1e3bc8396a78b1abc0ad53c38e621ed2265d28b099e132c28483e6a78309b42f387d48c7312b425785390a7618e29a1d343169a2d443dd8b4ea77f110c20383de891b1a7c229848ca77b13941918f32a77710bc83b4f33814e064402184f88fa31f440b14df98d561b0435b8fca9aef37e479993bb05e20b5c6bb4df9a77a37e470d82e11bd937e616c82f31bf14ef669b8d3b05b6350a9ddcf331ada0b7c6c54f3385ea0bbc16e8f328c931a7c32453b9864a479a9dbc5bb05ea00940b151f7804647dc028482980ea1fc441453b58b66058a9d9c19902c54ec62a1813ca1870eac8615169901a222c32e8459025e45a29d7c6830df1111e4418446822f045c09a4533893214ca9d6d3ad05d20b7479653ad9b0a0b446bc53ab833606b47304d8d9b1a4eac6a282d91bf54eae17782d71af1363670e8d8d05ba3cd29d4ccbd081a3e028fbd1f702c14e9e0b5816d0b8a10da9d2c03903254e8e484886d219d4b960a792e502d94e8638382c6888f0f74223539f821a033c1ce8130a73b16b42ec840f0d6217ea9cdc5b102920f7c4378816a5a71de42b392d29eab18d40074f2b9eaa37e479982e31e553d569cd8e1b05a23d529cdc2cf05ae382a9ccc569022243d21c3c387055a05646f64c07a68e301a293c735068e149a22cc88b101a11629cbc17304a94b36406888b0cd24b343ce457b8a2215ea9cac5190ec9487e90f8724a72700c411a8178a72300e40e1806aa71f375c70281a31b5d4e3669c82e11c154e2e088908ea713003449c53878c6a081a9c2c55d0a9622929c1cda71ed60ba4726523f895612bc392445988b6116426b887e8a67020c91f852f0a6611bc9c0c4f502694dfe3bc87aea6ef0c749bb537d8b3a0b2a9bdc40d07bd4de61b78694a6ef)) (q (ReplayFast.packedGroup 6 0x68c71847f7833a065c78747f59d12396c0d78db28f471fd43d1938f033e069c6f047f58fea395c0d581b31cb91fd66d78dab037236d23d1c197033a3ba23cec5690a8a13ac09b45558c5a0ec2290c59d0b1a1c9228ece471b460b747a244d18b6e3f7a22dc45b1d1e08f4681445b846e08d469544599b5637941278cee88ab09d434a4297852e1fdc0bb42fb89e6501a0bec87309ee28ca064c2fb125a032422a817d291a26220bec0c90aae03244ba817d0f721f244c289810a22158c22d8459243a409c4ae896b218625ba22dc4770ae9116632e876f07aa11644bc85550e1e25644b7800327ca23fc9414459924641344b5888512dd05f60be80c9819225f217dc0c912fa0bec22c8989282a259222cc97512de1444a44890b29164134800895d21221db44b5847722b6252a064c7f5019211544c4909121610326064845585f62592064c7f508b625d4a49847b0a9610fc22c851d0e564a14395845908aa11ec2a5855d0cba032428180cd0ae2414c45b8521114e0fbc84884d08193116422a879d0a020fbc23d854b0aba15c482988b71176148444591a5115601bc064923721320eec48e479d8f3a491449490fd12491e7648e895118b2253228ec455076e42444a244598732115423d854b212244fc7f4891d00de140c2b888b7111611648d2865d09a345fc4a6445588f6152c334879d0ede1344943845507320ea489f806f08b222dc4c78a410a2a140ca448fe9123d134623d854b09a6135c2b8904f1f11116e17d897512ce22341db909112be42c44a789990cd20ea4395898b0a3a1e8c48a8917112221b42b884d10a06116c493806f246d262e3de8996911b25d4241898b21fa265228ec56b0a3a15344cd47f592de0bec4b285910b3e1fd44c0888d0e6225d4496864b21d24d6432b898517ea18fc2d185a70b2215ac2cf8599243211ec1ea80031d2a25e486788f7117a25ac475922d0d8e0a4c49950e992ea005c0469171130a18fc4a580710cc234aa446c9810b3e16644ba847b125a15ac1ea85a30b4e164490c813f1246262474a916912f221ee45b90ce8feb24b44ba82fb21fa262c44683d5027e25bc21f854b12d614044b287f512463a547fe897924060124223887b25f11fd68c6898921fa25ac4b78501027e15741ea892312ba3a54067872b0fea25e2446c92d12de43f42a58975087e195c4c583d5027e25ac491850121d23a54446888b12f2480c4418601116e111499785710f0626128c6c7310f864dfa3cec54b087e46349f2879d116e134c2b852358a2a10da8c7c54b087e1dbc8c752258e621f0c1ad517fa1fa2542820c5f720814516398835aa1631cc4844917110e5422639887c32161267e45c8a409337266c4cb93db133d3cfe75c8e9d0436372242fcec31e02084c7cc48498732319a0aec3c502ba037c9d847958f8643fa209c4fb21110e7e912917f05aa0b7c9c642fb873e2624209897d246a248c90d8985082625f44b7854b12ea45144b58731246a248c1a7859f0b32005c845895d1e7e1f0c42f894b040e064c17d84578c8a000a17dc96f07aa0bec22b897885f71dc41ea850b1282156426489590e1e02d41c482ad06760bec42487949e7f25741a7801b0b460b344c2896f12ea104c4be896b08fe167c2c889810c96129431f8f3f055a25628a2d2351246104c4be850312ea167c2d185a70b32164487e89812432120c4c2854d0ae222e42c392f100050e7e91a841312ea1dcc4be89230a06519c496926112ba1cac1cf897d12ea167c2d185a70b3216444b7854b228a260487e898b0a96414ca49c7bd1309394e729884ea4c315a406f948924c214544bc896b2482252c334931f12dd519e91a8923082604fc4be5145a43245126f5c55313351fee79587fb1bd63c923fdcf2b05ce3c9208fc11f0ff548b6034861b245948d62098975130a25bc21f897d08f60f542cf85a30b4e16642c88e9512f2519c3de9219246a26040698c59125a48cc4b5546787aa3a544bc84fb094e11ec3b8938521de0434a15892c8827104c1a7890b1259104e4ba841312dd4dce32e88f6882710fc086855d130a104c44693751302155c826937312d632b44c444138aa61dc428883d50b0e104c4bc85551142256438787b90f2148ce2a984a707ba13f48758881113611143c184b6921714442b484ad0aae044445087c524652126424890a9ca7519c4864457887e0fbc23c83dd263e111c44684570492093c729531f87ba13fca0f90e901d24c7a87ec4a121f952463b9865d0f41523e39887c310bd52363bc948b8ac6155c08a90f4a4c3142c39a9260a44b45fc91282d305ba382aa44c7350ad2037c93054878a7614dc27c46718c5a46d2337cb430cc22b222c1c66f0b0619c2a42c1591bad520e13087d4a5cf170443147cd8c421f32830c2eb25cd009e2d7840d004d4026804851720c1221627f863f0aa610fc23e83ef07ba43e4222888520be03a420a48f787de0f7447b54818b9e4d729d1c1d911e143be2a693a321dd14a62ae843f0a524e7aa3fc8f10ec1224e38c910a8feb11e41f784a70a9e0f743fa8883112551f623c8acea8f7318c0d08db0a8f3467c6c054778cba4f92a3ac2a70c2e1bf2a39c3a9250d51c648a889121d13ba60cc8ee8a8df4c4400e4a8d9b1a2a32a36c7350c2e0d1c3b4483d819a0ab441e546b8a16) (q (ReplayFast.packedGroup 6 0x2f6c7448002828f002c5e4814d028e1f5ca418be50baa06cc04c8be30d4a02544d24147829a051c32b826100162f2429c84e7171e11d40fc8be50bce47745bd81b1267d07e627385390cae11d45c7814d028e09840d9933e829b05340058bc9032a07240e58b7b17ca00842eb93b5134a204435287e717c602645c7802d2381051e27385390cae10ac218826103f20b342c28b7b0362051c53d8a430cce198454089a50dda2f920a3c58516f606c421881f9059a195c130800b179214ec0a38be50dda47f485989e913e219844fa41478b0a2dec0d88021086207e4166826100a605340a385b30bae26949da8809102622d41594585886207e4166865704c2014c0058bc90a7647748ed85e717ca06cc2c290b313dd16165ed8a7b148619842fe8a80859b09840058bc9066e13a426e82cd23ba179c3b442cd8cae14ec27487af16f606c453141f9829a002c5e481950392072c5bd8be5004216cc2eb93b5102622d416681f917d90b360058bc903962f940ca814d03922dec01093b5102622d440485d70b6610c41308053028e2694159c5d70cae14ec25784b109d216143db865b157e252450186590b120f146938ab5059a0acc55b465b8cae13a429d87b7095e12c432d866112e628642c483c51a4e2bdc1668b0b05670acc5ea45858bae2b245a1866116aa17ec378840f17c510c632b853909ce10ac2188bed04c2002c5e4858517ca06cc2eb894f136619744fc81c9146d27e60d989a58b6605344d249b384c22afa4a7c58517ca175c0d985b3029a002c5e486690cbe253c0e489a596f6008490393b4929f06cc0298bdb14ee17f63738e8914611616130800b1792179c0e586ed23ba2dec0d88a3d13f110c6130800b179210c42c285e7039647745bd81b1146e19a452c45858f720cdc27484dd0ed110c63dc865700162f2419b853909ce13a426e84750fae1da2215c475013211b2130c05317b6002c5e4825f17be14f429d837f09d6098409e8b8f09ce14e4131847517d213a492e84af096210ac166817f025e27bc50c8a2303661e6c32e8be517da1bb450f442b97be0cdc27484eb17aa0cbc1a882ff15dd092e04e843082bf0ffc20683e517c1040e016805080a7048c5ca80eb02460cdc081800b1792057c5bd8123172a053425589c1049607244d281b317ca10ac5f084b500a62faa125c14d00162f240af8b7b17a206ac4d281d102f634ac5f3821d1365057e0918b95029a0cdc25584eb09ba01240d880ed020a27040af8beb276e12d44088be10fce05ec255890307fe01520bdc33709d213743b3415f829a048c5ca80ed036200940058bc91a562f9c98688110fce057c5c7802d0099057e0a884ad096200fc00e414d85c60ba440b8bda80a7170491f400b866e05c40bd800b05c60b44774894f17b60d7c5ea400b8956092c005830117aa12bc17e8ed88017057c0298be1005220443f3880920562a3c0cc800b16f600bc0ba8585171e08d45e8809f029916165bd8be101260536028840717c5002e04d8bd1001608d4790400b82ee05d42c2800b006205345c78bd502aa3b1a029c813116a20443f38199095617f45f18f2517ca10ac4818b7b07fe008401780ef00a517f6255842317ca0f942ec83ff0bf93c96255921117ce176435885f8902f048c5ca415f833212ac0af85ab0b7648fc5f5417b895605ec125c5bd0b6e2f849088be682f705ec40b880b09d20cdc275817106663ba40cc84ab02bf4ecc0af8029004a2f845ca92111d12048c5ed417b89d20cdc275817106663ba45ef8303033212ac125902b10123c94650817b17ca15f49d9802900422f842158b7a9e4b06642558001005e4ecc9da8b7b0b7a2f942158be09dd30b449a38bd484972f7c18181991dd205dc8e4824b16f63c860478b8e9dd32f7c18184e9066e13ac0b88333033216147748bd5029a415c0058175074214f4275813714193ba6274833709d605c419993469db312c41644ec7895a12c49754e8f9d122eec10c8b9e9d13088410a8be69cdb13749484e5d8336395a72dc123003a04840594871888621c272bc5db238637ae985866c9bcb07ec0264db588a6470c40e87f100e9362e27f90bc9a57171c91f4b87895649fa46ac2e706be0e7a190c4fd170d0c7e18f8321290d1eb627987ad08d90b9e46a82e71db234ec1758d8a9a072cac1ee8b488ff71fec7928f2a8ff74fb43fd42e791aa3b6417182e71a85242e1ff89fc86e71cd439883d086e30dcc1b848958392242a438c5b5080e21c444a848c892f125c8464cef881a33421f0c40d07c1334e27b93bc92bf0fbc4af4139805204e202bc54f00ad31ee39e93ee8b6b16d49df44138a96104a4a7c4b1129d07f610981fc98b306c48304bf58a9637aa519c279289d266e18a94449333073c8ff499784e64de2492c0e11249265663d80c88d1f1a3c06444698a7211a24c7d2270191262e13687d50b2a46d24c4d3f72659157e2af931a92eb12848cb4967876a49ba4afc4fd20cd254639e9322929f13ac929494d8a9e43e24a2c7bd266124a60339164924f016c669492580c24bfa48fce6d0e4924760c483328ef71dec86941618ab2235a09cc5bd02720582485c0391e4123be7eb8e47036a3382446d21122be27f2442c27b1d8d07f6117806d03f921ce1b380b111dd1fde16e82e11c991fd63fa87f71bbe) (ReplayFast.packedGroup 6 0x37041098e0697932a1c1098d40973f4a4ca3c4817a75a205c6a24b959eaa15125c7cb8f172a357c16e8edc972b0ba41688d5c971f375c8d18d3496f73c0c10b8e9a95df0b545d34a9b83e6083c54d4aed85ea357c1078d5295af4e0c56b82eb05da351256bcd8505ea383255bcf5b1afa0bd46ff4ab5816e0cfc69c4aa3954638841078ec49547084c89c4a9b931a0ba46a78a8b842e35924c6c98d1d2d2a1e6ab8d4f043a34ca51ac21320e2368a39dc43f12991a26344873b26b127b639887b0853327b414c8a34950314442ba4a7b87ce1332524c51721491e96236846f0cae01bc7fc87a494871de41c14a3d85a20b5472649f9a7ea27e41cd83a7142127e699b8a0c93eb145439887c3212927a61a6882093671edc36d87b083f701340fd91ce934b48fc3b04997a6d62b0a386c153132e1c324b9c50b09f1253e0178149081e007c0ff4673842608bc33981fc900f1f044034949921e000a428c7750eee21448ab48179c1a0b4c6fd480789124f7489145898b1231da3ebc50b0fae1c8c3b0439187221e3220bc41711751f5e2e185c1098d1f462d686210bf247e4335478b8932201a0b3c0310bb208d40b345e38ace495490e85e28b13162473c46679952040232dcf3505a2387232cc241049239f231cc5cb22b118462e585c705cd178e3ba87770a76159c06b83490a3229143088f050f2e178c83e45bb991e06a477c4589836a36c2256c49922210d46138820486031bdc3e542ff84da081214cca43075627a2013c237004d0a5e11e829882bf068c166414d895e12b455141478bae16bc0dc903a820b12bc2568a9a81db070c8ee40278bb605da005c00b173e009c8fd800b173e009c18384e909ba410c0ec8766804f002c5cf80ed17ae17545f2858917a22dec0dd800b173e051c0768bd702be410c8388123060a0c1c80781c117ce2e542d58beb17c22f2435980270bb24cac2fd40ed96f6002c5cf84eb09ba0cdc32c8b95020a03b414b8be5029a057c18389bd05da2faa14bc00b20d62e7a0a3cbdb0a7a14ec25784b1028e0dfc1c082c905fa0c9c18a8bc90b122f445eb819f00162e7c0a7907117ce087c17f91fb1d8e2f945c786b30bb208d414b42ff97ae12ac2588b7b02f6031c5ca80ed05ca26ea0bdc4eb09ba041a0a3cbdb095e12c427484eb05962f540bd8bdf06a2051c1808bd7065e0b3c17f8ad686032dec0058b9f0baa2f940a6815f160d05ee25784b105960c045ea8bdb00162e7c27484eb028e2dec2dd8bd706620b3c0bd85fd838a41622ddc00b173e41c45f382fd0b122f442ea831d17ca2f240dd86b30b5a057c01785d91f5e3282180c4af09620b2c5ea8bdb09560c0416782d90b762f5c31c8b94860312bc25882cb17aa051c0058b9f17b60c045eb817b0bab076c82c4301828e2dec0058b9f0b122f440db830120b217f2180cbdb0b122f440a3800b173e41c45f3821f02f607145e483010ba905ee5bd858917a2002c5cf907117ce087c5f2815f1516053625584e709ba432c21b41478b122f445ed800b173e41c45f3821f029e47ec7638be5171e1acc32d814717ae06e40a681c31792176411a8301052d05360058b9f11e205ea0a3cbe717b6002c5cf84ab03b24e8c0a3816b17d62e545f0878b0299196e0058b9f059e16ec0ec8bd68cb312ac25884eb09ba041c06346398696031a2fecbe50092002c5cf84e709ba05ac5f08437081a29222eac2cf150d16ee0058b9f05b623c45f5458980162e7c183800b173e13a426e858903a6075c3b345898016410c5cf45738b9e1d9a218c6e50c950b362ec9392856716cc0ce85d90bf5098635285fa83f308dc981415f8956057a0a3c4ab0962014e07c80c68017000c0a3800b17ae014c3ad8be5059a10c45f18be70d620acc0fc8e8917b609840da809b16f509862dd82608863027c0294261a40e0982166c05325da051a159c5d90bae2f245f481c70db64b8a130d3b7102d051e0fc805317da0acc130814717ce1e0c04f8be30d6a15bc5ba42618e1e13742748bed0ec24014371860b17ce1e0c36b89830c71051e0a382cd04c22f6c5f680530a7a13a427584dd232a0ad45f48431014202645bd8b8f026a15cc5ef85858f36478a2b9c1f90b76014c0058bd7095e266c3b58bd517920b7c0cd87d088632fa4029800b17ae07e438784dd09d22fb4159876103c214e42738be308da1aa459f8453171e1f5c04a8bc916f6066c215c56f14b90b360fc800b17ae14ec27487b10f5e014c133870f09ba0b3415481e10ec10b3602981f90a7613a43d7870f09ba1b5c3b042b38a5a13748224261800607e438780531d12098416682b30ca10b361668bec84c32fb40018e89095648445f081470a76014c27487af10ca09845f242cd89d213749a186e30ec10ace29684dd0dce15ca0fccbeb1a5607e2130c09f0122026c5f18b8f16f61aec0da944683f32fac001800b17ae3a245ed875500a6048c91f85cd01362f845f28b9509ce13ac26e8b7b020210dc074840d1391014e5e8805317d634ac5f3821d0005014e5e88003043a2f9c02981f905ea205a0fcc4ab24222f840298123172a12d4571414d896a2bb2029c14d17b5002e0298bdb00162f440a6c21b0005051e255802924222f82005c00b1792051c5f485ed02a20cdc25784ad09d213740a686270b5216fc83d414d80a6)))) (q (q (ReplayFast.packedGroup 6 0x24fa452c3cd239a3dd22f2c8a5168913fe05b84ff0bc9282e4fc83c91ee9217663d9278858f282c5098a0f058e2172818c55326912f261d28b1296eb19545b7c65115563e62558d35f20612aae5558b75209e2dba555d287156218fc5554a2b879e28ac7ba4a8b8c6a1dfa543cbc9150e083c54551eda3da285a5f5c77317d62444790529194ba05648218e1ca50f19043228b6ca50b1dbc90349e7834236ea48ecb7f222d1cfe39f891c93c30564149822693bf27844f3864513bd2786320864313c13cc670b82d11e6149fe93f92818c82190c59b527f96a6191459a4eed95be0f7456e482396520f7459a432d8e563bb4411832c86230b841768310a32f14bc2384af195e2197c32e8abe95e32cfc3348ac491b74d94585451f9226213446d43a387460ea4578448189021414395851e9fe30e8c8cb4f2588fa3c9228fc65d07de147a269c4d31fe223fa93ed1fb197949ee5738719168d2656064808317c22652937c625005e176c1218179261619aa933c3e51f711f3612787cca46f1f0c91b522d8a7248b291dcd85247543d615390f490e3008c43843e18b620f825e6c6a517994986296945099a713ac669511d83524e721a8c35122390e0e3bc83828b6b008c2da5253807e4dda234c53508d1111e2a78446a47b165c9f04c31986630c23e6c0310f99017e1ea805ea46f3614a0044d58f861352916c52f27e5489e0369442a36f16cc8db4bcd84922f32691c0491a4548362079404a40f13fc9624e578e3610e2428c453049e395a333d00d0ccd118e23184f88ccf034c333447587ae0f6423a468590a21a12665cccb23b947fe80981090b5147e60338c8ca3c7032424d8d84a3b7142c391860b0ec145c630a9170a39309bc34b51a58cfe46c28d1c5eb09f1465e3349471234d45fe23780c8a12b18fc84a4ff1901a3fc28bcc65d283d45560649154914b0f747c0455d8aba229208bc1170a8145c603284a1280d40d62429034a2cb0d841b2832ea2bf0cc491f9116a2b7445c19951598bfe44b402a48fd8c2a23f28abcf831c26067473b514989ca13dc3b05139868e07c289ac347151144c639a93e2a2470cc488bc4f9222300349eb43c187824f2287cd075097543d630c92da86bb148c1ae5067a0ce1b2281fc3ef08f240fa44fcd0d113e3a621e3c3c7050d0e0e1df8119070543a621a83fca1a70d2406485190f861cc42b386150eaa0e3c26a84af101e004c0688938a163165c85845e38bc6435a85ec8df21ad42ee2b38a4524aa48741e1945d1ff142ce28a8760a16316743484b7989022de284cc5eb0bda13e43ae8332a12b1224363508f8c7e1b12840c53f21ad41f6345935882932a3c0a4507b8a2e019496a4b63891212145b150678bea2922830c28d2909415e24d927ca09f190c00150418e624654743503b8e5651ca3d2c10d0ee60e943d2502ba4f60aba7fcc3490e6a4e527f4c2171e3d15ce2e2857288eb11d40644faf8e621eda7b5cb490f822d1a262c3a5021a1dcc1c484c4949301945244f5ba59e0dc2525c76f0e56033c1d587cf1222244c2c3884d0f1a1e4c9a591348a3f292c28f90ba9e4b19743b785530c7e10fc9f2888111fe4b1a790c3a529212de6282804b208126461b6836b259e151233dc67b26511c0e65e8e1d036a3e4a2a0c49b01061c0c93984f5132214fc5f08f210a822de406f8f250d0619fc1e5908e92c301ac05147038106126c5f089610e063c827a2ca4f0676269a79fc9d72682274279ad36316893cb65308a630f7a29724b0c67f1e491c0e041849b1e4a258405182a70dae1b6c48684e509ee037c069870292c33c94041849b0a6649cc27284f501be034c4c8852f087a1504847897b0136053c0a8896122920d3430a87a31261258632b8961130d3cae30b81e892c3005403583990b260f9c2d081230ca61324a3a87b912da25a4280854b090a45e488788b90e56111c4b04f258106126c23888c90a824e02790c083003a201491e913a9e0b03242b290f49ddf0564650918303463ba669a82f31bcd36f628680f9204136ae79f8dbd042a36aa6decdbd1c253b8e07e93ea947b28f47968dfb05d63d1a76ec2f51dc53b665c88ba705c22f025c9cba917260b845e14a9b953636fa764c0650a2e15b48349266947b28f470682df1ed52a6e4c682d315353b1e0d182cd846a40b41664ea180423a5e01785d922613a26647821519013a162d781669cab3afc11e8d069c9f008ca234be187b22f82119d06f053908b61198e85045a3952119c22b04663b226decf3f0422377a6d5ceb9041e3bda48cd28112324b0c7804919923208446f44d8587ae0f6423680c8921f243c6c28dab0422087c6e64dab9bc608646de4d85921e445c1108ea09afb1384a1b4d5f97621a0c9b7846e9a9f1bd410581e88643153c1904ca19b5236ac1088db097db2fb4728820f1cb12fb610d82151c9d20a6312882897c30f5c4c880c8804f40b40134ab98d0603249064a2b97c22ae450283a314552fae2ae92be95372a1c54d8bc9979234d25f4c2351ca12f9e1078eee97cb3a9410e8ed697c7374c5e88de89323126c237498d932226325f0cab9142526364c68dd696f74ab419980ad21012a8e5518b7a97bf121c1ee844897b747ec5ea4bd78386410a263c307098d2f56183876297a3083c1098e4696f72dec6ed49919322) (ReplayFast.packedGroup 6 0xa5e1928e1d1e0232f42df85df052e16fc7c582c70c9e41b43158f9d153e1ab421345df8b7e0c9470e8cbd1fc23e0414b81398b7a3e2c3f98f01035a008409c848904890c9665e8f011c3a06b401080931a3e0c947c985b309a217244fe83ff0942040c836885d0fd1134670e85b3197a00b478081ad00423e049d4810323ee1f7c3f48919151e22d40af91c71d02082c7ce43259c3a3c042df86e10846193c8368f810c5a3e742de8ec3123227ac88a42c7835a18645184297a0662462015c02b01360a5a14fc32509f10a5e0158297058e3c047cc809d1f161ae48fd8f930dfa0a7c033816b0bbe29ca14fc7011f02110c63842979e0200ac7cc8c2d185e387410e8297032a06ac0d781971eae3e4c74091870072479c9dc8f81062e0c8c04e8f8b08864eec03580f915190a5e7cc8f011c3a08742db802b031202745188f8b00ce1ae414b86fd1552121455642979e02461c7c08029048900ae0158297053e0b1e0ca9042853f488c0a78cbd1f320a7c04f843507aa432c2848c95210d0a7e04f80911f16347c016829e852f00ac65e81891e020a5c0ca81bb20b23e4a14bc29720d6134496d82c689a33e647c985ad1e021acc42f8cbd0e023e049d480231d2e3a0410586f516ba19145b3429f8e021fcc7c08023235616d214bcf01197a3e648358f930d660a5c7c586fd053e10d486585090be2109e556847b155d0a5e7cc8f930b5a3c04359842707fe024c68f91af0ce63a04761820b1f3a471c8378296884f3c047cc8f930d661c049d480931a3e46bc3398e811d86082c37a8aa8853f1c043f98f8108862a9a0fec02f03fe07e2015ccbd005607f202ac0ef00a907f670e8f01035a3e6410e84d1101620dc14f880920aa109c76181fd0126347a213cf01043a06b4268880b106e16dc0108245052a1a8411488c31f390a7e7808f991f161ae414f402b9c3a32f47cc8c2d185e00ac10b8ec3084e0654381819b03623a047ab85e704ae2664102837b031a123618b8cd4884f3e6470e802b042e3b0c65e8649084e0ffc10b8ec3230a3e742db802108ee024468f9003005a114c02887df0fd22a3c44c88b5238612340b28e810c8a3e4c0e58a788c93109c8c28f9d02a63e6423b869f0fe636143248f8107ce0f947f0858d0de608245358927210d19263f98f9d1f321a7c2218a65054e2d72015c02b084f027c7c541658d364712015ce1d197a30bc23b81651f0200ac0ca8703033606c47f08427083a3a047ab88590bce334c3a59082805716dc65e802109a2204440987e7116a19242c585c31f26103c358911d0bf651040288e810bae3d5c0158f9d114a50f2324ccbd07ce0ffc028802d0122347a0b2ce1d0b6e32f40108c2d185e101c22185b5027221d40ca8703033606c446c88111d023d5c32481650bce3e7466986d704c647f40c78317008a4b9c47a485d916a471c7ce47f3881e101c7c98fe11f011c7e18b834c8bcb1d2c79945df88863e022dcc5ad0fe50b1e001865124fe3e620c4c655058e062441383b7212216e40c58e8115f62b0c0b98a5c8b7306241639091283226544138b6f054e21742f24189858e06245b7452780c60d2c86490e6831316e42ef818914ba51b4272852683131cd41da8115054a284c4e8897d12f63c045828ae5209e3a040c483170e3e0df466a87d70eda2d149038b4e8bbf04541528a131e0208a434c89dd032a185c14e8f931072233c3e985ff07fe2a5c2f240338bbe00cc0bc4a9780fa060468f815f1d01277657d89d114ba0cf44ee4a1392fa25ec3fe927d15a927fe03391190c32452a2dcc5b913fe2a5ca3691350a1642a45094b059eae208458289d1067e2b92582c7fd15ab0f9450949ff80064a4457245b9943a16e41e8918d0cfe2b0c59e80711a3e27fc15c82a71d023c041158bb11d852a7633f918c945729745a682911585282e5998b4507ba2c9a502d3ff224524fe5a883ab15f516e67ba8a1d0b7240a498e8b508b732fbca0e8b50858f2dd421682c687472a3c2dc42c7858e04445ba882707464e2415280810782394c5f080d9003a48140a7893e87470b1c1d18b748d2b1a54505485da23243d4033861922e6421c90843a38746037c9ec9273121a2b0c5a88b0f167a19a47ce845510b90e8e1d18827131e28142f2897b13fe12848439306940b209c48684e509ea2b0c2f28afb1252281452e4a0ba70e46c2502c18b20e527fe57d8ac323b241cc52e49e5a7523e4a4eec34d1ead196e8ce8b5f090e2da22f2cb3312f625f4593908707ca17921d1c3cb1eea196c1d18ac2914b06540f081df03a6071c7c98cbd1c3a3a042d98fdf228e0aca32dcb1d160a0e6c56a42c7858e2dd22aec9dd13ca276a163d375058e28ac2ae82a50cb6157450e92b71eea3c0439a8a2b114a185c1a3946d15122a74272850b2902482a452c73514ba28147ab8821036e067c93c465b8e6a3fe41a4834121ce2e044788f570cb62b922aec8a514390b1e61582c713fe4d5c3b6853f20ae2c3c0868b33169e2cf400185530aba23fc88d49ff941627fc5874a13966617945934a05863a413c74049ff98f621767618ac303ea000a163c85d21fe4d5c3ba82c690bb284c5058a0510ba27fa93ec4a11d9149e67408cbd007201aa8e6c61509424b6c37d88fb136d413e0d1819703423e4c93e8e1c941f182c329493f9232)) (q (ReplayFast.packedGroup 6 0x1dd43b487630a164d52336c3c3242d19ae9b08b268c8f2cdc59c87bd1665179686b93428bbf1d8c86b87310eea247a268c0250056134437a85df0b07000c183900f16a649fc7cb894124f513468358024885f188442844218376068473c42c597962b1a122c245196a06dc7a74245837606e465342318bce1d7c2f241f99caa08c41178d1a82773aec1188f8e804b00940fc8245005500960fc89491bb20094647819b1cb206d477c81b11dca0b140ca8bf30bce334c9e080031a1a3bcc09d8efa83f30094015800303f210842ef81951292027437c857b0bb6065c2c184d1085d176e70b86731c25160e0d78579843a3e32268c09d0df2479c2f391dd04d6460490b879b16a907e60018949004a056c17f81f9035a06dc6fe82c5032a2fe42f38cd3131646046798e17027704ec0978a170c8a288217fc2ff18c606ec70a42ff835e06b465a42c584d626620add47b035a065c63b40258056056c0128c8f048b3bec04e86f9058a3bda012c0250df200ac2ef815b000610840fc808f048a385c70982c58ade15ec55542458056252410e84d11f0a08f4229829d107220d43e988b32386160c217879b230209ac5624029846e46fa012c15b004a027465c40258056177c0ad8093013a312c6318cb7047a087431085b70c8e09143c18029004a32ec658901118a107e6631821d196d05c62eb85db1cf1056e024802b129205c4001815b1b0a3fb40fc8ef71bb23bec77e8ef9081e00842db816511a61f9c74b8051085e00b417f8d0c83f33fb46c2804908420b1470b8e151c2618842d685d7081e471c4658a8f116607e421782ff19e608f4229866c85ff054c4c582ff236a231401f81f1023618d418b831d06f90b160248021043a3e147c6840f0b66471c74b88d3085e1f9c081857909a1056e0ad8dd91df63bf477c80210b6e024c686802d058a2334469880b0fce4ed4028804d07fe10340748ef51ac23fac1f284bf1dfe030c16f94351dbd0b162eb8165278a0ffc20682c51dfd056e00186f50bbe10840ad927f1c2d15e64c591391189056e001821d1f1a16cc2eb80931a3208f41638f7b053a20e446791c702b60ffc7f58f96858f103416342c59fd63bd20b8c02b129205c437c857900062fe43358ef71df62fc477e869f0c42214468682c506f6155c339c56f155519ae01585790006177c24684208c9f0ffc2038fe11ef519262218ef48af300ac0b886f91292000c21785790092028a2bcc8c505fe40a401f826d076e4d0c2bc808c88433e5410e8e1882e31084017802b1292000c5fc81711bb23bec5f88efd00421a7431085db012634348e1824f1cba207440f844f0fce21a4967866b0f363bcc02680e91ac20474092837117290b162ed822904e2473c16291808be3176c6f591ce88b7054c8098f5482e3177c04981710be2346422d8f95205a470a2f8c003043a3864246c1f9046e40b2210c02b0842000c24686491df63bf434e85f114e5192601585df091a000c217842114e619cc70b85f18c8a29fa246c02b000610bc2118949039e024c2468dd90c9e3432246c5df0be2384470c8cf31bfa008c24645f1800617c4268442f885e36c22efc6b70d563e52210c94902a6000c2108dd91c2e38646d88617131633cc11e85df04d646048f1812f205e27ba2efc5e723fa063c51d80130c8a24da246c02d0bbd1086015800317f21a644a4842f0c2e262c26886731df6123413591811dfa1e6c0a9842114c6163444e800e891b2fc48fe82050c923b941bd8999091919ce0018949131613442f38bf90be2334c339826b230204ec3f2c12f13dd19ce45f91fd1332081418b84008c9f3bec7728649805a0084077804d0fc21f94405871d261a0504168812f1dbe428477945f1805a0084001821d1ea23e542efc23d07bf0f7c14e44d19a1a087468c442f9cb2087473d44219dfa3bcc3cd89330d0a298a1efc8390fc64702166c0ef1a1d06ae01680748003232c4668a8f10de05e400083de831316fc0a983eb0072479c0c48343023626220c4c1d12781059e0d18166827350c4694402b831200ac0d5809b0271098635f82cc835741c478081391c3a02747c5808f1a3e09841ff8067035621947c986bf035e17c448c8a308357019c0478d1f1f1638747808f9d20061ab422981ab1f261bec0d78a768357361402e8e1d1e0230b46178421085e13440d581971eae3a049dc93e702a2036c27c42618272023c68f809d1f16387478089fd1f02177c4328f930d7e06bc20285f11d86246411782608be30fac1058229236e3a022efc5df0df619422efcd851c3a3c0426881950356065c7ab8e8102a200e48f3801d00d6402c18b80f924b513467c58f011f3a1ab40478d1f000e3c0476189192205098684b9108827341c409c8cbd1c3a00842688f8b0bbe3e4c381840f0b66024468f802d00a21f843f4886f116a17c47c085c9056a3e742eb82608be3103c7f785fe8bbf24bc09c44d182721ba432844279cca45da09cd07102710c9631386fa858f008c2d88297820644b48e341399e0232f46168c2f1c3a00840d683251f160a5c7c986bf081e16cc74b8e8102a204e421a83d524221724446816109ea0fcc1fa871b20164214980885501661c1c2d44139852e3e4c65e8e1d00420c947c5840f1e0206b42d986bf1d2e3a044fe8f8109a204e468f86711231) (q (ReplayFast.packedGroup 6 0x410c91181d317a9072635186af1f2906ce910872482bb009404f802b02ba06cc01287b3055206540e581c70392277435a87631fd6024400185e513d620dc43a8e4f15591ece015815d03660094304c26304be4f0c9a145db9d563d4410b8dfc8367009404f802502ba176c15481950056182435a80910136000c0d985e5a30a22fc2f241b383662362304c02502ba176c154802b03c6182430d86131fc2000c3d9918511b22ab441b856f080e2c9a51cc97b0f82260a3d9c15d00564d0c6c287b31471176e2ed809f00491aee07b874520fd176e01282a10bb51ad635a8f850d5e3e0a35ac6b50d763e3251cc97f21791ece3d98f870d3a3e123d9c6a90d6a3e522edc025005605743d98a390006233446c809b155a15bc9a185db2486066c53a8a5f08fa29c23d9d18504b24d0c3d9889d1ea928e60ae802b004a000c46688d901362ab42b78a39106e3f8443a85890d76297a51cc40716b629a42218a7e94274f0c79649dda15a505a09cc40d027124de70c82171d7d247e1248a38906f247c7bd46b78d6e3de42078cb08d6f10142038cb482bb057441b86b703a6204235bd04302b906ce466887513ba27ac0d986b682bb00ac41b815d126d27ce68b819d19e50576153815c93bb16b42d98e1690eb284c7c641b3919a27ac6928a97048216cc641840f1d4105768c286dd10ea1a0433f89dd110a477c0ae81b3146e000c46c89eb0ade27ca0d9c9dd10ea1a0433c818f0026477c39e88950dae06cc51987b10a62150c53c4ad5825e15bc50e4a798e7a159c5228a791d51277604d88750d02461436b86dd0b1228dc048800311b223344f5856f048229f453886451d7921d68c286d70dba191c7968ad5112a098c2f691df03660b140c78735064628cc18b804506f2501c43a87610a16277400148758eae3fac43a925123ca445a56acf2d0dae2abe04d8588955b318c65b821719052aa65538ded05a634ea553c2d105d235b254bcdc31b62090467948d991b23e120d9c1b31c2a318c0de8dfc83672a5c0d881b319692a5e7a781b5194d2a367c78ebb0492345a53fc19b1c2d28c675a8e0f042e3dca49bc937106e488c518498b8a320d322c4c98b0b1129e6255850b014a1da2532d209031928ee3d7937f270d24de0158837126e28c604f86f2919b233473d4a139c2a085c75d49dd87ca27724c5c98b033a06a463149eb933234624eec64713ba21747bd49dd90ba247a4ccccf3042e341a4c9cc8319720924625498b9c2a32d40cd8e7892e712ac4b947b5a8a6159c90b87b509c64a9a49bc003054a1bbc048893713163e547c28ebd1a3215bc1248ac29317361446c856f0c2a3f8448f84430c8e264c9ea49378122026c15286ef1b0a054c104936f040a22fc2c68471022a18549ea8fe10c8e24dc7bd8f951f0a346465b84070ade114c5af4937a6de11c400189370c8a110c7be8d130ade25262298b72926f4dbc0a98d8518362e1c46b8f770c2a4f54499c85d0c8d196632c8e7d1ca209246804659926619641218d1a92673afc1278d06923f384410b8eb691b33ae410b8e12919b36c410b8e50916710348db48378caa009236ac9d30f762752115cc8f1c9e3432012c22b004a16dc77d4649966a2cdc3e08b328b6f49fc00140258c9200ac012822b0b6e410c36a85b690230c1c54446d5832a1bf477c869921ea02740498701191e34347278ef48c9308ac012802b102216de2db88d9268516de4a4883704de396413a8d0d006208a477d8dd90b6e1a6436a86491df11b568c1943a8c931a0436a86151dee191c7f08648914b066c64746b7806250ea2f4c09d03d5160e390820c8a4f149c0cb81a31c29149e6d881af1cf10a462cb85e9282108ae45992a31166149c012802b05221a2c46c822b0e6223c40b59059128222943b08515094a2cfc5a38b3521da2ca2148c22b14564dac1488a5f051a000a148c7c105222982115d2a3119a000c115868b0b061adc36088a51f0a186c25245838b062362115c22b051e265a115cac524fe3af4115822f03ea39ec68c8b1120520ae246cc949119b18cc4619145001d231675c822b1ced22ce293802b0caa4d0a452c6b70d7a3e32434c51510d1207e5a187bd1681149e0128527114a1bf430b9059103d229636a92db103e410c40f868111861b5433f87310cae4dc40498305060e476c3b181c110262afc55e8abb15824c7c4dc481f8d0220da293c0250056207c293889990221bf243acc231832110c60b45278056009440f865710ea1a0c21684a1013a191c3809043000610b4293830712823cd479f866b07ba22640748cb091330f74a0f8f7b0c8a2d0243ac0250056207c24d88751fca1a5a43ac58b060921a6478900490b32014486481f929218cc41b86830cfa032496788590af61bf4323860b0c2a0f9c001800f08b62fe440f8115170e21765058f3507ba4d8242cc837129209bc36a842d013a07ac17f8f2c906f230c4a4413d900a04f240fce11043a3dea409c8131a0e08ac6804813845e2fa23e8c40d020519ce31985ed239113461a390b4804b00ac01284d11026195477d8efd0d3a4d0c86b89810ce623c477f878316a519ce3ba87770ef21e640a781950f2e3be42eb87d1045219cc0ec81c1191e396493793871d31204e01286f51023185c82c48098e6a0d323f9d09f01e51e6e86b86738e62) (ReplayFast.packedGroup 6 0x155c04f81231e0a26340a78307060a410c309918903de13dc0c080b300391ade93f928884ef1adc13b809327151e764e68b3b15c24a145a046598cb247ac58046718ce22d5a3cdca2107562bfa360c55114951ade3e486b7209a10aa35bc55715021adc001865124fe3d6235bc003209a0f94328927f1eba47b409780931a2119c65e48a208cb347a432c43a5874a268232cd1d314191826441858725b917be05d8c5305ba21f22c2c63f206113ce38c905c8967491c062893a88d30ef4521417d82221de41df817d0f3a11a49c5446d8a9e12ca215c12317a50ae62a890f884ef155c42784e50ae909162ab8e710ae90626239847109c214bc2ba415b89ea444209dc02d105100ae0158025804a02440c440258b0a056c0c482b9110a00fc13b8a51004a0bfc279869c804b056c0c482b9110a00fc13b8a5123b200943da831d0f350096215802502b6062433882b9007e09dc52887d5110a0b147968869048a19ac9298c8502d604ec431442b8572056c0c4803f04ee2944442869d2686091492987b484ef056c0c482b9110a009413b917d085619b4509934305fe185433586e1010a3ff432388c51e7e012c659442b804a0ae48be815b031209dc01f815125ea47c42c5859905fe1a14796413b837604ea15cc189011e056c0c4842b0c2e11b41a382b909e511b6215861708da07c22f3c6b7152d16160478188885710ac0ad8189007e00942c283470326162c2f78a788b0b4d0c3988025106e3a1a215c15b031209dc13d93c308564d0c279c0930df510ae040808502fe09dc13d861b0c2e024c3608afd169a2d5450f8b6107563dba191c58b10750a7e191829e8457172c32941898312196401286d102b610ac11585850f6a463486b85430c52179c18e84f28bcf062c1e48043256516160c48659004a1b44215809b045624bc1f5917d058a3cb4409858484570624152860902b50626012842b22fa196442e818907d607e411586fb013a0bfc51b422b885606240ad8659004a1b842f388a4831308a442e865917c21a64012842b22fa056c0a8818921e64f541a186fb094202744fe82ff0455062642e8659004a10ac8be81890df6027417f8f2c845708ac001418990ba19645f080250856056c0a886151326061c4f58189050a01ac18e940c93271b848f380a290bb1964012842b02b617b4367885d114b4774051485d82b6196434080250d96189c215917d1e5a0bfc01c91f301e61cd4a24483b8b2a194a409ca8d036a264a2c2ce1919e609246e14527807214649fc442b914a056c0a880250cb21a645f0842b13e6073c37d84a113fa16141f58343030209ac87990910c8e149c843885c8b0b000c0e681c1039e06540fc822b994608ac40945279efa344c2c28f6c8457149c45a883b053a08aa4f9c42b0cb2056c4f981d1147127ce01292590cb200944f5c6e1014523164f9848508f62c8a409ce1113d63bd2293c5b10bfe17e420685d7197110ae32c815b004a1b3c215852687c3008c1f04527804a189c279c8370ca510ae0e680a288431384279919482b729c40ad86590d02009436586d1154210848be83eb011e149c4098a3688432a84538815b0cb21a0401286cf0d961b4421083eb146e10ac4624aa194e2056c32c8681004a1b3c368869907d62a840478067102611b40018dab0ade2b4ca3e8acc95431b2c3688aa0960b2af498a8ac295a32d845b28b6d08f22dc2462c8c51ded2abe39890b2901f02bc407493f927e2872550d07103d52a5e7c18cb3081a3dda32dcb590cb529fe31387f894e34d0c538808f004a41c4012815b0da21b2c21081eb1e5929c60129071004a056c36786cb0da2149c34c86270c8e194c2e485c711f6250442e8ef51cea29c47bc4a758f7a260a538cd131d0a3dfa4f5c20f1d6d16ee1eb83d922fd056e2dd802502b61cc49bf83428b774d0c0ad80250b76227e2e590328b77227c2dd802502b618b453886528b7716ec44f85271e59227e012815b0f5b18b415282088c73185c8be45bb82b6001c012446da0e20092210c5bb1cb216ec2108c7687ef11b43d683f71541056e0129071004a056c4f58a75113e023c0f581e70c721d2c53cce87268529d630b85e90df529c631c85bf1473027437d49f3964e11e459e46c193e61aa43608efc93e73bdc3558f8693d7056c452c025054e194241bc5c727951966328802482b720dc34e8659106e227c047815a913f204c1418996906f196441b889f23c628dc79688132362024c3ba86fb12620e3a44fc8370cb200940ad85270dc2361444f808f1025227e162894727a920de32c8283106e478c04986fb1e5a24c49ea45278a4e39648c18ef8906f19640ad808f0505056e41b815b1cb119660488659114a265c51b80250dd21b8c44f915713d6114c4f98d0093d7009437186e922ae0b142b78ad1210211c2452c2a50d3a2abc1528475004a16fc35a93430c9a165485e489f9cfa3e3c0ce8e188d5f1abc8fe41f983f2227a122c2451df23b940de8c8e85ff0bfc6ec8c8f036a3be2431cef5081a3be2357c5e714a201143574037806e00ea409c81328ad16ee2dd81a3034232d241bc15b114a37623d9c5cf0ec51ec639890d704ce1ec235aca3912fd1a7634e8a5e8d5f010c43146a3a6d22bea34eca5d0f8229822f2c26304be4f0a0aecf8d0d3a3e3a012c15d004a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c2dd408ba26e022c9c5435d855a0cec5488857111620f4186835909ae090c22e852506b929c653889a490b7043442d4b678a9a49c25b2c827210d2d6e1458b5b16b910a642f8211043e3b5a20fc41f085213e2286d3cd0a1a391c10c8dd28a1b08541108ed6899314342558a3f118213e46de80f9083e132214fc045053d2d8666d819b1d190b2e1db82ca96bf028480d4a25944a3c3c78b869f1e31289651286b10d4a3c6a512ca251e212d767e286ad0d723f4a5adc6a70d7e3f2a541cd23199e2a0c05d4b59843233b2195c0d719960caa58ec4170509131e80784c69603190491c477b831a39ba195c0d716f60caa361c47d13e6197447386c28e431c843bd4417810a4552167c5f7145e122c20b42c79ad60b1c17282cf1a6d0dfe08a837e89a71c6405b8d8a898b1314269880694fb29f43fe43918c7e0e448bb4ab19562081a578c6b11df101860308c9495db1c64a2d4ad38ec623c43d1410789c213d40834ad18a9615245984a7d818a2b424fbc9f714fa04fc4d74ad1a496402a4f3c7b51f2526965698ad12756279a399c18d23fa4a9c2c5873313492b4e5688c6f032e31fa568cc9d275637a20c5c18d0316165c8554aa7a1a21c64a2c89108a3f033c28f8b828e730afc39c4aa185921fea54bc6270d19218e431818e951b12148c84a79a83e2f7481f4a75851e28da538c75b1181298e3a3907694731d243ad84f9014e31cc6fa8dad0352317a512c69b1e25045e30a92da81b3045c06c8540822f020c08b4a138f7a2c02506ca75130d27fe146939693e711f4a3b466f8d3219ba118c1cf046127ae15389fe911313a444445bb8b764272054c10f015112e623c84b885c7196c56842c785c62a9a0c2c1bb058d05962d6816481c303840c249dd8a6a48b2397c3492261160e3978582932713c46694825821220924c4c09d011e16ec42c494f8c06434a386c6330e1924ee399909888eb11d44c448ed83523a5a452d2291d91222626e89a490ff0bac576487d849e3972434cd2b2871218e399923c90bb1eec792484f97da328241dc1a9129d022e04580c921c520a63be888890271f0484a47c98c362772012c0251e011ed63dc80248f3b11fc59746d5a4ae415c97d80850d06018c2bb80a705051b0697d925707f201aa35bc39922510ac609f8a2284cb099413e86f681530ac40544685852648e2309c28f052628da2c2c4fb23a916060aa81530706258a299c4ab0a16445a279c50b0ec10f0e1e184f3019113f69238b4489e71a2c33644b987ba153c25c44c58f761612236c4fd08d912de2a984b68213042432a419d833a31fa25cc3ef11d912de1ee84fd0e3241d425b442b887e11e491943c387861a121f1c6d513ad0dce5888ae7098a2bf213bc55704ed0d563208645144904262ab810904ef0274540424582460d020c1c10d17d504263e2904d0f92060c08483370f720e145aa8b5308562b9c5a38277250a287c12289d2830741343dc87c50f92155c54084770932042419b83e3070a1604215818315d22d2405b8612830713cc1aa863f097202dc0c18add15c20dcc47b435596961dbc1aa44b989722b749428b2c89e72ce456f928516610f8e2ab8a81093211dc82683851ffa4c8412280ff016a184c001927f0a66154c1f184b909e628521f1cb4b07c62b8a25cc5530972253421d8523120a1e4a279cadd09e62cb2299cb390a662b7a2c0c9d713aa272c4e68f250b01184e5ab8b4916562d048bc8b3686ab2d2c5988355167516064eb89d5139627244e79373139914ce3b783e30aa2160450a84f394962bca1f1cb3115f2154c5258a1a86ab1974a348584848b144c80b41098f8a1f243dc810913022d541aa904d0a662ca459f84f31622091459a83e3158913ce3e4810906aa14cc59f904d16522d541db909116a62bf4562876f20f22cd21f1c7731fe10d563e48109143e19440918b5316aa1ee41c2800304ee12cc1f189d30ea21ada13bcae7168e49ec2a89285055e274c47f8ffd101a2e0c57e41098aae1f2413b81090eb62a04347809f205e05440a7917306a90dce32e879c86ab2304498410984ee1f243a8812307c6155c540865108ee1ee41c2800324fe04241a48347209a027c0c187b50526298452389a7250a296a084c7c90aae2a04001927f04ee1d4409183e30ca21d6c3dc809f0212410c30941098f7209dc3e481230aae2a04328800324fe0e5c3a883e3093211dc826818306aa0d2c1b98109060a162c2c6868d19ba03a46cf418396ae2bac5a58b3909e62cb2084c2770f921d6c2ab8a810f721d4409183e324fe027c0f5904d07ca19442e9834b0f6a0a3c8b984990d1e04843a4851106aa0dcc084836107a209e454380e919b9042624c8109237a280c9ad8fa8821312642ab856303060604809801d0d8212c489084f9015e0422337caf10cdd1b06826849907f90d5632e8ae1165e286457b83551681184e36082930c251ed66b28f1d193203a44ea89bb0e32273a360c6131e2e32640da8de28c2727bc5308a4f14b6291c3608a6286e727544dd89a1138a272c1aac553149509162998081048a216404f835484ef0dcc13b87c90a22405c2ab8a8110fe000c3288123205e49fc944892086e71f241cb8511000609dc1b085571502194430983730ae6027c4c645738ae60c12309c51100060d8c1b0835f022a) (ReplayFast.packedGroup 6 0x215c4268847019a0cec48d814521a2261c2c093890ee20e243c882ad015220f44a387930e261c5c186835905ee1cb431e802f03ee008400840a180ae24b4490405780ae14649b3898312aa10c42b580a1069e0e24491838681430c2c050843112c60ae454e8a0c857325544c1835b0616015c28c9367086215340a78155072624ac15c868f102e0e143e1902b130d0ae64aa898306b60c2c02b84310b4a053c2c98155016a03144bb872509f61fec51e83850f860ae44c3439398ce0e4c2c08399016a03144c38aa712ed0e1e1ad854d10b61e4449589090726228c05a80c5112625da1adc70f12f50c2e218895500ae16940a7859302aa13241ad40a1886225544c1805712e202844bf84830ad61ad42d2814f0b260554185835b873e1c949108a8507cd0c2e05a84b2859f16044c340a180ae14644c18955086216940a7859302aa02841c980b5018a25dc392871911261fec21d8385120a25144c387c3206d02864b880570a324d9c4aa84311256028416782a712610b3e067898306720b3c86f8a0d130e147c1528946859f053c0a881550bea1bbc30a89690a0211fc7018f27181639ac0cd830b09b502869b38057086225540a9814f02a225bc49883390f4618544b4847f1dce1b844c6800280af4d9c4aa834b12620b3c05084cd00ae0d6c152859a86b713348c9405780ae133405082cf069624c419b898312aa464c152892b24aa4d9c0a78155128e147c1d389870f86469479d87790791015e26680a1069624c428c936712aa10c42c987b9141a1cc402b861513ea464c91f835b0b361aec880435b829e05541ad800312c60e5c1c3459b92e224ac0a7815102aa00544a3808d02e601c46758cff05ba339202bc96d0862283439887b90a3225a42cd8971204a260c4aa85a50b2625dc392871927e2015a2cdc59307ce10c450684cd014225542d2814f02aa4694298921f278e35da266c431099a283439887b9014214644c189550b4a164c06289770e4a1d844fa85f51025133605a80a10a32260c4aa8431018a25b42c9897711ae13ec38c8413112625a430088fd117229044b840a192aa10c405084c9816a15ac35a897f130625b424484b3818a25dc20cd0cf200e224a050c4310ad61ad44bf8519130625542d0859301421d6c3aa896b0e3225dc266896d0c96108c85340a18862260c28c834b059e15ac35a80a1083225fc49885a1029e05442c98a4912e2120c5418b5f12da192c21b863f11ae12cc477441992fe0a2c498854d12d248e43208002814310c44bf82cf069624c428c898312aa166c2c9841900ca25a430e8a7b091617dc05089770e323f1a20cc4310ad61ad44bf82cf06961d443aa8065126225a424585f701423f22167c34b126210c44c1854d12aa15ac2d2814f02a2164c264897f0d6a29c402480f708321d143aa8725147e25cc1f6806512d21404167441982a2053c1a5893114e203e42a6841912f225ee38c924712ed25e61a58931029e05444b5875b00ca230220cc97f069624c428c814f02a2166c2c989690c3a140424585f7145e230445d804901f2417c53d841912ee0f744b644c9899218543aa85f50a3210c44c1895512f203144bb88138e3225a42c9896d07ce204a4bcc96913062554218859314f625dc1f4871912da204e02b848507ba25c424d8fb689930d2c498851926ce255421885a5029e05442c988c1147e03e407b91931256204c2648a0d0e621d84392897311c2166c00a83fd234a150c3bc83970ff91326218895526ce05440a7834b1262230407c91931256204c07b8519130616942c988e112d214044bc89870e621d843928559099125e62a6872b14960eac87b8b669027260c2a687b90f861d444c38a4b0c76204a4b7c34b1e5525ae0a781552569257638c841292b30e648d348139026000a4a5c20f1a8924f60ac8e46925b04fc2184923872e1ed21e2c73d02a205541e280df0669243e3bc93108d1f053c0aa868f1ad510c64bd84310a22027c8004431886225ea3fbc7f71e0e3512409c153029e05543e2443182a6053c08485a70aae14442d085930aea10c4822468f829e0554163c2c71551169e48780028b47048c1cf459f8b42054c0a785930ca6243a2ccc58b22dd164600b914e884f005ca0943d99de23acc1098f6887af005ca0643d583de41ac0f340c9884e204a00dc4852199005e34783d7019215941ea859f0b46006c2d385990b22005c4c0897d12de256490c83d91246487474a82c920f625e44b592032092104c05a82f505c243749728df087b316642d385a30d1e16442cf83d7130248644b7897d0a0645dc45c85870c022fd44ac8985127a42dc1ec89788f8b2a1c6df82e11f591a3e1eb80c909321a3c3e2857a87af032424b892d07ae032497d898f132a486c4be492d92fa2dd41eb80c925f6252c4c78995093615941ea8923243a3a541e8895d12de480c2428fa1074e24b25bad0fd12d52dce280917492cb101466143d9819215941ea83d912821c3c3c6876d0ee22e1c08a896496e308846f4485f9baa379c1708d34885310a442f8ea504323c7a5b7c12f244d2a663bc81150ace2a641c083bd06f52db62ac82bb14992da62ac88ad8a164082454c4a126751e96183926a872313ec2a483908a4b1dcc395852488a30adc067810d026211444544525819e043445687a488bb)) (q (ReplayFast.packedGroup 6 0x2d4c5a387190f720dcc5a68b3508262ca4032851921ba2a140808a5f0ea21d6c0018651227a49fc0ac90cb1c890dce5738011128e1ee4084855727a622545aa8b53168e1c642d48afd06e60eac8688115122204ac30080b528b6413459445a99ffa16a41a04947943e034e28c80d290873c546b182f51bbd034e7f980d3108600442dc48958212491c74a88951fd524c600589310422083c5d7493197e208545d1492d9ce632bc7b68f7106ea3dca495c2191d35248e49589231e2d24ae108821f1da1248e10c8e9e92431ed47cc491b824a3baa486cf851c26087477b46c1a64e1b0215cc489057123f610581cf0de923ce319853291df1cd406d8332802f005c93448df802e2db244dc017285d225e00b8b64912b005c53e4089802e0222333c0170ccd216600b927c87ef005c1fb4857802e45ea22dc01708b520f600b8858827b005c09e4819802e42f2409c01723fd201e00b88f28e1b005c3864805802e396a3ffc01722a11f6e00b90c08f9b005ca2f4797802e50223c8c01710091e0e00b942289ab005c26a4767802e35ea39bc01727a91cb600b93e88e2f005ca374605802e1812389c01713f51aee00b91528d5f005c95c46a5802e428a347c0172109036e00b80da8cc7005c3cb411b802e046a326c017210d037600b80dc8c7b005c3ed461d802e40ba2dcc01721b1030600b80c08adb005c2b645a9802e26d22d2c0171951168600b86628577005c15d438f802e0e3a2cdc0170e6d160600b88de8af3005c8054541802e404a299c0170b51007600b801c8a3f220c5ef4321887e0c841ee864520c5136e049890c899b0e3457344c986c20d7c54d419984421324655819918f913260d8819b1cdd12ce2598e3b042a3b42259c2210432372a247c48f1c2a15e477c448f891e086c1108f16891f38ec10f8de08877084462d443196fa3cca1e2ce1b1c8a087c6f343c19dd237621cdc1090f950ce67a28339067e27121c9c01710310e1e1c68a608707171c9ae435d86ba2eac60982df17f90d761ae8aef17810d7616882eb18050d6e28c876684bf44dc1db82c9070507d60ca87a325ee06320d5c4df09de1d920adc2a5175a2eac04d809f012231847018cf102b646140d582091c12381c1bd858d10e2058470041ab8dd21b9c5008e031c1a33c42b787b902b64614704845308ee01bc152936f08e210b459e415b80060a9c1528dc10356383412f824903ea09047048daf0dae1b448ef88951c0a381c630821902b6103c6fe81090ade2c5c814866a84bf06ac706806f0ade0d6c704845304bd0d6e6e08003054e0a9434c86d70da238147038219013637f46308109081e0d6c0ad8acc84bf06ac706856f1b821a64704825f0dc638147fb88e3112e123c1ff840513fa380212fce090356370403682a7054a11dc70386f30f9a026c6d78c6104be0d720d5cdc100da1b6c1c38e0911c6114c124809b0fe206ac63043878dda1b6c7028bcd1c110d765d686e30dae47f45288e071c12010c4388e0112061cd4299425f813e380c0ad86ed0dc644941ae8e0682b7027c04d843502d60e1c048809f013638145d58bad1c0633c428a8439214a056c053825f04c649046ff8e09025e114c3528a28870f027c04d843502d62eb45d582a50a2a056e0ad843886bb0d74048905919e2382c1c385c307261bb436b8e0d257638242b7878312910e4e00b8cf1175a2eac0a886af04be098c06e8dff25763824097869f08a628a21c3c09120b233c404d8c611c0221c470486d725c50d760018091013623c41ae8c6117562eb467885c1070e38044388e090dae098c3574387812223c4678809b18c2404407f8d3901d2277c37686d71c1a4aec704856f08a6278a1aec09f086a17341ae83871b82095c1048595031e0fd4a034387813e10d42e6835d000608646fe809119e231848048123072e34e41a7929701d204ec28489df1c1210e415283f523950d760df816c86b7381c6e08daf1c0a31842dc8cf086b344dc1af900c86ab005c008940c8677005c8fa864d0b42189c85e40a186aa0282185d2230ec506ce2ce81b285a70c2c1698f2905c23d9a169c30b05da0b4c7a1430b9b4235d416a8d80859f17645b742b9941204fc4df42ad95fa190c3208b0283ef0bb47d6417d85d60bd46c04145963e2c643208b1a81e303c416e82e9233e085c75340f1973e085c6a982d11aa103363aa8b7c81532ed45db8544814328b43218a2680af21a41d840199aaa085c69f4015802e506c008c15502a610c42b58955130602844958011141a0e0c2c0838912450046218895500ae2484050892b002a4ff400880f1101a140c4c1801912da02a44b18389100e25fc2a080cd12e102a60a98155076e0e0c4ad898701524342078c983113623fc85b89770a1629342ac812b0e1e0e144a2839702fa261a008c01501424ff4495843100ae2484281898312aa02d400880d912e2033445b8a4112d903365488857101a03344ad833b015243444c38581291e0e24156894706ba0c341208358819b1cd41e280df07820edc4c39305128e4b044ac4011930625fc06688b711762034008895b0e6a0f1406f83c1076e261c9829273128e4b041cc91a712e100463ff8503002203c2066c97f0a060332008c0a90a061534008890910da03368bb896c81530e64894894707360ea41674011901a) (q (ReplayFast.packedGroup 6 0xfac104837b0b1a2f0c1828ba287ef469429f87c30cfe0fda210d1a50a7e1f0c33f849b07ef43c491b842107ed1bfe25086fe8c5f1ddc3174b678a0240d2477cecb11dd0e463e0839094f7142c53d47bd8f7a2d9a130c1a304c1149e1a48526840f081c2d34b039bf22c0a450c02311411cee23c873a95174b7c5ed494f8e162a2a479c15116e91c260a988f286370c6c38442bf876a4bf42a0837d10520afc299491d80b215e42d0812a82ab055438385328b7316e4a104857832a2472401c011129d15862b0880287ef0fdc42b4527839a149a5b2c3dd16c92f561e890be97a73a2462e4bcd80162f34108821917ed2f365f8821318452df65be8c929797011c00e45db8bb62f2c6e082211d5d2f2e10a82191c0d2a2e1bb8a8a97932f0c5d18bbb043e2eba5e1cbc3043608845fb4bc3984608745f84bb79d1e002c6118217175d2ea65d48f10973f2edc5e18b9f18b92f0e10e821f18c52ede64c8c6b043632da5d4c2211bbd2e7e1108c8e970b086c7144b7d843631925bdc21b1c4d256e182907112b51896312806d25d12dd601f801c96df3cd405b8f3e96db138c99c49dd8dfa277437a48f38bc223ca5b2c4791f712d7e39a835a88bf117c3184b5d8c0614ca027c0ef009d0bae1b68f5485a32d7417582d118092d765e182d517512d6e60a82df17592c7e2d187fa96370e5c1b6811e9633326c614940a8c5f159c31790d6962f4d0c8a2899696072c0c35686b91fb52c0e7e686a11f9d2bbe206915894df0d6464d4a6d86960d6a4c5c76313161d82035c3ff00d526a6064838514ce29b4537928513510ea657f8b5702e60ea47414acd8192042419f8f3e81e703cc4804aa9832a1e8c46080f906992a9e0e680a4807701ac8cc803a944707ac4608f2c94272bfc5098afa940b28743de8a2290bf217c5028d5d05be359a502c2dd1db928065028a00953b47446194a9b9c82367417a8fd89523374c6ad82f51db50b2e4cd913705960b22439cc750e0e21cc4cd8136950b0c5c0c54a7d9bd235a417a8f2294e303246038bc505be311a526c487164d28f62d093fb0f2d28b63e08b0e88c315942304a2998122f1c16f8c48944f0d7c1e64a25944a34fc71b82ed1c0528965128d9705d635fa512c2e905ea3d82507c8b5207924ae4958a1e94131d443ab9040938b0c741a6473d8e7a0cd23fbc7f71bf627147a34a05940a388c1708dee940b0bd416e8f38940335bc69e82df1b21025e3fa8097118127fe7d98e2505ea364a4fdc9c11c6e37cc1708d3e938327047a082dd1b2d278e71c8fd105ea36624e2c2f51af1270616f82f51ae1166e2cd93588b7702042dd49b5821229724cfc109137e27044cf847d1369270693a8483165d26fe5a69275166926d60848b3c933f0424599499586ca426a4c7c2a70b6d25ee0848643814224ac321891284b7096c12c938a92ef36e469882e11b5924ae5a6813f13a5244e9798b3287371b7c1cd4331a69e0cc243dc8550b92194a419c0650a3212541f88a4908661d6c02f47dd8a160aec52647cf81360e4e1c981008f271cc480c466185060d8414345e3854a126c34190570df61be43158a0e829b1f0c9b887310ace146400890bb0bc6035c1a48a451ff219d4834814d14090abe2a882ae819303243c94609824635a2213c1231b4503260648887140d03261c2813f13762ba4001854d01922baca12876f12ee2b644bd87ce81930e5c5748003027e26ec15b80c907721822064c731002241a4571941d20321f0c32b8ae701920a4c2138a4681932b9c27d80c915d118261cb800315d20ef455987dd15ce24ac0018641002241a457184fb070a20cc3308ae115be45dc24488b9117a182447590671dd920ce27d80c981922b7a3eec397077a2acc56c93c70a321f0c9b891a5148e51545708173051a01c468280911cc10ade398813f13761ee43e0856f228a40a4a0e937f15ce2acc56c83990cae19fc9b880cf15c2291c03889ff10660adc3ee914c8f3f04fc83489ba879704fc4dd854909f6129c575812d0ab6004424d86d515660f3c1958ad90e560f2ca13879e87971cac06789110796244a195c51906920d047fe924d017e0caa36ac2a524ae415c02c92af06821b523dfc7bf090645a443d48119022410a185c8f10615261621f894d0c7629e2059c0b3003926064068773259a4144559924115b125f627d85031381097e1df825e92f724442c393490c8a2b7a4bcc3bf0e62406485787c304bf44a489f8bb104bd25de1a4835492e704fc4dd497195ca25be4dd813f140d24ae1478ab2827b04f44958f0304223b12495c21f125504f67b98eb504263bca08cc00f023204f212fc08304bd25b680791f9208525ae5128b5b0d662d724b1c6170ded256e2e286f692b31b8c373876291571ed461648a18b62103447648878246004444d8359072d1e4e0848ae48a4b4ebc8ae43af8ad60eba1e5c8ab07da1492043c111170a3fcc89983cb010e16821d7cb4d075e13365a68511200211dc24c8b55166a2cfc21f8b530ede2cd42a9800324fe49dc4438907099a1e4a1b9c3731525136e450857b09ca136a12fd0b104bd25563da8ec2912b1ee444a49498f7250649a14895a0524d0a449c54510aa11022d4c01120d22b9c5a98b470e320dcc5a684fb0f722cd42098b290b5202d4449907b0c02267c59f45a995ce) (ReplayFast.packedGroup 6 0x317a16bc2d7194a0bc464f42d785ae0b7c65d42a3829e054c2d3417ba5a21512043c10906aa155c29e83550692021c9e9817b079a19641a593d102120d0c151800282f70d540088a930e920dcc0bd93d10aae158c20080930a7e09ac1018415253a0dc229fc3550aae042429ed02327a2144e1a590430ca2027c2d34401a7a6144c9e8817b06aa0d245498749022a20942ab8109012603d400890230ac61002151c09f20864602043c355069200440bd93d30aae042415180868803168429e853b268e100229ec4f907f201141fd9015013e0a1a0bdc17b00050dce28985570212158c07c853d025505ee2ab902306e62a4c084865124922e440bd834b0eb60aa4821848f173e14fc0dd8a7482f70044289856301fe05ec51e4b918e9243225b3c1c30c4524364868ba9043e086c7194b59a8c214ca583c57902552ab60648109168a42dc4e84aa18f864f0a044c089247529061de92a0856f0adc49b82190442373a518c2c7003d0a2618a831705110e860ac8916842b2ab41d08221042a322a0d3c1a728751e6e3cd8b5693331ca4550801e930322ac5e282211885255e614811d06f90dd63da83748173255c2d680b9074122ce4b88375044233846978e931fae22cc7df43759f32279c7c08e8106ea32f24b8ce411c5e36ec63783751c8d25be458801e92af088410a8157021a06d464540b9835202e249bc937056d254e7a48f59044237fa48bce411b7606a463748d98212284a404c76110121d8a2d6cdb71c7606a4635439d8b6216bc2d68fbc828b074c0f085d281430514156839d014122ee04f857a91630e3499942c7858e35aa400c1d3100122be4578b9705de2e9a457c2d905ae2e4243acb2b07122c1a103c843040d1c362f087310fb6160438648438c66189c2d342af8e320aba407c6451f3100d601a801c8a7b14f401b85788497092c25590ca8497139c26e824b086e186c9d3424b89ce13748fd824a9003075c3b447d9978a2f1c2a2479f975a2eac2a2472985ce02b438bc7fb003d1c563da8f9e8e2310d4908888d07ea193221dcbd3043610ea212c4250f991b5671b8843041e3b3a332cd77003d15866a180e918d910ee21d8c5c8ab734d41088d328a2f359c1078d5889b31d7c27c8319101d0b9e173801e89af3ac45f38e0a88a31e447f3442b9fca0822214ce3104423f0a20ac4eb09ce12c45e543ed89c2139402343579e9a3d7c1108e0280df01bc518432b86ae2664110832a879723641e58219044237221e5cecd042a38ca00cc0191b290e8662d821918d50cae5ac8356856f3b4c7ca82151c8504c6684821904423742086c4b310e9042e1c6801e817308646d4409788522462037c06f04320854710406f9b8a0884762401f95d201bc503801f0f720324216942b15ca1ed428b942480df4dd4572801f002201bc570849b07ee509a037d37515ca007c3dc801115d2509456f813f137641a4571809721e6216456d842b15b9007e574810d003e2bac3e38ae500de2b8c04b8ade80df007c57587c715ca032400888970795007e008937515ca0cac503801f0f3e2b8a00fc76f021a2acc9ba8ae50656281c1d68adf27b62b842b2801107422b6439a801f0a2a185485283f100ba036c72f801c803f1dbc9ba8ae50656281c15b8adf07422b6427d810d15660eb49ed8ae112ae254c34c801115ba3bb45b984852092104c45b88bb0f7a02d438a87111002203482f84d909ae1ca43d08b67082a195c332801f0ac222bc458806f00961f64098810b01710e8627d84a7021a2acc1d6854d0ede1cac09f90d520a626ec1f6848522e22b72195c2b7021a2acc1db80d915b22b8481d8ade856f0adc9ba8ae4856f2b6c0868ab3056e281c1d0832b15d61f0c09f89bb0a3205349b88ad90792291c0b98c308657114457184fb0655114656d82b700220f2e834896e8657043456d82b70f320f3c50384a70a9204fc4dd83cb06562b842288ad8856f0324008889728560364571897d15be2b8415b8a4115d6260445b410da6ea2b94008810d15b2156c8489225140e2bac56f813f07561cac4dd906910b22b742c284850f7a2ba22adc10d15b24dd457282a50192004456d855b1376140c36a8a07112e16ec9c4912915a211dc5758399220d1b562ad89bb26ea4c622adcadb021a2b649ba8ae5002250ac83486d5140e2b8c57084a709f615242288aeb0d021e0c3e193570e6e1c149a6912688a30e742ad872b20a244ac2288916821b4dd457280110f2a49045758a070e2e2b6c3b9810d12e241a436a8ae315c2129c27d938515bd25c6920937512e11c5e9208a0726ea2b94064801112e63ff41a0891d00b202fc2988716885341c42144b7595721bd229fc5a717f214fa3c0d2cf22c2169a2b0c11511920fe427a93250039025e04b80c9056e1ed428bc9bb15d204fc503908915b60e2c00142b793762ba427d801108422b8452088b90b0e04fc503908915b6446c00140978ace2acc008942b0a2e281c15b85190e6205343e1842126e22b643998ae1148e05cc038847b1d16341439680990ec223c404b42b78a2e2acc06487b515d250ac503854f094e00443c0814d08422b645708071087e158456d82b70005145e5748ae7285613ec55980110f8218fc8bb88b71172222c28f8a0715ba443428b8ae11066125482090a68eef24c48388bcc8a7f)))) (q (q (ReplayFast.packedGroup 6 0xd7c97682d3110e0d84153809b022a024437882af002205b4064875101e22dac0ad83390e9e036c9928e57082748ec3bd431181924a543a882e085a70324821830703a6263c16942f9a5da048c1cb835f01920aa44c782f9060e074c16942f98246263c976839706be0324155875125290abe08487ab0db61f2a155c0c90246263c170424586b2226a11fc0c328d5088e09183e7244103ee4d789ad135612dc4d840cf872e004483480cf02da032408487b90006088c2a682450f9616a43bc864105560abc2d4864102121f2c2a6816d01921ee4598865101f6161459291771172161c3c7870f047e1a1452d40fb8e62019417c94292086296c0ac829301f6378c92e85ac85f303d489e901121250abe398851921ba296c3288159052648e45928065020244f40b58de30b5a497415442ab81924d4c484886d219e4c5c524899e848b088c001801120d214642dc80cf02da03241c287b90f8609141578719055625149418b38855f153400885b901921ee45a58a1b15f2292c3228b308557242445188ff101a1c64885932f016a0d0447091ed05562e0c596841316710aae579841315e9088e00890690a3216e406780c902120e143dc8a1d168a088c5a882af11fe20345c1824515f5088e0678311022a000c0b680c902120e143dc87c3169a19043c78905120e211c4168483212608fc19b89b502b20a4c17c8223055607cc23482a90ca23c72241c7b90192033c1888109169a1e3c48488a30c8200448348b450aa205b43a8852100f60c1c24180b515da12f459383db00ca48aa241c0c906822c6494a431181920424387871909f9033e2418b5702121f2c09180d314422d3c008816d01921ee4470906906822cac5a48aff0756033c3958b37082641245b98fe30621120e0848b4f02da1f0c2d489e10906122c5a08a49165527863dc801120d22d240848b4f219e22e4415812321ba29843e185a901920e14001927f13c12a4e1a48b5e95072eec1098ba294db2ec437b4a09891229324a8c06320850e6e023924f20360fe43bd41bda01a226a07dcc6b1c762eec5de81950b5a06f470380fb014908fe0318b9114d902666db823f1c7616b41cd82cf013233e241dcd2d059e3a42170c2e110763d0c16e8da090770bd416f8d7485c339146a082e11bed0526017840d00462284028828f02921f7a2b9ccab19be0bb462a439b98d638cc6db883b1a810cc60ac81e3936a31144f7416d8e9a41ac091816d01921d6c1cf416d800605b43ad87470eb21d341cb836506be1e4c432857302da0e5c1af87c30f261d6c3a3833104be078a198d3c709d64d1c198895106cf072c15441e38e9a1d6c0b687c3072e04241af879310ca04a414586570f7203241c285f506ce0aa40f1927f024603fc49586c511d220ac113817d1ece0ba46d0436782da0e5c1af8367072e1e9c3c9416d821228241cd874d02120e5c1b280030f961d6c305861702da07da2b9c57303ed29d6009937d001d282637687ca83ef032409181f692af377471582131b8d07de4c681f7150d0b461688b5b17fd254e78f8f011bd208840014939803e2b9a479c25d1f5d23be06291928d871dbc31f86c28e7b09cc461471b819204243e593430fed19b6434807a8c5f15143ec82f5173117966c1893887870f0c3a891450bca0d2c091811d024a49843178307251a0ec42d345e585420f0e3ab801111e24a8c3a287510eaa0f0c15287b10bca19b407c80f5018a02fca4385a10e360fe404f82e31506001434e8a5524ce10347e4466d8ea20f0c2f2914517021d14008834d289a0cd21e1c751228a2e044788123002223bc1a6944d078619b42e385a704de1cf2477c0c50ea24514478812311de14c429d85430e0a4d3494685a691df4d5c4778a090b4d1cf606d873c91df1d444f6827321ad1f361528b74866b036c19a477b82121982142c0bd0646045423b830f002204a4838812322c21f3400e82850ef612c42a284f506d220123e6c2a500220324493807d014647bc01c80590d961b3413f87cd076a0d3446a477b88ee0c3c8b0812302520c8c08a90910022042400e84b1050a15142a08369100a496c27292cb0cc10a16008830f22c2048c05e832309be13c42778805050a1b348ca8ab8850b0da408a81291cda0d7c1b282a5212200440848281050a1dec58e8181011e12c42b6854509da24a4330c8c511c90c3e15280110d064bec04284f507f2198405e8805061e4c22472c913142d1f96277919483eb000c191865122fa048c1ab81f50fca1b2c3b147e581922b5c1cb88d5073e04540088109113a1dec79682c502b20a3411d8dd705da34d20fac39722fa0324091839f06ae23540088591022a0c8c32886df0d9a1dec41281f507ae1f92412c6510dca1b3436f839706d204a408a8011057a007448088ef008a39b4479847322c11f961cb80c911aa0ce455b87c305311dee1408285163a4bd405793248bb7042402b85671e590d5e064855506860d941cf41999c0e20942ed91851eca0244688809f06ae114c04d8cab02a63d446088c0f1c0e20f40cc820504120dec154858d0b2a187c2ac81250d3228c4173887d21f61dea0ccc5db04b2095c4a981990fc92096091809b251203fc987453f82b2056a29ec3d112ad100621f865d08fa23947c44373808a010ca3292a685af0b5c6318c6d05b6) (ReplayFast.packedGroup 6 0x824047815301c6036c1da847512760afa071c32f0412003c848801901362f245fc809d070a0454848809d011e026c0a980190e921d743ad803720020074071812b03da09cc66a82c3015e468c29941ed8b360c02071c11502a6049448d80e306e21c4c0f6928f06990e1608a801917922fe429787810256038c3a4875d0eb641f42ba84f90f96119437b432f870a18dc31a801901362f245fc809d011e246c197834c870b0e1410186330032026c5e48bf9013a4b641bd85570f961d6c37b43858c6618dc31a85950032026c5e48bf9013a023c1028385050e0734311831707350e16102863301360274047826b070a0f1c3e192a30eb625ac495432f8c6618dc0a986bb03ca04ac37b832e870b18cc31b86350032026c5e48bf9013a0e1418a839b923600643a8875b1aee25ac49c438582a626241e64357825e287a03bc5771729002603b800900f10cce1c68938865f155c04e8067121a11c4171432994da028a157c5190f2d0a16157828486230844645430f85f2248c10f82190d623a7217cc2f90d722bc217ccf830d663bda169cefb1f1a34641308e7a85a33bec7c686a71f290a1676082851e390abe760821f04223b52142c2191d45069e01881a684771d6427c42258d621afc77d416d992204ac0568ea880bb017495240cf8ef23d5202ec3c50442087477f40198006033c44381f5055e02f4838805d003205b411287510b8e4d340f880670445089644380cf055e194409186cd05a21f0c3dc80c901524a0c483882d0dca18ec094839700ba00641c284cb242244641698347047607cc4ca83eb044a2704187877a8477032483881090daa0a141e8823b16090b4e15786510dca0c8c8388123072e017400c816d019207a40f888d5073e20941ab8a25050a4e92168c70f059f51ac11342af8246042444380cf01920abc387946b03ed0abe08480cf110e46b43dc816d0032017414c812902460abc456806718f21d440f842af8192042405492831212228c4368553155a0abc5468477091224ac37b82cf164a13fc4e442cfa23227ac94b820b1f590a6608480a90246032480783070f4a089c8d686452506154c6d0890910da228c55682af151a11dc8898269964a02dc4e44227819204240fbd1ad0e3205f60be8a1a83db15042f5948681f71594231405d824601740678751110e078c084801902da03240548003060e056460691ad00ae191407d405da8d6033c4438109015203240f1800302b2017482181ed0ca21b9436081f503ee05f406487191a8638dc05b92ef013107de0648a1b13421c6405b8d4283eb04248d641ed819e221c08480a90192078c001815901e203ee00c80cf02da378c1888e3b0372068c703871f1b6d03c632291ac81530424472405da086000c067816d110e006407d80f10eba1d241a68397022a03240f181590022048c06d80a9264a28fc460801d013a00dc02e8bb50a7244ec3bd40f180060e5c07881f503ed05f68d08b4481f70064067888703c61d440b688f116fe1e8c064817d137226843a7874100060e5c0ac828d01f62e8c19c837310ae472c19492d91bb60eb44eb417d819e1d4444381e302120064064833f03da05f456141ed83c6032419f813f140605f600180fb81920c1c83040f181920d94168822681532a140648b931db2029204cc10913a100660018123025209a40b680cf110e0e5c07880990dce1bc40be80fb0f861d3c3a082cf0a420a948218011019200640ad853f0332085c104800b17b23ab414c80db22b50066134816d019e221c1cb80f101321b9c36d86f102fa03ec3e1874f0e820b3c29082a52086045406483390e7207b4392858b0b9a0b4c199832f10c61f548ee8369008a11cc21a84410ef602a4174801885a7033c0be80c90672004406d42cf8e460b3a0f6c1ed22c90b3e2ac84ab054a410c08a80110192026c11194071cae13d4276932506f60ce40ad853f0332085c14c8eac84d303c404c82a50de205f407d816d019e410c1cb812301920e7c51280910db6221c3e18269067214fc14c8ab684d3004448082bd0a2a104a113c0c906da0d949b7839f06ba047a07dc17d20861ee40b680cf110e026415286e70db61bc40be834d0ea21f0c3ae80fa83db13ac278837a81f70e5c08a801101920e1409180910136036ca3593252476395c3bd89fb0bde0d945428d23003226a407480fa82fb0a9c04cc0f1072e0a2c06780c902120e143dc87cb0f26195c13482a90ca2048c04f809b131e02640ab830703a625b411392890ae620ac4e988e90d8a1b1c20789d90912276a04cc26905520be4091898f0136024409481090f960e5c0788115148606543c98651110e033c0b680c903da02640e38573059e05f47108cf91c0e04bc169417d82fa0ba47b342cf9b4205f46a040998736026417a8d4b1aae366c6c782cf19d1026671080991b990e6e7d58fd510763b520f6c1090f96159c1cb8115002205b43a881ed0bda1f749ae85990736004c15e8ff4873700443578c9a85f304241cb87cb01e246143c942d381de2682157c571219e140c8d089a284d304243e5839701e21e4c398877924ba0454008812904d2026c20a87a681e30e5c08480f10f960ef417c40f1872e0d7c09192ed05a6221c067801101921bc41538091013603c41cf89fb069a271406d839b100903c609180cf072e)) (q (ReplayFast.packedGroup 6 0x88a126c123060e0bac1cb816f06ca0d8409bc01913da0ea2093c159067e1e7a08fc0110032160c2858b58802b0d941b080190212507408f80150ec604dc126812726861cd40d586f50ec2082c5b6424d8032047c1b2846283570d1c04a41378ca218b41048015023e00641b280c9025204dc3b08735024e107a09bc01909ba137c2f18990802b0d941b6857f0022005431685bf16ba1fe200ac11f000608b41b280c90212168c00a812305c20edc0fa864511c9047e8358019023e45241b58361026d047e1b2836d0afe06ac00880190c5a172c8be903907d618e46be811e835710ac1b0800300320d941b6857f283a080c821900f12820064545822d002204243318123053207d41138a051e7e4a6c3228912824f0db41b5836506c2004400c80c9021215fc1e2824d002a182c30181ab06ba0e7c0938812849b04241b08019078a0d941b6857f045a00443b18d7d069a124c27488c306c2000c008836506da15fc08483c5003235f41168763069a124c274936f1112507450980c9041218b437a81c7049a13dc2778b1b05c2191c7f3864503e90936084836100325074162936f06ca03243b084f309be145458d8a0105be0fa44998309049a3cf2274c203023d124e0848361003250741e2822d06da0dac06485eb0bde0a9409186f50df651ac79a81291e7e166c05b87610fca13a42a28991087a124c2bb866a8bdf163410445eb8b5616342c580191afa0d8408483c5283a17ac15286dd1abe1a5a2f5c3611762082c08483c50d320064a0e8a13045a0d94064812328d6280442f82df1e6a0c2479f80b71ae6059c673459b819204241b08019283a51ac79a822d1e7e02dc1e2836d06d61454736866b087a15dc34186308aef006408486f50df618ec23b894d0c8d047e55c880722c614ca00ac57706da0d9400c80c914e21fdc514801526de047a00ac36d06ca0064101822d0afe1d7c3a580148aef0d8400c8109045a50749a293428ae70064064881726ba2b5a2b8c4ed0bd60aea2a8cda31b4a1a6c6ce45418ac6409c3c585748a3b3e1c1108e348a070e345a944ff8e0e1d5451844fd85e613c61c68b41166e29e459544eb871a2d2225ec68f160d05be2e3816e8907127c1f344758646194c2c086750f5d11a6152839913f21de44d941d783ae50ca232d4030175118e064841f82461fda209c50b0fe5091e495856f149909061cb8095845a025412082468663006406483311c8d091e0018109112a0edc00c80c92086078c4bd893c84830254328415b803203240f1822702b2393204ac0190e6a08b404a830b02b61b8c4ac876909be015a0adc003076e006481480c90662056c120824382122b34796409580060edc39a822d003203240f18159208602545e382410dc6015c27982271c99090600c81f500060d8c7234095854a410c0648003045a0edc0f1815903ea045400c9029021202541b6936f0f5a02a43228bbd1776047c5c38b6f1a81025608482a5003240a416290430192000c11683b703c6056412086e30da21ba404a841317422efc1238243176627145ce4095845a042428a850b0eae19ac1138dd11c7e392471b840f049231b404a8cfa8827006439a80570ec1090608482a5003240a416290430192000c11683b703c605640fa873504820d8e32280a884830a946e68bbd177609043af86d7014a390c1218db684832eec5de822d03c60d8c3ab80a51b6e16b4120809519f10d8e116801909e6089c722422d86c6006411693ff002241a2116c22d08260d8c9d0801906be507420f85192742000c64d88f101a20d7c1b28c290e0e004400c80c9021241a49ae934d0202170404d809d15461bf4909934302b22f8a20fc22d06c6107c9d08c2914dd107e1b1801911de4ffa1e3c09d07250ea600c80c9021249fc9a1851c86c70d8c1cb85190022048c08a810124b6035400e436380220e5c02c811b02460f1a005c0c90016048c54382dd15050c861da872e85bf25dc16f82f505ba399a16fcd4d05be351a116c4132086048c001851900220064064822d06421354820927f05c10c8628c822d000603241cf80190fee3fe420981090e363cb40ac8b931db20c8415280a5058a107c4bb4321845a03241cb80030212104c00c87f71e5a056476c8b93022a191c9238f350e36146400886671ff2217c42c828d0cd60b142f188c5064228041b083630f8a04a4449432191b2153c0648109127e207c2328719064108b628c801908260e5c001835f283a319c231900506ca491c7fc80c9021208b4796815908d203240848f2d02b2191c4ba83e51266255c71582a50c8a062c1d482c488d3042479a80c9242225d44998e1f1c5a1c6446c846596ae0eac510422da48e004400c80c90212119405e82c9002606442b68975013629f4047809d045a09fc58289e288cb032400c8a9100222f443e78a7c88c7006406481092686194493f8e471fba0bd46d1441f82e62362209c12321b90f1e92d801c878b4d0c197c3c5065e000a1e2c7b9283a0e5a1cdcae90f822b921c5c38914590e165888b53071224e2197d2a30f6a1ee4a0e830191622b6c1c58ae883db07b46608fa1081a3e920f6c1ed197e103c7d141ed880e2592071d2df0136054c00c8bf91792038c3a487510eba1d6c2e980370c9a0f94033841f01b60d32071c01901362f245fc800f022a) (q (ReplayFast.packedGroup 6 0x2c03d80110032042400d85c7076202f41919343084a06ca00dc01501d6026c543811f025200d43ab822d001601ec0088019019202744c4806728ea02a481083e512f60264134801b26d9047e075809b006a1d54116801100320324084809d1312047c37e82e112f64a64495411f8032194419283b0813303240848099016e2d1201ac03500220424116946b131205f40648719045a07d201ac0eb023e04441cb801100320edc1ac82eb006a07948a48134823f026c03d8015019204240018fad023e056c093808f013a1b54090856f00c6019c04c89fd025202dc2678b4482b700547d6811f00f603240ef809d13f615bc0ad41df80f6032408480b70252027426589fb0ade2d12093c00b01d60c54513412180f6032408482e102b238dc7118ad519f5002e091807b065e419400a8127039a04840948003150e0064075807b278e435c11685670022032408487c51b7e1d5c3aa800b05ba15144ee863108be1a2c34388df252e0e5c4cb864912ae506480f828f125507361cb856700ae006439893c721ae219408a8761025239b432891a50c61049e09380eb03570e5c0ccc1ab054e0baa093c07b065e00649e387b10552049c1cb865106be0aaa093c0eb000601ec1978019278e1ec415481e103be435c3b5822d0ace1d5c1cb825f024601ec0848397022a192449581f50f8219043368011013e04a404884150a8a18c485282471fd640845058fb481d7000c1cb822d01d5047e28b8d4281d7047c03d801501920424093898d0246132454380eb065e3cfa093c07b0032032408481150252066426f856709de14d429b93431e7e1da43b281270c2e176a0ccc123023e04a403d8015003203240cc80570996135c43f80951a72506412641998246066402b807b0032032408488d515120f120ccc07b0032032412190290671047e443822d023e048c03d80c903ea027c04d80a90c8a4a248cd856f0131047e03d80190212047c9a188370675047e1538019106e066406486510dc61b4429f85df023d0666064822d04820ce20adc1090531047e03d81091e590256387822d059d01ee1cb8123012a01ec0018115002a00646ad8b991736351410b8da302522154329801900f6000c00a8d5b012a351409482171b4608b4064858f0b8e4a2c6d387f715ae0b2c1134095812a01ec00c8123208641c44c78da2812b048c04a807b0006005400c8d5b146a35a204ac07b0006005400c81231ab6252c6b4407b8006078c0ad852100f60c1c1d8820e80f7078c0ad80b5045a000c00a8019019201ec478809505d60ce440b8e0d1d660e0c10b819880f7078c0ad8521045a047c008801902120a9c03d9297013e02444c78fcd191a20f46708fbf015224ac07484890ab9056e05a8011048a0064001815b03c608b40fa822706c63f720adc12903c602d41168003022a004400c80c920e248443fb81cd15ae0da407482230c5602f432883230a660b2c34c85bf044e056c54d8fc1032a2bba0f1c0b528d602d40018307045a004400c80c92442096c1af859105be07d47f58f63015218540f186450ca224f216fc01104b60d7c2c892210ab212ac1168115023e0b7c43d89fd0ca213b4250888c85bf000c1838559022a0d3c08f80150022006410781f5013e02447f580a9280e19142b88ce11dae3f34697813b1fb5096e910850b00060c1c2ac84ab022a047c00880190192205c955875510f6083c7f581ab013e0bac030940709ea2012111c0190192096c2a2862f188d073608f8019019231bc62b82f519c5047e001831905be0c640e680190192048c56b88170b8e047c9ae865109de20841114319839a005400c800303aa41c41ec800320e20754183831901920bb419a833103aa006430443358192000c83881d5060e0c641768019084d0cc6064800320e20754183831905da005400c82130246356a08fc8690b8e047c3364319802a006476d8fdd04263c8a16fc09b041f005400c8be305be2f920e6d2df0246005400c80c90632026c0e692ab0006015c5f18dbf05ba2a1a0e6c22d06321c1c4cd88730136023c96f80030662083c0e6871e8663005400c8bfb1d4a015c16f420f802a09fc00c8ee1066208e41078d0a8633000c00c80c902464b7c00a8a91024208b404e808f0136278c53e820f1c9a33f418c834d039a07946dd8a9b0b5e1afc0b343198192006453e87f706320c5c18a813513fe0cc600a801904fe08e467e411f823e4d72175c22d06990b8611681e285bf005400c8be317a23fa214cc22d13a10976084892a847308e40b7c12f140504de305875526ba457a00ac00302de04dc3168397002a1eb403d425b8032032462487d905ea2e6a09bc397002a0c1c00c839706c205bc09b825d113a0a94084934304b608b40fa892b0c820a841984137860e4dbc1cb836d06d604dc5c38298826f0e5c1b0836d06ca05bc09b82998a42082209bc4ef045a00643918123026e0a9c111809513d109360648109045a2dba0b7c16f002a0e5a0b7c123072e0934183836106ca0bac0b78136849b093429083b100320bac1cb8361049a27b41168365060e0a6437a86fd1762082c89f82df0e8a0b842f4834c85c30d841b2801106690b7e116801903d22b4c0f14299845a0c1c06481090b821d5430b8573252a2e3c7968f35043a2ad479f424d849a00643918555022e) (ReplayFast.packedGroup 6 0x4702027c00b0122027c68b804f1f0500ce005906b1df20004005906b1df2002c182858d20d641c47c682131d7608241149263201e410c049809d2122345c01986410d423e3c139820b125a04bc51040338016403c7bc8cb5004600b41148f8d04263aec0ca815712720f7c7a781c1006620e414e4033801639e47bc8cb5004608a460f8c1d0fa61f8c8e7817502f200cc028804d1f1e177420580e701d209cc453892d108a0c2417b400180160c142c7858d201e41ac821830720e2053c0008f911f1a084c17c8ebb1272498c10489270252007496f8f4f05aa0bb479781271b0d0006005900f20d6410c8388001026204d47c286bf080a04e465b808f17ae0b4a09cc00b201e04c40ca81491cf607047a880ef22b104d60059071201e04c4821819520d60c3c1098eb9088604d409c8c82826b002c18285ab011e2f5c68381671ca104c60058f7b04263ada000c00b060a16ac2c6900f20d6410c838814f24c608241148927003a04a404792df17ae00047bb8f4b1a2639d435f81a68253002c0518329086a179c5d8896b1651000600583050b56163c821819520d60c1c838808f25be2f5c00082d31f09000600582f9127204a4098840508860002098c00b1d8e3452094c00b1cfe39a416a82ed1cc63524093c2bd109500062ec80010bf5048e005814f0ab21934263818107d904867b58b448133002c3da934301321de4180409981324d0c39887af0e7a0f1204cc00b26860f1409087b50246027c15481d7079602642b78785169d048e0059343078a04844cb87b5050a1e1400586490d6a4d0c93f8b53169e48542b78b13133a50648d6851307ad048600587b5077a0c0208fc00b0b82116c0aa837c8077002c04e809b023e1be400191fb0b4e45745fc8bc905461854a3a80150c161d543a9874315720f5c01d84fe823f000c3a680148233002c047809b013a47ec1518989023e1d6c1eb8118823f002c001890d0b4e15ec5a68aab023e230c0b4822904e6460450e812f162e34ba08fc00b16063c6c35489528233002c04d82a3000602748fd890d17f22f2493f874d04ee2d343e58b3313a21cc450485150eb6298c1ca844d01b6297419e8afa821b4c4c50a410b80160e3440741098016000c008861d022220f43c892b3010245746d5907111310326005812d0ad60324075c7b5019b0e348d640c9825a15ac472813f139212145b988b91106161c8d6838d0c8a3cdc99a40c38016193406192648173002c5c440a980161c5a04cc00b0261025600580b9021901ee005812a80af18543058a7b0035011e08a8204802b006c00a84231281005630b80150eb6006c47c84ab20b21d2c3af8615012a01ec04c82a50dae02440238a3b00ad0266005807b0c2e00543ad875f003612ac47c809520b2182c15185a700ba1be43c2884317621c24461870d02d209cc390918102321e6a03dc00b0c2e00543ad875f003612ac30188f9012a4164305850d08b6026403d918500ba007c1788de9043e391a04cc00b0a1a195c37c82a5040a4dbc04c8221178e04545c340958016416434c89210f6a3e2c2868e1d185e087401282a50dae026c04882091f3a32f468f861f08a621f47408a65053e4f7a00dc00b002a1d6c30a801b0dae1bbc04d8091211a025449087b5197a347c7ce8f8b10e2240c7c04095802a1d6c30b905900361b5c30a82a50dde026c048908d008e1d2c51d805700f6025404cce471fba0bc400f4095844231bc71c8cfd10e2240c717407b9c9608847ed405780164234023936f08e219ac162810b16822d3c8f0847f0a3a3f2a023c00b0a1a0adc1e5832b0f6a15bc5618b4f04924dea01ac49b0a49006e005861720b2006c33285a70c062f245fc80150eb61d2c30a803502d21be424d84d914ea0ff201ac61720b2006c30180150e961d7c3ad800b0b4e19941b782a3179201745fc801f26ea16440fb800b05460f1c37c852517623b8c051401b8016185c82c85a70c06182c22d8bc917f20a8c00a874b023a049448d837b00ee18dc15f834d289616841fc8440802b002c30b801120b20b9c39480150e8e1d643768bf91792006c005811d024a28f4754401b8c2a3f844a040158016185c82c8015041a160c39a8998802b185c82c80150033002c39482e71332518c063401580160b9c3948ff9018d002e084807b002a4d0c00181cd0036002c183900f002a01ec00c8109072e25241168b171282097414791ad044e4b8200ac00b20e2006c00580350032175437a86fd0936024c00583050b1e16342c5904303824b7c2ea801b060e01ec00a8011003245246be8047100a266c13f832f0d2d00d600c88110015006e005801900360e5c01a82a703320c2a01ac07b02124d0a00dc397003240a400d800b03a60baa00dc00b244600643d98305001700d400a800300360264091800b012a3eb2005c0150246000c00d8a870252002c075807b003204249a1824d022e1d5c810401b821201ec005822d0252000c04c8123002a006c7968057099602a412682270a2d015e32880bd0252048c0758057269a1d5c27689292041006e001801b01d603240ac80a9019a015a054c10900f6002c1168f3f02520264091801b0996089c2b040998246002c0758011037a226c3c882cb06b20b04729403581d6002c03d810903564d0a00dc123000603ac04d80350eaa))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc82185a681c7002c34c8e7b01c632dc0d98f7b230e3e340c08efb011e3b1c68c41818016060473d41b3801639ec0718cb70366026c0058f8d01c632dc77d81bd011e34620dec5b10d32059a0d9c00b1cf6038c01d8cb68303038c04d8cb681c7002c07181a1033606a477d8e1724463e32071c00b005e000434c818101c60ffc0d98f7b0e02385c7f08f8d081e16cc7c284a312421bc436c8efb1f2a08dca1d41b380161a6445084071f1a06647c241818016008c010818081c7002c01780010d3201443f488b501c63e3445082b303033dec0b58e1681c7002c0c9800b0da61bb47ca81fd1df5000600580010c2e3e32000c2a7000217d40c0809d00c61bf437b80030016210c2d3820b01c607a20c0c00b0bea06cc68c82a70002169c70b8efb054632dc0f5815b041612847ca81851ef60f9c8a0858d0c9a060410441b380160a9c00085a7011e024c19441998016128c37589208003000c00582a71df61a640cc8f8d000232dc04781c31a323b1c73d4001801606cc0008f7a8367002c0cc82a70546432c38084a10a1201843264001801606647c682a71df6000425180931242346436c81768003002c15380011df506ae1178102834f403c7bd41998016071473d91fb196e0a9c77d81950d3212347ca86d3032710b4490417980160ffc20683e71ef505de0c28f9482070a748dc810282b7002c0108f850d323e3437b840f0b6623b41058e7a804f067c181802682af189c11541358da21b9c3d7413180160c1c2e38555174a24c432986290c56246a091c613158a0a3452f40578016000c15a809b0122027c18280110ca224bc329801f054a0a9c37387110c5a18ac21683e708e202ec3da89551a3e3e742f38f8b0492114c565404780160044048883d013e0a9c1528003014a0c14216801f01e6260428680b9009e0824023936f117e2e1c379891b0a42015a079c00b0f6a0e341c38b4f166e2b1c510815901e646149b78471168201c423d8cf481e7002c2b783ca814b002c216801f000600442c680a5054a0824153809f208603cc28683cb0f6a15bc080c38d169d03ce005809b0122027c15382a50b1a082421680030da21b8c2e4871101761ed44aa8d1f1f3a179c381891e81770e341c38b4f166e2cac0ac84851c62483405d40a58016163c2c6842d000600440808097014a1ed425086050dfa172c2e49119086a25bc09880f28203048c005858d0006003c08a820921e60404216801f002218ec2e385c90b7e04d423b86cf0942024c24d861d22c204e490788f5129e0dbc5c382870016007c47a858f0b161d8c18b82c91096004c4ff819121ca1e6c0fb838d0e2904e600587b50c8e19ac1c6894116822d244c282f320b904d600585bf0b92171c31d858d0006003c10490f3085a007c37d86570d0604d43da8647071a250447d8b2b168212e45a441358016004400f81010b1a000c007820921e604542e385bf0b1e1bec5d886830146458490788f5129e2e1c09a8125123a05b209ac58d041216fc37d86830202171c00f842d13c623ec4628b210f3a2cca091c1230dfa1be401d81299762028a091c1010b1a000c007820921e6007c00884a1013a024c30e81230c1603260058229085a1a6437a820b14460e84459942d13de032452e41238c1e07c447e81ea8203002c001858d041208a4216801f0b9617142e8904325b600d437e86f508ee0274049820b02460dd4275838d09e22d3c59b8b2b16820bcc2808d0315490296005842d003e000c00880970f6a02942e585cf0b8a410c37e861d21ca03aa052c00b0006007c1c680110b4e171c2e488b116562d3c59b8129026212146d58941014a027408091ac8257002c04791970255029600585a70b8e17244a0800326ea16fc651801f0d3216ac17e8a93026a0d1c0528665062a0c5c4278eef0bb20e1c2fc87b51196246454786cd287e05dc0fc808f1ffd029600585a70b7e171c549800326ea007c05289190f6a03ac09888b0814b002c2d385c70b9225042df8a93018e427c09a83470e6a164c06d800326ea163c5d287770b1a1f0c372875d09f204e43bf8131014904e6092891b2242503c2338960814b002c2d386cd0b8e17244a085bf152604d44b381150006164c06d8735174a1ddc3ae84f90dca1ee49ba858b003e03cc45480a3014a01041fe88c1003a119c1c389f7264a246c2f380b50eda29a49a88a66826b002c2e3801f0e52031c30840f38016000c2d385bf0b8e04d454985c91282328c3bb801f011e03ac48c813901e6427c30840eb801603aa09cc00b174a169c00f86cd0eba259c553884f0272460c0ac81a3071a1164563413980160e1c0fc8a36826b002c2d385c70b92000c2c78593025225042df8ca3174a1ddc00f8999069a0404047891d0a4e03e48b38eef07a23cb414186cd12310406005851910b2169c00f81150d4a15b40808013016a2f5420b9257014611dc37289190f6a191c3358f35071a26145a04131801604a409885a70b7e171c2c9858d0b161874413889b13120edc848845d0e52064c34b81eb0df60d343ae85b88263002c3e59343123104a600585a70ca21f0c00585a70ef2194469385bf0b8e45ac8d8873113ea1d8436785190cc236aa027c00b11861432019c00b20e2410c835900f1f1a3de401981d303aa002c7a7804f1969049e01185b52352) (ReplayFast.packedGroup 6 0x34640008063013a1ffc7c291b308a624ac0c48b3e80ff002c0188e1700f23e5477d80451a32000403f8f8d035e039c7c2845314ee4aec239847114d613842978a73090a15d45a640e78016385c2d98efb035e01e47ca85a7008a346411e8001184230946118c2708ee027465b802d004206141ef8f7b1ea229cc2248881052e0ffc208840302f20f942c5858d01da013407480e71b12229c26184bf0e4e059c3eb8e7b001e264c2a08f3325b21f2a076c5b3035e283c3f4407f80fe000452f407f801600c42d38e171df6011468c8001032e06b473d8cb704d6479c7b9924106ad00c60058efb00fe39ec01881a1034632dc8fd8f8c8063002c0228d1900623bec03c8f95238620743f380ed0d5a0b4482c800b1f0a076c0ee8f51196e108c7bd8023238103b600580451a3201e47ca91c3151e20d477d823d0539033e3ad8f5080ff002c03c8f951df6011468c80010bfa3e34168807f032a06ec0dc8cb71ea202747c28453019e4e4495d8b3e819f002c01c80451a3200046118c27128e03f407b812f25620c747b9407f801601e42fe82d11f1a011468c8efb1f2a01fc0678cb7030a1c047bd40cf8016000404e81c31f0a29ac0b584051ef501fe2fe800b07fe01e41688f8d008a346477d8f95047a08cc2ff4079801601e473d807f0bfa002c7c6800b00fe01e473d85ed1df6011468c8001019e02745b380ed1f0a490413c86bf06ae3dca067c00b00fe01e473d820b008a346475e806d1df608bc1518cb7005a06ec06782791ee6037409780730fde1c744f781c11ea203bc0a040cf80163bec03f800100f239ec1058ebd196e011405180cf05463464349859902063dec24189210f563dcc06e82388207002c0008efb00fe01e473d820b1d7a32dc02280a3019e17b4348861f08ee06ec68c802d00da08bc61083d30046103402887df0fc241543f5814b10de080403a8d2907c2043c2a785290ee22b1a067c00b0376011468c802d00da08bc227849500ea1c043f68f7b0fc6008c3e8407f801601e473d820b0b4d01e6005807f1df601e40d08197196e47ec70b4079801601fc0228d19000201e465b91fb0b4e210c00788c3013a42441398f851ee604bc50f89ef00ce2854245811880f3002c03f85e1008a346401880011846309c02480a308463dec0118079009a03bc0748f511b1217542d388431186117c067868d095a1d6c49040cf819e246a03cc00b00fe01142f08d191df608d401880010fbe1fac430906b0b4e210c00788c3069e09cc7b9812f076601e43cc844f0d19038e005864e816317040aa407f8016011468c8efb046a3e340af807f0346169c547883501620a54005809d196e3bec7c681a30292069a058c00b1df6011468c82611f0901fe0058f8d00163bec0058633008a34640af881b10ce1c7411a80011d8e1af4461800f1f3209cc1a78f73025e0ecc3cc81430ad61f2a022c093008901560d0802f046e07ea022c055008a413402fc29b07c901160058f850002011402f8a0901c5017e5a68b29090a2cd2022c00b00aa02440228f851df60a8c000805f1f1a1afc058405f8016011477d82a3230e1d6c30d8cb71ea2017c07781b7134d01560058091008a3e1477d80550d5a08947ca8f8d203a01fc30d875b110a3d4473d819f14ae122452e407f801640747c2809100aa3dec000807e81c74c5c599407f80160a8c171807f0c9a4c5c5054055801602440228f850546000402a904d016326fc0418833125501560058f7b01223e14151800100aa2d34171808312562cd4411906916c5015602287b9000215ac95184cc808b002c2bd8920801b002c7ca81951f0a3e347f6840f0bae16cc47685fb1cf6234c0e387e700aa3d42000c00b02063bec048800b01c6000402281031df60a948e58f95031e1654006818101624f7c21a8cb71ef63e142038d190cf6114c565824904123af2081c00b030232dc0068f7b01623e1420380450046038c00081771a32040c0058cb705163dec7c2840700461a647c686f70376472c13781ab1d79040e34c8a51045206cc081417780160a2c05880e30002221437b93c120b2169a058c00b001a3dec0c08cb70002128c250819912423e34378840d1df606ec52a4045801600347bd8181196e038c01f8d19008a128c0cc89211f1a1bc436c81771df50116071803f0302028c0058181196e00347bd8f85080e038c01f8d19008a02c437686db086a3e544648453164502c60058192801b002c0c08cb700021a640de8f8d001a05ac048809f1c2e34647c28021036a16cc016840f00a21fa445a85fb0bae3e5436d8046801b002c0de8f8d030232dc07180011df606ec00680b1030e1bdc8e591f3146609bc18b837906a6294a0c3c00b0162038c0a884a10c9a0f92058c00b001a06040de80e30002011402180b109421c042d3815b87ce1634104942d030e0d32058c00b196e309c0ad400d8016060465b81bd1f1a3bec0dd80e30002308c613800d008a010c058815b8182385c0ad85a681831c0486582fb210502c60058f51030232dc0718151000212841f280c11771003600691f303221bdc2c584a107cd0036005815102d6007406d872920223fac94b8a310942142426080b10dee003415d41bd8c2a3f820d9c00b036e06b47a885d51c2d060604d809d030200ec37b41818016038c01c80012396)) (q (ReplayFast.packedGroup 6 0x1132169c00b09790b46005871082bb002c0ae41c980160722167c00b126d0b3600589e68597002c1ba405d80160172151c00b05450b1e00585888583002c16b42078016081a15fc00b08750af60058bc88577002c4c0417b801605ea15cc00b160d0ade005853c856b002c52042b380162eda155c00b1799085600582148553002c15f429f80160ada14dc00b0f010a660058b9e852f002c1e5429580162472037c00b00dd025e0058096851b002c455428980162792142c00b121904f6005813c8507002c487427f8016123a13cc00b153109de00583c084d3002c44b426780161432012c00b0049098600592a084bf002c414425d80161ed212dc00b05fd093600592d28493002c1664171801605c2123c00b220909160058daa8487002c93042418016363211cc00b058d08d6005832a8467002c786422f80163aa2116c00b133908ae005920e844f002c5fc42258016328a111c00b0c99083e00588f4841b002c6004201801633520ffc00b0ff907f60058db083f7002c73c41f9801638520fac00b1efd07a60058d1283cf002c7a541e580163db20f1c00b1f01077e0058eb683bb002c77a41db801639d20ebc00b1eed07560058d1483a7002c7be41d180163e1a0e7c00b1df907360058cb8838f002c7cd41c380163e3a0dfc00b1f3906f60058d1a836f002c7a941b380162eba0d7c00b1c3906b60058e188357002c6e141a7801638420d1c00b1c1d06860058c62833f002c6fe41998016169a0cbc00b17e1064e0058bf28323002c6174189801632d20c3c00b1df106060058f9082ff002c77f4179801632ea0bbc00b1bb105d60058ef682db002c73b41678016384a0b1c00b1965057e0058c768297002c7a641498016323a0a2c00b1a39050e0058cf28283002c1c0413b80160de2099c00b1d71048e0058d068233002c75d410f8016320a083c00b1895040e0058ca681fb002c68640f780163e2a076c00b1f2503a60058e8081cf002c65e40e380163c02070c21d0001037606e83111931037610c821f1901033e10f8b70812b002c16381310ff5022e005837e80f3002c04a85888057002c015404387f613e402185f2800f002c003891880eb002c48c8073814a40ca036c00b25461f0c01540558016460c77c81971c29013600588cc808b168492d4027846e009a018c125201900360998371156100060058031008a346404d809f196e3e1401680010016488c7c6840f060e403c1829043073a3dec0a28195037e008c7a891c11cf61fa42ec939a8003002c0228d190062026c65b802d1c2e00840068f51036247043f0880b18b23e5c02680551e620ba400880010e0e3624083884b015a038400e405580160134018800d1ea2026c65b8e170042011468c802d036247043f0880b0fbe2a3c9da81631f1a15f40e58e7b238633147ca91851d79000600580010062026c65b800d1ea203bc4e98e170042027c7c280451a3200b40d891c10fc2202c0088055276a3e3441e80e3057226f482689c280ab002c00880010062026c65b800d1ea203bc4e9804d1c2e008404f8f85008a346401681b123821f844058c591f2e3cc417487071b12212c09280ad003a24940b686af0536196a026c055001600c40068f51013632dc70b8021013e3e140228d19005a06c48e087df0fd608a40268ebd00da01d40398453025e3e541338f72809b002c018800d1ea2026c65b8e170042011468c802d036247043ef8a8f230a095c7ca91c31cf5003600580311c2e027c7c280451a32003403c8229019e022c73d804d1d7a461412c8f951ee6114c8e1812f103a1fc4004404d801600c404d8cb7001a033c0458e7b0452011468c802d013e3e14036804d1ee6099c6da8f94809b01b4010802d025e01cc3f687d30fc605d402682fd01ca0d32045c00b0062011468c809b196e027c7c2800102a2095c3b582631d7a3dcc7ca812f08a604ec1a98289014e11cc04589f0819f002c018809f1f0a026c65b80451a3200046118c27033606d473d8f8d04ae1dac1318ebd1f2a04ec1a98289046101e60058e17001a01560188001055100360058031013632dc01080451a3200b404f8f85032a0a840f0800d038e230c7c68e7b1d7a176420781ff198900c60058efb00f23e540678055006203740f581e701da002c355875b1f31037600580cf00f23e5477d80dd01cd015600580e900aa011468c8efb00f23e5411e8001158903a600580451a3203a465b80cf00aa3bec03c8f95047a308c61382d1038a073c2d38f5101de26e486d936f117e246a074c00b019e01e40e882d101cd0376356809d1f09033e00580551df6000403fc1230005015600580791f2a3bec15180451a3200c470b85a700fe1ab47c2809d196e06b407480551cf609ac7b9812f01ba27ba02ac00b0062385c03c8f951df601fc3568f85013a32dc01086ab1f320b4402a80ef019d03a600580311c2e01e403f82d11f2a3bec3568f8508463dec2de809d196e06b40228d19005a1aac7cc80e90eb6079a074c00b1c2e00840bf81cf1ea203bc02687e11016058c4a18f3105d230a46c4407f806201fc07480ed8016385c0738cb70042011468c802d032a3bec03c8f95047a0f7c7a881cf091a39ea074c00b006201fc07385a70546011468c800103d64af41358f73003a46cc1ab40e7801601e47ca82a3008a) (q (ReplayFast.packedGroup 6 0x9cc0b4845104ea0274064406d80060a9403a804301664dd400b801f018a1d844c584f30a32104c96b806c818b01d43b180b326ea005c00f84e30636202492380f91e5a0f9449982c102b238a40dd8ddc8167185428a8117026220246be924724221d8c07c9234814f078c073840701ed01b67968f3f0cd624cc0258ccd248207da021c04300da0d2c05386cf0af6000c36782a520e201d400f82a5002216ec07540a780861a0c30b82a5002e1bf405381990ce617a2053d3750006185c1838d7d00da07040ec82a500860d2c3418229003e403c4a082cb246a0e3427589d5016e13c204ac579016501b60368a890c2e0a941838d4f033101b6021867d0cee2a24152801f106e055400183070129010e02182a50c2e1bd437d861720e202740f84043854a185c37a834b054a007c001937500860974458909101d5010e04b889f00e9005e39887c3014e031430b87610ed2005c9ab83c3037d005e2b38731014e005c06286170f8613440218679019a1d84857806d022a1de4461814080db04540088c2911be01b2066c003002e1f0c95180cc8087029c3e18731018a185c3b080170022010a066c96f0d2a0332021d1b128a61bd42988775232a4d3402182d2818b005c07a80c5069a1e543e192a3000640a44b78c7b019b097404b40c581ea005c05387c30e62004406287830ec2135433f860b0d9603343ed40c581ea005c3e18755018a46c437a85430eea07fc9a640c581f6005c05380110d02031408288c30331041639887c30cfe19e42b39195020a16048b0891a818b1a040a691df0cfe19d433c80fb01ea1d5400b80a70f861cc49518567003e04348ca81550482097406283870005043600883c70df903ee07a8755014e1f0c398947e81eb005c00880a70f861cc42b3801f21be1d941c7872d0e6e1b2c257859d0e0a1c1c1fb868111e208e4103811501a7049488f40cd90060dbc8218198818b230455488af1dc501b61b794810706066200bc7c3014e1cc400887670ec20a94951801728da40a400188f112de31ec12e8267232a11d200bc00300da004405382a5018a03342b387c30e621d9c3b4834b0e660cdc3b0870f05164a8c00f88f106020e341c380d320d2005c563937f16822d24510815908d205cc32b807104aa0ba46dd40cd8e6246941fb867f0a761de455083c924da03ec7f940c58f86029c39880110ece1da4153834c814f029c00140bb821a2c9a053c0a721121464951801f019a01b2053c003060201b200dc61d2039005e0698ad92086005c1aa80f501f2146400880c5010e293c09a80a70eb602ec42593470b2e05940ad801b142647f411882a50456000a0b2c59d0b1e021c527807f0c96000c0ac82ad1c8d006e3ad815b14262694371801b0005056e30a874b0022159c3b384210e5a179405140bb841e284c26a807e814f04d400b835501ea03e428c80bf010e293c0b28749014e2ddc16380bb058205ec91784e714720b6c6dc81a91c7d02ee00b835501f2293c28c8135010e02fc0b28749014e0b1c55480c51096163c2ce88d70176192c0018159055a16b205dc0030de222a405d40a781ea03e404380a7290e05ec425818b02b6497415287ca82f7083427c800302b22f045d382db036505964c594350e62284c1074135802e0d5407a80f90a32021c52787510e8a1d54614813502ca029c0bd824709f20aec001417b942601fc893945482cb0b1c91789170b5a1e1c57f4135802e031429083550eaa1d143a880f501f214640438a4f269a171c257870502b6192c527813500060a9450982b707922a7488b83a082b712bc2cb84311181005e0438a4f0a3200441eb904320d20f1c00b942d0242169414a809b096214ac2938af515f62be4579848507ba331c3fa4121802214641c940f38292061c0cb819300020a8c0cc817704b60084194849b0942024c36c80fd039e00b40078233081a44bc0b2400f87ca3fac1f382230ab216341bd800f257a04547ad817b050e007c1bb815b163d030e11a829708a60a7a05cc5090185026607981251176048413382bb0172054c1bd82a507ae0262090c8bb008e01fa079c09b01fe011c04cc8bb0136027c048807f04ce054c04c883d0c8624ac9448f691c8e3f3467081b1134e27443e493168133024445d807f04ce054c05c82bb013620f4092864306f63da47238ce105422f3a03fc1c9013201fc9a183c5077e46b204cc25d05ce0b8203fd3430d6a01fc1eb40438e62159c021881880ff0d24351834b0d3a1ee40e48b1702e61cc49bf865701321d5c1e283bd28321de4170870f0732159c19b811503fe148409082910d220ba403f8141268e31d4a40838309f211840cc846b01e6000a03fc3490d460d2c34e87b9162e05cc1e2839903e601fc12942e984ba20bc4188601109a0c4c18682d9221612ec3c48b4e83930ba412e409983921d7c3dc904101310ba618080028133026400142e7871a000a0e4c2e10f721cc43b0851909e64524557825d02420b9c1c2838b13aa02dc0e442e785c21ee4a0c80eb00050b861cd8938839309741c281210736192443a838b12be46b49398b40837f14c42a1807a81c301d4012c025019f033c07081ae819f033c28d4025804a033c78f40ed800203b434d81be82bb07240ae400b8016179a16fc00b05f10b76005851c85af002c2cf42d58016) (ReplayFast.packedGroup 6 0x1bb401d905900da0a64056c285043a101c0d340ab801a000c00480810001028600680030116002400084a3010102564e5863f13a9022e00485b7000101de3ad8ffa807310340ee40098ca21ee436f86e50012023c01c89fd00220b4201cc07301b1002636686e50dce00e400480a300ee016437286cd00220f5c14a85a10af20c8c3a4852b0a5a04ac7714077801a269c4f7813f203a297201cc07722fa00e40bb407782ea03f40e7845314ae296480e92bb14ba121400d4055a03a46ea004c0090073000c0ac801e80130a2c36f917d04b6015436681ad03f207f40dc8039033e023c0a1823d0d9a45f40d686e502ce050c22986df03f2002403b81aa8013050c34c8ff711ba238c20487f10c4a00241a7812d025e068c18e87c3079901de8be814302a20fac1a1826b2122046c0d1812f143201dc360408382ea061c20281dc80e701cc05f408181e2239203ec1cd03a610340e1403f82be076c20681fa806305fc0a281f50302071c0c281788027053c0018093011e004c03e8223219600fc13e906b04ca10d44b58031003500fe0a7801300fa088c86584170226023c049800d000600fc27284f509ee036c05580af200210cc03d82010a620204041845520860d4432c896300fe0b8c3e58fa681070a0409e80cd0d020b8c050822c810309ec13687b7019900fe0a7801300fa088c86584170226023c049803f00f60c1483580810b1643a2040c5570a6214ac0a7801300fa088c865808f0126000c835843501020c040458275065225ac3c98b47166a2cfc3e580fa807f053c009807d0446432c20b808f012600340018125015a16848358083027609d4194896b150224aa009c08f01260034001808d008200f4009803f0a6e22fc807906b086a020400d80dd1246103c116821919110206060800b886a002c00d403fa01e0c14835858d086a082400d808b0101004e006808d007e023c04a83cf07a20454009807b0a62410c182906b0b1a07bc10483150281004e0068095079e04541e8808d007e0104009808f0126049406383cf0efa049408a83d120860c1483583d50b160c7c1a28697045e256c4b585071255031e0638fe50881031e7369043098e49340634095801a023400980950ef204541dc83050b1a163c10482c902810256001808f0126403c8358083886a006c040c3010015003641380950022164441e80811136024404189890c3a088c001800d20e219441f59211003e010c1228119000e136c2b7810104b9003600690cb060a41ac2c5858d086a1a5c00d895b12d600c6005850312710036258856905360664006820506de00c204bc4a1003502560088003012a1ee426d825d12f225bc03f4095913612c441e80910106262430e87910b22209c111938912f2081408890c50ad2025c3d48119060a321c2c680d30129046600181990ca21b7c9088042812f20f40488003271225e41028096822f005c03f410f87e2006a086c50f003504160ef8133080e1014087811923f61b7c04d8198802b1d5400a40f580ca006a075c01f0caa01fc49c801115ca03ac503826928562b7c568897d091245dc45c888301ea2b8421f92c9000503ee03f801b094a0f945b240f58f2249ca075c65515ca007c03f8939002204fc4dd851920d22b8c56f848901d62b8483d801b07ca3bb48248fb9016a0f1a075c65515ca004409f89bb20d22b8c27d801f00fe24e456f9177116e222c2a484a7087e1efc8868aeb1566451457490eb15b5037e39d941f0d3640fa021c04301b310d400d40cd8cb20f3409e406980d2006a064ca9f003502fe14486e5001502ee34c87cb0055006e05f801701922bcc05d801b164e2cac2a680bf12d22cb4335876f0e5609a42c28b2101b22c8c462903b20a61adc55d40c981762cac00d908b01be0edc92093cf165a19ac9608abb0732006c593927316424f6c59140bb965602fc00d8b2712d2285405d8017165a19ac834876f164a161456e8b21018a2bcc1a080b505ce4d42062c7190a9a2e0c1d5872b149624443de8443273102fe59580030ca249fc000838d15b9006e2ab801b142a2c840448b23087e4a8c2888b2d208a407481187b9165611dc59491690aa618fc9cf40b3816a01ea044c4992039006e4b4801a80ef126c464847107f214bc957807a80eb0a547fe40738dbe1b84053406d82ea052420381dc80870914112840f057e002a01ac48501ed0066021904300064dd415280e1054a010c0018019006a004403685c7017a2ae439286ff16d101b6001937504ba0a940218019006a005c00f81991e5a056403682e500e6375c3aa86f50dfa09bc0624073803e0a94001801902b201b416c82e5008600d4008821f1bee0b543838755014a1f32036cd35043e350201ad375002e007ca35806d0332009402e8f3504ba00d408b84fc80db007c03a806d04ee0564796406d803e01d412e821b042201b417980731ba101b603a825d043601cc2ad401980da182c00f80030022180c152937500ee0054003825d11620454154838d169e005c02180b30cd61b84432863b13fa250400c834d017e02245a0847f027101de09887530eaa1d0c0cc8025044e0af4092811d00ee28f4101811f077603aa036c00326ea0a9400b806d0262066401286f50dfa082c062c09d144501b61528043000602cc00b801f002201b40cc86f50dfa)))) (q (q (ReplayFast.packedGroup 6 0x548e64013802612143234013802600bc03f87b90211004e506801900fe1ee409f8f3f0a3241a40098ff9148a01d439a80d728da14ac09b4013827e3cfc506906907fe01fc499942d025a00641628a1307a2004c7d0849b103e01c40498d20803301fc3dc8018805f2814510402580fe0092013c233043e009a012c7cb004900b6273824b22d9009e119821b1c55008e08a8140802b005437886ed0db61b9c1528003054e02440048023005a05ac013802f052d009e0a98027208d00be04880150db6000c15286e70dda1bc4153809b001200b40b5802f00364aec17d80c3056600c446b8509087213d427683f5222e01e449a8222806300543738003054e0a9436d86ed0de20244004802d02d6026c017801b2576008c2c585cd006201e402a4031831a0c7419380a8805f0ffc1f3858d0412085414b840f096500b604d8435003600bc821802c805f026c8218435003610a4017822108c900be6778fb4805b00b4207840518ca0884664402d805a08847148e3d18d221c467b402d99b2101c7dd4023802a0a9c04880030db61b9c00682a5004600b4821802e805b008c00a82a700061b9c36d86ed0de2026c048802d054a48049b78471086a006c0068031006604bc1288a17143211e416e8fca80670a9400680150dda1bc404d8091005a1b6c9b78471006210d400d8c4d189e00cc50c8b2f075a23143e38b42806719a423c847f16721f1c5994031886a006c0b78abd157e11e4626402d802a0a9c04886f10dda1b6c373800d054a000c0b5802d005f08d414f812f04a2280a011c2a70006026c00a86f10dda1b9c152802302d601bc016c153040a009e104858d022a0f9c46b8161017201ea011c1ed01b1005602380a500ad004e1d38bef1591003e784840d1e1d002e00780150026488c00540158026003c00a80230016098c36b83668047003c00a918500621b5c53f8039001e00548c280310dae29fc10a80130002009c011804d005e101c2da88770fd211dc02881950075009e0d3821703bd005600a8030804305740764015801e009c01086ed002a0262013c00f0122027c013803b032a0a840e583eb000200b404181cd0d3e058a016c027001e027c01d82a10412187c1f58001039606540488153002600b401981d703d2076c34f88508067008c0008091013e07840e5803302da0754017824f007d00ce20388710036092445289de805b003c048809f0026074c0e881bd005a00ec0ca82a103c20fac0db81270001009e0138032807f05b40a591bf01de379201dc08b0af600aa019c033001e0b3c04f8001042e003c00982150266024401d40338026003c0d081a7035a009c0198039813e0a5a019c00110e202440a140318026003c005c09f0015009e32880218026003c37486e30015004e009800f00420a94153816b004e097404f8009051a064402782670de6170c0b0837a804f003c01084a3054e002424e805e804300c4009c00f0026194437486e31119004e4fe800f07ea0fcc20e841b0ca20a943738021054e063a007c00f004e484425589fd0ca20b5c0198039111a1b7c30c904d20b2004a01cc00f004e12844fe40338b92058427683f50af221ea014c4370035009e0078651001e009c251842d0dbe002a013c00f04ba01cc454801a80270974070400f8026003c014870120d6002a009c0330012412c00780270072413400989bf050900e600780010066002430d82de806741340154027801e009c01986f90dee186400440338066066400781288067009c007900f0016446482c4027801e006c0148701004e029c216825c8053006c14c82850052103c7f0827e801f0a8c04980310942128c24d825d00660af4113819901c21bac36c800f004d00ce01884a10e0241ac01884a304ba128400d8027051100c693f800080530a6400080ad00d9009e00d800900021a6401384a3092e002c03686d3043a00a401981a70027004c0514029832a00040d081c50026020a013c699003600240ca800100521bac369806d043a084c08280310066075c0e981a70c4217540e281e703b608dc2f8802710a211e423f81e503d209c45674033832a101c01181d1050a17540e2814b02da00bc11b83de8063087483581a080531a6400d8009032a000400580390052024c36c821d00fa02bc0e080330312041c081823d053a20e44678147060e00c2019c01b032a00cc20681e903ce08f414e8839119e0c1c0a381f480531a6403086f10db2024c2508009003607ac380803f00fa05c40408029029221ac08340818de2002425186e500020a8c30e82a301021a94a144039829200e40c34029805e00a40c388a103b900a611b83a300510186050800903d6002c38090cb0a1201848b982228043008400d842d04ba0b34073840f01ed00861ff800b0d320a9c216816b04ba0b340d780e701d216cc01088ec81430a9c004408382be07340b1842f020d011656189b9027e280a01dc1df10e2048a004c08b0142002404d86f10dda002ca1680111149002600482a30142022c0008859000641a400d83e5015600ec04e85a500b21bdc0418113008a084c08288c302d20b0c4a88ab907ae1d442e940ab814200241519069011621641f2801b01561bac8218003000203cc10e80af853209fc20681a6815702bc00540a18116028484680aa815f000c04580090002) (ReplayFast.packedGroup 6 0x491c4724021808e48c2007c071014200840078071015e1d543a880430a42195418392970056000c1339185041203ac09c822904ae0bbc4b840438ea2156432a807b0056031408180028043026c038400f815e1d543a887572022010c01084b10956014c00740438ad2158c0c8804301f203ac17391ac8087310461b84ed00fa2e32010c7510eaa02bc03887570e8a04ec001813504ce04948c2809b06f6008407582570542010c1c34071826a02bc3a88307000601c406a8de8815f1d44057413b900223c2084c09d0531038e001809d026a048c7e640d581c604d41108f1e8193172406a89b7019100160848004815b02b400240a981520012083c1070009013e0278004812b02540024025804a001205dc0bb000900b601680048043008400240df81be001209cc551000901be0378004826f1004002413590a60012099c3910009014602880048263147c002412f8c1a0012096c9f3000904ae337800481e303c4002412983060012093c32d0009048e9408004823f1204002411da6a60012077c0ef0009046e847800482332de4002411790ba001208acf210009044e86180048223463c002410fa2d20012070d33d0009036e2af800481ab038400240d3a4be0012068d18b000903368538004818f32b400240c38952001205eca2f000902d641f80048157036c002409781a60012048c293000901fe147800480f3416c00240778cbe0012036c65d00090186320800480bb11f4002405b890e001202cc489000901263638004808f17dc00240278916001200ec7bb0009005e0618004802b1b24002400f89ce2e2c61a807d187d001e2ce870b223d00160018079000e002c002800d066646b2003c079002a001c00791fb013a02440ab80aa801315640be4007800a0054085800d1272001c02d806111ca007449c800d000a46b41c680150c8a000405e890b001204c4910934c801324e40098017047e05f425b89d705622d42003c10f2359001600a810b20d2021c0018027000a012403180f500b2027404780470b420ae400480c70a5e11c449c80a7071a13ac2368b36800b005408590692422021c0099071001e001c0668004804f000c04380150216009c00780470d4a50a48214047802a003c04e8046804f000c0438013002a042c834807700fe018c07a805900da007400480d11272410c1c684eb10821d44013805d169e2cdc25a904880ff048403bc003010e004c00a810b20d202d42d0893901aa0164005838d09d62d3c59b90490a3201dc03f8096821f0e34004410d871a002a085c2d7000504262b185670185015e02b8028815b1a641f140a5869e0292054c699152d011e0568046806b02a401a41078d32475a011c0230069009634c8024805b1a64016400f801e011a003c007008d0416190803482070d3c1804101856a00d207fc283006903f613c803481f741f401a40f784be00d2079c34f0ce103c634c8a2a81df1a6454a40ed8d1200d2074d2450069039e9ac803481c31a6494f40dd8c7a00d206dc69911a1034e34c8692819f1de401a40cd8dca011a063c6cd008d031608a803481871a643e540c1876a00d205fc38901d502e63dc80af8caa004a056c06323f602b2033c3eb1186019a056c6fd22fa003a055c6fb008d02a62b392cf022a0dc412640a5814a26ea034c03b28520d2c870806900760d2c5c880a906b5005600a80468153404407f40a796820e3457040a5806a0e244ea40a1802a194204cc0f51ff9006e02b80370035025e02b801a81231bf4023408b8aae04342ba406b806e01aa033c96b0dee011a01cc10f00ca019a01ac039006a2c3a01ccb1300724a8c58a808916122c2c9ba804710ba2c3201cd375007102062ab803e806b020401a89c68107043c0328472802f005c0234039811200e2040c00d027e284201ccb0b008e155c95185110aea236c589803911ee2c2203fc097008d01f6206802880f34dd4023404f8a9a2c0201ac087161e004c00183010016018c07a809d001200d4584404d80aa043c00d4047801a013c03c85a9008e0e14015404780f201f41a58a5f008e2bf449c804f0b5201343988013228a4dfc56291df02e603a4281800280fb011c57e80791272146402785a9009a1cc45a68b530a9a004c50f93950ed21c3c2e0885b16224dfc8368b350216000a023c0791272013c4bf8b53008e3ff203cc04f125501d6087846e806300c4691402d8a7200b2039c25911e5001e36f800680e30a2c067406f8f761b0a036c3ff07c9006e21c801a80cf10cc00d4065892a006a030c0670035017e303801a80af0fd400d40558a2a006a028c7bb0989013e951804d875e2d4c50f8b4d16aa04fc49c8011169a004c4e980471ffa41a457e8b4709f6031459a4047969a004c032906900362d1c4ae8b348047098401183b91095010e48b8b61036a067201fd027003500ee30d801a8073127c00d403386e6063a002c00507d6010a007c01301c1001621a801b00160014019800f080e325c10d8c68801f2e147854005886a006c00580050072103c5bd800e80732df40054005880a103400240339c62086c7874031806236cc71c81a50eb6380a018c1b103363a2c3ad8e6a805f124400d401f96622d2c5a28af9167640ec56040198a321a94954856c8027045c03f801f04ba004c1738b4e802701fc3dc80130036)) (q (ReplayFast.packedGroup 6 0xe40478074800f0084006800500aa01642b580030246001c61c8043187603fc39880090136009c03c803b01b2006c034822302f90026010856b00b2010c3988123187630e41168f1100fe002422780fb002215641bd40098246000401a855909d62b8a003c003001a01540628065013a024c04f810b0016001c03d81210011001e09280150ace001a00ac00f004a131c5a5400b8556105415e80ab0059001e0678125018a03f401a80070045001600280210a9615ac00980bd117204c40918002800b0084005856b002601640718005001a005c07f87310032005409f89cf1692018c52d80030122013a00cc0c509561564285807b006e1a3a00ac021001a15ac009803f1441002e010856b00b2003400b80ff0e62002c2b3801d003e000c00a812300fe30e400c8044802b00842a5856b002602f445e88eb1172220c02c8014803f00842b5800d002e1cc4005801d0ace152c00980bd117a23ac45c888300b2007c14580158006048c66891430029007e010800d0ad6004c02c80a300060234091822d00ce00f40208fcd187208ea00ec0fb020203b401380e701de028a005c00d002e1cc42b5810701f6002a00bc0210a9615ac00980bd1172003c4c38b5708ae04c45a582b120d2275a005c09f0042033c2b581070aca152c00980bd117a23ac45c888300b203140058003024604c400a807f08962b0421e8b868017000c010854b0ad6004c05e88b91106048c0058131002e01fc10d9143158231ac2ac850b098d005e010854b0ad6004c05e88b91106450c64c40118e622b0407d8b3a801f008400680b9001e00a400880171342007404489cd025201aa00ec021002e0034014800f074a00444e880a500a1005e3cc8087002e004400780bf01750046010800d0f3202e40078773005227544c180f3010e41a400b8b4f1692152c02c84fb20a6038c3958ffd15fd003e007802b01d20044510802b010e03143cc800f002e007c0108799017200440158087169e016406281ff1692433c45b800f01d22bfc395879b021e2d0404280210172016486788b909f6153c829910f0a46195c22380828023008400780c500561e640438017003e07fc3b7855301d200745a28a1b15f2044439583ab16760344008401d8042003c062801d00561e640438017003e1dbc2a9845701d200c43c6813311fe2bec8638a1c80631c64075402b8052275403089ba803f035c0608349020a3fe452280f70e7e02c2008c0f50095003e0108799003e016c006802b0026005c07180311ffa00441a5800f14c22b1c5108ae9024e2bfa008c011055d00c60108013005227544dc89d113422dcc40a80c280570084006801f00b600a43cc8087000627544dc80ad012a268403f80770092231c061401f80421e640158097025600340408013002e00c400890690132007c07583d11f6224fc023879a8063008401489d513a204444e6402b80ca00843cc802b002e004c0148031009a038c02c80f513a100c6010803b00be17d42b280550f32004c00b805700b230f401980e30072335c025816b0062298202bc021002600a44e88ac3169e03c403b876f0236239c40680b50f42212450e4043802604d409180171f9900a600680b900ae020402b804301ca46b401080291432044450e40298042115c3cc801700ba11dc03680e3005101b609f8b3c805300843b7855308ae015421f806f025a17d444088ff088a1e341ed870f005101760108799002e04fc59e805d00da3f347e783230151015e010850500b6010c02b8a2113062d04065811300da031c06d8aff111e222c448872720be239c48a8119022a2984001834701a601fc06e8ac680af008422b855300ae2b84030c0530005015e01083ef026d010e3cc8043011200845108017143a0164071804b007f00fc503404b80420154032803901920332021c0e5011204fc8d68003005f014c572402b805e022a010cb370042000a013c0cf00e60402010c05315bd003e0218021001e00340138ae5140e00ac571924712e500ae56f8ae500b2115c3dc90cf117204c43dc8ae5001a281c3ae875b12e62b7c02c90cf1172220c22b801101ea11242b683db00ad009e0068021004e00ac5998a17027e272c07a810d0005011e38c845700b2433c85c88b8804f010c01087b9004e151c2ac802b16662cc405e88b90b0e0474001402b88ae000c09a8046804f003400780270056115c01f8071168900fe2a9845716e622e44418587000604bc070402b801e00ac59840278e3200fc599802721de106406280b2807f115c02d905c8043010c00287b9001e021c2ab875d0e924a8c010800d01124074121803f08ee012c22b806113ae2d0c0388b4b016e037a038c9410006242c0234061810e4a8c23b804b08ae01844e6806d097201ae08b89ce80c31dbc04392a308ee012c2a9845709a601841a3806b15ee292c50c406b8ede047c08b8af880c3000c035810c80972ce44e58a17165e1dbc08f8af5068e295c08c810f10f10086010800d140d00863dc802115b24a8c5758adf0aae00fc044811315c1008604389bb15be1d6c1a38a4700c22b8c00184570aae04d40258021007d012e09a855702d6407401f809f00960422030d2a315d62b7c08b808915c1014e09a8061008f0e3400040438086000c09a8001071a03aa014cd7d0051010e03080028057) (q (ReplayFast.packedGroup 1 0x3c00392a315d6014c5ab4007805e2d3a002c1350042001402a856b002601642a58007219e22e4441800302460004224844b07b610f421f80a700ca) (ReplayFast.packedGroup 0 0xa000c09a812302060002002c0050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35007 : (runProg 6 (evenMask 217) (s35007,get4 s35007 0) p35007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6583 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h32 h70 h72 h78 h90 h96 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35007 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1068,(R Z5222 u90 90),Z1068,Z1068⟩,⟨Z1840,Z6500,Z1840,Z1840⟩,⟨(R Z2654 u60 60),Z7446,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u72 Z334 72),Z3671,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1196,Z5414,Z1196,Z1196⟩,⟨Z2055,Z6806,Z2055,Z2055⟩,⟨Z2822,Z7538,Z2822,Z2822⟩⟩,⟨⟨(R Z613 u80 80),Z3874,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1362,(R (R Z5671 u32 32) u96 96),Z1362,Z1362⟩,⟨(R u43 Z2247 43),Z7086,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u49 Z2898 49),Z7659,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z968,(R (R Z4576 u32 32) u96 96),Z968,Z968⟩,⟨Z1517,Z6005,Z1517,Z1517⟩,⟨(R u49 Z2492 49),Z7253,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3162,Z7781,Z3162,Z3162⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1113,(R (R (R Z5275 u32 32) u96 96) u126 126),Z1113,Z1113⟩,⟨Z1873,Z6585,Z1873,Z1873⟩,⟨(R u49 Z2682 49),Z7464,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z398 72),Z3712,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u72 Z1233 72),(R (R (R Z5469 u32 32) u86 86) u96 96),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u72 Z2094 72),Z6833,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2844,Z7574,Z2844,Z2844⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R Z4082 u32 32) u96 96),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1393,(R (R (R Z5753 u32 32) u96 96) u102 102),Z1393,Z1393⟩,⟨(R u45 Z2307 45),Z7145,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z2975 124),Z7685,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z995,(R (R Z4927 u32 32) u96 96),Z995,Z995⟩,⟨Z1586,Z6300,Z1586,Z1586⟩,⟨(R u113 Z2517 113),Z7288,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3235,Z7797,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1160,(R Z5338 u126 126),Z1160,Z1160⟩,⟨(R (R Z1939 u69 69) u102 102),Z6688,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨Z2749,Z7482,Z2749,Z2749⟩⟩,⟨⟨Z489,Z3763,Z489,Z489⟩,⟨Z1296,(R (R Z5545 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2198,Z6857,Z2198,Z2198⟩,⟨Z2860,Z7603,Z2860,Z2860⟩⟩,⟨⟨(R (R u16 (R (R Z798 u8 8) u14 14) 16) u32 32),(R Z4356 u86 86),(R (R u16 (R (R Z798 u8 8) u14 14) 16) u32 32),(R (R u16 (R (R Z798 u8 8) u14 14) 16) u32 32)⟩,⟨(R (R Z1435 u32 32) u60 60),(R (R (R Z5772 u32 32) u96 96) u126 126),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u109 Z2326 109),Z7198,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3079 124),Z7721,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z1017,(R Z4985 u90 90),Z1017,Z1017⟩,⟨Z1615,Z6342,Z1615,Z1615⟩,⟨(R u113 Z2550 113),Z7413,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3278,Z7832,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z177,Z3606,Z177,Z177⟩,⟨Z1180,(R (R (R Z5380 u32 32) u96 96) u126 126),Z1180,Z1180⟩,⟨Z2028,Z6783,Z2028,Z2028⟩,⟨Z2797,Z7511,Z2797,Z2797⟩⟩,⟨⟨(R u107 Z558 107),Z3823,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1317,(R (R (R Z5610 u32 32) u90 90) u96 96),Z1317,Z1317⟩,⟨(R u107 Z2228 107),Z6880,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2878,Z7639,Z2878,Z2878⟩⟩,⟨⟨Z906,Z4490,Z906,Z906⟩,⟨Z1494,Z5798,Z1494,Z1494⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7229,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3099 124),Z7757,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z1033,(R (R Z5034 u102 102) u126 126),Z1033,Z1033⟩,⟨Z1755,Z6422,Z1755,Z1755⟩,⟨(R u113 Z2602 113),Z7429,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1091 u69 69) u86 86),(R (R Z5239 u90 90) u102 102),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1851,Z6532,Z1851,Z1851⟩,⟨(R u124 Z2663 124),Z7450,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z345,Z3677,Z345,Z345⟩,⟨Z1200,(R (R (R (R Z5433 u32 32) u86 86) u90 90) u96 96),Z1200,Z1200⟩,⟨Z2063,Z6812,Z2063,Z2063⟩,⟨Z2831,Z7552,Z2831,Z2831⟩⟩,⟨⟨(R Z617 u80 80),Z3878,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1371,(R (R (R Z5709 u32 32) u96 96) u102 102),Z1371,Z1371⟩,⟨(R u107 Z2270 107),Z7103,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2934 113),Z7667,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z980,(R (R Z4588 u32 32) u96 96),Z980,Z980⟩,⟨Z1526,Z6012,Z1526,Z1526⟩,⟨(R u49 Z2505 49),Z7261,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3174,Z7785,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3524,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,Z5294,Z1148,Z1148⟩,⟨Z1878,Z6596,Z1878,Z1878⟩,⟨(R u113 Z2712 113),Z7469,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z429,Z3718,Z429,Z429⟩,⟨(R (R Z1249 u86 86) u96 96),(R Z5477 u86 86),(R (R Z1249 u86 86) u96 96),(R (R Z1249 u86 86) u96 96)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6842,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2848,Z7584,Z2848,Z2848⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4108,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1403,(R (R Z5757 u32 32) u96 96),Z1403,Z1403⟩,⟨(R u45 Z2312 45),Z7164,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3016 43),Z7693,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z999,Z4943,Z999,Z999⟩,⟨Z1590,Z6308,Z1590,Z1590⟩,⟨(R u113 Z2521 113),Z7398,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3241,Z7812,Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z141,Z3570,Z141,Z141⟩,⟨Z1164,(R Z5343 u90 90),Z1164,Z1164⟩,⟨(R Z1966 u6 6),Z6712,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2757,Z7486,Z2757,Z2757⟩⟩,⟨⟨Z512,Z3773,Z512,Z512⟩,⟨(R Z1304 u90 90),(R (R Z5550 u32 32) u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2203,Z6865,Z2203,Z2203⟩,⟨Z2866,Z7611,Z2866,Z2866⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4383 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1449 124),(R (R (R Z5777 u32 32) u96 96) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2330 45),Z7206,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3085 124),Z7733,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z1021,(R (R Z5012 u32 32) u96 96),Z1021,Z1021⟩,⟨(R Z1619 u96 96),Z6350,(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2554 113),Z7417,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u124 Z3307 124),Z7836,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨Z187,Z3613,Z187,Z187⟩,⟨Z1184,Z5385,Z1184,Z1184⟩,⟨Z2038,Z6788,Z2038,Z2038⟩,⟨Z2807,Z7522,Z2807,Z2807⟩⟩,⟨⟨(R u16 Z576 16),Z3827,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1321,(R (R (R (R Z5615 u32 32) u90 90) u96 96) u126 126),Z1321,Z1321⟩,⟨(R u107 Z2233 107),Z7049,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2882,Z7647,Z2882,Z2882⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z4554 u32 32) u96 96),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1499,(R Z5818 u102 102),Z1499,Z1499⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7237,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u124 Z3103 124),Z7765,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z1037,Z5194,Z1037,Z1037⟩,⟨(R Z1781 u66 66),Z6438,(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u113 Z2612 113),Z7433,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3495,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1097,(R (R Z5258 u32 32) u96 96),Z1097,Z1097⟩,⟨Z1857,Z6556,Z1857,Z1857⟩,⟨(R u124 Z2668 124),Z7454,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u72 (R u70 Z382 70) 72),Z3684,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1208,(R (R (R Z5441 u86 86) u90 90) u126 126),Z1208,Z1208⟩,⟨Z2080,Z6821,Z2080,Z2080⟩,⟨Z2836,Z7562,Z2836,Z2836⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3882,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1383,(R (R Z5713 u32 32) u96 96),Z1383,Z1383⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7133,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z2952,Z7674,Z2952,Z2952⟩⟩,⟨⟨Z986,(R Z4624 u102 102),Z986,Z986⟩,⟨(R Z1541 u32 32),Z6174,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u113 Z2509 113),Z7270,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3181,Z7789,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3539,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1152,(R (R (R Z5317 u32 32) u86 86) u96 96),Z1152,Z1152⟩,⟨Z1884,Z6626,Z1884,Z1884⟩,⟨(R u113 Z2719 113),Z7474,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3733,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1266,(R Z5499 u86 86),Z1266,Z1266⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6849,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,Z7595,Z2852,Z2852⟩⟩,⟨⟨Z750,(R (R Z4274 u32 32) u96 96),Z750,Z750⟩,⟨Z1410,(R (R (R Z5762 u32 32) u96 96) u102 102),Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z7188,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7701,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z1003,Z4951,Z1003,Z1003⟩,⟨(R Z1594 u32 32),Z6316,(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u49 Z2525 49),Z7402,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3260,Z7816,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3581,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1168,Z5362,Z1168,Z1168⟩,⟨Z2003,Z6755,Z2003,Z2003⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),Z7492,(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z542 107),Z3797,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1309,Z5567,Z1309,Z1309⟩,⟨(R u43 Z2212 43),Z6870,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2870,Z7623,Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4408,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1467,(R (R Z5782 u32 32) u96 96),Z1467,Z1467⟩,⟨(R u45 Z2335 45),Z7216,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 Z3091 124),Z7737,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z1025,(R (R Z5016 u32 32) u96 96),Z1025,Z1025⟩,⟨(R Z1623 u96 96),Z6402,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2558 113),Z7421,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3320,Z7842,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z320,Z3635,Z320,Z320⟩,⟨Z1188,(R Z5392 u102 102),Z1188,Z1188⟩,⟨Z2046,Z6794,Z2046,Z2046⟩,⟨Z2812,Z7530,Z2812,Z2812⟩⟩,⟨⟨Z589,Z3842,Z589,Z589⟩,⟨Z1325,Z5658,Z1325,Z1325⟩,⟨(R u107 Z2237 107),Z7072,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2886,Z7651,Z2886,Z2886⟩⟩,⟨⟨Z936,(R (R Z4562 u32 32) u96 96),Z936,Z936⟩,⟨Z1506,Z5843,Z1506,Z1506⟩,⟨Z2456,Z7242,Z2456,Z2456⟩,⟨(R u45 Z3115 45),Z7771,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1041,Z5201,Z1041,Z1041⟩,⟨(R u107 Z1815 107),Z6458,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),Z7437,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,(R (R Z5270 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1863,Z6578,Z1863,Z1863⟩,⟨Z2673,Z7458,Z2673,Z2673⟩⟩,⟨⟨(R u72 Z389 72),Z3696,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1224 u8 8),(R (R (R (R Z5465 u32 32) u86 86) u96 96) u102 102),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u72 Z2084 72),Z6825,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2840,Z7569,Z2840,Z2840⟩⟩,⟨⟨(R u109 Z660 109),Z3886,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1389,(R Z5728 u102 102),Z1389,Z1389⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7141,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z2965,Z7679,Z2965,Z2965⟩⟩,⟨⟨Z991,(R Z4648 u102 102),Z991,Z991⟩,⟨Z1572,Z6230,Z1572,Z1572⟩,⟨(R u113 Z2513 113),Z7282,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3211,Z7793,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3547,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1156,Z5331,Z1156,Z1156⟩,⟨Z1888,Z6658,Z1888,Z1888⟩,⟨Z2731,Z7478,Z2731,Z2731⟩⟩,⟨⟨(R Z480 u14 14),Z3759,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1278,Z5537,Z1278,Z1278⟩,⟨Z2177,Z6853,Z2177,Z2177⟩,⟨Z2856,Z7599,Z2856,Z2856⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R Z4330 u32 32) u86 86) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1415,(R (R (R Z5767 u32 32) u96 96) u102 102),Z1415,Z1415⟩,⟨(R u109 Z2322 109),Z7192,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3041 107),Z7710,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1007,(R (R Z4969 u32 32) u96 96),Z1007,Z1007⟩,⟨Z1611,Z6332,Z1611,Z1611⟩,⟨(R u49 Z2530 49),Z7409,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3264,Z7822,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3591,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1176,(R (R Z5375 u32 32) u96 96),Z1176,Z1176⟩,⟨Z2020,Z6779,Z2020,Z2020⟩,⟨Z2790,Z7503,Z2790,Z2790⟩⟩,⟨⟨(R u107 Z551 107),Z3816,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1313,(R (R (R Z5588 u32 32) u90 90) u96 96),Z1313,Z1313⟩,⟨(R u43 Z2224 43),Z6874,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2874,Z7630,Z2874,Z2874⟩⟩,⟨⟨Z894,(R (R (R Z4432 u32 32) u90 90) u96 96),Z894,Z894⟩,⟨Z1487,(R Z5789 u102 102),Z1487,Z1487⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7225,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 Z3095 124),Z7744,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z1029,(R Z5021 u102 102),Z1029,Z1029⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6412,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2579 49),Z7425,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3326,Z7848,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z325 u8 8),Z3652,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1192,(R Z5401 u126 126),Z1192,Z1192⟩,⟨Z2050,Z6800,Z2050,Z2050⟩,⟨Z2818,Z7534,Z2818,Z2818⟩⟩,⟨⟨Z605,Z3861,Z605,Z605⟩,⟨Z1329,(R (R Z5666 u32 32) u96 96),Z1329,Z1329⟩,⟨(R u107 Z2241 107),Z7078,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2890,Z7655,Z2890,Z2890⟩⟩,⟨⟨Z959,(R (R Z4568 u32 32) u96 96),Z959,Z959⟩,⟨Z1513,Z5976,Z1513,Z1513⟩,⟨(R Z2485 u80 80),Z7247,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R u109 Z3147 109),Z7777,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1063,Z5207,Z1063,Z1063⟩,⟨(R u107 Z1828 107),Z6480,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2650 u60 60),Z7442,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1083,(R (R Z5225 u32 32) u96 96),Z1083,Z1083⟩,⟨Z1847,Z6526,Z1847,Z1847⟩,⟨(R u124 Z2659 124),Z7447,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u72 Z335 72),Z3672,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1197,(R (R Z5418 u86 86) u90 90),Z1197,Z1197⟩,⟨Z2057,Z6809,Z2057,Z2057⟩,⟨Z2823,Z7539,Z2823,Z2823⟩⟩,⟨⟨(R Z614 u80 80),Z3875,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1365,(R (R Z5685 u102 102) u126 126),Z1365,Z1365⟩,⟨(R u43 Z2249 43),Z7091,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u49 Z2902 49),Z7663,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z969,(R (R (R Z4582 u32 32) u96 96) u126 126),Z969,Z969⟩,⟨Z1518,Z6006,Z1518,Z1518⟩,⟨(R u49 Z2495 49),Z7255,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3169,Z7782,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1117,(R (R Z5276 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1875,Z6586,Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z7466,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3713,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1234,(R (R (R (R Z5471 u32 32) u86 86) u96 96) u126 126),Z1234,Z1234⟩,⟨(R u72 Z2095 72),Z6834,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2845,Z7576,Z2845,Z2845⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z4084 u32 32) u96 96),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1394,(R (R Z5754 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u45 Z2309 45),Z7152,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z2986 124),Z7687,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z996,Z4931,Z996,Z996⟩,⟨Z1587,Z6302,Z1587,Z1587⟩,⟨(R u113 Z2518 113),Z7289,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3236,Z7798,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,Z5339,Z1161,Z1161⟩,⟨Z1955,Z6698,Z1955,Z1955⟩,⟨Z2750,Z7483,Z2750,Z2750⟩⟩,⟨⟨(R u78 Z492 78),Z3765,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1299,(R (R Z5546 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2199,Z6858,Z2199,Z2199⟩,⟨Z2861,Z7604,Z2861,Z2861⟩⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u32 32),(R (R Z4364 u86 86) u126 126),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u32 32),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u32 32)⟩,⟨(R Z1437 u60 60),(R (R Z5773 u32 32) u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2327 109),Z7200,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z3080 124),Z7728,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z1018,(R Z4986 u90 90),Z1018,Z1018⟩,⟨Z1616,Z6344,Z1616,Z1616⟩,⟨(R u113 Z2551 113),Z7414,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u124 Z3295 124),Z7833,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3608,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1181,(R (R Z5381 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2029,Z6784,Z2029,Z2029⟩,⟨Z2801,Z7513,Z2801,Z2801⟩⟩,⟨⟨Z559,Z3824,Z559,Z559⟩,⟨Z1318,(R (R (R Z5611 u32 32) u90 90) u96 96),Z1318,Z1318⟩,⟨(R u107 Z2229 107),Z6883,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2879,Z7641,Z2879,Z2879⟩⟩,⟨⟨Z907,(R (R Z4514 u32 32) u96 96),Z907,Z907⟩,⟨Z1496,Z5803,Z1496,Z1496⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7232,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3100 124),Z7758,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z1034,Z5037,Z1034,Z1034⟩,⟨Z1756,Z6426,Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z7430,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1093 u69 69) u86 86),(R Z5242 u90 90),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1852,Z6545,Z1852,Z1852⟩,⟨(R u124 Z2665 124),Z7451,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z346,Z3680,Z346,Z346⟩,⟨Z1201,(R (R Z5434 u86 86) u90 90),Z1201,Z1201⟩,⟨Z2066,Z6814,Z2066,Z2066⟩,⟨Z2833,Z7556,Z2833,Z2833⟩⟩,⟨⟨(R u45 Z631 45),Z3879,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1375,(R (R Z5710 u32 32) u96 96),Z1375,Z1375⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7106,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u113 Z2937 113),Z7668,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z983,(R Z4592 u102 102),Z983,Z983⟩,⟨Z1528,Z6026,Z1528,Z1528⟩,⟨(R u113 Z2506 113),Z7263,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3176,Z7786,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z88,Z3528,Z88,Z88⟩,⟨Z1149,Z5306,Z1149,Z1149⟩,⟨Z1879,Z6597,Z1879,Z1879⟩,⟨(R u113 Z2713 113),Z7470,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3719,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1254,(R (R Z5483 u86 86) u102 102),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6844,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2849,Z7588,Z2849,Z2849⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R Z4214 u32 32) u96 96),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1407,(R (R (R Z5759 u32 32) u96 96) u126 126),Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z7167,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3018 43),Z7695,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z1000,(R Z4944 u102 102),Z1000,Z1000⟩,⟨Z1591,Z6310,Z1591,Z1591⟩,⟨Z2522,Z7399,Z2522,Z2522⟩,⟨Z3246,Z7813,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z161,Z3572,Z161,Z161⟩,⟨Z1165,(R Z5345 u90 90),Z1165,Z1165⟩,⟨(R Z1967 u6 6),Z6739,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R (R Z2781 u102 102) u126 126),Z7487,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u43 Z519 43),Z3793,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1305 u90 90),Z5552,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2204,Z6866,Z2204,Z2204⟩,⟨Z2867,Z7612,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4384 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u124 Z1459 124),(R (R Z5778 u32 32) u96 96),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u45 Z2331 45),Z7211,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3087 124),Z7734,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z1022,(R (R (R Z5013 u32 32) u96 96) u102 102),Z1022,Z1022⟩,⟨(R Z1620 u96 96),Z6356,(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u113 Z2555 113),Z7418,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R (R Z3314 u96 96) u126 126),Z7837,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3620,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1185,Z5386,Z1185,Z1185⟩,⟨Z2041,Z6789,Z2041,Z2041⟩,⟨Z2809,Z7525,Z2809,Z2809⟩⟩,⟨⟨(R u16 Z577 16),Z3829,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1322,(R (R (R Z5616 u32 32) u90 90) u96 96),Z1322,Z1322⟩,⟨(R u107 Z2234 107),Z7068,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2883,Z7648,Z2883,Z2883⟩⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R (R Z4556 u32 32) u96 96),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1500,(R Z5819 u102 102),Z1500,Z1500⟩,⟨Z2435,Z7238,Z2435,Z2435⟩,⟨(R u124 Z3104 124),Z7768,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z1038,(R Z5195 u90 90),Z1038,Z1038⟩,⟨(R (R Z1782 u66 66) u102 102),Z6442,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u113 Z2613 113),Z7434,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1099,Z5263,Z1099,Z1099⟩,⟨Z1858,Z6562,Z1858,Z1858⟩,⟨(R u124 Z2669 124),Z7455,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3686,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1214,(R (R (R Z5444 u32 32) u86 86) u96 96),Z1214,Z1214⟩,⟨Z2081,Z6822,Z2081,Z2081⟩,⟨Z2837,Z7563,Z2837,Z2837⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3883,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1385,(R (R (R Z5715 u32 32) u96 96) u126 126),Z1385,Z1385⟩,⟨(R u107 Z2275 107),Z7138,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z2953,Z7675,Z2953,Z2953⟩⟩,⟨⟨Z988,(R Z4630 u102 102),Z988,Z988⟩,⟨(R (R Z1543 u14 14) u32 32),Z6176,(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨(R u113 Z2510 113),Z7271,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3182,Z7790,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3542,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1153,(R Z5327 u90 90),Z1153,Z1153⟩,⟨Z1885,Z6628,Z1885,Z1885⟩,⟨(R u113 Z2720 113),Z7475,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z3735,Z455,Z455⟩,⟨Z1267,(R (R (R Z5511 u32 32) u90 90) u96 96),Z1267,Z1267⟩,⟨Z2155,Z6850,Z2155,Z2155⟩,⟨Z2853,Z7596,Z2853,Z2853⟩⟩,⟨⟨Z764,(R (R Z4276 u32 32) u96 96),Z764,Z764⟩,⟨Z1411,(R (R (R Z5763 u32 32) u96 96) u102 102),Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z7189,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7703,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z1004,(R (R Z4953 u86 86) u90 90),Z1004,Z1004⟩,⟨(R Z1596 u32 32),Z6320,(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u49 Z2526 49),Z7405,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3261,Z7817,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z165,Z3582,Z165,Z165⟩,⟨Z1170,(R (R Z5363 u32 32) u96 96),Z1170,Z1170⟩,⟨Z2006,Z6758,Z2006,Z2006⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z7494,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z3799,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1310,Z5577,Z1310,Z1310⟩,⟨(R u43 Z2213 43),Z6871,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2871,Z7627,Z2871,Z2871⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4429 u32 32) u90 90) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1468,(R (R (R Z5784 u32 32) u96 96) u126 126),Z1468,Z1468⟩,⟨(R u45 Z2337 45),Z7217,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3092 124),Z7738,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1026,(R (R Z5017 u32 32) u96 96),Z1026,Z1026⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6404,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2574,Z7422,Z2574,Z2574⟩,⟨Z3322,Z7843,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3637,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1189,(R Z5393 u102 102),Z1189,Z1189⟩,⟨Z2047,Z6795,Z2047,Z2047⟩,⟨Z2813,Z7531,Z2813,Z2813⟩⟩,⟨⟨Z593,Z3843,Z593,Z593⟩,⟨Z1326,(R (R Z5663 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u107 Z2238 107),Z7073,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2887,Z7652,Z2887,Z2887⟩⟩,⟨⟨Z941,(R (R Z4563 u32 32) u96 96),Z941,Z941⟩,⟨Z1507,(R Z5845 u126 126),Z1507,Z1507⟩,⟨Z2482,Z7243,Z2482,Z2482⟩,⟨(R u45 Z3121 45),Z7772,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1042,Z5203,Z1042,Z1042⟩,⟨(R u107 Z1818 107),Z6460,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,Z7438,Z2626,Z2626⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3503,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,(R (R Z5271 u32 32) u96 96),Z1106,Z1106⟩,⟨Z1864,Z6580,Z1864,Z1864⟩,⟨(R u124 Z2674 124),Z7459,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z3707,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨(R (R Z1225 u8 8) u32 32),(R (R (R Z5466 u32 32) u86 86) u96 96),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨(R u72 Z2085 72),Z6826,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2841,Z7570,Z2841,Z2841⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z3935 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1390,(R (R Z5730 u102 102) u126 126),Z1390,Z1390⟩,⟨(R u45 Z2299 45),Z7142,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2968 u60 60),Z7682,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z992,(R Z4704 u126 126),Z992,Z992⟩,⟨Z1583,Z6232,Z1583,Z1583⟩,⟨(R u113 Z2514 113),Z7283,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3220,Z7794,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3551,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1157,(R Z5332 u102 102),Z1157,Z1157⟩,⟨Z1889,Z6660,Z1889,Z1889⟩,⟨Z2734,Z7479,Z2734,Z2734⟩⟩,⟨⟨Z483,Z3760,Z483,Z483⟩,⟨Z1279,(R (R Z5542 u32 32) u96 96),Z1279,Z1279⟩,⟨Z2178,Z6854,Z2178,Z2178⟩,⟨Z2857,Z7600,Z2857,Z2857⟩⟩,⟨⟨(R Z775 u80 80),(R (R (R Z4332 u32 32) u86 86) u96 96),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1416,(R (R Z5768 u32 32) u96 96),Z1416,Z1416⟩,⟨(R u109 Z2323 109),Z7193,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3042 107),Z7711,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1008,(R (R (R Z4981 u32 32) u90 90) u96 96),Z1008,Z1008⟩,⟨Z1612,Z6334,Z1612,Z1612⟩,⟨(R u49 Z2531 49),Z7410,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3266,Z7823,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3596,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1177,(R (R Z5376 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2021,Z6780,Z2021,Z2021⟩,⟨Z2791,Z7506,Z2791,Z2791⟩⟩,⟨⟨(R u107 Z554 107),Z3818,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1314,(R (R (R Z5598 u32 32) u90 90) u96 96),Z1314,Z1314⟩,⟨(R u43 Z2225 43),Z6877,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2875,Z7632,Z2875,Z2875⟩⟩,⟨⟨Z898,(R (R Z4474 u32 32) u96 96),Z898,Z898⟩,⟨Z1488,(R Z5791 u102 102),Z1488,Z1488⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7226,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u124 Z3096 124),Z7746,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z1030,Z5024,Z1030,Z1030⟩,⟨Z1731,Z6414,Z1731,Z1731⟩,⟨(R u49 Z2588 49),Z7426,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3333,Z7850,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3653,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1193,Z5402,Z1193,Z1193⟩,⟨Z2051,Z6801,Z2051,Z2051⟩,⟨Z2819,Z7535,Z2819,Z2819⟩⟩,⟨⟨Z607,Z3866,Z607,Z607⟩,⟨Z1330,(R (R Z5667 u32 32) u96 96),Z1330,Z1330⟩,⟨(R u43 Z2243 43),Z7080,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2891,Z7656,Z2891,Z2891⟩⟩,⟨⟨Z960,(R (R Z4570 u32 32) u96 96),Z960,Z960⟩,⟨Z1514,Z5978,Z1514,Z1514⟩,⟨(R Z2486 u80 80),Z7248,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R u109 Z3150 109),Z7778,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1064,(R (R Z5209 u86 86) u90 90),Z1064,Z1064⟩,⟨(R u107 Z1830 107),Z6492,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2651,Z7443,Z2651,Z2651⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1089 u69 69) u86 86),Z5230,(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1849,Z6528,Z1849,Z1849⟩,⟨Z2660,Z7448,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z336 72),Z3674,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1198,(R (R (R Z5421 u32 32) u86 86) u96 96),Z1198,Z1198⟩,⟨Z2060,Z6810,Z2060,Z2060⟩,⟨Z2828,Z7545,Z2828,Z2828⟩⟩,⟨⟨Z615,Z3876,Z615,Z615⟩,⟨Z1368,Z5701,Z1368,Z1368⟩,⟨(R u43 Z2251 43),Z7094,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2924 113),Z7665,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z970,(R (R (R Z4584 u32 32) u96 96) u126 126),Z970,Z970⟩,⟨Z1519,Z6007,Z1519,Z1519⟩,⟨(R u49 Z2496 49),Z7256,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3171,Z7783,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1120 u6 6),(R Z5288 u102 102),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z1876,Z6587,Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z7467,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z406,Z3715,Z406,Z406⟩,⟨(R u72 Z1237 72),(R (R (R Z5472 u32 32) u86 86) u96 96),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z2096 u102 102),Z6837,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2846,Z7577,Z2846,Z2846⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4088,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1395,(R (R Z5755 u32 32) u96 96),Z1395,Z1395⟩,⟨(R u45 Z2310 45),Z7155,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7688,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z997,(R Z4939 u90 90),Z997,Z997⟩,⟨Z1588,Z6304,Z1588,Z1588⟩,⟨(R u113 Z2519 113),Z7291,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3237,Z7803,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3563,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1162,(R Z5341 u90 90),Z1162,Z1162⟩,⟨Z1964,Z6700,Z1964,Z1964⟩,⟨Z2754,Z7484,Z2754,Z2754⟩⟩,⟨⟨(R u78 Z498 78),Z3767,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1301 u90 90),(R (R Z5547 u32 32) u96 96),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2201,Z6860,Z2201,Z2201⟩,⟨Z2862,Z7608,Z2862,Z2862⟩⟩,⟨⟨Z830,Z4376,Z830,Z830⟩,⟨Z1447,(R (R Z5774 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u109 Z2328 109),Z7201,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3082 124),Z7729,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z1019,(R (R Z4992 u32 32) u96 96),Z1019,Z1019⟩,⟨Z1617,Z6346,Z1617,Z1617⟩,⟨(R u113 Z2552 113),Z7415,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u124 Z3296 124),Z7834,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3609,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1182,(R Z5382 u102 102),Z1182,Z1182⟩,⟨Z2034,Z6786,Z2034,Z2034⟩,⟨Z2802,Z7517,Z2802,Z2802⟩⟩,⟨⟨Z565,Z3825,Z565,Z565⟩,⟨Z1319,(R (R (R Z5612 u32 32) u90 90) u96 96),Z1319,Z1319⟩,⟨(R u107 Z2230 107),Z7039,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2880,Z7643,Z2880,Z2880⟩⟩,⟨⟨Z908,(R (R Z4516 u32 32) u96 96),Z908,Z908⟩,⟨Z1497,Z5807,Z1497,Z1497⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7234,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u124 Z3101 124),Z7763,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z1035,Z5042,Z1035,Z1035⟩,⟨(R (R Z1779 u66 66) u102 102),Z6430,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u113 Z2604 113),Z7431,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3491,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1094 u69 69),(R (R Z5248 u32 32) u96 96),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1853,Z6552,Z1853,Z1853⟩,⟨Z2666,Z7452,Z2666,Z2666⟩⟩,⟨⟨(R Z352 u69 69),Z3682,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1202,(R (R (R Z5435 u86 86) u90 90) u102 102),Z1202,Z1202⟩,⟨(R Z2072 u8 8),Z6815,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2834,Z7560,Z2834,Z2834⟩⟩,⟨⟨(R u45 Z634 45),Z3880,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1381,(R (R Z5711 u32 32) u96 96),Z1381,Z1381⟩,⟨(R u107 Z2272 107),Z7109,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2942,Z7669,Z2942,Z2942⟩⟩,⟨⟨Z984,Z4596,Z984,Z984⟩,⟨Z1537,Z6028,Z1537,Z1537⟩,⟨(R u113 Z2507 113),Z7264,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3179,Z7787,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3531,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1150,(R Z5308 u126 126),Z1150,Z1150⟩,⟨Z1882,Z6598,Z1882,Z1882⟩,⟨(R u113 Z2714 113),Z7472,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3721,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1255,(R (R Z5484 u86 86) u102 102),Z1255,Z1255⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6847,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,Z7589,Z2850,Z2850⟩⟩,⟨⟨Z724,(R (R Z4216 u32 32) u96 96),Z724,Z724⟩,⟨Z1408,(R (R Z5760 u32 32) u96 96),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z7168,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3019 43),Z7696,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z1001,Z4946,Z1001,Z1001⟩,⟨Z1592,Z6312,Z1592,Z1592⟩,⟨(R u49 Z2523 49),Z7400,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3255,Z7814,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3575,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1166,(R Z5351 u90 90),Z1166,Z1166⟩,⟨(R Z1969 u6 6),Z6742,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R (R Z2782 u86 86) u126 126),Z7488,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u43 Z522 43),Z3794,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1306,Z5554,Z1306,Z1306⟩,⟨Z2205,Z6867,Z2205,Z2205⟩,⟨Z2868,Z7619,Z2868,Z2868⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4388,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1460 u90 90) u96 96),(R (R Z5779 u32 32) u96 96),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u45 Z2332 45),Z7213,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3089 124),Z7735,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z1023,(R (R Z5014 u32 32) u96 96),Z1023,Z1023⟩,⟨(R Z1621 u96 96),Z6364,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2556 113),Z7419,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3317,Z7839,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1186,(R Z5388 u126 126),Z1186,Z1186⟩,⟨Z2043,Z6791,Z2043,Z2043⟩,⟨Z2810,Z7526,Z2810,Z2810⟩⟩,⟨⟨Z579,Z3830,Z579,Z579⟩,⟨Z1323,(R (R Z5641 u90 90) u126 126),Z1323,Z1323⟩,⟨(R u107 Z2235 107),Z7069,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2884,Z7649,Z2884,Z2884⟩⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R (R (R Z4558 u32 32) u96 96) u102 102),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1501,(R Z5828 u102 102),Z1501,Z1501⟩,⟨(R u16 Z2451 16),Z7239,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3105,Z7769,Z3105,Z3105⟩⟩,⟨⟨Z1039,Z5196,Z1039,Z1039⟩,⟨Z1784,Z6446,Z1784,Z1784⟩,⟨(R u113 Z2614 113),Z7435,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1100,(R (R Z5268 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1859,Z6564,Z1859,Z1859⟩,⟨(R u124 Z2671 124),Z7456,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u72 Z385 72),Z3691,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R Z1222 u8 8) u32 32),(R (R (R Z5454 u32 32) u86 86) u96 96),(R (R Z1222 u8 8) u32 32),(R (R Z1222 u8 8) u32 32)⟩,⟨(R u72 Z2082 72),Z6823,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2838,Z7567,Z2838,Z2838⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3884,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1387,(R (R Z5716 u32 32) u96 96),Z1387,Z1387⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7139,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2963,Z7676,Z2963,Z2963⟩⟩,⟨⟨Z989,(R Z4636 u102 102),Z989,Z989⟩,⟨(R Z1544 u14 14),Z6182,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u113 Z2511 113),Z7279,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3183,Z7791,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3545,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z5328,Z1154,Z1154⟩,⟨Z1886,Z6650,Z1886,Z1886⟩,⟨(R u113 Z2725 113),Z7476,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨Z1275,(R (R Z5522 u32 32) u96 96),Z1275,Z1275⟩,⟨Z2175,Z6851,Z2175,Z2175⟩,⟨Z2854,Z7597,Z2854,Z2854⟩⟩,⟨⟨(R Z772 u80 80),Z4286,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1412,(R (R (R Z5764 u32 32) u96 96) u102 102),Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z7190,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7704,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z1005,(R Z4955 u86 86),Z1005,Z1005⟩,⟨Z1609,Z6326,Z1609,Z1609⟩,⟨(R u49 Z2528 49),Z7406,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3262,Z7819,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3585,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1173,(R (R Z5373 u32 32) u96 96),Z1173,Z1173⟩,⟨Z2017,Z6760,Z2017,Z2017⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),Z7500,(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u107 Z547 107),Z3800,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1311,Z5580,Z1311,Z1311⟩,⟨(R u43 Z2214 43),Z6872,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2872,Z7628,Z2872,Z2872⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4430 u32 32) u90 90) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1471,(R (R Z5785 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u109 Z2356 109),Z7221,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3093 124),Z7739,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z1027,(R (R (R Z5019 u32 32) u96 96) u126 126),Z1027,Z1027⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6406,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2575,Z7423,Z2575,Z2575⟩,⟨Z3324,Z7844,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3639,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1190,Z5398,Z1190,Z1190⟩,⟨Z2048,Z6796,Z2048,Z2048⟩,⟨Z2815,Z7532,Z2815,Z2815⟩⟩,⟨⟨Z594,Z3847,Z594,Z594⟩,⟨Z1327,(R (R (R Z5664 u32 32) u96 96) u102 102),Z1327,Z1327⟩,⟨(R u107 Z2239 107),Z7076,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2888,Z7653,Z2888,Z2888⟩⟩,⟨⟨Z957,(R (R Z4564 u32 32) u96 96),Z957,Z957⟩,⟨Z1509,(R Z5864 u126 126),Z1509,Z1509⟩,⟨(R Z2483 u80 80),Z7244,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R u109 Z3143 109),Z7775,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1044,Z5204,Z1044,Z1044⟩,⟨(R u107 Z1819 107),Z6476,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,Z7439,Z2628,Z2628⟩,Z3405⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3505,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1108,(R (R Z5272 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1866,Z6581,Z1866,Z1866⟩,⟨Z2677,Z7460,Z2677,Z2677⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z3708,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R (R Z1226 u8 8) u32 32),(R (R (R Z5467 u32 32) u86 86) u96 96),(R (R Z1226 u8 8) u32 32),(R (R Z1226 u8 8) u32 32)⟩,⟨Z2092,Z6828,Z2092,Z2092⟩,⟨Z2842,Z7572,Z2842,Z2842⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4068,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1391,Z5746,Z1391,Z1391⟩,⟨(R u45 Z2300 45),Z7143,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2970 u60 60),Z7683,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z993,(R Z4716 u126 126),Z993,Z993⟩,⟨Z1584,Z6296,Z1584,Z1584⟩,⟨(R u113 Z2515 113),Z7286,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3232,Z7795,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3553,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,Z5333,Z1158,Z1158⟩,⟨Z1890,Z6670,Z1890,Z1890⟩,⟨Z2736,Z7480,Z2736,Z2736⟩⟩,⟨⟨(R Z484 u14 14),Z3761,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1292,(R (R (R Z5543 u32 32) u96 96) u102 102),Z1292,Z1292⟩,⟨Z2180,Z6855,Z2180,Z2180⟩,⟨Z2858,Z7601,Z2858,Z2858⟩⟩,⟨⟨Z776,(R (R Z4340 u86 86) u102 102),Z776,Z776⟩,⟨Z1421,(R (R Z5769 u32 32) u96 96),Z1421,Z1421⟩,⟨(R u109 Z2324 109),Z7194,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3044 107),Z7715,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1009,(R Z4982 u90 90),Z1009,Z1009⟩,⟨Z1613,Z6336,Z1613,Z1613⟩,⟨(R u49 Z2532 49),Z7411,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3267,Z7828,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3599,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1178,(R (R Z5377 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2022,Z6781,Z2022,Z2022⟩,⟨Z2795,Z7507,Z2795,Z2795⟩⟩,⟨⟨(R u107 Z556 107),Z3820,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1315,(R (R (R Z5608 u32 32) u90 90) u96 96),Z1315,Z1315⟩,⟨(R u107 Z2226 107),Z6878,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2876,Z7633,Z2876,Z2876⟩⟩,⟨⟨Z904,(R (R Z4476 u32 32) u96 96),Z904,Z904⟩,⟨Z1489,(R Z5792 u102 102),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7227,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u124 Z3097 124),Z7750,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z1031,(R Z5031 u102 102),Z1031,Z1031⟩,⟨Z1742,Z6416,Z1742,Z1742⟩,⟨(R u49 Z2590 49),Z7427,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3337,Z7851,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3654,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1194,(R Z5410 u126 126),Z1194,Z1194⟩,⟨Z2052,Z6802,Z2052,Z2052⟩,⟨Z2820,Z7536,Z2820,Z2820⟩⟩,⟨⟨Z611,Z3868,Z611,Z611⟩,⟨Z1360,(R (R Z5668 u32 32) u96 96),Z1360,Z1360⟩,⟨(R u43 Z2244 43),Z7081,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2892,Z7657,Z2892,Z2892⟩⟩,⟨⟨Z962,(R (R Z4572 u32 32) u96 96),Z962,Z962⟩,⟨Z1515,Z5984,Z1515,Z1515⟩,⟨(R u49 Z2490 49),Z7249,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3151 109),Z7779,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1065,(R (R (R Z5212 u32 32) u86 86) u96 96),Z1065,Z1065⟩,⟨Z1833,Z6494,Z1833,Z1833⟩,⟨(R Z2652 u60 60),Z7444,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3472,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1090 u86 86),(R (R (R Z5237 u32 32) u90 90) u96 96),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1850,Z6530,Z1850,Z1850⟩,⟨(R u124 Z2662 124),Z7449,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z343,Z3675,Z343,Z343⟩,⟨Z1199,(R (R Z5431 u86 86) u90 90),Z1199,Z1199⟩,⟨Z2061,Z6811,Z2061,Z2061⟩,⟨Z2830,Z7546,Z2830,Z2830⟩⟩,⟨⟨(R Z616 u80 80),Z3877,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1369,(R (R Z5708 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u107 Z2269 107),Z7098,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u113 Z2928 113),Z7666,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z979,(R (R Z4586 u32 32) u96 96),Z979,Z979⟩,⟨Z1524,Z6008,Z1524,Z1524⟩,⟨(R u49 Z2499 49),Z7260,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3173,Z7784,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3522,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1121 u6 6),(R (R Z5290 u102 102) u126 126),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1877,Z6588,Z1877,Z1877⟩,⟨(R u113 Z2708 113),Z7468,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3716,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u72 Z1246 72),(R (R Z5473 u86 86) u102 102),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6839,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2847,Z7578,Z2847,Z2847⟩⟩,⟨⟨(R u78 Z716 78),(R Z4092 u102 102),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1397,(R (R Z5756 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u45 Z2311 45),Z7158,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2999,Z7691,Z2999,Z2999⟩⟩,⟨⟨Z998,(R (R Z4942 u32 32) u96 96),Z998,Z998⟩,⟨Z1589,Z6306,Z1589,Z1589⟩,⟨(R u113 Z2520 113),Z7292,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3239,Z7807,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z139,Z3566,Z139,Z139⟩,⟨Z1163,(R (R (R Z5342 u32 32) u90 90) u96 96),Z1163,Z1163⟩,⟨(R Z1965 u6 6),Z6710,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2756,Z7485,Z2756,Z2756⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z3769,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨(R Z1302 u90 90),(R (R (R Z5549 u32 32) u96 96) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2202,Z6863,Z2202,Z2202⟩,⟨Z2864,Z7610,Z2864,Z2864⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4382 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u124 Z1448 124),(R (R Z5775 u32 32) u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2329,Z7204,Z2329,Z2329⟩,⟨(R u124 Z3083 124),Z7732,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z1020,(R (R Z5002 u32 32) u96 96),Z1020,Z1020⟩,⟨Z1618,Z6348,Z1618,Z1618⟩,⟨(R u113 Z2553 113),Z7416,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3298,Z7835,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3610,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1183,Z5384,Z1183,Z1183⟩,⟨Z2035,Z6787,Z2035,Z2035⟩,⟨Z2806,Z7520,Z2806,Z2806⟩⟩,⟨⟨(R u16 Z570 16),Z3826,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1320,(R (R (R Z5613 u32 32) u90 90) u96 96),Z1320,Z1320⟩,⟨(R u107 Z2232 107),Z7042,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2881,Z7646,Z2881,Z2881⟩⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R Z4524 u102 102),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1498,(R Z5812 u126 126),Z1498,Z1498⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7236,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u124 Z3102 124),Z7764,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z1036,(R Z5052 u126 126),Z1036,Z1036⟩,⟨(R (R Z1780 u66 66) u102 102),Z6434,(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u113 Z2605 113),Z7432,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3493,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1096,Z5253,Z1096,Z1096⟩,⟨Z1856,Z6554,Z1856,Z1856⟩,⟨Z2667,Z7453,Z2667,Z2667⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z3683,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1205,(R (R Z5437 u86 86) u90 90),Z1205,Z1205⟩,⟨(R Z2074 u8 8),Z6820,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2835,Z7561,Z2835,Z2835⟩⟩,⟨⟨(R u45 Z637 45),Z3881,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1382,(R (R Z5712 u32 32) u96 96),Z1382,Z1382⟩,⟨(R u107 Z2273 107),Z7128,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2946,Z7673,Z2946,Z2946⟩⟩,⟨⟨Z985,(R Z4616 u126 126),Z985,Z985⟩,⟨(R (R Z1540 u14 14) u32 32),Z6118,(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u113 Z2508 113),Z7268,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3180,Z7788,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1151,(R Z5316 u86 86),Z1151,Z1151⟩,⟨Z1883,Z6600,Z1883,Z1883⟩,⟨(R u113 Z2718 113),Z7473,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3722,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1261,(R Z5490 u86 86),Z1261,Z1261⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6848,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2851,Z7593,Z2851,Z2851⟩⟩,⟨⟨(R u16 Z732 16),(R Z4263 u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1409,(R (R (R Z5761 u32 32) u96 96) u102 102),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z7169,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7700,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z1002,(R Z4950 u126 126),Z1002,Z1002⟩,⟨(R Z1593 u32 32),Z6314,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u49 Z2524 49),Z7401,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3258,Z7815,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3579,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1167,(R (R Z5353 u32 32) u96 96),Z1167,Z1167⟩,⟨Z1996,Z6745,Z1996,Z1996⟩,⟨(R (R Z2783 u86 86) u102 102),Z7489,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩⟩,⟨⟨(R u43 Z531 43),Z3795,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1308,(R Z5561 u102 102),Z1308,Z1308⟩,⟨Z2206,Z6869,Z2206,Z2206⟩,⟨Z2869,Z7621,Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4392 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1466,(R (R (R Z5781 u32 32) u96 96) u126 126),Z1466,Z1466⟩,⟨(R u45 Z2334 45),Z7215,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3090 124),Z7736,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z1024,(R (R Z5015 u32 32) u96 96),Z1024,Z1024⟩,⟨(R Z1622 u96 96),Z6384,(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u113 Z2557 113),Z7420,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3318,Z7841,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z300,Z3633,Z300,Z300⟩,⟨Z1187,Z5389,Z1187,Z1187⟩,⟨Z2044,Z6792,Z2044,Z2044⟩,⟨Z2811,Z7527,Z2811,Z2811⟩⟩,⟨⟨(R u16 Z582 16),Z3831,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1324,(R (R Z5653 u32 32) u96 96),Z1324,Z1324⟩,⟨(R u107 Z2236 107),Z7070,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2885,Z7650,Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z4560 u32 32) u96 96) u102 102),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1503,(R (R Z5830 u102 102) u126 126),Z1503,Z1503⟩,⟨(R u16 Z2455 16),Z7240,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u45 Z3108 45),Z7770,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1040,(R (R Z5198 u32 32) u96 96),Z1040,Z1040⟩,⟨(R u43 Z1789 43),Z6456,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),Z7436,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,(R (R (R Z5269 u32 32) u96 96) u102 102),Z1102,Z1102⟩,⟨Z1862,Z6574,Z1862,Z1862⟩,⟨(R u124 Z2672 124),Z7457,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u72 Z386 72),Z3694,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1223 u32 32),(R (R (R Z5464 u32 32) u86 86) u96 96),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2083,Z6824,Z2083,Z2083⟩,⟨Z2839,Z7568,Z2839,Z2839⟩⟩,⟨⟨(R u109 Z657 109),Z3885,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1388,Z5720,Z1388,Z1388⟩,⟨(R u107 Z2277 107),Z7140,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2964,Z7678,Z2964,Z2964⟩⟩,⟨⟨Z990,(R (R Z4644 u102 102) u126 126),Z990,Z990⟩,⟨(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126),Z6190,(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126),(R (R (R (R Z1567 u86 86) u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2512 113),Z7281,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3184,Z7792,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,(R (R Z5330 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1887,Z6652,Z1887,Z1887⟩,⟨(R u113 Z2726 113),Z7477,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z475,Z3758,Z475,Z475⟩,⟨Z1276,(R (R Z5532 u32 32) u96 96),Z1276,Z1276⟩,⟨Z2176,Z6852,Z2176,Z2176⟩,⟨Z2855,Z7598,Z2855,Z2855⟩⟩,⟨⟨(R Z773 u80 80),(R Z4308 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1413,(R (R (R (R Z5766 u32 32) u96 96) u102 102) u126 126),Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z7191,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3037 107),Z7708,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1006,(R (R (R Z4956 u32 32) u86 86) u96 96),Z1006,Z1006⟩,⟨Z1610,Z6328,Z1610,Z1610⟩,⟨(R u49 Z2529 49),Z7407,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3263,Z7821,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3589,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1175,(R (R (R Z5374 u32 32) u96 96) u102 102),Z1175,Z1175⟩,⟨Z2018,Z6763,Z2018,Z2018⟩,⟨Z2787,Z7502,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z548 107),Z3811,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1312,(R Z5587 u90 90),Z1312,Z1312⟩,⟨(R u43 Z2222 43),Z6873,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2873,Z7629,Z2873,Z2873⟩⟩,⟨⟨Z883,(R (R (R Z4431 u32 32) u90 90) u96 96),Z883,Z883⟩,⟨Z1477,(R (R (R Z5788 u32 32) u96 96) u126 126),Z1477,Z1477⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7223,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u124 Z3094 124),Z7740,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z1028,(R (R Z5020 u32 32) u96 96),Z1028,Z1028⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6410,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2576 49),Z7424,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3325,Z7845,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3641,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1191,Z5399,Z1191,Z1191⟩,⟨Z2049,Z6797,Z2049,Z2049⟩,⟨Z2817,Z7533,Z2817,Z2817⟩⟩,⟨⟨Z599,Z3854,Z599,Z599⟩,⟨Z1328,(R (R Z5665 u32 32) u96 96),Z1328,Z1328⟩,⟨(R u107 Z2240 107),Z7077,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2889,Z7654,Z2889,Z2889⟩⟩,⟨⟨Z958,(R (R Z4566 u32 32) u96 96),Z958,Z958⟩,⟨Z1510,Z5972,Z1510,Z1510⟩,⟨(R Z2484 u80 80),Z7246,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨(R u109 Z3145 109),Z7776,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1056,(R Z5206 u126 126),Z1056,Z1056⟩,⟨(R u107 Z1827 107),Z6478,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2647,Z7440,Z2647,Z2647⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3506,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1110,(R (R Z5273 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1867,Z6583,Z1867,Z1867⟩,⟨Z2681,Z7461,Z2681,Z2681⟩⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z3710,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨(R (R Z1227 u8 8) u32 32),(R (R (R Z5468 u32 32) u86 86) u96 96),(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨(R u72 Z2093 72),Z6830,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2843,Z7573,Z2843,Z2843⟩⟩,⟨⟨(R u78 Z703 78),Z4076,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1392,(R Z5748 u126 126),Z1392,Z1392⟩,⟨(R u45 Z2306 45),Z7144,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2972 u60 60),Z7684,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z994,(R Z4732 u126 126),Z994,Z994⟩,⟨Z1585,Z6298,Z1585,Z1585⟩,⟨(R u113 Z2516 113),Z7287,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3234,Z7796,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1159,Z5336,Z1159,Z1159⟩,⟨(R u45 Z1892 45),Z6686,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2748,Z7481,Z2748,Z2748⟩⟩,⟨⟨(R u78 Z486 78),Z3762,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1293,(R (R Z5544 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2196,Z6856,Z2196,Z2196⟩,⟨Z2859,Z7602,Z2859,Z2859⟩⟩,⟨⟨(R u16 Z784 16),(R Z4350 u86 86),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1427,(R (R Z5770 u32 32) u96 96),Z1427,Z1427⟩,⟨(R u109 Z2325 109),Z7196,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3045 107),Z7719,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1016,(R (R Z4983 u90 90) u102 102),Z1016,Z1016⟩,⟨Z1614,Z6340,Z1614,Z1614⟩,⟨(R u113 Z2549 113),Z7412,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3272,Z7829,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z176,Z3601,Z176,Z176⟩,⟨Z1179,(R (R Z5378 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2025,Z6782,Z2025,Z2025⟩,⟨Z2796,Z7509,Z2796,Z2796⟩⟩,⟨⟨(R u107 Z557 107),Z3821,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1316,(R (R (R (R Z5609 u32 32) u90 90) u96 96) u102 102),Z1316,Z1316⟩,⟨(R u107 Z2227 107),Z6879,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2877,Z7634,Z2877,Z2877⟩⟩,⟨⟨Z905,(R Z4484 u102 102),Z905,Z905⟩,⟨Z1493,Z5797,Z1493,Z1493⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7228,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3098 124),Z7755,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z1032,(R Z5032 u102 102),Z1032,Z1032⟩,⟨Z1754,Z6418,Z1754,Z1754⟩,⟨(R u49 Z2591 49),Z7428,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u72 Z333 72),Z3656,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1195,(R Z5413 u126 126),Z1195,Z1195⟩,⟨Z2054,Z6805,Z2054,Z2054⟩,⟨Z2821,Z7537,Z2821,Z2821⟩⟩,⟨⟨(R Z612 u80 80),Z3873,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1361,(R (R (R Z5670 u32 32) u96 96) u126 126),Z1361,Z1361⟩,⟨(R u43 Z2246 43),Z7084,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2893,Z7658,Z2893,Z2893⟩⟩,⟨⟨Z967,(R (R Z4574 u32 32) u96 96),Z967,Z967⟩,⟨Z1516,Z5992,Z1516,Z1516⟩,⟨(R u49 Z2491 49),Z7251,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3153 u126 126),Z7780,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1067,(R Z5217 u86 86),Z1067,Z1067⟩,⟨Z1837,Z6496,Z1837,Z1837⟩,⟨(R Z2653 u60 60),Z7445,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3434⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35007 ok35007)
