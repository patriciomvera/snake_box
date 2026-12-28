import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s31708 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 17347428929) (lf 8390126299830352) (lf 3589)) (node (lf 5299825683971458054) (lf 6062589015505936) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 21723557161004) (lf 15418152481838) (lf 21723557161004) (lf 21723557161004)) (node (lf 42523) (lf 5992633124538388) (lf 42523) (lf 42523))) (node (node (lf 22722974343) (lf 214325) (lf 22722974343) (lf 22722974343)) (node (lf 5372024290913567754) (lf 7262018771392528) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 30791799493) (lf 17482429013056) (lf 30791799493) (lf 30791799493)) (node (lf 62245573) (lf 9019315927932964) (lf 62245573) (lf 62245573))) (node (node (lf 10876100105) (lf 202083) (lf 10876100105) (lf 10876100105)) (node (lf 12868137) (lf 7262019845134360) (lf 12868137) (lf 12868137)) (node (lf 105037) (lf 29975148586) (lf 105037) (lf 105037)) (node (lf 33349167) (lf 6486179362923562) (lf 33349167) (lf 33349167))) (node (node (lf 29165431433) (lf 15419376713758) (lf 29165431433) (lf 29165431433)) (node (lf 25684176551) (lf 12804386479144) (lf 25684176551) (lf 25684176551)) (node (lf 30253882001) (lf 6203737748031496) (lf 30253882001) (lf 30253882001)) (node (lf 66973415) (lf 8390122004863024) (lf 66973415) (lf 66973415)))) (node (node (node (lf 13351210519684) (lf 220075) (lf 13351210519684) (lf 13351210519684)) (node (lf 6587436553) (lf 7189176125509648) (lf 6587436553) (lf 6587436553)) (node (lf 8471207455) (lf 27669332020) (lf 8471207455) (lf 8471207455)) (node (lf 24422989) (lf 6274932737073172) (lf 24422989) (lf 24422989))) (node (node (lf 7048439728771716) (lf 201023) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8200149541) (lf 7469964983286808) (lf 8200149541) (lf 8200149541)) (node (lf 52792967) (lf 28355622920) (lf 52792967) (lf 52792967)) (node (lf 64872167) (lf 16239836559396) (lf 64872167) (lf 64872167))) (node (node (lf 54862473) (lf 219505) (lf 54862473) (lf 54862473)) (node (lf 7933291059) (lf 11840968480798) (lf 7933291059) (lf 7933291059)) (node (lf 106063) (lf 14525357128752) (lf 106063) (lf 106063)) (node (lf 33873513) (lf 8316591358901290) (lf 33873513) (lf 33873513))) (node (node (lf 41760395) (lf 30115938350) (lf 41760395) (lf 41760395)) (node (lf 94777) (lf 17477328732200) (lf 94777) (lf 94777)) (node (lf 6128983214411523092) (lf 7330049980126216) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 67490489) (lf 8601228507404338) (lf 67490489) (lf 67490489)))) (node (node (node (lf 51718789) (lf 215327) (lf 51718789) (lf 51718789)) (node (lf 23800925861) (lf 15412515331088) (lf 23800925861) (lf 23800925861)) (node (lf 34141467806) (lf 13768341880886) (lf 34141467806) (lf 34141467806)) (node (lf 17622443339984) (lf 13076581087252) (lf 17622443339984) (lf 17622443339984))) (node (node (lf 45425285) (lf 213321) (lf 45425285) (lf 45425285)) (node (lf 6589011495) (lf 7259820821862424) (lf 6589011495) (lf 6589011495)) (node (lf 31325523653) (lf 15349178200084) (lf 31325523653) (lf 31325523653)) (node (lf 16042568028328) (lf 8390120394250276) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 9716666117399556) (lf 219519) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 7126927893) (lf 14039999604766) (lf 7126927893) (lf 7126927893)) (node (lf 32132402831) (lf 14527773581362) (lf 32132402831) (lf 32132402831)) (node (lf 12955422593949744) (lf 8386136275182640) (lf 12955422593949744) (lf 12955422593949744))) (node (node (lf 8139281) (lf 26862454336) (lf 8139281) (lf 8139281)) (node (lf 48590489) (lf 7190416834196524) (lf 48590489) (lf 48590489)) (node (lf 111303) (lf 14311925774344) (lf 111303) (lf 111303)) (node (lf 128747) (lf 14319173532732) (lf 128747) (lf 128747)))) (node (node (node (lf 6977933276680327) (lf 199979) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 24876765833) (lf 12801166832656) (lf 24876765833) (lf 24876765833)) (node (lf 33849917) (lf 7895068232945722) (lf 33849917) (lf 33849917)) (node (lf 16661580728514) (lf 6907841270010916) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 21378702987) (lf 221525) (lf 21378702987) (lf 21378702987)) (node (lf 14914706983) (lf 7049401782529048) (lf 14914706983) (lf 14914706983)) (node (lf 7614145052117128) (lf 16246159497252) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8812479994762410) (lf 13078997006374) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 41758355) (lf 26212335640) (lf 41758355) (lf 41758355)) (node (lf 8470687283) (lf 14589757521950) (lf 8470687283) (lf 8470687283)) (node (lf 21274129) (lf 34393335356) (lf 21274129) (lf 21274129)) (node (lf 25579375077428) (lf 16378886649904) (lf 25579375077428) (lf 25579375077428))) (node (node (lf 5262036981152760836) (lf 15421668114516) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25684694683) (lf 7895478670761004) (lf 25684694683) (lf 25684694683)) (node (lf 23374361) (lf 11289068849166) (lf 23374361) (lf 23374361)) (node (lf 6886012574028586078) (lf 16386402865212) (lf 6886012574028586078) (lf 6886012574028586078))))) (node (node (node (node (lf 9739) (lf 67501793) (lf 9739) (lf 9739)) (node (lf 31052353159) (lf 10877021469712) (lf 31052353159) (lf 31052353159)) (node (lf 8740697647) (lf 30089969710) (lf 8740697647) (lf 8740697647)) (node (lf 6237280849675981850) (lf 11289874155540) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 22720877189) (lf 214327) (lf 22720877189) (lf 22720877189)) (node (lf 25009673866) (lf 7895474912664592) (lf 25009673866) (lf 25009673866)) (node (lf 28642216581) (lf 7262026287585352) (lf 28642216581) (lf 28642216581)) (node (lf 60132005) (lf 7330603494040612) (lf 60132005) (lf 60132005))) (node (node (lf 12853769) (lf 204137) (lf 12853769) (lf 12853769)) (node (lf 17064489) (lf 7895888303269912) (lf 17064489) (lf 17064489)) (node (lf 11688643994620996) (lf 15352405205034) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 34288293583) (lf 9019454172193834) (lf 34288293583) (lf 34288293583))) (node (node (lf 14863981684872) (lf 13425307579436) (lf 14863981684872) (lf 14863981684872)) (node (lf 33200369319) (lf 22565382184) (lf 33200369319) (lf 33200369319)) (node (lf 15421268400272) (lf 7329637663262728) (lf 15421268400272) (lf 15421268400272)) (node (lf 64875241) (lf 12668290232370) (lf 64875241) (lf 64875241)))) (node (node (node (lf 18092549) (lf 206089) (lf 18092549) (lf 18092549)) (node (lf 14103629321) (lf 6556132301101072) (lf 14103629321) (lf 14103629321)) (node (lf 17062194735) (lf 14045636759604) (lf 17062194735) (lf 17062194735)) (node (lf 48671) (lf 8315626333429780) (lf 48671) (lf 48671))) (node (node (lf 79499) (lf 217409) (lf 79499) (lf 79499)) (node (lf 10562741395806756) (lf 11565286838296) (lf 10562741395806756) (lf 10562741395806756)) (node (lf 8106588688450694) (lf 15352396292104) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 60657319) (lf 7331428127767588) (lf 60657319) (lf 60657319))) (node (node (lf 75283) (lf 205173) (lf 75283) (lf 75283)) (node (lf 25012299410) (lf 11840973199390) (lf 25012299410) (lf 25012299410)) (node (lf 6020121941324106766) (lf 15352406777904) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33873457) (lf 8317003675764778) (lf 33873457) (lf 33873457))) (node (node (lf 79509) (lf 30115938356) (lf 79509) (lf 79509)) (node (lf 8739122729) (lf 8952246255009832) (lf 8739122729) (lf 8739122729)) (node (lf 14872050501780) (lf 12112897269768) (lf 14872050501780) (lf 14872050501780)) (node (lf 17625267687608) (lf 14318368225336) (lf 17625267687608) (lf 17625267687608)))) (node (node (node (lf 10228231) (lf 199973) (lf 10228231) (lf 10228231)) (node (lf 24876765863) (lf 13763241601040) (lf 24876765863) (lf 24876765863)) (node (lf 8740698673) (lf 15417615614006) (lf 8740698673) (lf 8740698673)) (node (lf 58987) (lf 17612083853332) (lf 58987) (lf 58987))) (node (node (lf 88709) (lf 212301) (lf 88709) (lf 88709)) (node (lf 8468586023) (lf 20414749720) (lf 8468586023) (lf 8468586023)) (node (lf 31325523593) (lf 14522669618212) (lf 31325523593) (lf 31325523593)) (node (lf 29152811) (lf 11704606938150) (lf 29152811) (lf 29152811))) (node (node (lf 40184453) (lf 13421542128656) (lf 40184453) (lf 40184453)) (node (lf 8202250773) (lf 6556821374921758) (lf 8202250773) (lf 8202250773)) (node (lf 8389164252630158) (lf 15349992946744) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 124531) (lf 6697698719199280) (lf 124531) (lf 124531))) (node (node (lf 25443857) (lf 27700010048) (lf 25443857) (lf 25443857)) (node (lf 8471737907) (lf 14041878659116) (lf 8471737907) (lf 8471737907)) (node (lf 126675) (lf 17610473240584) (lf 126675) (lf 126675)) (node (lf 66975419) (lf 17617720998972) (lf 66975419) (lf 66975419)))) (node (node (node (lf 9804456457) (lf 208171) (lf 9804456457) (lf 9804456457)) (node (lf 6486041818646664) (lf 8949631693648912) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 5769115597764849712) (lf 8952248670928954) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 27576901) (lf 8385584908751908) (lf 27576901) (lf 27576901))) (node (node (lf 27824824975) (lf 210267) (lf 27824824975) (lf 27824824975)) (node (lf 5444222897855679502) (lf 7894101596861464) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 8177645701662856) (lf 17622159654948) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62248653) (lf 16377544472614) (lf 62248653) (lf 62248653))) (node (node (lf 48049799) (lf 17480959458328) (lf 48049799) (lf 48049799)) (node (lf 15986880039) (lf 7261745772531742) (lf 15986880039) (lf 15986880039)) (node (lf 13040392721) (lf 14527778299972) (lf 13040392721) (lf 13040392721)) (node (lf 125653) (lf 8316592164207664) (lf 125653) (lf 125653))) (node (node (lf 5263726381305709572) (lf 10464699887632) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 13081846043802) (lf 26862446638) (lf 13081846043802) (lf 13081846043802)) (node (lf 56994505) (lf 12113702576142) (lf 56994505) (lf 56994505)) (node (lf 6885977045520137278) (lf 17623895038012) (lf 6885977045520137278) (lf 6885977045520137278))))) (node (node (node (node (lf 75397) (lf 201607) (lf 75397) (lf 75397)) (node (lf 15829951401606) (lf 8947707548285968) (lf 15829951401606) (lf 15829951401606)) (node (lf 8740695583) (lf 15420568410158) (lf 8740695583) (lf 8740695583)) (node (lf 128723) (lf 6203876797598740) (lf 128723) (lf 128723))) (node (node (lf 27017945737) (lf 210235) (lf 27017945737) (lf 27017945737)) (node (lf 31455794826) (lf 5921852599843864) (lf 31455794826) (lf 31455794826)) (node (lf 8036632260609156) (lf 7895482965728332) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27577895) (lf 7331015810904100) (lf 27577895) (lf 27577895))) (node (node (lf 9575653213215752) (lf 199021) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 23801975441) (lf 11566092144670) (lf 23801975441) (lf 23801975441)) (node (lf 31863445189) (lf 16795916888106) (lf 31863445189) (lf 31863445189)) (node (lf 32139496654) (lf 13079533877290) (lf 32139496654) (lf 32139496654))) (node (node (lf 14868143220872) (lf 14594746656812) (lf 14868143220872) (lf 14868143220872)) (node (lf 24608853655) (lf 7893828866436136) (lf 24608853655) (lf 24608853655)) (node (lf 109267) (lf 6203875186985992) (lf 109267) (lf 109267)) (node (lf 64869049) (lf 14317562918962) (lf 64869049) (lf 64869049)))) (node (node (node (lf 70277) (lf 206095) (lf 70277) (lf 70277)) (node (lf 7661177353) (lf 7893138450438160) (lf 7661177353) (lf 7661177353)) (node (lf 5733016363415923758) (lf 15420836846644) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 114335) (lf 6697282644239380) (lf 114335) (lf 114335))) (node (node (lf 53288587) (lf 198981) (lf 53288587) (lf 53288587)) (node (lf 45438629) (lf 7470652178059288) (lf 45438629) (lf 45438629)) (node (lf 10890807817) (lf 14523469160462) (lf 10890807817) (lf 10890807817)) (node (lf 27562537) (lf 8176265381054500) (lf 27562537) (lf 27562537))) (node (node (lf 47000211) (lf 199555) (lf 47000211) (lf 47000211)) (node (lf 16655125669522) (lf 21220056094) (lf 16655125669522) (lf 16655125669522)) (node (lf 32132931275) (lf 16247773255728) (lf 32132931275) (lf 32132931275)) (node (lf 28627505) (lf 9021515756511274) (lf 28627505) (lf 28627505))) (node (node (lf 5155429569463331854) (lf 15419383005238) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 7664325145) (lf 23102253100) (lf 7664325145) (lf 7664325145)) (node (lf 61017) (lf 8597099701624840) (lf 61017) (lf 61017)) (node (lf 17624996098232) (lf 16792278825016) (lf 17624996098232) (lf 17624996098232)))) (node (node (node (lf 39654023) (lf 208165) (lf 39654023) (lf 39654023)) (node (lf 31321313959) (lf 15412515334160) (lf 31321313959) (lf 31321313959)) (node (lf 17071673) (lf 13768878751802) (lf 17071673) (lf 17071673)) (node (lf 124645) (lf 11429460593700) (lf 124645) (lf 124645))) (node (node (lf 73231) (lf 215375) (lf 73231) (lf 73231)) (node (lf 14911036943) (lf 15413589072920) (lf 14911036943) (lf 14911036943)) (node (lf 31329718981) (lf 14523743364132) (lf 31329718981) (lf 31329718981)) (node (lf 65919723) (lf 6697147621204006) (lf 65919723) (lf 65919723))) (node (node (lf 77335) (lf 13425300239376) (lf 77335) (lf 77335)) (node (lf 15718443541) (lf 8949358694788126) (lf 15718443541) (lf 15718443541)) (node (lf 13040393805) (lf 29985120316) (lf 13040393805) (lf 13040393805)) (node (lf 64874163) (lf 8386548592046128) (lf 64874163) (lf 64874163))) (node (node (lf 25461273) (lf 14183106911304) (lf 25461273) (lf 25461273)) (node (lf 16524801587) (lf 17477865603116) (lf 16524801587) (lf 16524801587)) (node (lf 114327) (lf 8387367857063944) (lf 114327) (lf 114327)) (node (lf 65923821) (lf 16381571008572) (lf 65923821) (lf 65923821)))) (node (node (node (lf 4758336132710927364) (lf 215343) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 8175442375036040) (lf 14587878473744) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 104131) (lf 15420031537216) (lf 104131) (lf 104131)) (node (lf 30722629) (lf 12116655366180) (lf 30722629) (lf 30722629))) (node (node (lf 7258857692533894) (lf 213345) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 12869165) (lf 14588952215576) (lf 12869165) (lf 12869165)) (node (lf 20223499) (lf 29974100006) (lf 20223499) (lf 20223499)) (node (lf 62245549) (lf 6697148158074922) (lf 62245549) (lf 62245549))) (node (node (lf 14955029) (lf 13424767036446) (lf 14955029) (lf 14955029)) (node (lf 5586648824694721558) (lf 7473126884546590) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 25469457) (lf 5780013451320328) (lf 25469457) (lf 25469457)) (node (lf 33353271) (lf 8177091625394224) (lf 33353271) (lf 33353271))) (node (node (lf 15691170269828) (lf 10464704606224) (lf 15691170269828) (lf 15691170269828)) (node (lf 17205014647962) (lf 30089963566) (lf 17205014647962) (lf 17205014647962)) (node (lf 115417) (lf 9019312975142926) (lf 115417) (lf 115417)) (node (lf 34291441343) (lf 9021518440865854) (lf 34291441343) (lf 34291441343))))) (node (node (node (node (lf 99975) (lf 206083) (lf 99975) (lf 99975)) (node (lf 7661178405) (lf 6415119933788176) (lf 7661178405) (lf 7661178405)) (node (lf 17062723103) (lf 15417615608884) (lf 17062723103) (lf 17062723103)) (node (lf 128667) (lf 11702191019028) (lf 128667) (lf 128667))) (node (node (lf 7047339141565572) (lf 199997) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 14642600491) (lf 10878095211544) (lf 14642600491) (lf 14642600491)) (node (lf 27038279) (lf 15346759126024) (lf 27038279) (lf 27038279)) (node (lf 62771943) (lf 13078728570916) (lf 62771943) (lf 62771943))) (node (node (lf 23794622089) (lf 205711) (lf 23794622089) (lf 23794622089)) (node (lf 46487696) (lf 7259546749259806) (lf 46487696) (lf 46487696)) (node (lf 54893253) (lf 14524551819312) (lf 54893253) (lf 54893253)) (node (lf 29153897) (lf 16240641865770) (lf 29153897) (lf 29153897))) (node (node (lf 79507) (lf 17480964701228) (lf 79507) (lf 79507)) (node (lf 8668436978558118) (lf 14041341788200) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 109141) (lf 9018624975064072) (lf 109141) (lf 109141)) (node (lf 64344793) (lf 7331430006815794) (lf 64344793) (lf 64344793)))) (node (node (node (lf 76421) (lf 206101) (lf 76421) (lf 76421)) (node (lf 14107828777) (lf 13763241597968) (lf 14107828777) (lf 14107828777)) (node (lf 34275683999) (lf 12806267106358) (lf 34275683999) (lf 34275683999)) (node (lf 34553049809) (lf 12664263700500) (lf 34553049809) (lf 34553049809))) (node (node (lf 45425291) (lf 206149) (lf 45425291) (lf 45425291)) (node (lf 31856089765) (lf 6415395885439000) (lf 31856089765) (lf 31856089765)) (node (lf 5912387943877872708) (lf 15346493835284) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31333388969) (lf 8599302482993188) (lf 31333388969) (lf 31333388969))) (node (node (lf 76309) (lf 211867) (lf 76309) (lf 76309)) (node (lf 15718443571) (lf 15414394379294) (lf 15718443571) (lf 15718443571)) (node (lf 32132931215) (lf 17622162800688) (lf 32132931215) (lf 32132931215)) (node (lf 33870417) (lf 9023439901874218) (lf 33870417) (lf 33870417))) (node (node (lf 15281266963606) (lf 14594750326842) (lf 15281266963606) (lf 15281266963606)) (node (lf 10981448363298840) (lf 12530047020076) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 60951) (lf 7331012052807688) (lf 60951) (lf 60951)) (node (lf 33355323) (lf 8177092699136056) (lf 33355323) (lf 33355323)))) (node (node (node (lf 43851399) (lf 207143) (lf 43851399) (lf 43851399)) (node (lf 31319216805) (lf 7049400708787216) (lf 31319216805) (lf 31319216805)) (node (lf 17070649) (lf 15418152484922) (lf 17070649) (lf 17070649)) (node (lf 118467) (lf 6204153822991396) (lf 118467) (lf 118467))) (node (node (lf 10615537167) (lf 211285) (lf 10615537167) (lf 10615537167)) (node (lf 8468059663) (lf 14176633776152) (lf 8468059663) (lf 8468059663)) (node (lf 29180138121) (lf 15349987703844) (lf 29180138121) (lf 29180138121)) (node (lf 62772939) (lf 9019316196368422) (lf 62772939) (lf 62772939))) (node (node (lf 40185491) (lf 15419373043728) (lf 40185491) (lf 40185491)) (node (lf 15717386773) (lf 8949633572697118) (lf 15717386773) (lf 15717386773)) (node (lf 21274185) (lf 31733897276) (lf 21274185) (lf 21274185)) (node (lf 15733664309) (lf 13492657616944) (lf 15733664309) (lf 15733664309))) (node (node (lf 22051) (lf 15420594372684) (lf 22051) (lf 22051)) (node (lf 5660817894048289818) (lf 7895066353897516) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8670640303869078) (lf 8599298724896776) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 67237100) (lf 16383181627452) (lf 67237100) (lf 67237100)))) (node (node (node (lf 4758337233298133508) (lf 198961) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14376787499) (lf 7261743893483536) (lf 14376787499) (lf 14376787499)) (node (lf 5840188786643076100) (lf 15420568410176) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64344805) (lf 8174890991509540) (lf 64344805) (lf 64344805))) (node (node (lf 14177456166022) (lf 220075) (lf 14177456166022) (lf 14177456166022)) (node (lf 8737021457) (lf 7261744967225368) (lf 8737021457) (lf 8737021457)) (node (lf 53843595) (lf 15348110221354) (lf 53843595) (lf 53843595)) (node (lf 29152847) (lf 8315629286219818) (lf 29152847) (lf 29152847))) (node (node (lf 20574972553) (lf 14182426123294) (lf 20574972553) (lf 20574972553)) (node (lf 25684176563) (lf 8952244912832542) (lf 25684176563) (lf 25684176563)) (node (lf 28105872017) (lf 9016975707610120) (lf 28105872017) (lf 28105872017)) (node (lf 126695) (lf 9021516561817648) (lf 126695) (lf 126695))) (node (node (lf 7394316839) (lf 7469551592681488) (lf 7394316839) (lf 7394316839)) (node (lf 8740170285) (lf 13768341875758) (lf 8740170285) (lf 8740170285)) (node (lf 111257) (lf 15962004813838) (lf 111257) (lf 111257)) (node (lf 8989227831901374) (lf 8319481066606660) (lf 8989227831901374) (lf 8989227831901374)))))) (node (node (node (node (node (lf 5637) (lf 33866305) (lf 8390129521055848) (lf 5637)) (node (lf 5299825684776764422) (lf 10877018323984) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 21723960600620) (lf 17479744648238) (lf 21723960600620) (lf 21723960600620)) (node (lf 63051) (lf 6203739358644244) (lf 63051) (lf 63051))) (node (node (lf 27017941639) (lf 219445) (lf 27017941639) (lf 27017941639)) (node (lf 5372024291182003210) (lf 7473125005498384) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 28641168005) (lf 15421642156096) (lf 28641168005) (lf 28641168005)) (node (lf 62245541) (lf 6486178557617188) (lf 62245541) (lf 62245541))) (node (node (lf 12853775) (lf 207203) (lf 12853775) (lf 12853775)) (node (lf 8737020433) (lf 7473126079240216) (lf 8737020433) (lf 8737020433)) (node (lf 14651005509) (lf 14525355555882) (lf 14651005509) (lf 14651005509)) (node (lf 29138479) (lf 12254899627050) (lf 29138479) (lf 29138479))) (node (node (lf 29173822101) (lf 17480961031198) (lf 29173822101) (lf 29173822101)) (node (lf 25684176535) (lf 22565379112) (lf 25684176535) (lf 25684176535)) (node (lf 30253879953) (lf 6485212726839304) (lf 30253879953) (lf 30253879953)) (node (lf 66973367) (lf 8601228238968880) (lf 66973367) (lf 66973367)))) (node (node (node (lf 68101) (lf 198921) (lf 68101) (lf 68101)) (node (lf 14105727527) (lf 7470651104317456) (lf 14105727527) (lf 14105727527)) (node (lf 17062196783) (lf 28476211252) (lf 17062196783) (lf 17062196783)) (node (lf 49759) (lf 6486038971179028) (lf 49759) (lf 49759))) (node (node (lf 71179) (lf 205119) (lf 71179) (lf 71179)) (node (lf 14642600485) (lf 7892177451498520) (lf 14642600485) (lf 14642600485)) (node (lf 60661447) (lf 14311926571016) (lf 60661447) (lf 60661447)) (node (lf 62770887) (lf 16377276037156) (lf 62770887) (lf 62770887))) (node (node (lf 54878865) (lf 199029) (lf 54878865) (lf 54878865)) (node (lf 15449483827) (lf 11840970053662) (lf 15449483827) (lf 15449483827)) (node (lf 10892381711) (lf 15349990849584) (lf 10892381711) (lf 10892381711)) (node (lf 29151825) (lf 9020278805920810) (lf 29151825) (lf 29151825))) (node (node (lf 49102491) (lf 51150900) (lf 49102491) (lf 49102491)) (node (lf 8739122741) (lf 7895065817026600) (lf 8739122741) (lf 8739122741)) (node (lf 32940337813) (lf 8174474916549640) (lf 32940337813) (lf 32940337813)) (node (lf 67482297) (lf 9023990731434034) (lf 67482297) (lf 67482297)))) (node (node (node (lf 51726981) (lf 217375) (lf 51726981) (lf 51726981)) (node (lf 24874667685) (lf 12526286301200) (lf 24874667685) (lf 24874667685)) (node (lf 34141465758) (lf 14043220836406) (lf 34141465758) (lf 34141465758)) (node (lf 52837) (lf 14313536387092) (lf 52837) (lf 52837))) (node (node (lf 88721) (lf 214345) (lf 88721) (lf 88721)) (node (lf 8468586027) (lf 7470927055968280) (lf 8468586027) (lf 8468586027)) (node (lf 27030030985) (lf 28358768660) (lf 27030030985) (lf 27030030985)) (node (lf 120427) (lf 8601226628356132) (lf 120427) (lf 120427))) (node (node (lf 9716666118187524) (lf 221567) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 15717393957) (lf 14177439082526) (lf 15717393957) (lf 15717393957)) (node (lf 8389164252632262) (lf 16797529598002) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 12956659814015024) (lf 8597242509288496) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 17055257) (lf 26894700608) (lf 17055257) (lf 17055257)) (node (lf 48583321) (lf 7260785578898476) (lf 48583321) (lf 48583321)) (node (lf 126681) (lf 15961199507464) (lf 126681) (lf 126681)) (node (lf 128699) (lf 16243326221372) (lf 128699) (lf 128699)))) (node (node (node (lf 70153) (lf 203051) (lf 70153) (lf 70153)) (node (lf 31321318057) (lf 7049675586696208) (lf 31321318057) (lf 31321318057)) (node (lf 17068593) (lf 8950599403475002) (lf 17068593) (lf 17068593)) (node (lf 117349) (lf 7330053738222628) (lf 117349) (lf 117349))) (node (node (lf 27821153931) (lf 210263) (lf 27821153931) (lf 27821153931)) (node (lf 14910508559) (lf 7893826718952472) (lf 14910508559) (lf 14910508559)) (node (lf 8177095005538440) (lf 16247770109988) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 121453) (lf 14315952306214) (lf 121453) (lf 121453))) (node (node (lf 48049811) (lf 14182424550424) (lf 48049811) (lf 48049811)) (node (lf 7664854567) (lf 15414394388510) (lf 7664854567) (lf 7664854567)) (node (lf 13040392777) (lf 34415116348) (lf 13040392777) (lf 13040392777)) (node (lf 125683) (lf 16791205083184) (lf 125683) (lf 125683))) (node (node (lf 5263726381306497570) (lf 17484863044704) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 33738815147) (lf 7895890987624492) (lf 33738815147) (lf 33738815147)) (node (lf 25473609) (lf 11426507803662) (lf 25473609) (lf 25473609)) (node (lf 6886012574028577854) (lf 17623358165052) (lf 6886012574028577854) (lf 6886012574028577854))))) (node (node (node (node (lf 4650039322884967428) (lf 67501793) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 24471752326) (lf 7047751441333264) (lf 24471752326) (lf 24471752326)) (node (lf 8740697631) (lf 34124365870) (lf 8740697631) (lf 8740697631)) (node (lf 128735) (lf 6696320571557908) (lf 128735) (lf 128735))) (node (node (lf 22722974341) (lf 220471) (lf 22722974341) (lf 22722974341)) (node (lf 31455795371) (lf 7895887229528080) (lf 31455795371) (lf 31455795371)) (node (lf 8036632798268098) (lf 7895344989902920) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8601235784829092) (lf 8597240898675748) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 21242377) (lf 207209) (lf 21242377) (lf 21242377)) (node (lf 12866065) (lf 8952244107526168) (lf 12866065) (lf 12866065)) (node (lf 11688645606021706) (lf 15971283161130) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 34288291535) (lf 12667216490538) (lf 34288291535) (lf 34288291535))) (node (node (lf 14868143221908) (lf 23102248995) (lf 14868143221908) (lf 14868143221908)) (node (lf 25683650215) (lf 13766462826536) (lf 25683650215) (lf 25683650215)) (node (lf 15421268398224) (lf 8174062599686152) (lf 15421268398224) (lf 15421268398224)) (node (lf 64875193) (lf 8316180115779634) (lf 64875193) (lf 64875193)))) (node (node (node (lf 9710085) (lf 208137) (lf 9710085) (lf 9710085)) (node (lf 7663276581) (lf 11839094151184) (lf 7663276581) (lf 7663276581)) (node (lf 17062194719) (lf 15420031537204) (lf 17062194719) (lf 17062194719)) (node (lf 115423) (lf 8597101312237588) (lf 115423) (lf 115423))) (node (node (lf 87691) (lf 219457) (lf 87691) (lf 87691)) (node (lf 23801976485) (lf 6415121007530008) (lf 23801976485) (lf 23801976485)) (node (lf 102985) (lf 15972884860936) (lf 102985) (lf 102985)) (node (lf 8671741968485542) (lf 8316590553594916) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 13380115) (lf 207221) (lf 13380115) (lf 13380115)) (node (lf 32529542323) (lf 7470927861274654) (lf 32529542323) (lf 32529542323)) (node (lf 6020685853485732878) (lf 15971284734000) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29139505) (lf 8177090820087850) (lf 29139505) (lf 29139505))) (node (node (lf 78996) (lf 34142485556) (lf 78996) (lf 78996)) (node (lf 8739122713) (lf 12804923350060) (lf 8739122713) (lf 8739122713)) (node (lf 16796599297172) (lf 7330462296989704) (lf 16796599297172) (lf 16796599297172)) (node (lf 17625267679416) (lf 15967641958456) (lf 17625267679416) (lf 17625267679416)))) (node (node (node (lf 10231303) (lf 202021) (lf 10231303) (lf 10231303)) (node (lf 23800925833) (lf 14038120556560) (lf 23800925833) (lf 23800925833)) (node (lf 17071677) (lf 17479207780406) (lf 17071677) (lf 17071677)) (node (lf 6381115388755739682) (lf 8599300335509524) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 105093) (lf 216397) (lf 105093) (lf 105093)) (node (lf 6589009423) (lf 20417895448) (lf 6589009423) (lf 6589009423)) (node (lf 29180138181) (lf 15347303339044) (lf 29180138181) (lf 29180138181)) (node (lf 28087851) (lf 6274935152992294) (lf 28087851) (lf 28087851))) (node (node (lf 55915157) (lf 13423421184016) (lf 55915157) (lf 55915157)) (node (lf 15719494197) (lf 12528167971870) (lf 15719494197) (lf 15719494197)) (node (lf 8389164117101710) (lf 14527775154232) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32303731) (lf 7331017421516848) (lf 32303731) (lf 32303731))) (node (node (lf 25461279) (lf 28505319488) (lf 25461279) (lf 25461279)) (node (lf 8471737899) (lf 14179318136876) (lf 8471737899) (lf 8471737899)) (node (lf 108183) (lf 7331424369671176) (lf 108183) (lf 108183)) (node (lf 65922747) (lf 14319978842172) (lf 65922747) (lf 65922747)))) (node (node (node (lf 9808650761) (lf 216365) (lf 9808650761) (lf 9808650761)) (node (lf 8175442375036068) (lf 13763241607184) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 35395) (lf 14045636759616) (lf 35395) (lf 35395)) (node (lf 27576869) (lf 9018903611069476) (lf 27576869) (lf 27576869))) (node (node (lf 27824823947) (lf 212315) (lf 27824823947) (lf 27824823947)) (node (lf 90673) (lf 13764315349016) (lf 90673) (lf 90673)) (node (lf 104011) (lf 14522670142502) (lf 104011) (lf 104011)) (node (lf 62248621) (lf 17614499772454) (lf 62248621) (lf 62248621))) (node (node (lf 78361) (lf 13423424854046) (lf 78361) (lf 78361)) (node (lf 7395364375) (lf 7472852006637598) (lf 7395364375) (lf 7395364375)) (node (lf 21273105) (lf 15971293122640) (lf 21273105) (lf 21273105)) (node (lf 64342741) (lf 8386960908909616) (lf 64342741) (lf 64342741))) (node (node (lf 30781297317) (lf 10464701460496) (lf 30781297317) (lf 30781297317)) (node (lf 17205419664554) (lf 27400366126) (lf 17205419664554) (lf 17205419664554)) (node (lf 111317) (lf 6697144399978510) (lf 111317) (lf 111317)) (node (lf 34560929519) (lf 17624163474492) (lf 34560929519) (lf 34560929519))))) (node (node (node (node (lf 99973) (lf 201987) (lf 99973) (lf 99973)) (node (lf 30917873286) (lf 6063276210278416) (lf 30917873286) (lf 30917873286)) (node (lf 17062723127) (lf 15420836846638) (lf 17062723127) (lf 17062723127)) (node (lf 108187) (lf 6204151675507732) (lf 108187) (lf 108187))) (node (node (lf 27022140041) (lf 212283) (lf 27022140041) (lf 27022140041)) (node (lf 88621) (lf 6062590089247768) (lf 88621) (lf 88621)) (node (lf 8036632797480068) (lf 7895895282591820) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29150759) (lf 8175440747327524) (lf 29150759) (lf 29150759))) (node (node (lf 38084233) (lf 203117) (lf 38084233) (lf 38084233)) (node (lf 23801712784) (lf 6555859302240286) (lf 23801712784) (lf 23801712784)) (node (lf 53843653) (lf 17620550615082) (lf 53843653) (lf 53843653)) (node (lf 34154075342) (lf 13491852310570) (lf 34154075342) (lf 34154075342))) (node (node (lf 79387) (lf 15416273426467) (lf 79387) (lf 79387)) (node (lf 33199842983) (lf 7049678807921704) (lf 33199842983) (lf 33199842983)) (node (lf 108227) (lf 11425702497288) (lf 108227) (lf 108227)) (node (lf 67496681) (lf 16241715607602) (lf 67496681) (lf 67496681)))) (node (node (node (lf 39129733) (lf 220433) (lf 39129733) (lf 39129733)) (node (lf 14107824677) (lf 8948669620967440) (lf 14107824677) (lf 14107824677)) (node (lf 25684700831) (lf 15421642156084) (lf 25684700831) (lf 25684700831)) (node (lf 115297) (lf 7330601346556948) (lf 115297) (lf 115297))) (node (node (lf 44906123) (lf 200005) (lf 44906123) (lf 44906123)) (node (lf 31855040165) (lf 7892864646271000) (lf 31855040165) (lf 31855040165)) (node (lf 14116229701) (lf 15348102881294) (lf 14116229701) (lf 14116229701)) (node (lf 12673603213496360) (lf 8317002870458404) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 47001235) (lf 201607) (lf 47001235) (lf 47001235)) (node (lf 8202250803) (lf 12528165346334) (lf 8202250803) (lf 8202250803)) (node (lf 28105873039) (lf 16383601597488) (lf 28105873039) (lf 28105873039)) (node (lf 33872465) (lf 8319477576945706) (lf 33872465) (lf 33872465))) (node (node (lf 25677346447) (lf 26221248570) (lf 25677346447) (lf 25677346447)) (node (lf 8739115545) (lf 14041878652972) (lf 8739115545) (lf 8739115545)) (node (lf 45591) (lf 9019312169836552) (lf 45591) (lf 45591)) (node (lf 128635) (lf 17616915691576) (lf 128635) (lf 128635)))) (node (node (node (lf 43848327) (lf 197927) (lf 43848327) (lf 43848327)) (node (lf 31317118601) (lf 17474107500560) (lf 31317118601) (lf 31317118601)) (node (lf 17331158585) (lf 14043757707322) (lf 17331158585) (lf 17331158585)) (node (lf 117443) (lf 7329778860313636) (lf 117443) (lf 117443))) (node (node (lf 10607664651) (lf 216399) (lf 10607664651) (lf 10607664651)) (node (lf 8468059687) (lf 20417898520) (lf 8468059687) (lf 8468059687)) (node (lf 29178038921) (lf 15348377084964) (lf 29178038921) (lf 29178038921)) (node (lf 62248651) (lf 7330466323521574) (lf 62248651) (lf 62248651))) (node (node (lf 8139287) (lf 26210238480) (lf 8139287) (lf 8139287)) (node (lf 8201194005) (lf 12803045880862) (lf 8201194005) (lf 8201194005)) (node (lf 21274189) (lf 31193878588) (lf 21274189) (lf 21274189)) (node (lf 65922739) (lf 8597654826151984) (lf 65922739) (lf 65922739))) (node (node (lf 25461265) (lf 15420057501768) (lf 25461265) (lf 25461265)) (node (lf 5658706694147429402) (lf 7191378906877996) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 126663) (lf 8177086256685064) (lf 126663) (lf 126663)) (node (lf 67496685) (lf 17618526308412) (lf 67496685) (lf 67496685)))) (node (node (node (lf 4758337232222555140) (lf 216367) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 8175442375035016) (lf 15412515340304) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 100933) (lf 17481623703616) (lf 100933) (lf 100933)) (node (lf 30722597) (lf 6697147352768548) (lf 30722597) (lf 30722597))) (node (node (lf 14175577117830) (lf 215393) (lf 14175577117830) (lf 14175577117830)) (node (lf 8737021481) (lf 15413589082136) (lf 8737021481) (lf 8737021481)) (node (lf 28089931) (lf 14527770435622) (lf 28089931) (lf 28089931)) (node (lf 62233261) (lf 6908254392180778) (lf 62233261) (lf 62233261))) (node (node (lf 7656974857) (lf 13425303909406) (lf 7656974857) (lf 7656974857)) (node (lf 5588619561984091174) (lf 7895339352758302) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 28105874121) (lf 9776435043336) (lf 28105874121) (lf 28105874121)) (node (lf 31247927) (lf 8317829114798128) (lf 31247927) (lf 31247927))) (node (node (lf 30645766788) (lf 7047339124469776) (lf 30645766788) (lf 30645766788)) (node (lf 8740173365) (lf 34124359726) (lf 8740173365) (lf 8740173365)) (node (lf 59093657) (lf 8386131711779854) (lf 59093657) (lf 59093657)) (node (lf 9024756340350174) (lf 8317831799152708) (lf 9024756340350174) (lf 9024756340350174))))) (node (node (node (node (lf 75403) (lf 207763) (lf 75403) (lf 75403)) (node (lf 5513169417) (lf 6555857423192080) (lf 5513169417) (lf 5513169417)) (node (lf 8471211567) (lf 15418152481844) (lf 8471211567) (lf 8471211567)) (node (lf 17209720673434) (lf 7330051590738964) (lf 17209720673434) (lf 17209720673434))) (node (node (lf 7048438653193348) (lf 203069) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 8199099941) (lf 7047752515075096) (lf 8199099941) (lf 8199099941)) (node (lf 5876288089845695494) (lf 14522662278152) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 64869095) (lf 13491047004196) (lf 64869095) (lf 64869095))) (node (node (lf 28089589385) (lf 211313) (lf 28089589385) (lf 28089589385)) (node (lf 46485648) (lf 7470652983365662) (lf 46485648) (lf 46485648)) (node (lf 62235341) (lf 15349185540144) (lf 62235341) (lf 62235341)) (node (lf 33873517) (lf 16378081343530) (lf 33873517) (lf 33873517))) (node (node (lf 79499) (lf 51144750) (lf 79499) (lf 79499)) (node (lf 8668436978558102) (lf 14178781265960) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 15725791765) (lf 6204150064894984) (lf 15725791765) (lf 15725791765)) (node (lf 64344761) (lf 8598067411450930) (lf 64344761) (lf 64344761)))) (node (node (node (lf 84613) (lf 211225) (lf 84613) (lf 84613)) (node (lf 14105727497) (lf 14038120553488) (lf 14105727497) (lf 14105727497)) (node (lf 25684438174) (lf 7049680686969910) (lf 25684438174) (lf 25684438174)) (node (lf 30257295568) (lf 7331013663420436) (lf 30257295568) (lf 30257295568))) (node (node (lf 88715) (lf 209221) (lf 88715) (lf 88715)) (node (lf 62218925) (lf 6556133374842904) (lf 62218925) (lf 62218925)) (node (lf 5912387943877872648) (lf 14522665423892) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 61197001) (lf 9021514951204900) (lf 61197001) (lf 61197001))) (node (node (lf 11422411283) (lf 213375) (lf 11422411283) (lf 11422411283)) (node (lf 8201201189) (lf 17475986545694) (lf 8201201189) (lf 8201201189)) (node (lf 32132404935) (lf 28366633010) (lf 32132404935) (lf 32132404935)) (node (lf 33870385) (lf 6486180168229936) (lf 33870385) (lf 33870385))) (node (node (lf 15281266963598) (lf 15419384053818) (lf 15281266963598) (lf 15281266963598)) (node (lf 10981929802289176) (lf 7190141956287532) (lf 10981929802289176) (lf 10981929802289176)) (node (lf 6165082517612825622) (lf 8175436989231112) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 32298555) (lf 8599305167347768) (lf 32298555) (lf 32298555)))) (node (node (node (lf 52240007) (lf 208167) (lf 52240007) (lf 52240007)) (node (lf 24874666633) (lf 7471613176998928) (lf 24874666633) (lf 24874666633)) (node (lf 17331157561) (lf 17479744651322) (lf 17331157561) (lf 17331157561)) (node (lf 124651) (lf 6485628801799204) (lf 124651) (lf 124651))) (node (node (lf 4865508142411944966) (lf 212309) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 14914706987) (lf 14588952209432) (lf 14914706987) (lf 14914706987)) (node (lf 31327621769) (lf 14527769911332) (lf 31327621769) (lf 31327621769)) (node (lf 62772907) (lf 9019453635322918) (lf 62772907) (lf 62772907))) (node (node (lf 41759383) (lf 13421544225816) (lf 41759383) (lf 41759383)) (node (lf 5550549658663143444) (lf 13765120655390) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 10892382737) (lf 31999188028) (lf 10892382737) (lf 10892382737)) (node (lf 15729994293) (lf 14317294483504) (lf 15729994293) (lf 15729994293))) (node (node (lf 26147) (lf 14596229081166) (lf 26147) (lf 26147)) (node (lf 25684698795) (lf 7262022529488940) (lf 25684698795) (lf 25684698795)) (node (lf 111193) (lf 9021511193108488) (lf 111193) (lf 111193)) (node (lf 65661164) (lf 16795500060732) (lf 65661164) (lf 65661164)))) (node (node (node (lf 20573393543) (lf 201009) (lf 20573393543) (lf 20573393543)) (node (lf 5370334616419582986) (lf 7472850127589392) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 5840189336398889988) (lf 17482160576576) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196997) (lf 8315628480913444) (lf 61196997) (lf 61196997))) (node (node (lf 74257) (lf 221537) (lf 74257) (lf 74257)) (node (lf 17064495) (lf 7472851201331224) (lf 17064495) (lf 17064495)) (node (lf 61710027) (lf 14523744937002) (lf 61710027) (lf 61710027)) (node (lf 29152815) (lf 8385998030921770) (lf 29152815) (lf 29152815))) (node (node (lf 24870465173) (lf 14594742986782) (lf 24870465173) (lf 24870465173)) (node (lf 24878343847) (lf 11842315376680) (lf 24878343847) (lf 24878343847)) (node (lf 30253883025) (lf 7328538151626760) (lf 30253883025) (lf 30253883025)) (node (lf 126647) (lf 8319478382252080) (lf 126647) (lf 126647))) (node (node (lf 5298136284355380230) (lf 7891764060893200) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 11122667829094444) (lf 17479207775278) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 47691) (lf 16236883769358) (lf 47691) (lf 47691)) (node (lf 131713) (lf 8601230923323460) (lf 131713) (lf 131713)))))) (node (node (node (node (node (lf 5639) (lf 26405626232896) (lf 5639) (lf 5639)) (node (lf 24606232199) (lf 6414432739015696) (lf 24606232199) (lf 24606232199)) (node (lf 97855) (lf 27669332014) (lf 97855) (lf 97855)) (node (lf 38427) (lf 6274108103346196) (lf 38427) (lf 38427))) (node (node (lf 27022135943) (lf 210231) (lf 27022135943) (lf 27022135943)) (node (lf 25144153739) (lf 7895337473710096) (lf 25144153739) (lf 25144153739)) (node (lf 30788651653) (lf 17483234322496) (lf 30788651653) (lf 30788651653)) (node (lf 64342725) (lf 12254094320676) (lf 64342725) (lf 64342725))) (node (node (lf 21242383) (lf 209251) (lf 21242383) (lf 21242383)) (node (lf 17064493) (lf 7895338547451928) (lf 17064493) (lf 17064493)) (node (lf 5984586550283113540) (lf 14526160865322) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17074789935) (lf 7330604299346986) (lf 17074789935) (lf 17074789935))) (node (node (lf 29173822089) (lf 13423427475496) (lf 29173822089) (lf 29173822089)) (node (lf 33201943223) (lf 15415736556584) (lf 33201943223) (lf 33201943223)) (node (lf 15421268400328) (lf 11288263542792) (lf 15421268400328) (lf 15421268400328)) (node (lf 64868023) (lf 9023440707180592) (lf 64868023) (lf 64868023)))) (node (node (node (lf 5509637) (lf 200969) (lf 5509637) (lf 5509637)) (node (lf 7661178377) (lf 7892863572529168) (lf 7661178377) (lf 7661178377)) (node (lf 17062196767) (lf 30089969716) (lf 17062196767) (lf 17062196767)) (node (lf 48719) (lf 12114507882516) (lf 48719) (lf 48719))) (node (node (lf 11279883) (lf 209815) (lf 11279883) (lf 11279883)) (node (lf 14645748269) (lf 8947708622027800) (lf 14645748269) (lf 14645748269)) (node (lf 54365831) (lf 14527762571272) (lf 54365831) (lf 54365831)) (node (lf 62770855) (lf 16789594470436) (lf 62770855) (lf 62770855))) (node (node (lf 28097979017) (lf 200053) (lf 28097979017) (lf 28097979017)) (node (lf 15450533427) (lf 6415396690745374) (lf 15450533427) (lf 15450533427)) (node (lf 14919441935) (lf 14526162438192) (lf 14919441935) (lf 14919441935)) (node (lf 29151793) (lf 7331841249937450) (lf 29151793) (lf 29151793))) (node (node (lf 49100435) (lf 27700010036) (lf 49100435) (lf 49100435)) (node (lf 7664855593) (lf 7895340694935592) (lf 7664855593) (lf 7664855593)) (node (lf 32939281045) (lf 8315212405953544) (lf 32939281045) (lf 32939281045)) (node (lf 61190841) (lf 13081412925496) (lf 61190841) (lf 61190841)))) (node (node (node (lf 69127) (lf 218399) (lf 69127) (lf 69127)) (node (lf 22726658697) (lf 12801165256720) (lf 22726658697) (lf 22726658697)) (node (lf 17480431529118) (lf 14180660314166) (lf 17480431529118) (lf 17480431529118)) (node (lf 54885) (lf 16237689075732) (lf 54885) (lf 54885))) (node (node (lf 105105) (lf 216393) (lf 105105) (lf 105105)) (node (lf 6589011471) (lf 7893139524179992) (lf 6589011471) (lf 6589011471)) (node (lf 31327621831) (lf 29969381396) (lf 31327621831) (lf 31327621831)) (node (lf 29153899) (lf 9023439096567844) (lf 29153899) (lf 29153899))) (node (node (lf 40184467) (lf 201089) (lf 40184467) (lf 40184467)) (node (lf 15717393941) (lf 14589757515806) (lf 15717393941) (lf 15717393941)) (node (lf 7825252091006094) (lf 17620552712242) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 12956659812966448) (lf 9019454977500208) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 25443865) (lf 27431573568) (lf 25443865) (lf 25443865)) (node (lf 24878076056) (lf 7894104281216044) (lf 24878076056) (lf 24878076056)) (node (lf 111255) (lf 16236078462984) (lf 111255) (lf 111255)) (node (lf 66975475) (lf 16380765699132) (lf 66975475) (lf 66975475)))) (node (node (node (lf 9804452357) (lf 204075) (lf 9804452357) (lf 9804452357)) (node (lf 31319216777) (lf 7471888054907920) (lf 31319216777) (lf 31319216777)) (node (lf 33849913) (lf 7895343110854714) (lf 33849913) (lf 33849913)) (node (lf 28627557) (lf 8174478674646052) (lf 28627557) (lf 28627557))) (node (node (lf 21378702983) (lf 214359) (lf 21378702983) (lf 21378702983)) (node (lf 5442533085787212814) (lf 12802240574488) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 8177644761352328) (lf 16797525927972) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 28613165) (lf 15965226039334) (lf 28613165) (lf 28613165))) (node (node (lf 41758343) (lf 14594741413912) (lf 41758343) (lf 41758343)) (node (lf 8470687271) (lf 17475986554910) (lf 8470687271) (lf 8470687271)) (node (lf 21273161) (lf 34393341500) (lf 21273161) (lf 21273161)) (node (lf 64349909) (lf 17615841949744) (lf 64349909) (lf 64349909))) (node (node (lf 5263725831013024772) (lf 5569595485728784) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25145726619) (lf 8952246791880748) (lf 25145726619) (lf 25145726619)) (node (lf 25473561) (lf 6204150870201358) (lf 25473561) (lf 25473561)) (node (lf 6886012574026480702) (lf 16386939738172) (lf 6886012574026480702) (lf 6886012574026480702))))) (node (node (node (node (lf 69253) (lf 131809) (lf 69253) (lf 69253)) (node (lf 30917873831) (lf 7469963909544976) (lf 30917873831) (lf 30917873831)) (node (lf 17062723131) (lf 15420031537198) (lf 17062723131) (lf 17062723131)) (node (lf 114331) (lf 7329639273875476) (lf 114331) (lf 114331))) (node (node (lf 27017941637) (lf 201017) (lf 27017941637) (lf 27017941637)) (node (lf 31452124810) (lf 8951418400057360) (lf 31452124810) (lf 31452124810)) (node (lf 7473132551373956) (lf 7895482428857416) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 118375) (lf 9019453366887460) (lf 118375) (lf 118375))) (node (node (lf 10884489737) (lf 209257) (lf 10884489737) (lf 10884489737)) (node (lf 17064465) (lf 6063278089326622) (lf 17064465) (lf 17064465)) (node (lf 11688645606021700) (lf 16246161070122) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 17486886587598) (lf 8316179042037802) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 7612489329617032) (lf 23103045676) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 25683650199) (lf 15415736559656) (lf 25683650199) (lf 25683650199)) (node (lf 15421267873936) (lf 8314800089090056) (lf 15421267873936) (lf 15421267873936)) (node (lf 67497705) (lf 8597655094587442) (lf 67497705) (lf 67497705)))) (node (node (node (lf 18098693) (lf 197903) (lf 18098693) (lf 18098693)) (node (lf 6587435529) (lf 7189451003418640) (lf 6587435529) (lf 6587435529)) (node (lf 17062190623) (lf 14183613110324) (lf 17062190623) (lf 17062190623)) (node (lf 114383) (lf 6486176410133524) (lf 114383) (lf 114383))) (node (node (lf 104075) (lf 220481) (lf 104075) (lf 104075)) (node (lf 46488235) (lf 6555858496933912) (lf 46488235) (lf 46488235)) (node (lf 14112034373) (lf 16246152157192) (lf 14112034373) (lf 14112034373)) (node (lf 119401) (lf 8598065532402724) (lf 119401) (lf 119401))) (node (node (lf 4938833749578622995) (lf 203659) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 32528492178) (lf 7893140329486366) (lf 32528492178) (lf 32528492178)) (node (lf 6020685853485730830) (lf 15972895346736) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33872489) (lf 8317828309491754) (lf 33872489) (lf 33872489))) (node (node (lf 81439) (lf 26220199990) (lf 81439) (lf 81439)) (node (lf 8739121705) (lf 23102250028) (lf 8739121705) (lf 8739121705)) (node (lf 16796195850388) (lf 8174887233413128) (lf 16796195850388) (lf 16796195850388)) (node (lf 16937801330872) (lf 16242520913976) (lf 16937801330872) (lf 16937801330872)))) (node (node (node (lf 18632199) (lf 204069) (lf 18632199) (lf 18632199)) (node (lf 31319216807) (lf 14175560034320) (lf 31319216807) (lf 31319216807)) (node (lf 17331158589) (lf 7895067696074806) (lf 17331158589) (lf 17331158589)) (node (lf 118501) (lf 8601224480872468) (lf 118501) (lf 118501))) (node (node (lf 105133) (lf 210255) (lf 105133) (lf 105133)) (node (lf 14911036967) (lf 13764315339800) (lf 14911036967) (lf 14911036967)) (node (lf 31327621829) (lf 14523474927652) (lf 31327621829) (lf 31327621829)) (node (lf 6525512327493358634) (lf 6486041387098150) (lf 6525512327493358634) (lf 6525512327493358634))) (node (node (lf 55913093) (lf 26210229264) (lf 55913093) (lf 55913093)) (node (lf 7664323093) (lf 7049402587835422) (lf 7664323093) (lf 7664323093)) (node (lf 107089) (lf 28371355708) (lf 107089) (lf 107089)) (node (lf 30729779) (lf 8175442357940272) (lf 30729779) (lf 30729779))) (node (node (lf 17052177) (lf 30115938368) (lf 17052177) (lf 17052177)) (node (lf 8202774059) (lf 14591636570156) (lf 8202774059) (lf 8202774059)) (node (lf 114375) (lf 7331836686534664) (lf 114375) (lf 114375)) (node (lf 65918651) (lf 15969252575292) (lf 65918651) (lf 65918651)))) (node (node (node (lf 9808654857) (lf 210223) (lf 9808654857) (lf 9808654857)) (node (lf 8174891678910600) (lf 14038120562704) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 101059) (lf 14183076237376) (lf 101059) (lf 101059)) (node (lf 28625477) (lf 6274934884556836) (lf 28625477) (lf 28625477))) (node (node (lf 27824823943) (lf 207763) (lf 27824823943) (lf 27824823943)) (node (lf 6589012521) (lf 14039194304536) (lf 6589012521) (lf 6589012521)) (node (lf 20748875) (lf 14523475451942) (lf 20748875) (lf 20748875)) (node (lf 31871310509) (lf 8177090283216934) (lf 31871310509) (lf 31871310509))) (node (node (lf 6565385) (lf 26213899294) (lf 6565385) (lf 6565385)) (node (lf 15986353703) (lf 7895064474849310) (lf 15986353703) (lf 15986353703)) (node (lf 25469513) (lf 16383609986128) (lf 25469513) (lf 25469513)) (node (lf 126583) (lf 7331842055243824) (lf 126583) (lf 126583))) (node (node (lf 23129574020) (lf 6414020422152208) (lf 23129574020) (lf 23129574020)) (node (lf 17205419664538) (lf 27669325870) (lf 17205419664538) (lf 17205419664538)) (node (lf 56994457) (lf 8315625528123406) (lf 56994457) (lf 56994457)) (node (lf 34560929471) (lf 17624968783932) (lf 34560929471) (lf 34560929471))))) (node (node (node (node (lf 71303) (lf 203659) (lf 71303) (lf 71303)) (node (lf 86569) (lf 11564211523600) (lf 86569) (lf 86569)) (node (lf 8740691487) (lf 17484844941358) (lf 8740691487) (lf 8740691487)) (node (lf 128715) (lf 6274520420209684) (lf 128715) (lf 128715))) (node (node (lf 27022144137) (lf 220475) (lf 27022144137) (lf 27022144137)) (node (lf 6588487205) (lf 10878090492952) (lf 6588487205) (lf 6588487205)) (node (lf 101959) (lf 8952251355283534) (lf 101959) (lf 101959)) (node (lf 31247911) (lf 8316178236731428) (lf 31247911) (lf 31247911))) (node (node (lf 46473871) (lf 209261) (lf 46473871) (lf 46473871)) (node (lf 46487720) (lf 11566095290398) (lf 46487720) (lf 46487720)) (node (lf 62233291) (lf 17622161227818) (lf 62233291) (lf 62233291)) (node (lf 34154073294) (lf 14316489177130) (lf 34154073294) (lf 34154073294))) (node (node (lf 15482395) (lf 15416273438252) (lf 15482395) (lf 15482395)) (node (lf 33201942183) (lf 7894103744345128) (lf 33201942183) (lf 33201942183)) (node (lf 124627) (lf 7329775102217224) (lf 124627) (lf 124627)) (node (lf 67496665) (lf 16791473518642) (lf 67496665) (lf 67496665)))) (node (node (node (lf 43324037) (lf 210195) (lf 43324037) (lf 43324037)) (node (lf 14103628297) (lf 19341007888) (lf 14103628297) (lf 14103628297)) (node (lf 34275686071) (lf 17483234322484) (lf 34275686071) (lf 34275686071)) (node (lf 33866321) (lf 8315763772384276) (lf 33866321) (lf 33866321))) (node (node (lf 53302923) (lf 202053) (lf 53302923) (lf 53302923)) (node (lf 62216875) (lf 11840163174424) (lf 62216875) (lf 62216875)) (node (lf 14112033289) (lf 16385203297294) (lf 14112033289) (lf 14112033289)) (node (lf 61198025) (lf 8177090014781476) (lf 61198025) (lf 61198025))) (node (node (lf 47003283) (lf 213919) (lf 47003283) (lf 47003283)) (node (lf 7664330277) (lf 12803044301854) (lf 7664330277) (lf 7664330277)) (node (lf 32132931271) (lf 16795918460976) (lf 32132931271) (lf 32132931271)) (node (lf 33872433) (lf 8390121199556650) (lf 33872433) (lf 33872433))) (node (node (lf 25677344399) (lf 14044994508858) (lf 25677344399) (lf 25677344399)) (node (lf 5622748059043647512) (lf 14591636564012) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 60999) (lf 7330599735944200) (lf 60999) (lf 60999)) (node (lf 33355379) (lf 7331430812122168) (lf 33355379) (lf 33355379)))) (node (node (node (lf 52236935) (lf 200999) (lf 52236935) (lf 52236935)) (node (lf 24876765861) (lf 6556819495873552) (lf 24876765861) (lf 24876765861)) (node (lf 17071665) (lf 14181197185082) (lf 17071665) (lf 17071665)) (node (lf 120551) (lf 8174203796737060) (lf 120551) (lf 120551))) (node (node (lf 6316368399) (lf 218447) (lf 6316368399) (lf 6316368399)) (node (lf 6319525391) (lf 13764315342872) (lf 6319525391) (lf 6319525391)) (node (lf 31325522569) (lf 28362962980) (lf 31325522569) (lf 31325522569)) (node (lf 62248619) (lf 8174891259944998) (lf 62248619) (lf 62248619))) (node (node (lf 14430743) (lf 14182422453264) (lf 14430743) (lf 14430743)) (node (lf 15719492133) (lf 7049677465744414) (lf 15719492133) (lf 15719492133)) (node (lf 10892384785) (lf 31197024316) (lf 10892384785) (lf 10892384785)) (node (lf 8813030826419378) (lf 9019867294363696) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 18979) (lf 14183643782220) (lf 18979) (lf 18979)) (node (lf 5660817894048293930) (lf 7261747651579948) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 102039) (lf 8317823746088968) (lf 102039) (lf 102039)) (node (lf 34425399532) (lf 15970863194172) (lf 34425399532) (lf 34425399532)))) (node (node (node (lf 4758337233296296964) (lf 219439) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 87595) (lf 17474107506704) (lf 87595) (lf 87595)) (node (lf 11428729413) (lf 14183613110336) (lf 11428729413) (lf 11428729413)) (node (lf 26511909) (lf 6908253586874404) (lf 26511909) (lf 26511909))) (node (node (lf 14177456430730) (lf 217441) (lf 14177456430730) (lf 14177456430730)) (node (lf 6589010449) (lf 17475181248536) (lf 6589010449) (lf 6589010449)) (node (lf 54368971) (lf 15972892725286) (lf 54368971) (lf 54368971)) (node (lf 16317982808236) (lf 7330466860392490) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 14955017) (lf 26213908510) (lf 14955017) (lf 14955017)) (node (lf 5588619561984091158) (lf 7895476791712798) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 28105874065) (lf 7328125834763272) (lf 28105874065) (lf 28105874065)) (node (lf 126707) (lf 8388197859500080) (lf 126707) (lf 126707))) (node (node (lf 30646815364) (lf 7188076613873680) (lf 30646815364) (lf 30646815364)) (node (lf 8740173357) (lf 12806265531438) (lf 8740173357) (lf 8740173357)) (node (lf 111305) (lf 9019450414097422) (lf 111305) (lf 111305)) (node (lf 9024756340341950) (lf 8388200543854660) (lf 9024756340341950) (lf 9024756340341950))))) (node (node (node (node (lf 99979) (lf 209815) (lf 99979) (lf 99979)) (node (lf 14103629349) (lf 11564216242192) (lf 14103629349) (lf 14103629349)) (node (lf 8471211551) (lf 26862452788) (lf 8471211551) (lf 8471211551)) (node (lf 25475669) (lf 8315214016566292) (lf 25475669) (lf 25475669))) (node (node (lf 7048439726935172) (lf 205117) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 14641550885) (lf 7188490004479000) (lf 14641550885) (lf 14641550885)) (node (lf 54366919) (lf 14523467587592) (lf 54366919) (lf 54366919)) (node (lf 61198023) (lf 14315683870756) (lf 61198023) (lf 61198023))) (node (node (lf 28097979023) (lf 216433) (lf 28097979023) (lf 28097979023)) (node (lf 23801712784) (lf 7892865451577374) (lf 23801712784) (lf 23801712784)) (node (lf 62233285) (lf 28366108720) (lf 62233285) (lf 62233285)) (node (lf 29153873) (lf 16790399776810) (lf 29153873) (lf 29153873))) (node (node (lf 95899) (lf 17596462) (lf 95899) (lf 95899)) (node (lf 8668024526163094) (lf 14591099699240) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 6128983214411523140) (lf 11700580406280) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64336569) (lf 9020279879662642) (lf 64336569) (lf 64336569)))) (node (node (node (lf 100997) (lf 213273) (lf 100997) (lf 100997)) (node (lf 14107824649) (lf 14175560031248) (lf 14107824649) (lf 14107824649)) (node (lf 34141467830) (lf 7894105623393334) (lf 34141467830) (lf 34141467830)) (node (lf 34418834648) (lf 8316176089247764) (lf 34418834648) (lf 34418834648))) (node (node (lf 105099) (lf 206151) (lf 105099) (lf 105099)) (node (lf 62216869) (lf 11840167893016) (lf 62216869) (lf 62216869)) (node (lf 5912387943877871624) (lf 14523470733332) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61196969) (lf 8319476771639332) (lf 61196969) (lf 61196969))) (node (node (lf 11422413333) (lf 215423) (lf 11422413333) (lf 11422413333)) (node (lf 8201201173) (lf 21223204894) (lf 8201201173) (lf 8201201173)) (node (lf 27836386959) (lf 29977245746) (lf 27836386959) (lf 27836386959)) (node (lf 27566641) (lf 12255704933424) (lf 27566641) (lf 27566641))) (node (node (lf 15281266961550) (lf 17480968371258) (lf 15281266961550) (lf 15281266961550)) (node (lf 24878338713) (lf 7893829403307052) (lf 24878338713) (lf 24878338713)) (node (lf 111315) (lf 9019861925654536) (lf 111315) (lf 111315)) (node (lf 130811) (lf 9021517635559480) (lf 130811) (lf 130811)))) (node (node (node (lf 43855495) (lf 214313) (lf 43855495) (lf 43855495)) (node (lf 31321313957) (lf 7893825645210640) (lf 31321313957) (lf 31321313957)) (node (lf 17070641) (lf 7191380785926202) (lf 17070641) (lf 17070641)) (node (lf 120515) (lf 11704338502692) (lf 120515) (lf 120515))) (node (node (lf 4866635141830415366) (lf 217429) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 14910510607) (lf 15413589075992) (lf 14910510607) (lf 14910510607)) (node (lf 31329718921) (lf 15352403632164) (lf 31329718921) (lf 31329718921)) (node (lf 65918635) (lf 12666679619622) (lf 65918635) (lf 65918635))) (node (node (lf 40185479) (lf 26212326424) (lf 40185479) (lf 40185479)) (node (lf 5552520258781471764) (lf 14039999610910) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 25469519) (lf 32804497468) (lf 25469519) (lf 25469519)) (node (lf 25579378755636) (lf 15966568216624) (lf 25579378755636) (lf 25579378755636))) (node (node (lf 84517) (lf 15420862808142) (lf 84517) (lf 84517)) (node (lf 25684698779) (lf 7895341231806508) (lf 25684698779) (lf 25684698779)) (node (lf 25473621) (lf 8319473013542920) (lf 25473621) (lf 25473621)) (node (lf 67234028) (lf 17620136927292) (lf 67234028) (lf 67234028)))) (node (node (node (lf 22720877191) (lf 203057) (lf 22720877191) (lf 22720877191)) (node (lf 5372024291182269986) (lf 7895062595801104) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 5840189336935760900) (lf 14596199980096) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61196965) (lf 8385997225615396) (lf 61196965) (lf 61196965))) (node (node (lf 4464137) (lf 197987) (lf 4464137) (lf 4464137)) (node (lf 12869137) (lf 7895063669542936) (lf 12869137) (lf 12869137)) (node (lf 54367883) (lf 14524550246442) (lf 54367883) (lf 54367883)) (node (lf 33349223) (lf 8597104265027626) (lf 33349223) (lf 33349223))) (node (node (lf 24870465161) (lf 15414394373662) (lf 24870465161) (lf 24870465161)) (node (lf 24878343831) (lf 7893141671663656) (lf 24878343831) (lf 24878343831)) (node (lf 30253882057) (lf 5851894024521736) (lf 30253882057) (lf 30253882057)) (node (lf 66973427) (lf 8389847126954032) (lf 66973427) (lf 66973427))) (node (node (lf 5299825684777029154) (lf 8947295231422480) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 11122667829094444) (lf 24981304366) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 63069) (lf 16374323247118) (lf 63069) (lf 63069)) (node (lf 33881697) (lf 8319482677219408) (lf 33881697) (lf 33881697)))))) (node (node (node (node (node (lf 34311) (lf 131839) (lf 34311) (lf 34311)) (node (lf 31052354215) (lf 6555170228419600) (lf 31052354215) (lf 31052354215)) (node (lf 8740697655) (lf 28476211246) (lf 8740697655) (lf 8740697655)) (node (lf 63003) (lf 6485214337452052) (lf 63003) (lf 63003))) (node (node (lf 20573393541) (lf 213303) (lf 20573393541) (lf 20573393541)) (node (lf 31590275755) (lf 7473262444452880) (lf 31590275755) (lf 31590275755)) (node (lf 30791801541) (lf 17484844941376) (lf 30791801541) (lf 30791801541)) (node (lf 64342693) (lf 6697284791723044) (lf 64342693) (lf 64342693))) (node (node (lf 10884489743) (lf 201065) (lf 10884489743) (lf 10884489743)) (node (lf 12868113) (lf 7895475986406424) (lf 12868113) (lf 12868113)) (node (lf 11687544482993220) (lf 14527771484202) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 6597710727469374510) (lf 8597241703982122) (lf 6597710727469374510) (lf 6597710727469374510))) (node (node (lf 12664958429320) (lf 26216529960) (lf 12664958429320) (lf 12664958429320)) (node (lf 24878337687) (lf 17477328722984) (lf 24878337687) (lf 24878337687)) (node (lf 14390073069712) (lf 6907425195051016) (lf 14390073069712) (lf 14390073069712)) (node (lf 67497717) (lf 9023578146135088) (lf 67497717) (lf 67497717)))) (node (node (node (lf 9703941) (lf 201993) (lf 9703941) (lf 9703941)) (node (lf 14107824679) (lf 6415394811697168) (lf 14107824679) (lf 14107824679)) (node (lf 8470158879) (lf 34124365876) (lf 8470158879) (lf 8470158879)) (node (lf 65119) (lf 7330463907602452) (lf 65119) (lf 65119))) (node (node (lf 73355) (lf 211265) (lf 73355) (lf 73355)) (node (lf 14645746213) (lf 6063277284020248) (lf 14645746213) (lf 14645746213)) (node (lf 60657287) (lf 14311929716744) (lf 60657287) (lf 60657287)) (node (lf 64868007) (lf 17614231336996) (lf 64868007) (lf 64868007))) (node (node (lf 14317311564936) (lf 202101) (lf 14317311564936) (lf 14317311564936)) (node (lf 32664022707) (lf 6556134180149278) (lf 32664022707) (lf 32664022707)) (node (lf 6020685853485732934) (lf 14527773057072) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33873489) (lf 8176266186360874) (lf 33873489) (lf 33873489))) (node (node (lf 49100427) (lf 28505319476) (lf 49100427) (lf 49100427)) (node (lf 7664855577) (lf 8951009304419368) (lf 7664855577) (lf 7664855577)) (node (lf 16796599297220) (lf 6486037360566280) (lf 16796599297220) (lf 16796599297220)) (node (lf 17625267687640) (lf 13493731358776) (lf 17625267687640) (lf 17625267687640)))) (node (node (node (lf 3936775) (lf 198949) (lf 3936775) (lf 3936775)) (node (lf 31317118629) (lf 19344156688) (lf 31317118629) (lf 31317118629)) (node (lf 8740698681) (lf 14592978747446) (lf 8740698681) (lf 8740698681)) (node (lf 54887) (lf 16787446986772) (lf 54887) (lf 54887))) (node (node (lf 53828241) (lf 211277) (lf 53828241) (lf 53828241)) (node (lf 14911036971) (lf 8948670694709272) (lf 14911036971) (lf 14911036971)) (node (lf 28104298121) (lf 15346766466084) (lf 28104298121) (lf 28104298121)) (node (lf 28628523) (lf 9023988852385828) (lf 28628523) (lf 28628523))) (node (node (lf 55913107) (lf 13420736819216) (lf 55913107) (lf 55913107)) (node (lf 8202250789) (lf 15414394382366) (lf 8202250789) (lf 8202250789)) (node (lf 8389164252632206) (lf 29978818616) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 12956659544530992) (lf 12668021796912) (lf 12956659544530992) (lf 12956659544530992))) (node (node (lf 17055249) (lf 27669333568) (lf 17055249) (lf 17055249)) (node (lf 95803) (lf 13766999703596) (lf 95803) (lf 95803)) (node (lf 108231) (lf 16373517940744) (lf 108231) (lf 108231)) (node (lf 66975467) (lf 16793084132412) (lf 66975467) (lf 66975467)))) (node (node (node (lf 5509489161) (lf 207147) (lf 5509489161) (lf 5509489161)) (node (lf 31321313929) (lf 7894100523119632) (lf 31321313929) (lf 31321313929)) (node (lf 33849905) (lf 7895480549809210) (lf 33849905) (lf 33849905)) (node (lf 30724709) (lf 8315216164049956) (lf 30724709) (lf 30724709))) (node (node (lf 27821153927) (lf 218455) (lf 27821153927) (lf 27821153927)) (node (lf 5444222897855681550) (lf 7049676660438040) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8177645701663880) (lf 17620549042212) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 12814616116631596) (lf 16240104994854) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 48053911) (lf 15419375140888) (lf 48053911) (lf 48053911)) (node (lf 7664848407) (lf 7191377027829790) (lf 7664848407) (lf 7664848407)) (node (lf 25469517) (lf 34418262076) (lf 25469517) (lf 25469517)) (node (lf 125669) (lf 7331429738380336) (lf 125669) (lf 125669))) (node (node (lf 5263726380768838660) (lf 6062176698642448) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 33737762475) (lf 16803886) (lf 33737762475) (lf 33737762475)) (node (lf 59093717) (lf 11701385712654) (lf 59093717) (lf 59093717)) (node (lf 6886012573489609790) (lf 16799258171452) (lf 6886012573489609790) (lf 6886012573489609790))))) (node (node (node (node (lf 71301) (lf 199555) (lf 71301) (lf 71301)) (node (lf 30914203270) (lf 7892176377756688) (lf 30914203270) (lf 30914203270)) (node (lf 8740695599) (lf 17481623703598) (lf 8740695599) (lf 8740695599)) (node (lf 108235) (lf 8596276678510612) (lf 108235) (lf 108235))) (node (node (lf 22722978441) (lf 205113) (lf 22722978441) (lf 22722978441)) (node (lf 16105367230090) (lf 8952243033784336) (lf 16105367230090) (lf 16105367230090)) (node (lf 8036082504795268) (lf 8952250549977160) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29151847) (lf 12666411184164) (lf 29151847) (lf 29151847))) (node (node (lf 21258769) (lf 221547) (lf 21258769) (lf 21258769)) (node (lf 5478632320136138768) (lf 11566090571806) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 54893259) (lf 16383600024618) (lf 54893259) (lf 54893259)) (node (lf 34154075366) (lf 8597654020845610) (lf 34154075366) (lf 34154075366))) (node (node (lf 14868143221896) (lf 26217578540) (lf 14868143221896) (lf 14868143221896)) (node (lf 33201942195) (lf 12529510149160) (lf 33201942195) (lf 33201942195)) (node (lf 43603) (lf 9018487536109576) (lf 43603) (lf 43603)) (node (lf 67497657) (lf 13080607619122) (lf 67497657) (lf 67497657)))) (node (node (node (lf 18106885) (lf 203023) (lf 18106885) (lf 18106885)) (node (lf 14105727525) (lf 7470925982226448) (lf 14105727525) (lf 14105727525)) (node (lf 5730834862954798110) (lf 15420568410164) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 130783) (lf 12251946837012) (lf 130783) (lf 130783))) (node (node (lf 44899979) (lf 222127) (lf 44899979) (lf 44899979)) (node (lf 31856089771) (lf 11565289984024) (lf 31856089771) (lf 31856089771)) (node (lf 14114132549) (lf 14522663851022) (lf 14114132549) (lf 14114132549)) (node (lf 27576905) (lf 7331840444631076) (lf 27576905) (lf 27576905))) (node (node (lf 39660179) (lf 215971) (lf 39660179) (lf 39660179)) (node (lf 32529540754) (lf 8948671500015646) (lf 32529540754) (lf 32529540754)) (node (lf 6020685853350202382) (lf 16246162642992) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 28627537) (lf 8599303288299562) (lf 28627537) (lf 28627537))) (node (node (lf 16530959) (lf 14182432414774) (lf 16530959) (lf 16530959)) (node (lf 8739121689) (lf 15416273427500) (lf 8739121689) (lf 8739121689)) (node (lf 45639) (lf 8315624722817032) (lf 45639) (lf 45639)) (node (lf 17625264533688) (lf 16379960391736) (lf 17625264533688) (lf 17625264533688)))) (node (node (node (lf 37556871) (lf 207141) (lf 37556871) (lf 37556871)) (node (lf 24874667657) (lf 14587878467600) (lf 24874667657) (lf 24874667657)) (node (lf 8740696625) (lf 8952248134058038) (lf 8740696625) (lf 8740696625)) (node (lf 120549) (lf 6203878945082404) (lf 120549) (lf 120549))) (node (node (lf 14041896522884) (lf 213327) (lf 14041896522884) (lf 14041896522884)) (node (lf 8468585999) (lf 14588952206360) (lf 8468585999) (lf 8468585999)) (node (lf 28104297097) (lf 15348108648484) (lf 28104297097) (lf 28104297097)) (node (lf 62773995) (lf 12116923801638) (lf 62773995) (lf 62773995))) (node (node (lf 14588969297028) (lf 26210232336) (lf 14588969297028) (lf 14588969297028)) (node (lf 15718443557) (lf 7893827524258846) (lf 15718443557) (lf 15718443557)) (node (lf 10892384841) (lf 28374507580) (lf 10892384841) (lf 10892384841)) (node (lf 64349875) (lf 8316179847344176) (lf 64349875) (lf 64349875))) (node (node (lf 25440785) (lf 34142485568) (lf 25440785) (lf 25440785)) (node (lf 8202774043) (lf 15416273436716) (lf 8202774043) (lf 8202774043)) (node (lf 126687) (lf 8316999112361992) (lf 126687) (lf 126687)) (node (lf 67499757) (lf 16244131530812) (lf 67499757) (lf 67499757)))) (node (node (node (lf 4757210232804084740) (lf 213295) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8175441434724488) (lf 14175560040464) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 102083) (lf 14595394670656) (lf 102083) (lf 102083)) (node (lf 28625445) (lf 6486041118662692) (lf 28625445) (lf 28625445))) (node (node (lf 10877042234502) (lf 211297) (lf 10877042234502) (lf 10877042234502)) (node (lf 8737021485) (lf 14176633782296) (lf 8737021485) (lf 8737021485)) (node (lf 28088907) (lf 28363487270) (lf 28088907) (lf 28088907)) (node (lf 62245581) (lf 12117460672554) (lf 62245581) (lf 62245581))) (node (node (lf 6564361) (lf 26213902366) (lf 6564361) (lf 6564361)) (node (lf 8470154775) (lf 8950595645378590) (lf 8470154775) (lf 8470154775)) (node (lf 21271057) (lf 17620560576592) (lf 21271057) (lf 21271057)) (node (lf 31254071) (lf 8317004481071152) (lf 31254071) (lf 31254071))) (node (node (lf 30646816933) (lf 6554757911556112) (lf 30646816933) (lf 30646816933)) (node (lf 17205419660442) (lf 28476205102) (lf 17205419660442) (lf 17205419660442)) (node (lf 59093705) (lf 8597100506931214) (lf 59093705) (lf 59093705)) (node (lf 34560925375) (lf 8177093504442430) (lf 34560925375) (lf 34560925375))))) (node (node (node (node (lf 75399) (lf 205711) (lf 75399) (lf 75399)) (node (lf 6587436581) (lf 11564213096464) (lf 6587436581) (lf 6587436581)) (node (lf 17062723119) (lf 24444431412) (lf 17062723119) (lf 17062723119)) (node (lf 104091) (lf 6485626654315540) (lf 104091) (lf 104091))) (node (node (lf 5921439234722948) (lf 198973) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 8200149547) (lf 10878092065816) (lf 8200149547) (lf 8200149547)) (node (lf 20746823) (lf 15346490689544) (lf 20746823) (lf 20746823)) (node (lf 27037223) (lf 8597653215539236) (lf 27037223) (lf 27037223))) (node (node (lf 54862479) (lf 197999) (lf 54862479) (lf 54862479)) (node (lf 23801712784) (lf 7189178004557854) (lf 23801712784) (lf 23801712784)) (node (lf 31864494789) (lf 14523746509872) (lf 31864494789) (lf 31864494789)) (node (lf 17486886587598) (lf 15965762910250) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 81563) (lf 15419380383788) (lf 81563) (lf 81563)) (node (lf 6697699689188502) (lf 8949634914874408) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 108179) (lf 8174200038640648) (lf 108179) (lf 108179)) (node (lf 67496633) (lf 17616110385202) (lf 67496633) (lf 67496633)))) (node (node (node (lf 51712645) (lf 205077) (lf 51712645) (lf 51712645)) (node (lf 7663276553) (lf 19344153616) (lf 7663276553) (lf 7663276553)) (node (lf 34275686047) (lf 17484844941364) (lf 34275686047) (lf 34275686047)) (node (lf 6345578553394901072) (lf 8597238751192084) (lf 6345578553394901072) (lf 6345578553394901072))) (node (node (lf 74379) (lf 204101) (lf 74379) (lf 74379)) (node (lf 46488229) (lf 11840164747288) (lf 46488229) (lf 46488229)) (node (lf 14114132489) (lf 14521860114452) (lf 14114132489) (lf 14114132489)) (node (lf 61197993) (lf 8317827504185380) (lf 61197993) (lf 61197993))) (node (node (lf 7400970914441363) (lf 210303) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664330261) (lf 21223201822) (lf 7664330261) (lf 7664330261)) (node (lf 28105870991) (lf 17620552187952) (lf 28105870991) (lf 28105870991)) (node (lf 28615217) (lf 8601227433662506) (lf 28615217) (lf 28615217))) (node (node (lf 15277104901262) (lf 14182433463354) (lf 15277104901262) (lf 15277104901262)) (node (lf 10981929802819624) (lf 15416273430572) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 36375) (lf 12662653087752) (lf 36375) (lf 36375)) (node (lf 33355371) (lf 7331843128985656) (lf 33355371) (lf 33355371)))) (node (node (node (lf 39657095) (lf 202023) (lf 39657095) (lf 39657095)) (node (lf 23800924809) (lf 12526288923664) (lf 23800924809) (lf 23800924809)) (node (lf 8740172337) (lf 14593515618362) (lf 8740172337) (lf 8740172337)) (node (lf 124647) (lf 9018628733160484) (lf 124647) (lf 124647))) (node (node (lf 10615529999) (lf 221519) (lf 10615529999) (lf 10615529999)) (node (lf 14910510631) (lf 14039194298392) (lf 14910510631) (lf 14910510631)) (node (lf 31329723081) (lf 29973575716) (lf 31329723081) (lf 31329723081)) (node (lf 65920747) (lf 8597103728156710) (lf 65920747) (lf 65920747))) (node (node (lf 14433815) (lf 14594739316752) (lf 14433815) (lf 14433815)) (node (lf 15719492117) (lf 7894102402167838) (lf 15719492117) (lf 15719492117)) (node (lf 13040393801) (lf 31730751548) (lf 13040393801) (lf 13040393801)) (node (lf 125557) (lf 13080339183664) (lf 125557) (lf 125557))) (node (node (lf 20003) (lf 14595960645708) (lf 20003) (lf 20003)) (node (lf 5660817894048293914) (lf 7472853885685804) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126615) (lf 8388192490790920) (lf 126615) (lf 126615)) (node (lf 67237108) (lf 16245742149692) (lf 67237108) (lf 67237108)))) (node (node (node (lf 4758337233298133510) (lf 220463) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 7931189803) (lf 7191375148781584) (lf 7931189803) (lf 7931189803)) (node (lf 13578310213) (lf 14595931543616) (lf 13578310213) (lf 13578310213)) (node (lf 62247653) (lf 7330466055086116) (lf 62247653) (lf 62247653))) (node (node (lf 14177456430726) (lf 218465) (lf 14177456430726) (lf 14177456430726)) (node (lf 12869161) (lf 7191376222523416) (lf 12869161) (lf 12869161)) (node (lf 61709003) (lf 14523476500522) (lf 61709003) (lf 61709003)) (node (lf 122479) (lf 8174891796815914) (lf 122479) (lf 122479))) (node (node (lf 5047131659050690568) (lf 14044987168798) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 5588619561984085014) (lf 7895889108576286) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 30253883081) (lf 8594763239398408) (lf 30253883081) (lf 30253883081)) (node (lf 130807) (lf 8599304093605936) (lf 130807) (lf 130807))) (node (node (lf 85543) (lf 7258445358575632) (lf 85543) (lf 85543)) (node (lf 8202775085) (lf 24444431406) (lf 8202775085) (lf 8202775085)) (node (lf 56988313) (lf 14312731080718) (lf 56988313) (lf 56988313)) (node (lf 9024756338244798) (lf 9021519246172228) (lf 9024756338244798) (lf 9024756338244798))))) (node (node (node (node (lf 99987) (lf 215971) (lf 99987) (lf 99987)) (node (lf 7663276583) (lf 7048438636105744) (lf 7663276583) (lf 7663276583)) (node (lf 17062196791) (lf 27400372276) (lf 17062196791) (lf 17062196791)) (node (lf 25475661) (lf 8596688995374100) (lf 25475661) (lf 25475661))) (node (node (lf 7048439728771718) (lf 197951) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 14645746219) (lf 7258858749180952) (lf 14645746219) (lf 14645746219)) (node (lf 60658375) (lf 15348101308424) (lf 60658375) (lf 60658375)) (node (lf 61197991) (lf 15964957603876) (lf 61197991) (lf 61197991))) (node (node (lf 46473865) (lf 218023) (lf 46473865) (lf 46473865)) (node (lf 91699) (lf 8948396622106654) (lf 91699) (lf 91699)) (node (lf 16245767640260) (lf 29976721456) (lf 16245767640260) (lf 16245767640260)) (node (lf 29153841) (lf 17615036643370) (lf 29153841) (lf 29153841))) (node (node (lf 41760403) (lf 51150894) (lf 41760403) (lf 41760403)) (node (lf 8668436978551958) (lf 15415736565800) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 6128138514200037396) (lf 6907837511914504) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 67490521) (lf 9021516830253106) (lf 67490521) (lf 67490521)))) (node (node (node (lf 43330181) (lf 214297) (lf 43330181) (lf 43330181)) (node (lf 5335924988247821320) (lf 14587878464528) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 17480431529118) (lf 8949636793922614) (lf 17480431529118) (lf 17480431529118)) (node (lf 34418834640) (lf 8597651068055572) (lf 34418834640) (lf 34418834640))) (node (node (lf 74373) (lf 211273) (lf 74373) (lf 74373)) (node (lf 16241464267940) (lf 7189452077160472) (lf 16241464267940) (lf 16241464267940)) (node (lf 28104298181) (lf 14523739169812) (lf 28104298181) (lf 28104298181)) (node (lf 61182633) (lf 8389845516341284) (lf 61182633) (lf 61182633))) (node (node (lf 9714463336047620) (lf 217471) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 15719492147) (lf 13765120649246) (lf 15719492147) (lf 15719492147)) (node (lf 32132404879) (lf 15349991373874) (lf 32132404879) (lf 32132404879)) (node (lf 33858097) (lf 7330605104653360) (lf 33858097) (lf 33858097))) (node (node (lf 7824008685366414) (lf 26862452771) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 48590505) (lf 12804924929068) (lf 48590505) (lf 48590505)) (node (lf 114393) (lf 13487288907784) (lf 114393) (lf 114393)) (node (lf 128755) (lf 8601229312710712) (lf 128755) (lf 128755)))) (node (node (node (lf 52252295) (lf 197931) (lf 52252295) (lf 52252295)) (node (lf 31317117577) (lf 8949356815739920) (lf 31317117577) (lf 31317117577)) (node (lf 17331157553) (lf 7472855764734010) (lf 17331157553) (lf 17331157553)) (node (lf 124611) (lf 6696735035905060) (lf 124611) (lf 124611))) (node (node (lf 4866635143709463558) (lf 218453) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 8468057615) (lf 12527362665496) (lf 8468057615) (lf 8468057615)) (node (lf 8177645701663940) (lf 15972892200996) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61707947) (lf 7331016079339558) (lf 61707947) (lf 61707947))) (node (node (lf 48050839) (lf 13425302336536) (lf 48050839) (lf 48050839)) (node (lf 93751) (lf 14177439088670) (lf 93751) (lf 93751)) (node (lf 13040393745) (lf 32807643196) (lf 13040393745) (lf 13040393745)) (node (lf 13096641922902068) (lf 16241447172144) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 7125357093) (lf 17482447125582) (lf 7125357093) (lf 7125357093)) (node (lf 33738815155) (lf 7473266202549292) (lf 33738815155) (lf 33738815155)) (node (lf 23374409) (lf 6203738553337870) (lf 23374409) (lf 23374409)) (node (lf 130687) (lf 16248963387452) (lf 130687) (lf 130687)))) (node (node (node (lf 27015844487) (lf 211253) (lf 27015844487) (lf 27015844487)) (node (lf 5372023466279846922) (lf 8950593766330384) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 28642218693) (lf 15420836846656) (lf 28642218693) (lf 28642218693)) (node (lf 64346853) (lf 8597103459721252) (lf 64346853) (lf 64346853))) (node (node (lf 6581132809) (lf 200035) (lf 6581132809) (lf 6581132809)) (node (lf 8737020457) (lf 8950594840072216) (lf 8737020457) (lf 8737020457)) (node (lf 8247326714725514) (lf 28364535850) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33349199) (lf 9019316733239338) (lf 33349199) (lf 33349199))) (node (node (lf 24870464137) (lf 15414394390046) (lf 24870464137) (lf 24870464137)) (node (lf 33200369331) (lf 22562233384) (lf 33200369331) (lf 33200369331)) (node (lf 28105347729) (lf 5992631513925640) (lf 28105347729) (lf 28105347729)) (node (lf 64874167) (lf 9023165829271600) (lf 64874167) (lf 64874167))) (node (node (lf 5299825134215644166) (lf 5921851526102032) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 21723960603692) (lf 13768878748718) (lf 21723960603692) (lf 21723960603692)) (node (lf 63059) (lf 17611278546958) (lf 63059) (lf 63059)) (node (lf 33881665) (lf 8389851421921360) (lf 33881665) (lf 33881665)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19b86726bda1466ec615b22f9b6a1b3a15a8308486859e1566dc615b1b39b568559b721219b2a16685966eb9aea36d815e1588519855c6666e0614701fa0e734383e9484ca7e30d495323780b62a08d4625448bf1b39b564849af601f88be0fa8cfa341a0e66e9520336384f922fd2126bd826201f842a1b39b568519b4285588be6dc848612e9ba26caa0c26e986be6538d2280390c24318cae32d8cbe3a48e9e3e5902240a9bb242a920233383fe003808a3258042364834e6eb87de39d8e1e3f79bb522fd2126bd88be8038e9e84ce1326ec48bf8519b4214986ce161994e42f901e44ba15a6e0869622f9bb1858cda2857cda630d48bf1b388be6d5615b6e09baa1b39b561a59bb23988e6a6e98f266ed594f149994d161db421619b55855e1464849af6098a1121949bb21af9ba284c9b71161e0c216187166e55ba36d0852610a86ce6e861474849af60988566851a112197a1533a98fb5851c5666ea9b820f586ce6d587b61f387ca142850e8518e9e6ec86966dc84ba853ce626e961471b39b566e09b962248fb62d1e00e6e5826201f994a6548b46851a14b2388c35851ccc2010841233080423c282d21cf4b47803826201f86ce6d5994a65484861be86fe1de9b2a0a785922d1933e2ec8cc22538041484d2126d08562651c7723439bb21ab9b81484d2121af994684f9bb21a89b72850c4ba6e986ce6d5a0ea1dc613f3438e9e0fa802219659471b39b566519b7212ea1276e9857a839610f42f901e83dd12e22fcfa61ff88be6ed521313a842a1b3921214999466dc9ba312184ba6caa0c26e98d220fe90aa40890c2653c4fa363857a6ea59471a49b81484d9464849b71651c4ea10a86ce6d5848612e9b2a8309ba634883fa42a902243080760fa8d066ea8d8e14c84f91b3c56e8439b728499af61b392131a892115dad26643046cf1b390731209071491c0760f645bf16985be6d0522f0ce87d916fc5c216fa0f5484dbb240fcd0e1dc502f1fd84f684d912d383e02209f46cf1b39bb2259cd0e15b877301d83e91b3db2a15b87721b39ba6256c4b284e46d322c95791b3c56e8439b721138d22333a1266bd9212359895684f8ec2491901e429856e8439b72333a1266bd844e3489212359895684f8ec2494902e45b86d21b386ca3ab994e651994a8508e966e688d6016896625688fa2dd91ca40f91a249e8b5a383976a3729ba93a5c8da0218d122474e0f48b91fa3488cce0eb994e3418dea3618d9e36a8c966eb9b426e88e9639090823f18e0e2768a51850e1266bd8a028509b9a235805a23e6143849994a236808634489222f58b5584fcb322cd9b9a492c8da0218d12248521315b8cce8499af648390224928ec22cda1411dcdb2a8499af615ba10e41c842a12c9ba63338d2284f8b322cd9b9a236808634489222558d66484902e4478771850db9a825c086825613f849907212c9ba615ba10e333842a1dc911a408924a3b047731dc9b7141cc56e18a503740d907184eccfa0f7613749890bd1dce0221dc612715b807e8499baa84acd060fa612701f856e8439b720fa8d0e6eca1266d0a12a84cc6966e0612f2f6831d84adb8222c853e5d8612715ba016848c156146611f2e2873d846cbd22d561174969169844ce9e197610f01d84aa0f6610b0218d120f847c31f08c35841d25a425610336f816a14760ff3438e9e19780220fa60fb098865d83ddaea6eba0f3057a0ef36d851983acd06839ce626ea60e319486560088ca20fa60df2f38c75420c3b202585aa0ff41ef2dd908249791c907ac1ea00a81ed834db126e086a66bd5fe37f88ade2b2a0d17f8dfe28348aa653c5fe32b58ac264448a72299f6a7d4889a7de48a72299fba2239fe1229c8a622d9f81836db826ed88b66dc60d70cc833a19760d35408ab253b60cf0248d220ff60cb05a8c35831c16230d518b48f9189830db2a6d585826d060bf3158bde2c18c7582ec1ca82b5ba382e85ae6eb895e6e860bb6d0895e6cf60b73158b222f38bb182cc44610b9b1582bc32e0db6073316a07182ac9a22608bb1829cdb638860a336e8519827cdb238649d30d08041271c9d22e089c5826c8da2d28d0a249609734483e936ccdb236b8c35824c9f630d8dae2a5608f2fb8319822c3320cd8041821cbee0c76083478a07f49a91b581ec9da28351ab27e8a95410d04246a6077316893a27a8ae62a2607324e8a9181bcf923fb606b3e18fb5819c9ea28f4e2b36d8521389ce2a32a8e25818c782817cbf20c7605b42291f24a047d7144851a0c8c33a36e8dbe30d430f0c88b8a0c347d31f58c321f460570b0833e0df605338481e5813ccaa326a04b062a0470618de9810cdd23778cc180fcdd63788cc180ec3460dc60371d1880e19086e980cc2aa09e82ed1aec6421f986b980bc8d62b68ace23c602b3918e3a7ef60270cb8371808daf60b89b71807dbae6ea8e3e6d5601b054815a30d6017327807e0fa60130ec85b61e584f9803c262196600b0ea83c9) (ReplayFast.packedGroup 6 0x1ac83d2424909a4999232483906e0a0827e2cc8b360b59b9a1e2892210a84c612489566e99b2a3488d65871c59286cc00e6c4a1b26d085366e061b36e0800e6c4854e6ea84fb0558daa86c4407169879613e84f6323800a10161bb3638dcd86cc55a14761832508041346c8d62cd88f5164db560039b12164842e6ca842a1bd845e6e98d3e10880ba02f802e65299521968ea286e45936d5859286c86f6346a1c610584261288d4a86061c71bda1bf00b8659346c78e1bd995232b842602e80b26ba8d1a6d087b61f2a0ea6e5837e167835e5984d1b0039b120ea858a14a814a13d90c6496909634661b316486f686f8cae86c8425870ce220d68a4206f61bf1bd865586dccaa32d842686bc02e19860136eb9b96364a011218c862853c02a00d842632b8661218c862109802e02c86626ba8cb6162a1c1218ccaa35285226eb858e6d045936d59b2a2188596830859a1649aea6eb9b96057913f36d87b614848636d58862498908e346db820039b120ea85422249bb23a7a1ae3469baa33783c60f2a0d2011805e80382626e68b4a818829d346ce9e86b800e6c483aa652995233f89260f083ca8348cea335a00e6e69ba61bf88da0208b4a82a8921249ccfe0039b12011805e0159b9a6bd88da2d2a14d224c3aa33986aa0f148636ca9b56249913e42f90a60039b120ea86be86d86f20fd8d1a3238d266e5800a0259bae6baa10e13f9b4236d815e148878e6e088922188fbe387610f003a1ce6c449276ca9b560039b1224986521968e9e6eca1ce0039b12339878e0eaa10e6d087b66e59b8222486aa87283c5843d0be42984fa13d8c8e00283fd249d0be6d5800e6c483aa00d802200f825209a82626bd805686fa1c61958ca232d8e923a98e9e6ec8ce61ac83ce425909a4969232489906e494a1d20039b121ac8ce62499baa8438dcd249c00e6c486b2015994a65482822cc8b366e68a2224961d30039b12149852a1479b41871c00e6c4a1c6873c5426e061c71e3800e6c49af601583aa13e9b421ed9b966e0a0d2224a1ca0f061bf0039b120989af601590be4299b2a6d583aa3228c8e0ff800a0259aea86f878e8719b421ed9b966e0a0d215088920f3a1cb425925a44d87f5871c3aa14a84f586fc00e6c482626bd826600d865632b8ea23a79bb21aca1be13696fd870c5226d061bf361994a65485226d08d926eb8e222a0a1bb3d28bb186dc00e6c483aa1af86f66ca842e0fe61b300b865186bc6fa099865985dcbd22ec472334f800e6c483aa65299520f483c23318ce633a842a6ec9b9a3608f1282a872202e8421849c0be108609b020a09983ac00e6c49b8283486761aa9b6a6ec86f61b3ce9e803400f1b39b5683aa176003848e849501f3a786553d8d01e1404f533d48b863d8400f0039b810d2c34e0d28041003c6ce6d5a0ea85d84866dc88ae00361ab352a19302c842585dc6ce6d59b8222ea191003e1760039761869c3b242990be0ff800a13f619386486ce830800e5f361838609ba5868d0c640a9081867cf861f8619b32d8e1d865ccfa1dc619315886ce055851a36a8db6807618f34c994d862d0a649890f218761873a79bb1860ce4a6eb617f496913585ec36a07761771b39b5685a8d066ea854a6e0617336e8c3585bd25a489616b1498771859c2066ba615b236a14f28e8925288ca2230d60eb01da0e9850c7961fd52573f788793afcebe0a09036495610f3af8a028435223325922249891f984cccfa0f960eb0f98cfa83a512f34183e5407d0be407912e1fd610f2cc8b362499b9983fc8da24960f702f8bb1653cfde387594734c8d8145bd16e48c9251491c0b210750af0578e29191c416106802a32a8521159cd3e6e943b734383dd003d0ae19190ae0ed800e34385666ec9b426e0879a1a59b6a6519b7142bc3b6003878e42b92466dca16a6daa0fe6ec86a26535ba3055851d653daf601f82620fa8ca2197524785090af0ed800e1589b4242b9b6a4919b726e099471e387966e586f219586523a782626ec86ae6bd524742b9b6a0ed800e1e3922b6e086921a59af66ec920b098a11142bc3b6158800e6d0879a6e0503b40e92292d1d26242943b71b39b560eb83b20ed9b2a6d09b6a42b84866dc920a0f59b821a4869622b9af66ec82628448e9e142850e1ed87ce1f28b45482c3ae6ca90ae1219b726519af601f83ea343a13142bc3b26d085671589245003c00e15985871499245159c00e1b39b5642b8d060f783e6159802201f9b826d09af61ab867a6ec9b6a3a7865a161a10e65350af00386466ea86ce6d58cfa85350230218d120f948bf343864701d83e5003c8be6daa16642b856242ba16e12e9ba61219b2a348a15a22f9b6a10a9b426e8994e19190c240890aa0ff800e83d9baa332920983de15a42b9b4265390be40788be6daa16e1b39b566e0867e83d9bb142bc07622f9b6a0fa8d0e6ec867e6e0502b40a90ad482d20236390d2325903a482616f149a14183adba61b3a0ea6d5616b)) (q (ReplayFast.packedGroup 6 0x1c8c00e6c4843214983aa6e586ca6e0868e873926242383ef0f188920f08cde6ec89266ea40070119b720039b1210c83ee101855a6d0994a65488ca0019bae0fe85260119b720039b120ea9b82836868e15d9baa33783c6424926644687f50fecfde86b8e262208a7e1ef87ba30d40070119b720039b1210c85260ea8d9216b8d266bd83fa49890aa423926643084fe0018722861c68e6e048cb0fb8406011800e1af88ca861a1a66eba1af8638fde1378e260748635869c0466dc855a6d085ae869959622c9b81869c0466dc874e1d597cd861c0466dc800e6c484321569b422218fde6e09bae22c85ae565966e5c18382188946d484c1de02b8bb1232dbb61af91420119b720039b1210c84061569b4214988ca484874e808a1421e39b8286186ce6ec6187872889144ed23244e61430988651484db72232800e6c484320fb994a654959655785ae1379bae34c8e1e3888fe248451431ee836621d4f6334c8e1d1fdc0461db9b71101c5260119b720039b1215d9baa6e08f626ca843210186be0039b120ea8cde0119b721a383c6425925a44d91421e387f5450ccb6450605305285aa13f51430039b120ea8cde0119b721a383c6424926644688b21daa0fa8084407149855a6d08d863d89b2a0119b720039b1210c83aa15d9baa3379b821a383c642392626bd9bae42990be1019b96425925a44d8cb6654914218887f61e3866221d887a00d826a099a0520db47f70119b7222c800e6c4868e1fd605332d886e86ba05183ac88638481e96bdc5ae6bd51430039b120ea80466dc9b82337868e10c83c6426923241b8d8632d91421e38662834c2520988e0d6bdcd268694e0f0039b126bd80566dc868e38351430039b120ea9b726e08cde1a384320f1908e49890be140814a6ba822a18d44071b284053d8c0466dc800e6c49b821a385766ea8cde3618caa1569b4214983aa45083d20f1800610aa0aa6e5888e1e58f6182ac71610651436e08d86149800e6c483aa423926242fa0aa140878e45060ab425925a44d80466dc800e6c49b821a38caa149814a6ba80b26e6c4261c59b96223a141450cd860039b120ea85021e59b961c5a1b51c8c5260119b720039b120ea83d20f08cd610c9ba61c89b29432cef6217cbea35f8f59200c0be10747cb0ea843217083f916fc55a6d0459305785190a0ccfe3eb40476e082821bd9b2a1bc9b9601186be0039b1216487ca6d085be149854e8319ba91f3cdaa14645bf003a0d26e0878e200800e6c49af6015a0d20ea85bd1f2c00e6c49af6015a0d26e083aa14da1ce498908e16fc85e0f4459316490ca15d90ca6e080460039b12652995283a9b9a1f29b4214d9952652859201190ca83a9b9a1f29b420a086f66ca86f26e585be6e086be1e3800e6c483aa873926242387ce871885f82a8ce686147cf0039b120ea800613d90c228e9266450885d1f2cd021f287ce36a8a2237a60eb6e082821bd9b2a1bc9b961af800e6c483aa33a805e83a9b4214da1c64239262873d0a642f8405871db820039b120ea83d282a86aa861e1ce6e960eb432a0c736aa121432dbaa0a086f66ca80461bc86fa1649b821af90ca480c55a451c33a3e187dd432c00e6c4854e6e585be4329b96654818a80e889651596520e0839255e979e0c18c75432c0720039b121539b961e383aa654885e451923243292026d08156067822a80e9aea225835e594485f01ca0c6067814e21760c708a885f6ba88960d7885d0a0c00e6c4a1c66ea82821539b81493e0c601042830039b120a0a1ea6ec8ce6011878e0ea9b82861a0ea8719baa164a1f21569b42363828287a9bb26e0a1860039b1233980461e383aa00180561409af6431a00e4968e924938eb987ce1c60a0a1ea0039b1287c80566bda15280361f30a0a1f28619b8187cc00e6c4828287a9bb233980461e383aa0f49096496913687c9b421ed9b826e588961fe61f3423926242fa1c66ea800e6c480461e385920ea8d8e140814a6baa1ef08a8631879e13642361c7011a1e60cea1c587ace9e19661e70a0a1e33a98659871d94a65490ae87151734769171871c59215da1c5861c00e6c486aa8618659877cb4642361db32d8659875cca232d8de982ac00e6c48cd60eaa0a9871d94a6548c360d58da68038ca237a60eb20083d182ac3d20f2a0ea28950af28a8c35200d09649691362004a2710e9b2909fc4921084047871800e6c483aa09f86be1bc86f66e59b2a0118a2682a9ba63358d2210e83ca423926242984020fe809616985c26ba9b4242b9bad82ae0aa873cf366ec60ab011800e6c486aa6e04a270039b120159af6098a1126e086aa6ec404709f86f66ca86fe1bea1c60039b120ea994a6548282197a1123288cbe3a99bb2339a1ce0f483c6011805e015843a6e69af66e9a0aa0d4891e2898c35874c15e14861cf4269232494800e6c48ce63a48eb90a0c26a098835509fe1c6164800e6c483aa19586523288cbe3a7802209482626ec9af63398056) (ReplayFast.packedGroup 6 0x3eb4e0f383926d6e6c32e31882b60db9af66e64f8b3e38f8a33060c716e9ec1830cc5e3e4886e3fc60bb2c88b552d3cb222d351ef47c91ed82acd9e06f4ebb3178eb9050c9422ec413f04f801a050602334ca01f33b8d81804c6427cb5bb709e8b41405d01631e5bb31909f1d6e6c1c248982260c45b972fc83156cac74e1ba50972fc90956bdc2ca82e5aeb0d081c20db51174579115455d1ee47c9155654d1de5bfd27249b56fb3138ee22098fc5494c2960d5522b3138ee22158fc5489c2920a28041460d6fa450cc563ae513724e89cd446c97a430d1b649a918142fc8660b3a03941ed1b649a90793aecbe23ae50a70ad8315425c2be0c5508b3b18ece330502f47c90893aed01a31e4e0f49c914d354c2b680e4d4f315a0dd0f2c05e0f24c932f48b51322c15683b489f0398893429926241148633548d4e2ec480336d8e1d1f2cf921eecf063fa4723354a125140cbb2354880109accb609a865d13dccaa0fbc0a610740470019b6a00380466c441bf33b8de9011c6766e040070119b720039b120019b56115850213484f683083ee06f96fd140c3ee06f87ba140909a48c9252423926242f80066d580460039b120ea87226e58716218a1b685387ca1489aea6d0814a22d84fe6eb8c8a3248d4a109802e1988e9e3ae9bb11f2c0b21b484e610547230119b720039b120019b5611583ee1c886be218889e1ee81be140909249990f618796fe13986d285947bb001a10e6d547b736a815615a851d1c8c0466dc800e6c480066d5845613d9b42227852a0fb81be1409092499911a1db44f705583ee0018e2a1488daa80743ef0119b720039b120019b561e384f66e5889e6e0868e150a1ca0fb46cb1b28d261f246d334fa191140c0466dc800e6c480066d5845622443ef0119b720039b120019b56115868e0fb44f71e387b60119b720039b126e0868e0019b566d0852a22b845687283ed004c16630d4007001a1b26e08046004800606f83ee425925a44d9b7222c8805001c0121c880060119b720039b120ea878e1ed9b426e0868e14d83ee4239096498925a42f922613d9baa3378d8e14081460529aea1b48a0237344f71c887b66d0800e6c49b8214d878e0119b721a380120fb908e49890be1ee87be00183aa652995242b8e0e13d814605286d26ba40131c880466dc800e6c484321199b2a0049ba5383d95265287221ef87ba42b87b66d080060118e0e00a814e6ba85ba16a9bae6ca8d4a1c58425383c00e6c49b8214d86d26ba85ba3838d9e6eb46d36dc822a0678072808830e1b44e0f16e85aa6eb9b2a3528e1e37a8fde0a047231c880060039b126e0854e14d9baa8319b41249e17e42548cb2fa8bb1224c3ee6e047230039b126e580060119b72228a1865d845bf36a8515101cdb614543fb055851106fc04648a9b71004c71634f849a106400716f8012011800e1499b2a6dc9b1210c9b821a383ee423926206f9bae001a0da425925a44d80466dc800e6c4868e149880506fcd926bd40071499b820119b720039b121a380126ca84320fb9092499911a1c887f66ba80060b5994a65483fa22c876a1af914236c40130119b720039b126e0868e14983aa00481be1199ba634f856682a9aea6e5814a16c889106fc0466dc800e6c4868e00182d614983ee4239092498926642f911a06f800e6c483aa232841a00b80b232b8d4a1989aea6eb878e0528d9216e8505004c0466dc800e6c49b821a385260ea842a0fb908e49890be1018d4a0049bae6ba88b736485ba05284fd101c0060b59b8210a85260119b720039b121a383ee424926644681be423926241690be0ea842600b808a02c9aea05284066e5892616e9bae194878e1408d863878fde22d4927052800e6c483aa13d84fe1e38d8636488768709bad101c14a20285b224941bf0119b720039b121a386be1c5876a2239b95001c0066ca81be02c84061569b4214980466dc800e6c49b821a383ee425925a44d9b9a004c0b223284060119b720039b121a383ee426923241b908e49890be32b8cb21038d4a6eb8d9283480460039b120ea86621e385020518012010807238348cb10180466dc800e6c4868e0fb908e49890be10784163528716804456734f849a49144070119b720039b1210a8466159841d06fc0066ca84061569b426ba81be16c85ba6e59bae352a0aa10a8e1e3f79b8222ddbb614980466dc800e6c4868e0fb9096496913622d880506fc55a6d0814a0019b2a10185260119b720039b120ea9b821a388ca24987160fb908e49890be41684fe13d8d921e39bae3528e221098a4202281be0d688750fbc00e6c483aa0fb4927149800e6c483aa6e5879613d90c649690960f18cde15d9ba9232c0466dc800e6c49b821a380066ca855a6d085260ea842a1199ba634fa0aa6e58893223879640b40071569b4214980466dc800e6c484321c880066baa1861fdc09616a83aa1fd83fe3218c8e0f1a1e681447f70ea90a642a9262499908e43083c6322a051))) (q (q (ReplayFast.packedGroup 6 0x2974a5b3128a59293cc4a2934a573128a550f3c3aa0f343c30ea83c144ad15e44a502747c9025005d25a005504f496904d45ed26645e5167499916544cd26644c50934999091465d23e46550d748f90d52ddd25e2dd50bb49790b9440d25e440506b49a9069464d26a4644c1349c8c11096d272096512349c9121436d272436514b452921945dd14a45d49374768935418d1da41850534769051447d232447506f48c906d325d262325505b4989059366d21e3664c9747e8c95472d206325517b47f8c95304d1d2304506b4758c112ddd1ca2dd50274738b7524dd17a24d425b41a8259005d02600544030eb8401861cc4686162130cba16f0ad83713f3cc4e3f36127315a12582bcbf289060a72fba259425c7824254c932c88c91405cc5e40548b70ec88b5432c77e4325af73189af581bcc6282b6063352a0a56dacc5e81b51ab31691a9245c8da245492323689213aacb2a3aa426f2cb826d31fcc5631f4c773158c752d6cb222d64b532c88b5127fc8e227f491b2368919247c8da2474a8b3168a89320cc563204a8f3168a8d2a1cc5a2a14a933168a912a5cc5a2a54ff33178ff13f9cc5e3f94fef3178fed6c4c00e6c440070019b69815c2be818437b31883790dbcc620db437331883713facc5e3fa5f732f7a16d766cf7a8845bb7318a05549bc1222fc926e6dec17e05b91b549bcbf20ae89428218f4227351b701092260ac831109fcbf2356847a114846a11d89c6273a10a2ea894224f9d2273b9ca6818827d2d5d1422d54c7b3158bde31e51a73fd9425442c18a5e44b574698b5541dc3f25d64b575e7957a0e794560e296523189af64608b563fe97a25d8a29a1d8977218a975a10585ee7664b5755e91822d587625d84b575e7957a0e794560e296523189af646090765dc910a5e380da3588b568a79b792d5d79e0e794560e2965288b8c622d58b8a3cfa0ae6dd82367dc510b5e7838a594839e51590765dc82aa88b8bca31191822fa926e7de8afe5e48c3e31b91de478927249a910a46da2165e88eee3d59bb65d8526f2fa979e0e296520e7945641d9772460926e2d5507731891828a682ce82b81d25d6862a389979617b8e067a84b575e78bca0aa900e5e897622d582ee41d9272442a21549bd79e0e794560e2965288b8c622f28c4646082da062979230f8c6e4779272442926e40397a28aea2173b8a2165d6437f318837d809cc6280962bb5dc82ce42fa0ae809977e074880a3dc979637f8fc9469d1a65e762b724f8bb18accc626bd816e08980420b0a0ad88fc93a2bc89cd88bcaba88fa22d8abc02e0a751a755e91a63fd878a8ab8ffa5e862af3de87ba8aac38a5944b5709c827a2d551a755e8bca311838a0e79652515878a318832e0b3836e8a6a02642f81a207497a2202977e5d697963dc8e0a3f2926e49f927248f91de4698aba31b8bf62955bb72f28eae3b4979a2c78c3a6ed62a76ba80410ddcc620dd629b317a2998a8c06204b629f05f81398a6c2ce21ca0258a5c27a5d862933de87b98a3cc620cb9af68a2c3560a6828e8a1c16e0106283316893a2ec627f1a886b2747627b1149ca16bacc626ba62732648bb169acb3669a616f315a27145ae16e45a62770af8319430d0c225c41c307081ca01062732be8c7589bce0e234626b3e08f7e330626730c8fb5766c3f276651874979185898ccc24228eea3d3625f1ee9659896c2b60488311895ca9e5ee625349c8c4e49b8fc5893cfaa8088f4d843d1825dc975a0fc85ee18a978e2b68d62892a24e2ec8d4629a8722388a10e76a624f3099a5667686d20db624b6939da61c88bb1891cf72313883e3b88fc5890cef61e08f5d2d5cb565e6623f07497951eecc6221c87b92cfcb1e2cf623b3158c7988dcbd62d562334038eee3d547cb317900e1f2622f2b38ada2ae97925e3a0765e5622b3bb97a140cc0164769031889cc5e1f262232ea831146fd1f246f621f3158be631e50674579065886cc362ec8a6605880b6079519b49c9199885c8528824b572c88b5548ed23e48e6213317900e3bb8fe987ecf0687ea0c1354c86e3178d512d5ced22d5620f3188d5143bd15e43b620b0fc86ed881d27e439d23e439620318e9ec987ecf9221a834687ea0f21f761ff3ab8fad87ecc620b383460df61f727a8c351ccce863718fb51cbc72e2eb873142fcc6242f47cb21a87c987cca7207a61e7048a085873c10e03d8041872cc620cb836e6bd81c208d92260c461c70ca910d846cb22846510f1ba87ae443912749a9125870c06206761b749c910986cc14e01051c749c91c62dd61af3be8f0233061a733f8de9456d15e456619349fa03b48f91a54c2cc6221ba039460d30a46061872f18ada31b617f34f8d81859e01a01056f703d961b05b9225553cf7e3eb54273158be231e530b5bd930a0e583a20e9961a55394266e6cbf26e6614f0278135849cb0231d610f3278d81837cc323eb5d1b1aa9d19444d25e444507f497907d836cef23ba8cc1834cf86) (ReplayFast.packedGroup 6 0x3de8eee3f98dee0328bf25e391828938d623ab8b425d691ba17b923a3a08dc63ec48ef3de8eee3f98c5e0328bf25e790963ac88ee0ada10d3acc78624cc11e0c348ef425847f766825a21d42235e7827e5e3979a11f910a5158bba30ea186478a07e09c8b3e23a8b4223b91ea48e91f641991e646180ca2fc8ada4c693165d88eb20e496520ada06e068975a17e893246087860c780c6088493335880d625d8e8e3a289323629222373510b09c91095e4c2b66ba9af6489510b5e68bba30ea186478a07e2cf88ea44250bb4038f7a41dceee3f9447f5e68c3a86191e642e80ca2fc90965dc9792515839259482b60c583121d087860319182358861641d847d5e4c0ca42597725e68c3a86191e281f91de5bf8bf22ee825a062977e5e4a24623a97a22ce8eae8bd62ff1938ea98bbcb822ea831935ecd7a33062bb27a8a95886cd1283f61270ada06d7bbcbae0c75a2f80e91e949bc2b60c752672a8926909fc27e5e651f30e4965109fd79e49b94562b880ca4c791f209f811a04a8106822918218e861668b96520ad836e4998b12075819d499d31e0329266713c14e4895a2f49ba2ed09fd79e47c926e5158ae20328bee4c78392594832e0ad836e82183121e182920f6827e2c481d6076922547cd26e5158ae20328bee4c7a2ee5948c620cb82b60db91f2027811a04a918218e861668b898e5e59096096817a0108b2e09b8bb23ba865568bc0ca4c792665e5c17a489526703290960969c4e5dc977e5d883da1909cee79f86b21958ec67bb51f3032926e8bb96520ad832e0db81a231894562b88bee815977282183121e182720a4918218e97620f6861609f8ae65e5926647c8ffa5e88f7a3bb930a886977e850864268b51f330e8bba31b91de47891ea466a07e48e8a5a2cf8e8a24aa2b909fd456032a0861e19182185863a8158bee8499cee09f84367b88f2247c62ef0e49455883c2ba46d61cb24e8b1149be2ee03281222fb8c3a2ee931e815818a5e4926e3fd8ffa5e88f7a7668eee8bd8fe63ab8dee5d6a20e09ca09a2d091b2466a2fe2bc97962768a5606c96520ada1c98bfcbee27089c62ea8f36821620f096a0a621d526f06280ca048a0565dca2ee2fb8c3a2ee931e31b91de47896fe81fa2fe09c8b423aba2f65e8a246883977e5e5a0d22bc926d8bfc0ca0488bee4c7a2fb0c482ba6de62f74038f7a3bb8faa3d3a0aa3f962f33678de9883c0ca37f8ee28918fce5df880a215a20e59462ef2b391098bad0128a462e721c83718b8cc2a3ed40cb45080c955ee03a49f8fcd446c8ea310911a2cf40cb032945655e839e5e762df01e891d8b6c1da81b62d7053819d8b4cf0621c8ff18b1c33a3e1a2c58b3c09e04c62cb21b8f923fa508780e9085050c0ae05062c73ec8fae30d8cfe3698de98b0ce023f262bf3d68d5a25d62bb2398d5a27262ab3018fc18a7e01a06762970d1837d89fc06604c625b018819e00a8131892cdb229f89fd890c93a2a2623f89a8fad88acff63fea22a3d7622f24b8a51885c06e2466127515975a18c85fa6d540cb032a216849979282f8aca5e351ff0b491fd849e2162f8a125820e0822ce621755e979e032a22e8aa40cb45080c9282c8ea2cf8a0a855d19646e4a633f98a6230d60cf296a1923f25267381975948fd23e2cf40cb55e979e0e29652032931e462523f81f91d74788c6d462daf646250c331088ea4308b3d472d042490518b05f822e05ba06e41ec2c20104d5f2e2a06d2d5cbea35f926627240cb27780c9044cd0a24740cb5e7957a0328b564c78d5e0e296525d88112001e1560014d5f55e82ea032c0ca277cbe231d42db335a009096c33a0d540cb5e7957a4c780ca0e296520cb9af6096957a5d8838a5948bca2d5931e30e82da2778113044a2b1277cb5655e9b720019b121df86865dc8b4241e91d525cc2c209b42db8a59579032d57a5e7931e0e296520cb9af6032825b8a29799032d57a2f28c3a2d580c60b7838a594a0ce31b8ff62c797620cb8c620b6931a4c58ffa5e88eee8a69d9a3de9772202886e3f9977e190818a5e4923e2cf91b246ea1b646291961ba86e22da8ee63b78092885978e03289723578e5a2828c0a27889de09691c9885cbea35f89ce88f8b8e24f8db238860cf478a07e2cf923e44260b33de8fed824e07e2cf51cb40c91c924dc936472605333d891d80ccf7a3fa52733de8fe549ac9da29352672e98f59498c082247525f27a8a89496ce022148fcd48fc8e623a978e35f89c548ccef63d6521f0b4921b02a8bb1481cf1e2ec51ff0b1804147eca0a293919a46351f3694a249476cc5a82446bb1d186b9475cbc280c51d31aba27d0f2ccea0f251cf0eba051457c44282c4fc7114a0cd0fdc3ae0fd43ff0eb83fd13fc3b213f45070ec850523cc8d623c48f723588f523ec8d623e43c70ea83c50f4c3aa0f44a533128a512d0cb1e2d04b3b2c78b3931bcc4631b4c533138fc50d8cc520d84fcb3138fc93f0cc4e3f04fd33138fd1297cc4a)) (q (ReplayFast.packedGroup 6 0x39a513414909d943ccaa37a650b132863993be4ee655845a66f64ef117a4ed941cd4a1085a5b26d813564fd99e64f846a696648734f84216a3da8e22ea4856a3da3e2319a8d940d42220594d192ecc5e318a4ba940a4b292ae4aa5b2650392e8c5e3189696625a4ff212987193ed08e84d88b593dcd3e029842193ccd8e13f64a3318a4a293c885a21196a593ccc5e31896ca21098b593bc47664b64eb3528419937c0b210564a3928a4dd939c85a62d64e320c88565fb64df3178c62937980620c9669937cc5e31888162069675678d9ae68f842e67864db34fa4b5935c0a610564d3029a4cf34f841d932c08e03964c7877a489930cbc663764bb318a4ba92fc832209881a5a464bb3178c6292e987e20596a192ecc5e318880e20896b192dc41e00c8cc1104c4121ce64b3215883e5a964af024a47d92ac83a62d64a7352841d928cc5e318882e20a88125ac649f0248401926ca368dd648f3168c62053a48d925c2422c4649336484fd923c22691e648b02585c691f648722c9a355c0d7025c3884a58764830ba80dd91fcd260ff647b02781e191dcd4a4914b732fc8f5d1b9c6921a69d491b8c6e62dc86e16d3c45e11a9b4d91ccbea2fc813991bc52a91ac04e802646702f80b22a26463039a45f45d9055716e45e71686a6741645f19e8676703645b3828fc9915c92e2ab8a51914ce062ae8a55913c38a0e595e1912c2661c68659644cace64464132a98ab264559132ae8ada64442f302882f290464472f58ed22d3644326a8cf601b892190fcbaa26483115d6cbbe5d6643b33b8cfe3d364372f18aae31b622b3dca2293f0caba37fa4323f08b622da8c6e68b8a4d90cd27e4a0a03a47b8a4e2d78c6d90bc2962f68b5282e8d0a05f818a05b891e048a42b8838311909cbc62b6a251908c156148641f01b8cf626a891d906c2962d463f348e91e96c8cd023428fb96bedb22117844611d9af96c8e3f211a843a6c863f38fc9b01905e41678b9d3e14a9eb9905e41614b8542732641773c853677b64130198139903c43a0f1640b08a82462a2640710e844673864033de8fb18ffca362c45ce77789ce614d9ead8fee3fa8ff9d561529d318ffc5421519f858fedce67b4854e7ab63f75f884ee60d63f31149c9d8fbc4ae0f663eb34183dd8f9cbce88e63e32b88ace4fa63df02080418f6cc3e31b63d730f8ace31b63d307681d601063cf32c8cba38863cb3278e2186ce386809832e0a682ca86c83758f1cc0629363c380f8fb18efc86210963bb27e80418edcda627f63b32f489cd8ebc07201e8b518eac0728d641c38e181c18e9e1ea69e63a36cd82de709628b8cd8cee13649d3822a289070c1c20dee3860de83760b289d18cdc0768cd639f05381e58acc24e05fa2b18e6caba89463973dca2518e4e3223eb4a3f30a8a3d8e3c3460dd638b2e28baa27263870cf82c20dc628705fa2858e0d79a23c49730cf89718dfcde63ec637b41492158ddca722c463732768a5541ec2ca41e5c6319d9c618dbcdee3f9636b2f78b0632063672c08c7d8d8c33227f8c358d7c3320d5635b0cb83555d6cc4223a97598d5c52a151854278c635314d853a7af62af006a2ad8d3c01e00d829d282cc4227690c23968a098d2d11249ea245654cfce6548c6d8d1cc422d0634334e8d362ec633f30e8b418cecaca446630333ca3017d1c64252e5d8f0e4838a4f543b30ec852a0f2492714d854277f48070f189262015d1b7639f467469f2d7d1c67e1a19d4d763dd8e7d19fd9894e25231b6337341857a0fa6333528968e0e095b9222cc6231788898cbcf861f65abf23a8b3d3a8cea28035a871f6a0a21f45a7b3e187e28ca8fb1672d9a66af99ae1a19a79669d9ca6a186aa66959cb19f8676672632b15a87cd7d1c6767d1632701c829d445d1164a1632330c83558c7c12a1de82be8214c93241829a324625389491dd8c6da2e296631734f84258c4c01e04c630f2ef8a098c2ce023f3630717e8e023a2630333b8fb98bdc0a68a862c323a9f95893cd323e2622b211a2c1855cf7a3eb610f3678cc15e8cd7e3d7579f5e795862f297c55e7cbc22ee95895e6d176428578f3858e12330577f340891d0d0c342075836d5dcc1a20db57633818e855d6cb3a8558a19032d142032531f3b88b7649e42233e48ff1032c0ca08882964c7565324e8a85515c2be0c7531f88d82214c6c1020ae8311304c9da30453172e18bae0c4522301e891947cc07a442cd0a248506724b92693a0cc3a2ee8ac623a923d23bc1ce010427f8228355088d79e09f978e2b680ca4c78bf20888ff63fe97a23178f7a3bb8fe623b94563a0839259482b635487ba843977e5dc975a18c878617ea23288a920a35b976242286423848b1679f4e8347c80ca4258eee3178bf20ad83161e1a10d23bd79e0888ffa5e88ff609f979a23b82723fe97a23de8ff63bb8fe67668c5e0328bf25e38ada30e8bba4c797923a08786047a23288aa0560c78d6e21d8b96422833a36c4e83) (ReplayFast.packedGroup 6 0x8b18d9e2e48fe51bec6fa2ec66b33268e21860c8de86065ef2b585fa97b66af05d91fd9aacdca28566a714a9d4d832e0ca1f566a317d860a5d7669f5c285de46040fb03e80419a6c16e05f91fd9a5c7f268e66933b58de23ed668f2a981b297a40fb47f840a03e81ce25280c1421caa606c8362421a5e938ace2a994833630d668b7d886a674b5c5b7169d1e7c4868271c668721884219a0c8e227e922599fc4d21b484e5487c33630982be974921e4895cab32c88de32e88e272a659f9068bda0a5925296788da324a5a2822666f053a66d99ecbee04d66770af873d99cc56e8fb666f02781dd99ad6fe3f3621b021a219999c07e0f9666301fa129997c14e077665b3c28efe80f451f3e0851d995c41610680ba21841132f3a0ba044a3c5994c16a1484a1b1509d89284ca122fd8a19993cb862e28739814c99a814664b2998c35991c94204289c9990caf627f663f027812d0b1c72e1cf82c6197663b15688ed98dcd0a98cc07a83f471b1c7871a2ec662f2df8c3598accfe3408b59989c9da2a88e0a90c8fcd988c94227348ef055819d071c1c623b661f34383e5986e61a212885a600661b634884260a661778f9dfe1509cd5501c39e501611f2e1a11d984cad22a8950d829d79282942cb0cb82ca809660f074a06d0b2c37605382c9872c9ca87289c5982c496981c0a604d60832b188ea8208c6d980ca8e2a5893a2c6659b2f6a59997fc94296e47b313b87b197ec0fe27365f7803a1ea3288cb637a8fb597cc84a8e56593883831d61fc822205987d92fe4be96496b197bce0697a91ca3a165eb381a371979c01a00781dd8dbceda8db65e3184860a46065df0a3829a01065db8c9835577cdcf68d49df1975c51e32783e9974c8de2c98bb18d8c0362cba36105cc1720608041973e41a2f68112966620f2e2a20d09bc2b209b65cb0ae80c1971e3ea0f78d0e3ea65c37ac9ec62cd9c49888cb828885eab7aa88b22319ec97aadeaa22e9f657a4de9222c88a22319ead7a4e5c27a488ba7d265c322a88967a365bf25080c1964c81696465bb27389c296dccf683f65b361983a652765af027806204d5f3f7989f3e1e69fb9506d41a0e383a65bb541b506839654565ab544a5a70e383a65a35513528839650140f32b58ace2a9951103bcb1e3109069000c0ee00080f1864cfce864a3714b8d2e201065a30ae81060c4659f906a59a3b5a2dd966c29682e54d31fa860a23454bf2f78aee31d54ab52f94d220994a9181c6061fa88d1965caf631d8b822e28a8a30b836d6afcc426af42cb0b2825e01054bf203881a52f6593203881a5a8658f963838e0e593f5963d5460e993c98cecbbe8ce511b2ef9119430cbbe430598336a9981942c24a94264b3209a4b1938c85a93864132aea4116d3c4666d3525b3b89259962c2c20db646f116a46d903ccd690346e71a886e590fcb8290f635314aa35195fcc5e95f59af30e99ad667cd0a66762f7125a2f58fbc06a8fb62e70b3a2e50f2c3aa0f263c72f38b518eecdfe8f18fc92a4ca922a3894a8ee65878618ada47a923a3a361772c8a175293c92e293624b30d816289251fb27691f9955c346318a555960c3460db657f2c988de2fc8eee2ec4fc33dc8fc195eca962c2657732e8cbe32c8ca666265738c88fb595bde5a7b9852e7eb656b2f28bc24f05d87761a56a1a586aa74a656b7d69fce1a79d41761df7e761868e7f3604b2f58b4d2bfcafe8ff5fff316a55d76adffa7b88e3e7ff5cab3878a956cbc4ae0f85afb32e8ca68124c3330c8fb1457dafa76a915e72a845a6cb656723688de2fb89c9958cf863ec653f3c1a53d957c8e22c9a55b0cea5573e18c35906cbda90665533de8c5e953c8e22c9a54b0cb8c358ffc8da23781222fb89c18b0ca9e8b05dab6be9b5a73c843676a598b8ff8ffa401998a33065472f58b51950cbf22c988de3bda53f0af8bb1662d39e662847f3178b263de88e211fa5330d48c3511fcc5e2c98eee2378bf22ec82b60af847d662d2c23de8c5e2388b2630d838a0cb92e9660c55e37a597365c998a1a399818ffccc24e68ffe4f18c5e3bb8f7a766939a2388b262378c360ce832e4c083864b38bf22ec82be21d632b0ad8bb1680d38a23a939566bcbba31b599f2d289211eaced283447a71ea8c0e1e94d7b35b8d792f9cbe6405599766799ae680854266559af14b99ad667da3e667853667c5a63006802a06759c794c99c6150854e69859c7667854a671615b01e8d028565a730e493e168ad9d26b3854269c5a1366e99eb68485366a859bf68a85366b3598f3168c568ff596b34f848233e83e2006841d655c1b2382996964cc38a5574fc7055a3290ebc3ae3f1592f64c998e66f845264b593367a993210e995567ac43611a99e98bdc23e8bd653b029812d93bcba22df831164fe4ee64f65371478cba01059af14a99ad94cdab268f854666b652f0e8952594ac38659665271c08885948c702947cd3e106651b33e84be01a83e193dc4a693d6517)))) (q (q (q (ReplayFast.packedGroup 6 0x3a3d5162fc8ffe3bc8f5a3568d6e35a94f62b6a5863a38bfa48d96fe5be94b650682ce425a05681b82928534d373eb8f523d58d3689a68230ae8106821654b42ba561383ce0e8914fef7f49d4e3f6c53a78f49ef3de900e8df945e51f8fda53284ee27b840653885de403863277f90063f9d1425454fdb40394e23de8c5e0cea56218c8fda42b4efb6908fde69b49f30e8951527bc9ee3de94e227c8efa4048fe68b494193f9cf7a27b94e227c8efa4048fe63fc94ca31794b621d832e30d8b2e2ca866252787e61909a753f9cc5e2e48c360cb94193becf7a31792723fb8b923c1a54a21d49ef53889f227b94c927ccf7a3be8fe6830901250649ef27a950e51f8e0627c89ee1e3852206694e251f85f6517863213b9df598accee3d44fd7091a37629c8c728e78e262c38fd605061a386891cd2d6e62a2d6a0ba28e8bd28b7681f3f78e25a06cd3e4914ec33388ec1a05ccf62486813281896223c516f1498de93b0cb36346916e3b066332e2870e75264c732a8d817caccf698c5d4b1c8842202e8bb1745e4c60f3547b0838a4a51e5c6f7459f2aa0486aa19d9c6d745e8167459d4a1a29d09745c67a1ab9d15a05dc0a704867e70768137ca9c5e1a19c8d7cac6b21a986827ca680f00a801e04b680b0bf8355a01c30a26e813da00cce61ac80560f36513014a51203967ff05288b606e906243367fb33583cd9fdc4320f3400b0ff800a13f67f32fba182010810627067ef489a3599d7d6fe4668dfe300835e9d767eb027a39d283d19228341cb0ae81ca0db61bb14ea1b99f9cf7a8928fe59f8c4361169db196ae5aa59e948e0e498499f7d5ba4f583a656967db032839a0e89461963e7c68728b197d1d4ce7d194a169ce58e54c9a7257967d76e4896a7e967d300e802606767cf3688fad9f2cd0a8b767c72fa8be22c667c327d8a959efc616184946d9eec02e00d81e59cccaa69cc651394483c99edc57e3eda06a3e085219ecd0220f98cfa27267af13984d69eac0a6109669f9a785e617f975d9e9c06a84c67a360c97e20fc97199e7c15e1444a0f23a8a0d6bac32e318818614485166ba8b968325d97884832e8d6a3867655f6333483ae7c6c8f245990a974bdd2e7459f2a1a39f1974bdd2e752866a7d85d2f199867674b654f318a54d781c4ee1fb8642781679b3bc99896a2e7626a24c0346696fe30067970fc85d19e4ca862a3894a077678f2fc8f55965c09616583fd8c2c32e0dd62ab3de90123eb451736e8515304cc4a30f8c1186ccee2400a25176bc82e8c25d9786ca5d9303cf063fc4c032968a562daa2a92ffc1d296541ef07b8c5249e92822dd902e300836107bcc0e2ff81ee0d85c231a986aa19d9c2276b86ce76544871c084859e2c96a23c4487121841571fc0ae02d8bb20c18bd68ab5c7307da74e2b798e1703dc7271f86aa7034dbf36f851997ae31e46065af0ce817a0669a8592fcffa625633f2a9a5e961fd87e92f62ff2eea33d3bfcefe8bf5abf2ef9abd968c22696b658b2fba5a10cfc33e962665336fa651282cab228264273fea425274c17e2746577319a5753f0cffa3f067873baa2815c9cd6a3d340cf03397259a5d0063fe94e93f6d49e51f945e17da6952e7c33a3e18b922e78ef23ba8c36957a04227ba7853becc5e957833a3e18b923be8f028108fb23f687de066a0c99e1d08a3ed67831d69e8d9dfc8861f6677b0a5a2356dcc49a18d57f7208882a5fd40070019b719ddc77e3d667733bc8f5d9dbcd7a139676b35a8f5d9d9e1469988fb59d8cb2e2ca86599d7cfce2daa3b95cdd70606c97359d6cbd682e675701da6d19d4c84261c614b2c9a14999ae66a477674f2b68ae2535674b6a7853668367477f39e3a14c9ec59d0c2be1dea6e9472c9ea4728a9587dcc5a87d40c32e980c1483d1664834ae727a8ae6594673f13b85cd9ced8ae190988d9cdda2e90d5ba76e99d6a10d9dd9859cb960aea165251c9462ec673337f957a49a605b8168361989cc3e989672f0a5830d7bbcb867bb672b2b68ace635531b340a0fd2d4c38a5754167832816614649132f6931a2d4891201067270138cde0f366b7062a6b5667c082667440b10280c197dc26297d57eb20897e99c8c07e0f6671f062985d61fc83261f671b110a4ad96fc40a96f671701fa61d9c4c38657e670f02c84219c2caa663f620b0ab884e88267073408cfe2d34e8b3818e89497caea49762bb37ba2b99c0c84260566ff0e295d99bece0617365fb860a5f99bdc09e010450716e85059bcc04e0f366ef28c92219bac8821cd57eb20a97e99b9e01a27f66e302c81dd419ca9e41966df18685f64f466db0ce925189fe2ae89f51cb2e38c353a2ce8a4728a59990cb0299064ff215a4fd9b5cb2a3bf8bb19b4c56223b66cf149a29d088cf0621a8221245cd0224566cb24e8af296e66c738394d19b0e41a236a42d9afe206173506b27590699adc1869ad66bb36f89fd454caaa81e50d743591519add0128348f923ec8cfe3158dea) (ReplayFast.packedGroup 6 0x40093362a68aa22af94924d38bba30e94968ff929d525d34e8d682720ada06e068a212202979251a949638294a62398b3e46c919a5bf8fca3f38c0652d53374008bfa28282b681b81a20e9934e66b91de3008e0a51a933682997d14d3e35a0a5934e5e489ed2fee35a9fb8bf9529c28a0a4817a9fc549b1e1831d282e7ee282a35a2fed34a5e4a86e5264a0b2fe8a0a40097ce2fe8a0a5f98ff62ab892e8d682720ada06e0688e0a61a8a5a3d9919e81fa1fe8bf4a0b28293578d693565e4a856529586b5f98bfa2ab892e8d682720ada06e068a21220290023828a5a467a03a81f927e8bf8fd23ab8eda3b88ff69e3878260b57e72fe8a0a8d6829661a90026114bfb2828aae8d682960ada06e068a21220297e690d99ae2fe8bf661aa45680e97de49fa4595f9ca0a8d682b681b81a2884880a477919a5bfa456301a8765f9a45a4d59792a1657e78848a0a477919a24b8aae5bf880a8ee97e5a1dc1a2477919a24b8aae296a31b38197cd282caae24ba35a0a582b681b81a2282a876611a31a5f36877954a35a5e48a0a8d6829645082b681b81a22ab892e0e9a5b251aa31b66b8e068c64a0b4018aae2f1a35a954979252397ce0a5984624b895609ca7ee45082b681b8c622fc8eee42e89522c58bb217e8a0a693983e614c19a18c54932a88abe614818a52468733818a59a1bc3a6610686b0e99469a19c312089a06da18d0ee46b685f0e994919cfc5de9cf685b0e994a59fbc2b681b81d29fb91424d4929e0e993459fbc2b69fba06da15c3a661368530cb92519fbe2da075a7eda13c0fe8a1636f31192668db8b75419d1b24669065a12c34630d562735f9625a11e342360615f0cea15e9586843400882e989683f18a818618d5c4f0ad9c4e81b683b2faa28153dcc3e2a894f55cbc28a0a48bee489a1828b681062c4a5b958fcbf205b817e96480f687392260ac9b95589cbea273485b29c8e25210c85a210884658f485b589885a5cb678b334a789a0dc3463e4886e1f7400b3498d9216b8009323cb4684d908232391cda0ccb9a2e08baa2e3a3421328992360682f1318d81a0ae82a72984526e9682b0ee846a6e95b43792896a6d0682725a9d5d9e1c86e76667837f59e3e16b9dd5472cc5a47267339d8a00e3a98c359bcc12a82166e717aa795174c5ee38185d19b1e57e4e762db0aea2d99a2d67e23a9689984c3121308315429c2b642984c20c465872ca865d952c2b60db4e8b06b8e895fae5e203286021839439058c16207956935faa54a5a48812599654b203881e59a653f317a53d927c2ba48657eb20597e98d4e6e630d62e710882fa2186233339a6f1882d7fa59b883a5fb62030af82b621d61670aca165810c366992575f450975d741c33a1f1a0c9232cd823bd88c9703dc0e72ee02a7ea8e327eb5c0f7ec9fc23979fc95e5c22a0db551b546a3568d49ddd546dce2750853272e4d372f58d35545df667538432775550f118844a728550734c8d9e66254e370391d29a254cb1aa9d05527c67e74b547f51f86721a79d0951fdd1e1a19f11517cbf21e197a1483c04a333896a2cd88f64838d65511c04e927a1de80253f30ada5814abc0720b24b671d2a20927bc9ee53849f349d927a4a19126444915a1e9945e1b849ef450941a54583a24fca21220289ee54182b681b949e4ab944654690022d989f2425a056532947e0a4828a0278f7201081d6543a61253dce0a276a432916549f450951630f949d52dcb6a297549f27b9505517c58223450170cb8c5640590122de8b862e2a7e681b54472f995163bb8c5e506832e0ad8d5281ba2e653294b6527864227b900e9f990066a2485f1e1885d13de05642587820af8bf23bb8f7a403a23241da0ae3b18ece4828d32330873a12984f53f9cc0247749f32d989f24fc941a2edc8668844b6752d951627b95063b890023f98bb62d98b5e2f28bc69cc93f253d950e51194ca891927a444a036527544731692ae3e1825a51180720a2a762803a1669e154473e1833a1f889ee055944681aa15a15a8daa0678dea0468cee87254473ef92ae3e1833a1f881561f6888669ea35a3cba8224894fe727b95062b38ee24008c3e31b91de5bf9dae51f4f0f3e1833a95249ef53889ee4fc83a23f94e8f2fc831e6e581025e54a6b2068ffe1d1a6c689149ef06686320668e8e52789ee54694e23ff945e18287f281094464508bf27a39eca68e9a3e1d18f0e3c98fa652d9eba7af82be38c8e5e2ec9ec27ad8a6a8c78b15511d45e53887f2182944618ea781810cf2e1e1a2013a3c19a51794e218289ee5468ffe3a387421e0878652794b6511863a1fc83be20988d2738914e8fa96fe81aa2465324e8f2fc89ee54694e23ff819a5178e8e81a8fb65328f663e08f7e20687ea8108f5a3b68ef631494b64a1915a5348746527604351794e218292ae35e944618e9e8e1d6949d3a3d1422fc819a51794e218289ee54692ae3718dde34d8f9e3a3a0422ca9142538941a318a14f0cb90ad)) (q (ReplayFast.packedGroup 6 0x309a5d90bbcab20bb91823fd8f7a42e89e61e080ca2f9a5c693a862a18490065db977a5d783f27279c22767510332f998943fcece3b1998941fc70293a49e745089e63fd82ee2ac91423de8faa032878a0e1a25d3eac3a20324f77019829d3d3c0822464ab33fd942603290062ac4f0324f825a3b7c2fe82689c90bdc3060bd8bb1384c41a93a8f0249c4d9b2039bb10bbd1a60bb4bf73b882ae20887e63dc864287142ef0bb9d9a032878627983a22acc0ca293cffe5f242ef1e182ee45089e7032900656242ef1df8ff60bb8fbe21e88863e183461aee0d29588fc63b187e21ade00e09642ef1d094961df878645082ed13ce7321f842ef52d80ca202842a3fd90065de97ca52982aa42e8dee38497c20bb8eae3b4979e5f18386596886e5e287e619086ba43f910686d912246691be80d86e21e98b422da85aa2fd8a5d0bbc0ca38497c242e8dee3bb8f7a31794a65de880a52488765e282ee4688faa0cb8d9e3888d323d38b7a2fa8c365ec89d62ac8a4d0bbc6421f982aa4c9932a440907e44486ba80d86b62d88ede3b98ce60bba46a4238faa3258dc63dd89e613c87a644a8d99384d0ba385932e384908a3bb8f7a032949221da7da0748faa0cba06e2e28b9690ea1f637a54939e1949155ed57a2aba25555ed7b22a897a552dc0ca45083a25db5497032878652554a709c827a88d97c5526c3a256354975d783a255a549394a9589522c5aa025908206d906242c54879e481e9517ca32814542f30d8f7a827535733da2dd4d4cbb21c4a6854d3c78e198462708a86254cdd14a359529f4858d6548dc96a0148dca7d84d1b0168d190bec0a20be812d47dc99e2fe8131470c49a85f51af091863143ad17641580e9438c07a247a11a83f50df01a9b2d436c06e5df50672e98f4d3afcd668de80e93a6cdea3e0a019095cb3601682563a6868a3af411f04786d9410daf68a147b31fa87b13d5dbae25a9fe92fee5ce2464b6f2fa8ef61df97a123dccea23d8ab75e683c9296c06204c4a574199abd282c39a217c5f256e473341e8bb11b6cbf252645f345085ca17c9849181c92e2ad8a5917cd14217287328a69832354a35a85086063fd93525e494a20ada06e5f885f20a598669fb8c622fc8eee42ea1aa1b6945e18da7a2676814271346db61894a22b08b1e31281a26158b16254892e2ef8bb221799e66a086da4684733181914217286ef3ff986d181c5ca450a35a4d49792528a7ee6188ac2172914228298562fba35a4d4979252882b681b97e20a598669fb986209ca2122028bfa24a8b5e2da904261b8d528a6983660c8f561cc86ee2fd8c426178a564538606066976d295c1a24668e0629547330ad91421728a0a615a06e884880a9fba35a09c829661993525e494a25f885f22fb8bfa24a8b5e2da904261ba29a60c8f5635498362db986206891b247090da86d915a1ba88d21e6a6f91bbc2b645085ca282985681ba212202a7ee8d682720a598664d497922fb8bfa24a8b5e2da904261ba29a60c8f562db8b3e2d088e63ab873286d86ee9e88d7e43847330ad91421728a0a615a06e884880a9fba35a09c829661993525e494a25f885f22fb8bfa24a8b5e2da904261b8f7a61892363818731410d4a25f898620688e0a3008fce46c923649fa03a2958bf62cf88e68c18d5a9fa89c93d5c7421d4a08604a97192fec5ca450a35a4d4979252882b681b97e217ca7ee61881a2884880a2fe8f5629691ae43b85ce17291424d4a35a8fd976e28298565e4829605d819a5cb4f5745085ca9fb986238197e1282c5ca450a35a4d4979252882b681b97e29fb9862068a212202892e2ad8bfa2824e8f382a0cd2fecd5242f986e60c8e0a3b8957a2964a0b450a7ee17298628d693525e494a22ad892e0ada06e5f881a2884880a60d885e80e927e282986e3828f723f24a0b17291428d6829661982720ada06e068a7ee618935224b97925288ab6217919e81f9abe61791ae43b97e2884880a8a69832381a6e65c687863a3485fa1c97e1172e35a282885e172983a5e4a85d172c85e8d685ca5f39792a1a45cb21785c91b6c6da1b58b75217e55243745cb8d682964509792172a5b261145cb2fe8aba437a29a8d697924109486354948a4cd8f5609c82b681b81a2884880a66b91e281fa2fe3ab8eee172885e50b45cb47d915a477a1b643685e60fc875223485ca1e686e1438cbee4385043437a29a0ada212202a06e0688f562fe8abe66b83a660ba35a09c91e281fa2fe3ab8eee410885e5c4504347790da41050e39919c4d437d29e4d550430fc85d13d5e35a0a58f5640198453d5cf5640193353d5c3a63d5a31a2fe4f573d583a65f34f570e98bfa3fd929e282a35a09c82b681b81a2884880a613983a8a6982e2fb8abe3bb945e5c483f29b990de43a90e281f9042444a2fe2968eae2db8b6a3d587421bb529f2fea35a0a582b681b81a24a7934e2af98465f38e0a3fe8fe73f999ad4d3d29e4cdd48e8d693465e4529f2fe8a0a) (ReplayFast.packedGroup 6 0x32f8ca63198cba32c998a2a8931d088ccba32c8f664bb80ee4b992ea0888e1a31792b5088ccbe3298c6632e8cb26628aa2088930637f8afe66b91de46692662daa8424b652b795083a24ad52a311c84666c052932fa89c92afc18a4a88abe4a492a52afdc9e2af52a32af88e22c983920e783a64a8a5564ad52a32af818a00e80324c392e92afc18a03b92a22af839e4af4abf03b92a22af83924b9531f3b892ea2bf882637fa66a66b52c73e48c5e4b1530f07993f14bdde3677d854273452df78a9dea1509cc54a4c3960e992914b2de3e7b285327f447b320487b12abc39e4e642a32eea08103bc2a245080ee4e642a32ab82a2236802600fa4460a792ca0e4a35a4ad52cb0e78aaf2ab80ee4e78e8f8f390b92abc2a245080ee3d98f724e692c24a98bca4b792ea2ab935a3b8883e4e68f6632e8cbe32c8ca6062938a30f92c92abd39a3dc8cba32f8cb232982ce7088bea4e1892e2aba02681b880a068933e6628e8d4b7c2a203b92c2450838a4e652cb662a3992afc2b62af50ef74b90ee532947d43bdd2e1a5947d2afc03a00c93a10a8d0ee0a8914203b8f662368cba32f8cb2329939a4a98abe4b292ea0ada6c63dc8ee220fa41a4e58bba30e998a89452cb0e4939943bc2a22fc914203b939a4a9935a70883924ba42a345080ee0a88f652bfc8da91192f50a8c8da32e8cbe32c8ca64e6a4464e58b1e2ee8c3a43b93868ff81222bf8a9a959938a35f89da662930e3f099ae9b1939e47791e60a882be7668f7a403a1b6466a36e4d6880a4d18b6a5e150ef4e68cba32f8cb2329998a2ab88da911939630ea4364789192062938a680a07903bd1424c792de4b290ee3d992ce4d880ee4f188de2c98bf294f8fcb1e38c4b21d9d9903bc9da0ca8c4a2368cba32f8cb23298f7290693c203b92766628fc94d8d2ca4ec92ca4c792de0e3818a4ac531f4b290ee4c791424b3535f1d48612234531f318a5424d292f31e391a54b7d2ca45093014b2cf664b292f20e588da91192f61e390062fc802632f8b2600f88de00e80322ae99ae47796fe3f2930694f900e19892e24b787e68044fcb2068fc94bcd2ca43b83964ad52cb95492c94b4c3a627b52cb4c790ee3d988da91192f24b492ca206935e66b91de5bf8fc94d7caba3d952f3318878e4bc531f954931d4d2c2b695f531f4008c6243b878e4b492f395091a721ea21143bccbe32990ee32e8cb2469998943bc38643b91424bc50ef4d2881a3dc8f6645090ee4a1a45a0e8934143bc8da9118f66450a56a4d2881a312915a43b839a0e892b24d781862c7932e4db93a624b931e4d882ce81b93420688e0a9cf536f2fa9c224d88756534531f0aa931e891534b4d291420e893c53f2cf7237f8fc94d7c8da91193c14d2c38695483a23ae93014bcc3a24c04f673d993b64ef52c70cea1493d9cf664b193924bc9f123d992c64e49c9e4db881a4ee935e5e793494eed3ba0b38ef67135c9f3e19c9d4eecf664b193920e893b97c4d3924ed8ffe4ef53b73d992c64e4a5524bcc3864bc52ab0ce887d3d9cf6645093b93d9c8da90693b630e8bba4e492aa7c493be7fa92f2318a212953a5422028f6686c935d7fac3964e45f134e4a5520e592f1727cc620d1a149713cc562f8a5d14eac4be9e953a3079a06d4aacace2b68ae24ea93a22bf92a9708cef631882ce9745bb33088c162ec459336a85916ebd82a20498d16cbd902381981533cccf22325a871a7a2315f9ccce25a8d195e9ca322fe5787190874a1ba578315c89595dddb525d9c2066b957570ada60d55fdb0a1109ca1526da868768519314c4d28c584e50b2d1420b297ca4cc80ca6e694990b2c0ca314881a20b82ca5d54c530629b2e6eb97860b282ee21ea30a06881d25e08c525d9957e5e797755e1c2ca0b3a06e98381a25f98c5331497a55e0d78231497856ebc2ca884887a318909695097916cbc2ca450932e5e2976e6cb9b9a5625b2f1f982ee1d7975e9a8a26e88a5b2b2ae8dfe3f959e720f979f3b8979e89159db214a62561ac5ca55b5867238a2855f9c3a255f4c530bb8aa25f9919a80e91de49fa3da2d8a6263148f725d557e72768aa230f82ee8dc8a523828b5e2daa3965d557a70e895810b2daf60cb8c623e1a55e09680728a182ca2cb826274187e15e8ced23eb579f445972f0aa86426ca571304a86d9563c2b621e837152de06a21e5493877a469468c38e0324a4f367a6b28bc42ef469949229391a20bb94b603290024cc963d52dca4e46880ca40083a651954a726d8b19525c2ba0c754935248a4f03291a2293549303291a24009499468d1a20325327048a1e6a08830e0aca3dd468d0063de8ff64c987ba5de80ca468978a0bb976e1f987461909f124078fad4c9d65a4c9958a0e180c94cac0529e253274cb9d9a46884f621d51bf562a52a03251a3468958a0bb8ff6958a0d233f8eee42e8ec65418b71468c0ca9e1a52944ad50e6c951073bba0b28938fe92acdd9e6f485aa77749e72cb8b22))) (q (q (ReplayFast.packedGroup 6 0xb8c3ba0b899d653499fe19299ee22b854211587fa34f86c2426909244790f637c861e1b4995e1689a1e1da857e46092ea64d82ea1dd476b2ca8b2633ba10d1b4cd3e67f99ee22b86d249186be129876a0ba993537cd9ee37c995e08494ca64d4df307d81fe0839936683806202984a669646c319299ee11599fe15094d20f083c61b08cde68647fb19299ee68587fa325ce6268647fb19299ee11594d267f85426858cd60f1909243d88ae0b899d61fe9936532995e081861e3928e761679a1e6899a0635297851b0cb2201786c11feda1619299ee67f85421d083ba2c880c6139994e25a86c38569a09192d9fe22c82e2675864a6878d4a1d08b2a2c98b922de86c23678cc233b8cfe3d646c30b899d61929a1e4ad9936118804e67f94d252783c2426911e44e86c2325476f07e80e51b0c7fa1e38b2a2cb876e4d386be49586c1325cc223ec46633678e21192c2e26758c96192856668586623919a0d192cc961928dee67f82e26758c1e2e3995e2a58df66858d3e0fb99361188df137dcb8e3078dee2a5995e325864a67f846637cc8b25cd4c9753482e2675842a125849a64d9a16013a7fa4278e4638c90526839a1a325995e02382ea5e7464b0b899d62e38c1e37b864a2a585666858e326868b8e3078a962a18c9708e8c5315d8631198c23a18d464b314866237c99361188c9637c9936118866237b82e26758c221929a16947a2d25878e0658c464b37c9936118804e31499fe53483aa335a7fa192908d37ccc521988dee67f82e26758c220fba4d634f9a161198c968b488b258a4c975d38e065c346630b899d61269a1610a94d21259936013a7fa4238cd631499fe0ea864b22c8d1e37b8c222ca8b2e2e49b2e3fc8df6602933a59b8df23258872a0d97ee198864a5fe4df737b8b923088ff22ca8b2e37d8e064e396be3258872a0d988a19898aa192c64a67d5a0325b9a0d314cdee67f82e267587423078b8e2e58b7a3148a962a1823a18d88b212599360c782ea3809595314ce0237f99fe22c98091cdc14e9b846c3681888e1d08b922e599f61cd87921b098711ddd93601399ee11594d21dd9a1a9c985464278c52414808a037477701394d22c8a15a6828cea0f3909a4478775314c4561d083ba0f0909a447876a1af8c51655c95625a896e682a6ee683594f01394d211583c242790520b899d6392986a687a476657586b02381fe039579f07e80dd5d5c3a20e5986a59142e30b894d31a399fd2afc5962af42e30b886c667d8b2a1af94d10b8d9fe5d5909a44784322c88b2e22c82e21da99760b5a3255e1cd9e65342e322c82e15d5c4322c897562c88cea3379a0a8569a195d5e7f60f1805e682a15a538d49e67f54d32cb8659532c0622c98b2e053a6f5527c54e14d9a1951fcb7a98b547b22480dd4fccc9a3278e1d4f1dad225a9ad54f0cb2230d53bf00c803a07753bb4ee8ad62b394f94eed4ee2b8991529ecc5a2e38a7a30d53a73078a851b9d4e24e986e6704869e72350ef43b947e74b53b700b803607750ef52790ed4e9d4e21b9868e1a59c1d4e8c0ea2b780dd1f1cef63bb88851f0c7c61f052b712592b54e7cf263ed534318685f6520533f1df86554b6d78e42e52bb4048c7d4a6d1424d0929a4cf80ee0e883964ae97564b6539b25a9ba94a6d3424a683a64cf53974e5933e17e92a54e5c5f618692994d3c76e1fe86be4d34ec3053822e29c80b2079405b0168ec14e4cbae98c538b16ea7fd4e1d692882537b16894794afc0527d84ce301792bd095cce20954bf71d18bf523dc05e23d5377336a8114dcccde86e536f3ff9dad0a8cc3e0a848fb33a88f943ec53243e536b1189a854d9c22699b5363133a805346cce2346535b128a5214c0c2d24c0534b72a80ed4d1c56e256531f15ea3e905ac16a9ae4dbf05a8dbd487cc1a4874e2b36d8e294c3c1ae97b5307310a30d4c0c10a96f52ef20ca4fd23ec05e23e488b222842602ea0f54bacd3e4b9c4a60fb52e33bc8d3e2dc4eff3e58efd4b1c2e603a52bf33aa3820f252b7029a4a549ac07a8568a3a8ec977d499ccde80250fb162814a93c4fe73f788593d9cf663f99cee1119d693f9c43a10b9ee13d9ddda769845e7294e8f3188c362e5837132fe3e24fd8ad65824c6f337a4692e1cbee04683112afc42e081861e43ea10640aa00a321a5950b8c2e21da4aa32e19271088ce0a20b8fcd07ce0c22eb930903bd14208880ee4dd81f24b193c507ccfbe0888aa24c080ee4dd8f6632e803a32c8032957934207c8e2e6554aa303b82224509c9e4dd42230888aa272780ee4de93664d283a24af4aa32af822232f8c6e3d980ee95d8aa230f89da2368dfe90c8b623f3880a91193723f981a28c24c6f72782212d8caa230f8b622da8c6e68b926932fc0ee7279369088cabe0888cbe0e5938932fcabe3a38cba32c8f662a8822231988da32f8ca6662838a0e592c24e7a41a9d793962bfd1de66b422300f802600c803a08892e24bb8f662bf8e8e4c14aff) (ReplayFast.packedGroup 6 0x68686c34ea86273989a15100c7860a7437368580c601599922e38b7a4089a0a272896a5c542e305c99ee22b866660b4173015999215b817107ac056664867a19f99769c59a2105cc05666481ea0ed817264d805666481ea8519976012842a12084aa12c99d667e9a160248d220b89a0a25a92c64118b4610086be1b1a13e67d42e3015a09666441eb01599922e48b7a68881ea0b884aa12c8f590b8c0569c8999107ac05666481ea67e84aa0b8a13a68542e365d805666481ea67e84aa8429a0a2cd81722e58b7a0c48b8e2de817235689ca64d9a0a25a8b220b795f507ac17264d997601280566648b222e58b7a1d082e60c681ea10a848212c99d668580923488cce4839a0a49289563af41eb05c99360b980566648b228429a0a2cd9562112847a675996a685417301599928fb805615b9991015cb222cb82e267e81ea0158df265d40570dc9a1607a86260b899fa3098b262cb8b9601586c2657836e24599ee117820644e908e2d186d2675849e02981724ff835e3929a0641f9a1d245c1ea08f82e267e81ea1dac4c218d46d3348a5951b0d4ca07a464b01b93190dcc1ea18985260b899fa2c884ce9109a0a0178cea0dc864a65d8f366888b361ac83d2427917240d8d1a255813e0b58285192c1ea2c882e237d99f9108cc260d54373061862507ac4226839936192995e080808e01386c225581ea945913907ac1ea2de8b8e10886c22708cf6189837267b8c1e1928a8a0b899fa13199363088b2a2c88b9210d86d26758d3e4d6a4da1078fea0068e2683f8dda37046c3189837267b84226839936192995e080808e2e38c1e2a282e267e81ea1498c222e48f421b09a0a258a51210d99d64d691c23fa8cee3898ff11b0c2e267e81ea0dc99ee3cd9a22339864a65799360138b2233da816470a82e02099d634c997610d9a1e1ac9d15192c37267b822a07a837267b82e20ee99f9108c1ea0dc99ee0b899fa13186360dc824667b43bb131863507ad93668586c2685837267b86260ee9a0e07a9a1e38c8f750eec37267b8e8e18941eb685842264d81ea07e995d07ada1610881f664d846a07a83ba8dd442364d804e11a913a42790520dc99ee0b899fa1089a1e19280e6023809265799d6124a475192c6c264d44230b899fa64d804e0dc99ee11a913a42790521089a0e192891638c9a19192c42268380e6023809265799d608e849218d442325b80e6023809265799d6124a4763919a1d0dcc37268384223959a1d108c372683842239e9a15108cd321da99360dc9a0e013845a44e909e45c86262c88b8e2de9a1a4dd9a0a33d807a248819a96e437364d83721b0864a68582e267e8aee6868e6a1084aef4479a15192d9360dc86c268589564af9a1d0dcd936116804e44e909e414986a65781ea0b899fa08b837268583ba8dd9a1e39484233d09a250eec626149934d0dcc45a013913a427905261a995e4238b463929a1e3b099d602483ae17e80e507ad93601383ba07a99ee116913a4279052192837268586c261a842265784da3b08e4a687442364d81ea67b864a013845a44e909e414986a657842208b821250f442307a99ee64d83726858b222e38b7a272a15a325437367b864a4ba933a687938e2bb8b06013845a44e908e2d1933a687925667582e267e84a234f909e414986a65780b210887023098b960538372078538f4af99ed4cec45a013913a427905261a995e0b899fa4ce99d60248212039534f2808a323389a094cec4a291d52eb25599ee4af9a1e34c876a18983ba15f52bf013845a44e908e2d182e267e925667584a234fa01e38f9a19495c59a9c6464b2de9a0e3208e7a1929a153fcda1e38e9a1907ad93618982e267e8ff210a84c6188849268599d602481ea6838e8f3978f7507ad256013913a4279052189857668686c23098c2230780e638c81fa687995e29ca81e3a381e9495c6266898e5a3dd49172c8895625a9a0a28b89153fccff218d513b18985260b899fa8028ce63359a223cd9a15447cd321da4f7715d9a191b4d9360b899fa11a8f42685462718986d23dd8ff32de824631d4f7718c86d11b0cb2265546270b899fa1b4911e12499d61319a163dd99361b08ce6013862644e83ce42790520248ff218c513b1aa99fd447cf7664d804e18986c23398eae1b48c222c899fe3ed86aa85683ce18e9a0a42781f6091822a4149a0e65789629324ff307d824668080e53ddc6d20b899fa130877708f8639189c6261928775189c42a685846a64d86c20b899fa3dd99761ac86d23098b961894f772c88df72cb8df30bf8f75189c62608f836e96a47fb25a92bd1ddc6c23ab8c223eb46c345086d21dd82e267e9a223cd9a162c88f2e68982ee85687fa1b084c218e46c36829a162e38b7a64d89ca25a86c2615900660e46c367f8c2630887f21fb86c21f798a11fec24639c9a0d1ddd4e268882e267e82ee3cb9a251b4d9ee67f854222e80c91b0c2e267e8b2e19d86aa67d9a221bca1e9192c2e23d099f9)) (q (ReplayFast.packedGroup 6 0x2c69fb977dd50a2c499222b09fb977cd50a2c699162b79fb92c3dfe22c39fb977ac81a5035daf994a17174bdf66753951611892b66e45d276ffa3767f5561f220961e7e44fdb149a5627f4957a3f65cff149a06a3ed851e5465ccf3408a227335caf1109cad37fcdfe6095cf7750866a7c95cd360f88ea60e5ccf8588de9445c5a67774b673b8925a4458b65602ce0237f98093c2c84621498792aace0a2aa81ae86449233c2892172cc5f66084c0337f8c0172ac82e20696694dbc5f64db8e029af40d303480d655657a701e97a5511c4365114a932a18a9108ec23a8dd53932e593912a8d0122a8513b01391393fcceea3fc53770149375121c0b2121545f01e945d3c0c23a87c4edf2fb8f01283cc422834e9b05d8e9927cc83627c4d373b48d35313cc5e9f941ef31381ed0c1c3063b75327236932570acba28595507316a041487ccee54143030c0921d6ebdc2a6eb548b0529489729c0c6a0a5c9f3e6a15d181ce0a1815c8f3168f0a2514a6f29b8bb1713e73670fc9da70f56e323788e25b85c471d798315a8d6665a8967570fca9e88b5bb79ee9bb5687ce0a6874b633828b62a105a0f9088d19616caba616473f2a280ed104c50e1428cc20108f0a1044503140873d599c82e599572368397221d69831681c2b6318834267d9a060105c2f309837d70ac82e2069801708c1622ec5c1f20b8ffe17d925a1d1a26d5a8c82a20796a1599c82693896656eacd468275b7b9a29681681da069275b6b3a88bb14d7ce0e4d75ad733d8d816b4c40e1354c07358a3391ebcc061eb50c324b8a9e4305a8734089c569cd272375a1ad68bdbd28319ddd689c86e6da5a238b2886e2eba295687c1ae9b95a1b64d857d685d5ba1d195c54acd2b20e8928d67fccae67f4f8b3e29075683c7521d19719682c61a1849449681cc260db5a0306ba45167fccb638859fb2079a4167dc3420768041181c1ae18143af2d183ad3a2c92e3a259ef10b9d39370c9f637041232fb81229b259db3b899d9675e6022c4599330a8fad3f4c32a3dc884a3f4596b34c8f5d657ce467ae4e8b17e8e89649c7823bda78d63bccfa3438f595b8ca9603b5607466a451300caba30053af63b995e5b8914264993ae0e8996a581597715d862d65ac3a66e689ed657d1420e5992513dd00e88984f529ec16a1f0416302d8b8e30d8a7a0584ab72ad88f9655cc6219686529d88ea6a12512f01a912d653e27a6c2593701da13160bdb92753846a7f1571f4228fb9555d71e1d78746555571f5c7874e55757ef7119ea61a29e755c3d7367b1852a78e570370186ae73f52df4b7970e14d97015c3d70e74e57b705f81222fb9b7a9b0a5fd5eac07684aa0e63ee579f14d9de55e1db5214d9b355d3dc4a14a9c315cdc53615086a6709571778d85a26f3570f4b7852e73b570378a852a7ad492798589269a99ec9249c92614b9d012a1c8de2388a8603b551b54697025c3852e1529ccd5c3dcf614f9cb15c0d51a8d5854e77c56bf12ea1395a4c7b61478fb1419cb8241956333b28cc155ec5be1458fb13b2cf7e3b28fad2b1d57a5f097b62b197a9587d61e986967221196f1588c5967645553554971a0e29621587e61a5ab4a132b288ea28455f757d9c2e787868a78055f757d9c3e19b9e0d57dc6a219c9c293d8cd9e3d85563123a1394c1c9da4c14aa32a8a239538c8620fb51ab07591a9534ccae866549f1f4a1e21f754432b88ace510484321097013f8cc2a3f88a954e3d38e118846e73c538f7a6845a7494fd32a18a8a37b81a28168fd14e1cf7a4038fb14cec2b60c4516b45a8dcd4bada724ba933a4d3c39e0e096c54ceda720e692e9213d6924e1933a20d884e5a9533b9d496954c6c75a17988d14bada724ba83a20e1941d4bad4e60e2941108dc09e29c82364b1c15e07952bf29c8b0d483c0de224a4ad44eccd611aa009447cc9a94350373178c5a3894ff33b18ea93fac22a8e74f772f58bb13afcbb23a3c0ae85e4df74228fad376dfba22c9f79346c57e54682ed325cd228684aef1b9a0fa43b46d31b49b25248c40e1cf41cb0ad81ca8a9430f00b80220c5a67a0c349170088135222c86222246d31b49dc901fc07e84c48af16a85ba77446d311a9ca11b1cb2e96146c37ff80ed189c99e885440311186d10b9cd4a10941eb163a49105cd2561668442862405767f8c263088b2a2cb81ea1f787e219686f205c99ee01599928cd9a1a1b08056664807605c99ee67e88ae2c88b2e64d82e20a799760b9869256942e32e58b7a0c741eb2ca8b2e19781ea01599922e48b9601d82e21ce8922123a1310b8c056664a336686807605c862667b41eb2ca8b2e19799f667f80566648b2201d82e2199867a07a99fa10099750b8cb2a2cb865e67d8056664a336686807605c99ee0b899fa189c6260dcc4ba84c42e32459936015999201d817267b846e0b8a1320dc42e367f8056664892212399d61b182e1248c17267b8056664a3361899a19245c17267b8056664a336) (ReplayFast.packedGroup 6 0x7ee9bfe02396a15afc56e01d819e0539bfe0238b1a7ee82025a8498b08e80766e483767b2898a10a847684c9fc5262c98a14996be4b25cb3149a1955afe56255e56a33a596a27e980529189375262deca7f4898a33dce627f149af7f49fc63989ec9262dfd233d9eca01d9b92319945e7e980525af8b1a255898a6ff986a411a13643e9cb1262cc666e48b1a26b898a255945e7e9805201da3767f59df2775848e9ec5df3024925642c905203a839e03956bf06196be7aa80c972ce6d278f423b6e49fd20dd9d4e08e9eca72c876e01385461168c6e4279052255986a6ff8c6608ba37638f9fd572cdb920dd823a0dd9d4e7b2845a7f4854631b8cf6423a1363199cb278f90fa6ff822e2c65cb37b29cb20618e3e746cc8a7f55cb3599837533ddeca7f4876f39b9fb908edfd2753876e08e4cf338c9fc51dbc53a78f81561499ac66b387d508edd4e6e4804e3198cf27ee82464e48c6e33d909e51790527f19cb22558e327f5823a6ff808e1db5cb37ee96673198b194e4dd4e6e49ac66b3842a60b84361189dd67d98b122c68d3e3d2939224e8f222ec4cf77e99fba0918c666e48b1a2558cf67f19cb2944808e5995cb37ee8c6607e96676ff823a44dce327f54cf70f2909e414804e33da51202380925994cf733d9dd615981fa6ff4cf7024839e03a4cf37539b926b38a9a33c9fa601e8cf610a982e10d84624d589a22609dd67d9a5ba34f93923c8a17533dca9a6e4804e31b909e4148ae244d8cf6711ce5e7f1513701e9b928b7a0fe2558bd2039808a02380926ff9dd615991363fa4cf37538cde6e4804e6b19ace2588a064dd8ce245c842a60b8436118909e7759f660f48d3e4e4a51e10786f602f8cf27465b73149a095437cd0615c90dd689c23a4ad9bfe7759a2310e9a17323908e0f2592b157a2c616f58d33929fd5619c52684a582725788f153bcace53b424b0928b1953bcada53b57f7340a2dd5a8c96e2589fc64d59fa559ccdea36a8925599dbfe1599dd5587db92753982e10d8cee4709dd551dcf22752525b132899e7f190a73979fb93f8dfd63959fb934bc5e69ef4cbb05587d50ddd4260dd488b12b84b22224bcf59997f65a845b362498120fc973d0ddc5b20dd90be0dd8bce16c81863f88d2e0ad971232e4d2f2f385263f890a64d09eca34b842a13084aa13184926e49d4e7f19dd644e8cd634890a24528d66255896e78050a7539989260490a617e9fba51d990e380925a49f923a3a18dc69585477689a3766884fe318d8dba7b24d2f7d99a161d59c45026cd2e02683fd16cc3763f885b14edd8f264188ea6384fe30618bcd16cc5b20dd4dbb36e861a185973d36eda0a53945b316c9eca4d094e617e981116cc6364ba9df62f3833a4948dba16c9bfe97993b632e893a2fba31e04a8fe296e949e7e4a3761429fd69b885c27754fe316c9bfe4ef92ea18d9df62218f921f1878641da78e83a8e1642245b318d92ea2f385b27e48fe21f187862dc9f66132a05653994ba1d1a5a93f8c20a07e9fba6e4812a2c64dbb59c94820e3981116cc35e59c85b21569e3d32ecb1a6349fb92f3dac66b3a2c52c3c5260674a63018a63d18ec52618e488b9f59fc50ddd61e6b1832e0dda23a31fa21e2e28bce2f78356809836e4888072053822e7e9a2ce2c392be0679b925419fd62989e3e32e888a7b24cbb084858e51d89ee23a9471298cdba874488b149863615b857610a9d4e7f48c6e38c908e7f18b4684d9b72783437758783762229df67ee80ee2988f0a32e822a7b285f672c8aa66094cbb81ba2b22ea8cb93c2e4126468aca6484cbb061823e5898629298e70a63c488b0dd9df658780ee4624377587888a6bda60e0748baa0b098662a2961e22281d20cb837698382ce3c28bae2ea9ac66b38fe2298488b32e9fba634888a42993427b28b6e18d58d36349df1222c88a3c258d32b293b9627caca54250a763c8ad65394cbb222832e3c282ce32e90a54ece7c68a050a70db90a68dd9fd6380990e585839a5474cbb2228f0a0b38b1a6b1a212849a2da2fb81d68dda31e8a09c8e18d92461c28cba7aa98113c2c87a7e49bae6278f0a604488b22293b27ee8cbe8a498d27ee8ad62b294e652e93ba4d0875624e9eca7d9863613096254ecceee2c69ac69f1a2824eca30a8dda0b14ecc36a4ec58d363c839a54253b32c6893a0cb9ac66b3836e3f88bae29850a760494820e695a1222dac66b3a2120ada1268b688720d090a62fc8eee222a2822ec89522c68cba7ee8ad652050a763c93b272c9df24899eca2fb90a618d4cbb7759fd6849a782166a1d27b28cba18d92264294dff6348e0237f58d364a8e0660a589f634989e20d982977dcb127ee80f277d5e9b53180da50d5e1f23a9509587de1e4509e9a5875f1309e8bc28d15e9b4ba8f7a42e93863eb8d9e3b3a04578ec0121485e1f8879e1d09ac26a30d5e1f5878bf242e9d9a3bb8f7a6b19ace3ec8fae90e8ec68bca20295f8bb2351a03d783c00a7755e03))))) (q (q (ReplayFast.packedGroup 6 0x8ddac66b3855a32e41eb38e9fb903add4e3379fd602680e203a9e3e07a9dd69e0809210d8d2652483fd07aca021599bfe22d90d240e937103accde0269ac66b3855a03a9dd610da46a460908e1318b467d9a48a1b29bfe7e48dbe1f0a79d03ac156026855a038849a460851294784627d987021bda5ad026c2367ee809a3f89fc5026c1ea08d9fba7b283b2753809a0928d9e08d80e234c80ea149892683c8a2a1ed8f863888fae2a288de42240eb03880ea026824a0dd9e3e7b283f6775842e2809ac66b38a3a0189fa60f28ce242389563239bfe08989528b385932fc8f624d98eee8ca43f734c92e50ddcfc6026424b224823708e809b26b809a07ad3aa03a409b7f49eca1db9fd27b280ea0388a0228c9fa633d9d4e0179fd27b285463568146775842e4998ce22ad908e2ef8b4638f9fd602681ea78f409b2a680c66b09aca05582366ff8596025a59602683f634a897645f91c61b786d67e4913e7cb414702984a653b40eb03aa336051423b28d80e103adfd20519eca03aa19633d41eb3638cda428903a37341476e480e20519eca753845a0138a0228d8a3a7ee9fa633a896233888f2149892645d905661a85926ff41477b29fd21db80e22809eca7f49d4e33785466e4804e116926638f9fd64279172423a13628c9fa623c895603a81466ff90fa3229e3d051dd4e7b2854608ba0f229c8ec278f8b167758c66160975d03ac19a038c37608e80e205180ea4379d4d03adace6b1814615d80e2018823e06781ea7f1815a053833603a9fba092898a447a24250b424b2a39fb907accee3a640eb0518576038806208f819e0539bfe056a63a78f8c666b19ace5a8925a03a824a2c49fc6331895698092b67758d22420933642d41478cd80e207a81860519fba7b2889282a83b1224dfba2819ec907ac0e20519fba7b2806207a88ee06789260539bfe0838ace51641eb03881467ee9d4e7b281ea0ecce7a7f141eb14980626b19ace262899226e83b210a84567d98f2207a43b3262895690791367e941eb0be8bb1051dd4e7b280623718c662a682425299fc6117889223b819e78f8926051814e07a9bfe7f5858a8bc8b1a6c889560ec489331982425299fc61178a9a371852615a9e3e07a9fd68dd8b1a6ff8956267858a05283b37e983b223d8ce24238c3a66ba13647884fe4648d9628541eb5298e4a7f140e38cd80e103ac5760918e9a06740e307a85766e49d4e01380ea7ee80e27f1982e25b8cd622481f608a9bfe02380e6412916680b9fa6340a2f22a3ce467f5489303880ea7ee81ea15d9ac66b3a7d226289c601e8d0249aa29e24fa269038c0ea7ee9b92753804e07a85766b19ace33ba2f206f99823a69fd62a18da68589e3e0cc835272482160b7889208aa2866ff8a8e0228a4a16e814a64481ba255905e41380e1224cc66262819e32f807a2fba43e27040eb75381ea15d8c6609193922c68b1244780ea367a2f233f8fae3de8e1d03adb92013895624e9ace6b1992a03a9fc615d889233f9b227f68fae7e98c2a980814e067807272489e3a00979a5f9489324e85766b19ace3a68dea067a1629f0801a0cb81dd03ac5766b19ace33ba2f206f9fd6858a7c20d485667249dd69e082de024a4ae22480e907ae3363259fc607a81862789fba3f8ce7a7b24c9707a81862789eca33b9fba8bc8a05278c1f66e49eca08b9bfe2789fc63258d028bc98d1325dd4e6e4808e7b2845a7e9a7d694489263929d19278dd4e7b28cee5178dea8bc9fa636a9fd633a9e3e249a4fa91b41eb6e49ac66b381ea2788c9627188da01ea15a340926a24f8942822a16258c49e37b29d4e33b8c96278895633b9fba116944235c8fe28bc819244d9fa6236a0fe3b2a03d44dcace3384a073959fd507adb927b29d4e1168c6607a9fc62c68956281913a149892623b8daa01c9c92a00a1a67f64a07116804e427905261a8e4a74941eb7539eca33b81ea278c52659c41eb5179fa633a8c662c689562a6845a0138dc691a88f6338908e4278c3a66ba13641491e261a91926ff8a168dd89e27f581ea3f19e3d08ec37608e923699c9fd23199d4e44d925a7ee9c463199d4e4969fba018823e98e9e3e14e8cde363a41e7e9805e28196be255916a23c525b10a823e0189ac66b396a27f1846610e9f6677582fa8bd80a60c281369a1898e1c4c7122ec51377f4823e31991367ee9a2651091367ee806208fa63a78f853a25596664969fa5689dfba5afc23e2625137018823e98e9e3e14e96a27f1824a2679fa668991355a8c9b609253530be813626389b24d454ef018824269652377f49eca08e9236090876d48ddfd27b2823a0dd923653b876d599ca0633854ef26d8cf548dd666325dfba262cae253b423b0dd823a01d898a15b8c9641cc42a0f64c974d19b927f48c665a88c9609189c6236a21a2f4a6222744c977f493467f1856e01da63a0679e3e0538d8e6ff8c9641c9dd616a92368259fa5325d1821208c9677556a35af81f6091822a) (ReplayFast.packedGroup 5 0x120888a334932a7759172348929d08ec0ea02680160389ac66b39d4e08e842a74b824a6e492b6775843a7f18ceea0ca02226e8f222ec806208f82f9092dd4e36780c610d982e5879dd634c856681d8e2108ec016026823a6e4823e314423b7538016038824a775823a7ee80920138a0228e9fa633a896223c91764158216039427716f8f86059424b753804e03a8016367809a0388d4a1988e1e27a823a919841e109849a124a2267f19f660ec9172427a7fa4da869a19a9fda724920a7cb423b08e801703a809a0389fd20059fc60929d4e01d856e41c824a753856e09da3ee6e442770929d4e15b8a0209d9dd642981ea78f8a0228c9fa61fe85aa87b9bfd09dc0c63528482107a10a0229fa69f5932a014917641580e607d862d092c1ea78f853a0929b924ad9dd610e92b67758d2207a9e3e14e8d8e8689bfe0278fea29c90a5092ca0244e909e45c932a7e98e5e28c9fb9005c0ea02680e20929dd634c9fd2280934675381ea78f8d8e14e827610a9d2e10d9b921b59bfe025814a47390c600583ba7e9401701780150ddd3620dd46d7027a5a253b8fea26aa06509dd34675381ea78f853a3378d3209d9bfe323908e31b83ca6e49fa613283bb26a9ad509dd346753822a09d9fba0ee9f661b29b9213286351b2c04e91a909e41480920fdc216920427734c9ac66b3885a29c8f0203b8e223278db20d9910507acdb607a424b03a8d3202680e26b19ace126a4ea10780be02e88ca3278e2227aa4662ba819a18b40eb0389fd603a827602680ea5e0824909dc2767f143b33358a0228d8a3a7ee9fa60179825092dfd60929fc603a80e209dca363919fb9092dd4e09280ea7f5809a0388a020ec9dd609da78228d8a3a7ee9fa60fd9b9213287750fdccea017843602489627c6a47d0f4cf860ce90ad0ecccee7f58a026b19ace159849a34f91c26ff89562b980ee0ec9e3e16e814a28d8a3a7ee9fa6292805e33a88f2458905a0f49b92a0ca4f68bd82be23243d3023820206e43b334f849a33b8daa13ea4b6947908a3bf427703a80e26b19ace0ec4017845a1060ea88d633a88fa00583d22cc825209d8df272443b33c387b5092c0ea15d809903adfd67f4809a03a934633c40eb7538fda7f59fd203a8cf108dc56e84241eb156a12103ac0ea4d1809903adfd27f5809a03a9b921328d8a6b19ace08f823678f824a7758d2607a9bfe86895164d88e3a7ee837726d94ee04f8f2292741eb02794ee07a424b05181e9)) (q (ReplayFast.packedGroup 1 0x7f2401702680ea005823a43785723419b922569fc6038842a11483e2775801a92940e3026801608e80e24379b922808a3a4d1931e7e99fc6) (ReplayFast.packedGroup 0 0x9b39a8e52))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,7331012052806152),(2,5378642594998538279),(3,14315832778760),(4,8811376984807051),(5,67174460),(17,14311925770760),(21,55399466),(22,8049860569109),(31,31316855445),(38,16386944694321),(48,8701967509033095),(50,45121580),(51,1848031001423823249929),(52,3356599552448143881),(59,105667),(60,15420849431117),(62,1912739255313095791748),(68,7931148401453188),(71,22722981009),(72,3826349694823768708),(79,13766483845257),(80,4439367835581750919),(81,31327604361),(88,8811375495815311),(89,8812203231238315),(90,27702433451),(92,2001853407536357385),(111,16317984118956),(112,13357121610372),(113,7296516234747524),(114,3500398229374706308),(122,62743211),(123,605636406856062699580430),(124,34288006815),(136,6886012573481468463),(141,26487378085),(149,15721588245),(150,95892),(154,4511883238773978291),(155,12252776573075),(157,8354806394083499),(159,26077105284),(160,34425395941),(168,4511584128113225),(177,4440069733091471014),(178,17477874295340),(182,10281058111080964),(184,28368253576),(185,32125832838),(187,45154860),(188,13766483585673),(189,4439367421650088597),(190,6520674013221508),(192,8667952042027657),(193,2263912680934764524181),(195,3320570834507081360),(200,16178928514731),(207,41756302),(208,27824827531),(210,13356717902980),(216,10066995192540174),(219,21381065870),(220,31321311876),(221,2153052284161651449993),(222,13357121608836),(223,13078081645710),(235,26745981390345),(237,32928518309),(240,10277415978813956),(241,10280715588489253),(242,20075359784997),(243,10280715587439108),(244,16316367477435),(251,30914203273),(253,4758655063023684612),(254,48847019),(255,10351220965264902),(256,20217631886863),(257,32126884011),(258,3573301278731210887),(260,153668442904573770420959734998148),(264,108180),(287,66946713),(289,13150294198927),(316,2309849325800975316117),(317,34276470425),(318,31858451115),(319,10492233332577802),(320,1163753641889992114262166),(321,5372203513187933706),(325,33737496747),(327,17273598334602),(345,31319215759),(353,44124717),(356,1130835733758820806368905),(364,7893828866441255),(367,31858448555),(370,21380776500),(372,5443132182185135118),(380,41759284),(385,11760318273576465),(393,14596634151561),(398,23800651821),(401,12806295212199),(402,16315023723145),(408,32140283086),(429,32529804467),(430,17625789590682),(432,100027),(433,55407795),(434,923798378502990613001),(435,32931145365),(436,4185192348230111782),(438,22722981000),(440,10911423485731878),(441,16792291452981),(443,8952241012638260),(446,2272956331817464852147),(452,2051487104609281724054),(454,4006810751191576243),(456,26757124263),(459,13081444705446),(460,1163753641890543205946500),(461,22455853199),(463,14320815146638),(474,24876753033),(476,59857061),(489,11052161512006698),(490,67218107),(491,5659164228560118810),(492,5660818100069358106),(493,62223531),(494,17626477194911),(496,7825388855981739),(497,64847518),(498,66942647),(499,31854777994),(500,25550480554),(501,15283954734730),(509,938299795181423119),(510,3699591022661129),(512,34154073259),(513,1803695849640841253),(528,8949634923265576),(531,25012288575),(535,15414528600088),(536,8142874722520726),(551,5316783586016496644),(553,9021518455545921),(555,8385296055686671),(557,20493313791503),(559,64311461),(562,1102436881185352412123286),(571,14041903603844),(572,11406618723912196),(574,22276404709925),(580,1968278032946862040202),(581,7048439057683078),(582,14595962014340),(583,15695473642116),(584,8140671397221014),(585,9019316742717485),(588,12667106699409),(589,276136600307456582733022214),(593,4439684908055109270),(601,64316069),(604,23932512403),(610,14045654598225),(625,15970888681608),(628,28639306374),(631,115408),(632,2111383731701033481),(633,108184),(635,28491950096),(636,1809848127610818949571631),(639,16108059989642),(642,7892238646667281),(643,14677735074206793),(644,22829384112713),(646,2365440418530687476269),(648,4511953607518947994),(649,1921456566119264700936),(655,17280318675652),(659,16455818647724),(660,11757088458443790),(661,3876132708717076),(662,13764334260870),(663,11759150042745870),(664,11565311008393),(666,4472889954560557),(667,2272956331818946997391),(670,4006599370886444715),(673,62496963),(674,14321487285390),(676,8388202029718660),(677,16383071587470),(680,66968801),(682,1182883606523211701777),(683,15419352035857),(684,3176526907431739439),(687,1154648567740374532),(689,4042487292436193836),(699,8601641915861045),(703,28329629755984),(707,14038136850477),(718,11970670340647492),(719,11969020535539732),(720,11970670340647444),(721,199463),(723,32805857988),(724,7047332816257055),(725,8598825759494792),(726,32811362964),(728,2310318100881637935),(729,2310315211166077471),(731,34412523177),(732,17625264517273),(733,7588219999861902358),(737,13833189533829),(743,64854715),(749,25146769049),(755,17479216169535),(761,66962073),(765,4472889954560543),(766,14045668520580),(767,30253334161),(768,14539958836829710),(769,2995972835911688),(771,17557083487415),(772,7444245754626742810),(780,67229851),(786,34274372766),(787,4620674966540596367),(788,62218896),(797,59093200),(798,67224265),(799,67224272),(800,34418831568),(802,62740651),(803,13689750181400079),(804,55939717),(814,29851474091),(838,8315629300941372),(843,19344417321),(845,17622843622584),(851,59091664),(852,34274623129),(855,56966798),(862,16661581497513),(870,3429003009867935285),(876,16455554409626),(878,15415749165105),(879,53303467),(880,8812479994764970),(886,9021517635559489),(892,14593398482057),(893,17625801936066),(895,17484865920608),(899,22076165223991),(900,17626459361447),(905,66707150),(906,8812546828629163),(928,4510276845343252),(930,2309507692091432465),(931,13145724755594),(933,27432946341),(934,8354394077239435),(936,33199580821),(938,17212950832818),(940,22722979985),(942,130785),(943,1163753641890542799363722),(944,32132910735),(946,67233493),(951,2263913631119372546713),(958,4602095208312634416),(959,32812922551),(962,7895482993000529),(963,17622037535419),(979,14595962014357),(980,34423820472),(981,2198916445158978658377),(984,34154076905),(985,4186670920545378345),(989,8670639901215894),(994,9024754725537986),(1002,23110899737),(1008,4475093413303355),(1009,121515),(1010,34273311803),(1011,13449243307596862),(1012,984165112332262958710294),(1013,2374719880105242485391),(1017,17693038444175),(1019,4620001234596689965),(1020,65660594),(1029,34284607647),(1031,32932195507),(1032,51728549),(1033,7732335187937758230),(1034,203559),(1035,219935),(1036,7298155903778819076),(1037,122591),(1039,64313509),(1040,26079995025),(1043,203529),(1044,207625),(1046,199439),(1048,207631),(1049,34423820487),(1050,7519155002404807706),(1051,204565),(1053,34426713326),(1054,13352958760068),(1055,16449639108775),(1056,10351220562611727),(1057,1425850945823847446),(1058,32944803010),(1060,201509),(1061,48050836),(1067,8812409389685402),(1070,130798),(1071,49114783),(1072,3665026476184084),(1074,32801910441),(1077,164653),(1078,16313948932745),(1080,16798207543956),(1081,217903),(1082,5857215542374697988),(1083,16792295131189),(1087,16867739156609),(1088,8248979208898177),(1090,16864778488452),(1091,295535712162958065967576086),(1092,215863),(1093,3176519818316635687),(1094,1876493624525727752),(1095,31870261420),(1096,211771),(1097,213819),(1098,2996169743513440806),(1099,31853726345),(1100,201533),(1102,20080191621641),(1104,225),(1105,49903274),(1106,208745),(1108,11687544348772369),(1109,181057),(1110,222017),(1111,8174891275718697),(1113,201541),(1115,16317982808109),(1116,207685),(1117,208709),(1118,7083676930625537058),(1120,23129511976),(1121,215881),(1122,28102442641),(1124,213837),(1125,217933),(1126,211791),(1128,23096999441),(1129,17479759380121),(1130,16383070518923),(1131,54878892),(1133,3897946378871049348),(1135,7893140344193068),(1137,7444104811786046486),(1138,8812476094559374),(1140,12666426124821),(1141,14645507925258320),(1142,8282786366043278),(1147,220001),(1148,32939020485),(1149,3772200457488108676),(1150,1016519721563463126084),(1151,13356179985540),(1152,25550480045),(1153,4637526219185287830),(1154,32932193941),(1155,524607676662008246438916),(1156,1163753641890538370178698),(1158,4439367835568378503),(1159,8531073871233153),(1160,28507738309),(1161,13352152929414),(1162,13449243308617247),(1163,33604335282),(1164,16798747553975),(1166,217969),(1167,1182342260393806694420),(1169,30914203279),(1170,28506688165),(1171,1182642999169650672864388),(1172,55915673),(1173,20218437193225),(1175,14252498297486),(1176,15695473642133),(1178,8354667072948872),(1179,14868144796296),(1180,34426711278),(1188,15969948371080),(1190,99886),(1192,3176313734648058376),(1194,17480430468251),(1195,26088128149),(1196,7894720084738576),(1197,32124522121),(1198,66962128),(1199,8423454732787855),(1201,14179201261190),(1202,4620001647718856749),(1204,14587881891905),(1206,17556007132866),(1207,7330466882428973),(1208,17623238659737),(1210,30106267792),(1211,12806283623967),(1212,17479216476731),(1213,4293630999095958058),(1216,13837221043335),(1217,1948551218833166868),(1218,34274623126),(1219,4511031954267665),(1221,33191962760),(1222,2953787186055602265641),(1223,62214309),(1225,7085621263016586),(1226,22279223282185),(1229,14327268701671464),(1230,14864787777672),(1231,16655126455977),(1232,15412515340849),(1233,61170341),(1234,66684558),(1235,15414385979921),(1236,537756691893639875993603204),(1237,31326310597),(1238,31322895015),(1239,1182881740580977405481),(1241,41492105),(1242,20081805642249),(1243,2291984841710523406),(1245,22279761463817),(1246,7257891174375951),(1249,130796),(1250,2002345645007969798),(1251,4185826495331062281),(1253,51191857),(1254,2180467588098120782405),(1255,34559613161),(1256,4758653892645096452),(1257,16383610035910),(1258,61164169),(1259,28507678796),(1260,2272739912539397500048),(1261,4042698398648797760),(1262,7895345002488392),(1263,26213949583),(1264,17209721459866),(1265,4186778676689408521),(1276,66707173),(1281,5569039427451929),(1286,7895889121159233),(1289,131297),(1296,7189176131035688),(1297,1840990801943611913),(1301,14868151087752),(1303,61186757),(1309,1102436772887853377605799),(1310,5315656586598026244),(1311,33611420826),(1313,4294759097229713034),(1314,1838984329988415503),(1317,14868143214727),(1318,1755815794922142377098),(1319,6697905711297682),(1321,8213379964543113),(1322,4582214040906137104),(1325,17487558180534),(1327,59088585),(1330,55385737),(1332,66709231),(1336,4006810747158736009),(1339,16039733695110),(1341,1182883748497923013679),(1345,4511002735713009295),(1347,5851883828957705),(1348,7892176369641488),(1350,16241463478317),(1363,67234035),(1364,7892865466263592),(1365,6415121008323112),(1368,31317905061),(1374,34408585387),(1375,2996169743511343652),(1379,8949636802622617),(1405,4401999415700646442),(1409,14537822084554254),(1414,13352152932998),(1416,3068292482136298511),(1417,14320680915592),(1423,26086552209),(1428,16383207118025),(1444,17617195718282),(1464,62490254),(1469,13352152933001),(1470,13449243308622391),(1471,211839),(1472,2253679091545940451364),(1475,2253679302659554957861),(1476,27022144150),(1477,4293417954743442986),(1479,17623922887874),(1480,7893828866441785),(1481,9024137055809737),(1483,5588619562386745881),(1485,3176525659607685669),(1491,3176525659471366676),(1493,11832786184236),(1494,4088820295309897),(1495,23110638636),(1496,6633809683578380335),(1497,5005534751367688),(1498,201515),(1500,21381065743),(1501,6202225922679304),(1503,16313948932740),(1505,3176524833227033096),(1507,8988677133934274),(1508,13352959290001),(1509,12184728448145),(1511,1810957439385584294437),(1512,67237077),(1513,28104034969),(1514,67197093),(1517,7332395196428945),(1530,23129563185),(1531,2253823701251048630832),(1533,31863181509),(1538,27682201152),(1556,53830288),(1558,7262012463945780),(1561,31852922925),(1562,4758337853920645636),(1567,8949636802314815),(1575,4042412786540909072),(1595,16935783854245),(1604,14183645102673),(1609,34423795353),(1611,8178121091125289),(1612,5921432907304991),(1613,61165733),(1615,8178122433302569),(1617,16455287541928),(1619,2996169749554024996),(1620,605636407631978352910398),(1621,13905808932498),(1623,8174883871946800),(1626,9024136384721080),(1628,7858781410060820),(1629,31856087184),(1634,8530729333014657),(1635,31868166800),(1636,67233995),(1637,15348110280749),(1639,32935873173),(1641,8600335166765621),(1643,24206461151824),(1647,9022546548644389),(1649,16247773284397),(1650,16797529622581),(1653,4295322534408691854),(1654,2310318100881632815),(1656,7858231926880297),(1657,4512334934207001),(1658,7860431464978981),(1659,3752770632618889767),(1661,3735817206215810692),(1662,3807735219564077103),(1663,63823566),(1664,11758256689536529),(1665,1163698138963099972604548),(1666,7892863572542001),(1667,4259643996794585660),(1668,7860431487017005),(1669,1244544569842616847),(1670,8319547118802088),(1671,2787748967574243398161),(1672,1893942594608318991),(1674,9022547363430445),(1675,4293630996130062383),(1688,27425579143),(1690,4402949244878872597),(1692,4620674420414973101),(1694,17617331500170),(1697,8354669894144648),(1698,17620553760818),(1699,29978878017),(1711,23376050819604),(1716,4187480713144128164),(1722,25009405585),(1725,41755271),(1726,62228113),(1732,14311925762056),(1736,67226309),(1738,4512340042358286),(1739,17482429029952),(1744,1921998196476869644842),(1747,6486037373407781),(1754,2051487104608878013589),(1756,51726893),(1758,3826243861036165150),(1765,24736246932),(1766,26079998609),(1768,31455795371),(1769,2143575159334322085929),(1770,4584081570301316762),(1771,8952248663048767),(1772,17281662946454),(1773,14181755332240),(1795,16386971770940),(1799,4472890088778287),(1800,1182864577049222853501071),(1802,17205947608708),(1803,14525352717454),(1807,22962928652814),(1811,2309262226121593358),(1814,6486178581737525),(1816,1755652461492973095444),(1819,16791486146613),(1820,15420027600913),(1823,4439367419895815815),(1827,8142461599575702),(1831,17623785514171),(1833,4186670233060135433),(1834,6555167948570142),(1835,2364179410627099641865),(1836,61164077),(1838,16248989605436),(1843,4511953607516838042),(1844,7191367228096564),(1849,3428939870628241453),(1853,4257672150975017525),(1855,8601228251567149),(1857,7825387378530475),(1861,1025597568283200200196),(1874,2273100658525699920039),(1889,8601229325293621),(1891,10464713271327),(1893,50953375),(1894,130750),(1898,4295746327951757392),(1899,8283611399280282),(1914,1718398549105181473808),(1921,3212548339787914797),(1927,2069715346709482342928),(1934,4511848054401889451),(1956,25549692993),(1958,1848031006371625574409),(1979,33200091784),(1988,11970669398223385),(1994,31328409797),(1999,4619016622739333179),(2001,4041782085629797904),(2012,59087561),(2050,10280714513697284),(2051,32528492181),(2053,31586339477),(2054,33612735627),(2055,16317849112744),(2056,16455825723560),(2057,49888918),(2058,16248964162108),(2060,34426711230),(2062,217935),(2063,16661983364269),(2066,64072388),(2067,62246545),(2069,48050824),(2071,24736246920),(2072,32132126375),(2074,64084155),(2075,41757838),(2076,16383207117454),(2077,27836912270),(2079,213845),(2082,26078940292),(2083,7084723748284552),(2084,14678217186379796),(2086,32936921749),(2088,33733826186),(2089,13838694822545),(2090,16455825725612),(2091,34420649625),(2093,16935246204054),(2094,32805857940),(2095,59085457),(2098,8811376976942746),(2100,67233979),(2101,63530651),(2102,33213237442),(2103,67233947),(2104,12806297311397),(2107,32123213450),(2108,32123213455),(2109,4439367835572841607),(2110,32529540757),(2111,15696548432516),(2112,27295045803),(2113,203557),(2116,32932193938),(2119,14937676148390),(2121,41759374),(2123,14661984791688),(2124,31316855428),(2125,199467),(2126,31317905573),(2127,16860746438821),(2128,25012299413),(2129,32928516757),(2131,8812409389685407),(2132,32812947635),(2133,67239668),(2134,62236869),(2136,16318115456154),(2138,59853357),(2139,25543128217),(2141,8670639898856598),(2143,16042292236455),(2144,13839362495620),(2145,24206461155401),(2147,17693045019327),(2151,25145463962),(2152,1913118077396995599),(2154,32125832847),(2155,17556679805122),(2157,211767),(2159,32528492167),(2160,14041896522889),(2162,2143865151686605611144),(2163,6836301899043977),(2165,32677140652),(2167,151333),(2170,32931145362),(2173,17208109275802),(2174,17548613343391),(2175,67236981),(2176,25684423319),(2177,196399),(2179,6836302568296580),(2180,49888921),(2182,28507736741),(2184,26749511816),(2185,34426681015),(2186,26268053304879),(2189,109204),(2191,17624995580098),(2193,26268053304887),(2194,4512023976262841487),(2196,605636479971047367548990),(2198,7191378926837897),(2200,4619935135344734402),(2201,64084123),(2202,33749059778),(2204,2273154701721233337481),(2205,7612493356935304),(2207,7472851218407561),(2208,8670227180917398),(2209,26076586630),(2210,8354456611933320),(2211,28639313553),(2214,66940575),(2215,4511425016489910404),(2216,11565311005318),(2218,66971873),(2219,28494080647),(2221,4439684908055106198),(2222,14252498295919),(2223,794219294222349724478114824),(2224,3753896878680609340),(2225,9022483217872556),(2227,7047339143139972),(2229,14041896525444),(2230,27824829063),(2232,64084171),(2233,537785035316401783739585158),(2234,34284596895),(2235,13699912116360),(2236,16455824414892),(2237,23800393865),(2238,7613176523858568),(2239,23380216818196),(2240,67228389),(2241,6633810992469925393),(2242,49888910),(2244,7047339142091398),(2247,27025822361),(2248,128660),(2251,25550480538),(2252,7892177464115252),(2253,121509),(2255,22962928639502),(2256,8213862748890262),(2257,11970669802986004),(2258,21388970456631),(2259,28494080651),(2260,4511848054402947226),(2262,81556),(2263,75923),(2264,8812203230206099),(2265,34418825873),(2266,34418823825),(2269,8424486197076111),(2271,34425379501),(2273,49888915),(2274,15969947823752),(2275,25550470798),(2276,67233940),(2279,27686674054),(2280,3176525669672703001),(2281,4620319064599372938),(2282,81541),(2283,56732293),(2285,16314218419850),(2287,4006810749037784198),(2288,9024411665007789),(2289,30254925972),(2290,32138447566),(2292,7296517979840132),(2293,24206461153357),(2294,12393708110520397),(2296,7188076619407896),(2297,67224277),(2298,31854776485),(2300,189281),(2302,8316592178887725),(2303,14320680120977),(2304,67239660),(2305,6203733590430247),(2306,14252095660689),(2307,10281059185872421),(2309,8174891812573229),(2310,55937177),(2311,31326309001),(2313,2292129226040578622),(2314,3897946380213751940),(2315,28639310481),(2318,17625265851096),(2321,109252),(2322,32530851479),(2323,14588955633695),(2326,6886012574018337839),(2327,166665),(2330,10280714513697289),(2332,14934711012484),(2333,32122162831),(2334,7258857692533897),(2335,10351839440555526),(2336,4757809466641222660),(2337,16036109831814),(2338,20218434833935),(2339,58531465),(2341,15421268400265),(2342,8425381564850319),(2343,4439367835569164935),(2344,29979344431),(2346,4582212389222514231),(2347,10351839440555529),(2348,12803062398519),(2350,29979405375),(2351,8949354794876982),(2352,7472843820673088),(2353,16180409634984),(2355,31316856454),(2356,31316856457),(2357,24471752329),(2359,24471752335),(2361,4582205921134403103),(2362,32125833383),(2363,29970737288),(2364,10492439491008010),(2365,31320526473),(2368,2346092744527199895056),(2369,16448426692230),(2370,16039736072329),(2374,31317904009),(2375,31320527015),(2377,17480431259294),(2379,3104046132817582110),(2380,17209720673429),(2381,3356741605425482884),(2382,5922471102452356),(2384,29847547545),(2385,55937172),(2386,21381067406),(2388,66946719),(2390,29851489467),(2392,67229883),(2395,4258728515105497133),(2396,64084116),(2398,2199205137617264938126),(2400,25140472974),(2402,27017947271),(2403,4187236143350227080),(2404,3897948511188619396),(2406,64072345),(2407,55941273),(2408,26887659145),(2409,15414386255889),(2410,30106263604),(2413,16040145816196),(2416,4402421487757457456),(2418,6977933679333511),(2421,6556135953077380),(2422,28494606482),(2423,14663325914246),(2424,23129522737),(2426,7084657579677736),(2428,605636407174237379393055),(2429,8810136270100629),(2430,1097585026462719624679044),(2433,7048441742037636),(2434,7049060217328260),(2435,27824827537),(2436,7612010441550996),(2439,32927468164),(2442,17624997415608),(2445,32939022533),(2447,5921439236297348),(2448,8248633055847050),(2450,4511425017170179215),(2451,14936870577318),(2453,7825802244214951),(2454,17005571305133),(2455,21244223110),(2456,31854774933),(2457,30645766805),(2460,46484105),(2461,8668436978551961),(2463,3321064998818619016),(2464,14252218067590),(2465,2051487103507484191878),(2467,22962928639519),(2468,33614572205),(2469,17474108310032),(2470,26086289041),(2471,7893141671674417),(2472,15416273437233),(2474,11687544482993197),(2475,13356185759364),(2477,34284598929),(2480,55915153),(2483,4511425016482564141),(2485,8565087184449174),(2486,55932569),(2487,10464704881176),(2488,11497396838026),(2490,2347174596356646452374),(2492,13837355266710),(2495,7188070305660959),(2496,8945497771111967),(2497,31869743317),(2499,15829951401615),(2500,4042272598806004255),(2503,15412649564212),(2504,23129574037),(2506,14045642269248),(2507,28636689032),(2508,7824836412650645),(2510,3825609295454562867),(2512,2347174596287253527705),(2513,4403828865601927213),(2514,7438218999912997),(2515,13763248169536),(2517,27425327760),(2518,64072340),(2519,14539958832373279),(2520,55405747),(2521,33599605397),(2522,9024135307039416),(2523,2236278240606310189192),(2524,17623385223352),(2525,8672154281406121),(2526,109209),(2527,4584466189447150746),(2529,66942623),(2533,2787442124183280833038),(2534,8707201486143617),(2535,25009673871),(2538,30917873289),(2539,4187445528637821604),(2540,3898195765886259332),(2541,8601228253939850),(2542,27687461007),(2545,29180139664),(2546,32936923333),(2547,34423823083),(2548,27431622800),(2550,15416286009369),(2551,15413601658904),(2552,4617889892538796553),(2554,27686674057),(2556,1922089187255280800900),(2558,10281059184822788),(2562,24870728329),(2563,11565311006345),(2566,31316856463),(2568,27026076295),(2569,1921997983236976035849),(2573,34274628767),(2574,16933231366806),(2575,90792),(2577,2153160793249573589142),(2579,13838691410569),(2580,55918233),(2584,171823),(2585,7610771342698641)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31708,get4 s31708 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31708 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8dd8b1a3f1820e4a68eee9f18d7e90ea261337c09a1698a368cd824233784d9377c33230d4d4302685a639c8cdf061a0a9135d11e33e8e7213582420268cde33e911e3774267099865133ec09a1698d9e34c8cee33e44d7169809a3678e1e3508d4632c8f6240d911e3378fc6429820e05384d68cd8786136809e01894ca04c8bea3f8525b28d94a5484cd9e33e44d78cd84d5447d11e458c22a4b1511f169809a3678e1e3518e2615d911e18c4ddf8cd84d9337ccde37785a60268f6245891cf08b8e71458c09a44de49a39c4e7f7ea9b8225a9f95337ce7e4848cde377824239c4e7f16993f239f81863374e7f3378dde169809a8bc8a360934e7344d8e7e39c9eb93aae26a3aaa03d44ddeb639d9fa93c2d9123c250b71cf9161337cdde0269072473809a4c7809a1698d9e34c8e1a808a07641c8dde0ee94a6337806242d511f497911d377d2120268dde65d913641c52130268f6216951cf4c78c6d470c32e4aa473f23788e21cf427736a827545fe6965398ffe5474feb00aa3113a3c15687045a70268fc61694cfb499998931acc6a33e4ddf15ca3e933edec23909eb931ace5239d9fc122be33602645a7026a3360268cfa22b85a6473822613684d28a28f36062818647080992a1d2124d845a722b8cfa02691ce0538a864d48dd6378913e169917e3a3925a4e5a0da2338c6a3fa4d572338c692a1c8ae4738cfa0268a363748dde4998a868368cc235e8d5613584da24f80b61e18a594d8deb63949fb14d4c19e9f4926601884da1348f369f38d7922bd2c622b913d4b9c78e19752c731480994a7ce723939fc1499cec65534feb3fa8b124ec8b19496d9de1669ab548dd9aa68e852a015521b33fa62922bc22a22b52133938e7e7b051c39f38de91b7c17a1b74cfb33e90ba41c4cfb33e91ce0ee921208991c1484c09e473c20e44f51c331b83ba01894ee33790b739f8c6e0ee99e268e9d9e7388f2242d517f7679dde16b9ec1337deb667b9dc531bcc6e767a4067ae43bb33783ba767516b3789a71458d08a88f4cfb458822a33e516322b913f42e90a742990063ff982941cd0724018ffe5d4513708f86d144acf363eb4cfb65d809932fccfa02ec0ba94748033528801163c58e68b43e30f89ce26d4846a7ae40eb03a8cbe6d4510712389b601aa60502fc84664340bb34fa4ce02f80b93c1cf063844f133c4992543fe0ae4b88425030cbae030485b216977532fccbe7ad485b21681fa6f450fb3dea37d437c9562c650d30859fad2acc0a2486420f0838ab13c4cf123cc90d13c8cf223d282fa434e27225450b710c842e7a34c6b31a821e5394cdf0ee8cde73850a76058ffa60450735cf8ffa5d040bb02e88c9222ccfa651409b222819a026818a18c503b8aba2a136bcdae3874e677859f5a14e9d1d222c09aa0f888a09186320648b1a005a7c635f809a3ee8fb23e08f7e3b48ece83fa58e130a79a3d7488b005888a3994feb7719e2a16b9fb13f8c732484488b026a83e35b888a08aa4023ec8f824d2971d222c09aa0f8d6e9008fb23e08e1e2224fdb2b793b93ddcf7644a9db93ddcf7610d950e7474f776c284326db4e673dd8e6639c9fbd3dddfae3969fa93c0c0b24b14d0f31892e9170c5c23439f5610c9d3d39add4614e9e3538dce367e6896e6df4e3725789626e14d1b3469fbd2dcc2fe2dc4dcf6c29b8a14e9b39365cd8e742866e7044d8f19a869a7174d0f34385c1338cce27eb4d8b7f09e2e16e9bf134ade2274c853a7e14d0f113843a74746d334386d12b9cae67734d1b74f853a78b4d0f343843a1149b09050c1428e74d0f74f9b8610d9dc916dcb223dd45a734385b677485a678d4d0f7889f8a16b9dc1170ddca728846676e45b717085b676448af22b9dd276485ba6f148af34388ae16b9bf9343de361719bcd33ddd3614e9e25338de2a14e9d392b9dca214e9d91026c0162b9809a7ae8e5a7af409b005809a2b98ce268e9a3e34c8cfa30c8fba3b18db26624cf325a8059338debe3468db63969eba34c90fe3ee4cdf10d9b51336c2166d44cbf0809bd1325c16a29e9e392b9c09a0058c962b98fba3438fb23df8dae34c94266624c979588fb236b9a0d31bcc6e10b844674f4c6f728845e7724b377c89d3a1a09c852b9ce6a39d9fbd1cccc621cc4ab741ea06d2a3c562322437f41e837d285d73e0e49629281c18684e420f0839bce1609bc5083c58a58840eb03a9b820839ae526bc4d6352a7ad26ac96a61a499301aa53925dd1fe1ce43db01d819a0f6495b057a6e1254c13604f8bf292748f71109dc9224daba6a68b36661488b35b8d7e5c78b1a2a1400b84d8009216c2125d9477701da61e3ee476f34f8f4a51d458f5c5858e1629bf91b7d22609f46d71519fbd18bc0a601882424d443e30f89b0a11d9d3d0f8c45e1169b850eed57e116842e6c943b30879fad092c59a91f423b3478d26772421b255891d077c95625893567e740eb08681fe6fb40e307d81dd026c0160269ebe38d9ec1) (ReplayFast.packedGroup 6 0x578dbe8288c350d3c34e142a19d363cf3ea11498b363898a62794f915cc5721dd52db407954e195440b716840a1a4866670252c73bc99694aacc22305a34289a529f89aa3c14a6c67e79d52670ce87dd497c1929ab4aab2148aa9324cc92494523776b8521486ce5e7ae521343ba1421b951fb35ba77147dc1025254f8b2fa8f89473cef22faa769174e33ea1885d13a2e2063a24bab3fca8452e0cb822ea831d467de8a1e69dfd458cc3e30e93ad44fcdd680fa0da5c951376d982066bc4c930a58c9244d51271908ee24495137962a08944ae1428d78651449e34a1ba511f7ce879a79146471ec9f2d16edda2191a4ea9379de27b585ba6f5511b447911a9f89cad447d11a6c7842e6cc511b6d9a7e2740441b106841632ba1bd440dd321a09f1d43fd3be4d2491700b891542dc61617e970541fcffa613420f2b8820d40dcf424574ff33c6a2713fae3361dd4fdb38c9ee93e2cef28ad4f6355e892532fcace2ae960126bd49a52745db176a79507cc86e07c47133fe95e907cc1f226ba8351adc7121ad462f1238cbd127c49e18b476f128876d3c4c06e47d4f0720b936d3b2cffe3b24ebf0628ebd377cffa6ca492f2a7892d363c1f63f649932cb8ddd102c68e36342d30b48409122c48a2644a630898a613b6ca3a5fd4e7f3df8ff11cfc242089873e39f4ecb206935d3afe3fe5ed4e9b05e8e993a2c8526874d9b2b78e89058cb9a0584adb1f98d99026c09a7b247b33fd80991d4cffa5b245ff17f8751173cada861a4264798eda2da91868af432713b8f7220485de380a22a49d927e44990e61ec85ce0c9977139fc17e39f4eab0e196e539fc16e2ad4e730e9940138dc3a20e296c9212c81a2124e1354e83965764df717886025c14de72eea4c1362c8728844d5f9f69589355c39a5054d430e6953524bc8ea310892e47e48db61f88d934dcffe6794cfb3589119337c19e8a7814e2e5a06d1dec2be1de831532cc83272a4a5b32c80322964cb32968fea006809e2ad47531d488d131ae05621e4c5341ea025212c84a211966d2dbd80a6cb477363b87712a1cdca5ae4a4f58a838255748db236a4aa6254a0f53a86b71ad9411236d2ee23649af83ca38d236e4b25a548af1e0a2751c4c83277a46b721294c1169ca0e467458f3578c750a0c39a0e39521083cace53640eb41483f5005c016026c09a45880e9026c09a08380ea0a0822629894ca018a48e16382be3c4a0ad163c22629894ca923a70e33e92e1026c20e0a080ea02ca4ce91d809a350931e0f89071135ce3639f4283083828216384a602684d631a458f0a0822603a4283163820e03a80b20a0877e1098cb202685a6765a65d169c77e86a90ba02c842632ba52621e83663f186b6867458f08380ea02c82821df842681380990a0c0ea22ba67e2db84e602682821699d9a16345a703a88ae99f8282083809a1c585a642e8f7a21c8d9e3fc93be9db45a703a88ae99f8b6e139809a0a0858f3d88a4e2a14283026921a03a820e22ba67e139840e0a0818a76690ba1c58d9e82a9102169428322b84e60268f6203a822e2a140eb08380ea1638496026828265d458f08380ea0298282163a4d69338d89163c20e03a809a0a0858e135c0a6129849e43f8f521228d9e35289ae4228b6e009813103ac282083809a03a86361359d9a3508e123de8d9e3528e2241f8716107921a3fc80324b640eb0a0809a31487121cf8282083809a03a917e42e8f7a3678d4a37d47133378282083809a28da58e2c488da340a15a34d8eca12492da355470f1c38711362e0ae8a84d57216917d337cd565b8820e129849a0268cee34f828235f8f8a337917d355c20e0268cee34f9211337c0ea293ca362c6428302682823378a4d04ec9be04e4d433c1927133ec0a62fca2e50a0c20e0268a4e12682463f1828244f8d8a4a78e427ec42832938622083809a3678d4a387818a026a2f23de82812e9db3a14a9b09293cba642e81860268ba63de818a2934ba7026820e135d34a135858f3f1858e44f45a7836908a3aa44d73678d4a4fc94d2330420f02684d64c785a63378ba633e8c6e44d820d2e9c09a1358cde4c78ba631b91ce083cfc6083970a4019705337c57618a4ba7169809a061818a82a4a4f0a0a2f1135c09a135857618c84d6062809a16985768bc8a4e33f99929028b822e9a4392a0c69a7d444d71698cde1358d3239c4593089a7e9135ccde1358f7a317809a8cd859237982ee3f1923642b8a821368d420cb93652a0c5921358c5e3de809a37982ee1698d9e8cd8fc648da01a3378e223eb8d422a0818a3178eee7668f323af459302685a61358f7a8cd8cde31785921368d424d9832e532a249350c4d63de809a1698d9e1cf8df5164c09a1698d9e3888d428cd8cde40d8a821358f7a31785a60268d7e44a84d2018a2ce1649a3a3559a9d40dc09a33b85a63678cde42d4e1715a8e8d350cd42337c4d602685a628da3363378d32385a4961364cdf0268a3613585a63678cde)) (q (ReplayFast.packedGroup 6 0x20ad9b666e8c3503cc0f220a8aba2b0950920ac0f254088232b89921205c0263e29089204ceee3bd8879066c19a032458f08a824616347a751f8c75102c40a365457f15f951a032474775b9d723e99d7517fcece17f417705d80c91b8cee22aa46c3326a3c9199c02676545ff3e890ae37a45ab06296810fac94a073a5c90bbcf8614540ef482a15283e403b00991422fc984a17c968e00f986e20c80ee09690963ac818660d98325c880ca0ca8f720ab8ee21fa910e18fa2fa00980f6043a08a00e426f009963d03bc0261b880ee06cc18603240ef03b9142612803e60c983661b80261fa85f25a3883258f87861ec971a38385fd03bc0260a285f200f833a06196f605ba05606c403f2fc8186291403b09ba285009c2ee23888de03ba40a0099afa0bb40270bb8186009403316a88ba2319f59009c0ee31680262388b2600f803a00c83ea956a5350fac0ca0098ca60fa45ab7af88b27a742ef0bb85aa4b0928e45083a64b345ab45082ee16a92b24a945ab0e68aad169c54e74045834d492ca77f853e7c2447f23087b1101df321999f690fac3ea54642ef11f80ee316a5422388b2643fa21295688790b9ca3632042cb62b98a223a98a5072c35e522419f067966a60188325fe419f067882a939419f5ac882e5a9411f205881259d40cb0bb811e06789ae07282ca318832e03287a60e9a21284982b6519886e21c945251386422fc8eee4038d5d0b2c1ca04785a650083a603241cb04781ca0b282e64b895250b9cfaa04742cb8d682ca3de8c620cb89ae8a6900e0bb81ca04780ca0e895729e195761909a8a30d89d61b090ba1019af60b9956a20787468509e1276d85aa1609bea23481d2453960656041cb04780ca0e5882227c828a0a48a5e0cb81c9297c11e0328396067965e2fc8a4740390ba3bb818a4e1a43a8bc49f3096811e0328396067a35a597909631249af03297560474823067933295492d51ebc8e62cf8b3a09c8eae0d5a15a89946c355b87e655d46bf3de900e5e846073b4a4460cb8c622c8a06a3e19ccd067cfbe04780ca06786060e883a61af460706785a6032a52e047419f16980ca047819e4b586061e086c1181c19e169860609680ca0478fbe39c828a0ce816e06c46c358f8e71067c19e0ada1261818c6209686c20a4828a8f4859209682923e1828a1b0814e01080b28b5833a058a76603282ee2fc8b9e1b68fe29648632978918240d9a6d1e9c0ca04783a20e993cd181c5a60328fbe04783a20e98606593931255d945246997924254607032811e0e983a21698fbe18195261afc2ca4f34607032811e0e985a618192d659194021af964a1b8c78258f46bf03287e63dc85a60bb96fa1d1864227c9641181cfbe0cba16e18186be21e4607032811e0e9a1262fc8fbe0b292965138ef6425a0560a4828a0279a068e745a7032839604741c33dc8ee2070426740b82ae0ca83622919025070c2ae0ca906a3f4419f3ef82c9047d14204791be0679462070a29a0b241c3067946205f819e51882ca06794624cb826681ba60e5f081a2070880a5de930a032978a5db87e6190975e047958a1d382ee9a88e06234914e86d9122466972e2da8a5e30287ad099d32e0679462070880a047958a5db977a1d3835a0bb836a169886e5d7978a09980ca17d86421f988d2453a1b6448972e1b887a63b983f252285ae6fa8fde6f945a706782ca518411f06794624cb811e062a0a6849a42e5ee97b206881d24b497c22b189da1699c3d047d65a181828a5db819e518932e05b8352873a056032977a04797ca2fd81b25e2480f40d911906cc88626b411f181932e067946206297ba032828a05ba1ce815977a208a2860ae811e460975e0fc880e5f081b2174480f032819e51882ba047a69e3bb8c5e2fc97ba0a592d20a4812225297b22fe8bb223a862a692460706794624cb816e05f8bf290a932e067946205ba35e873419f5db8d5218181f6203a7da562975e17e832e85b82b6849a29a5de80ca067978a0bb87e61d18642234914e86d91221b887a60fc85ae4608eee2fc87864688fde18c9ea1468cc5e0bb8d5f6a28f7a708480f032819e5e2880e5de8d528a68605354d322032460703293220cb819e18181f69f6958e56246075f291a259680ca067978a354976e1f98ef6425a0560a282922fc881a3dc932e0bb9a065d797c2916927e4a1a03a45686064c6a5ea5ec4d5307d8d5d067c0ca4c8935e56281f65d785fa35497ca5d7932e2fc8d520ce82b68498f8609681620a4828a053819e67d8b9e3898e021cc8632699535f07da7d94c8c38e59652d34b491425f152d303292d20e895854b4c0ca4b492e2595a12606893220bba0a606281d25eb93ae4589c4e5ef52e30e580c9175c5d64b892ed4d4d2ca14b854a79c4fef3fb9352762853e735535314d854e79c534b1f786f28674fdb3f69ee27bd8e3a7be4fdb3f68e5e3919f013f6cfda7b952ef76a8e5639ba0054b8ce4a39ea001289dca66e98a266c4450b) (ReplayFast.packedGroup 6 0x46e919623a8c42454477b35094150c5cc2647082be1de83120c5806204d870a927558f0cba54a8d38ab5562d7866c05587015958614b853e697558768e85326ab5583257896e6cf85366c34e67399958272d854e786558314d853e74a4a932a4999a670854a66a4a932a485421539a5d2a4daae1519a39245e0722458a9155fd57e7b941133ac811155ed582561957a6c05587151854a6c255836d79b1a1509b8955fc54e73b557b1539b5108cc4ca08c8635141cd92052850555dc14e02c8041140c2be1e08ef62fc850155ccef6275466b66c9a7e19a9a9155bc77e6b4556b1e189d5115c4566d655632fc829d211c83621498b51bdd4c253a884651b441b1bd8419556c0b28ef55572b298e1549d38e549846a737508b0a48ca69279089553e4a2691553b002908d1a7c69e7069d721a89d211a7d53a725869e71d553b1a686b27dd47031c08789549c4764e3552354898fe2b094e5548cae22ae94dd506d41a27b96c20e49905546e6fe63c41c33b882ae49d81c249e4aff3fe8aba9d78afd545c29a2c88eb22ad80b61cc550b0e895092ebcbae204a025543e60e0b08025542c39e5234bcb2ee8bca56d52ef06c942946fd2ee46f9ed214b9e4146fc54a46f52ef7e19e2214c9ead3f6d06a0db45d73f685d639892ed540d0fe16d54d31ec9ac54f3cfb228d8c7d112c44a767539742f832e31881b23e1825a1f789e606293964f3a19d52fe35a0b3a06e0a3829a053a0b6527c0b6010549b1b7936d44fceea3bc8b773548b6a3ed49f727d8c81070cb7624a81c13c3d01a8f940cb44f80c9149c5263c352271499225525c5265a454931499ba132ec52632e42ef14982ed46bc52646b4cdf1498cdd17fc52617f460714986050d3c34e032450b1498509480d202032547f9a480c9460d18203241f314981f115cc5720325477149a2d53d8c5263d847731498771519c526698427714982753a3c5263a350fb43e80c9104c412032510f44380c91f3c5261f3546368680c9516e37e0325453149957940fc52640f41671498165513c52655843fb14983f950bc5265fa5407149a72106fc52606f5403149a2f14f3c52674143b714983b5147c526147451714985154efc5269e753bb9ed80c936fc52636f53b3149a7654e5c52697d5393149a0c94dcc52699845bf14985bd4dbc52687548ef14988ed3eacfaa0325363149a5d54d7c5269465353149a5094ccc52684e532f149a0ed4c8c5268fa531b149a1454c4c52689652e3149a1f9322c52632252d7149a1014b4c52684f52cf149a0e14b2c5268284b6b2da80c9375cdd603252c3149a01515ec57a032456315880c915bc56e032457715d80c915ac56a032419306480c9155c556032455f15780c9156c55a032450f14380c90f7c5260f7462b1498629144c52614446331498631146c5261464de337880c90f5c3d603247d714987d5188c622032418306080c944fcf7e3e8913d453d14e03241c70718a91063c18e0324f0f3c3a2c54acc53214a9f868cd9d3144fcde244f52af14983fa77752ab1e0826d1b7c1961b747df0ce825a3e187de8cb8fc61b3a0694a9c09e0538ca54a7d0fe3d65297015929614b852a66a529768e8536666528f73f815615f525f14997a9493c67a736522701c835242ba29d47fd3de55680d657351bf14f9de146dd1be46d9ef546fc52e1529e6546dc53e77b400b2d18009468c7b27f450437eb9d3a1519eb520bcace20b40270099041462c0268a34c930098c91460c026497516b00992a9453c0264a7513f009913d448c0268f446df00986dd25dc02625d473300987312adc0262ad437f009837d446c02668144130098411443c02645a50ff009a0d9422c02696441c700981c541ec026a13506b009907940dc02670a44f700984f5409c0269fc4fe3009a285244c02624440fb00980f93f4c0269a64fab009a6593e5c0264ab4ee7009a20d3acc0269774e7300991fd35ec02635e49d300989d10dec0260de4e0f009918937ac0265e4427f009827d365c0265e34d5f00991b5354c02689a4cc3009a1cd329c0264894c830099089314c02686b4c0b009a0892dac02680f4b4f0098cc1010c0260104a134648a112cfc0265864b270099b992b1cac675e85367994ac7153853e73246d72b19d3e1b59eb92b1cac6150854e7bd4ac775e854a73c4aaf14b9afd2aacfde4fc4a2314f9de527fd70273847637a39ea61aa9cdd1d2c6e601c815b484815a81a4187555874a1d6876256f415b1b990ee80382622aa829e4848f960ce8ba22e58b8a2d38a225df93c232d8aae009815a061907a27f94be4ba4aaf875a00d2aac6e643ba00e48480263e59c29297c956360434b0098ba22e580ae0d2924d212c84a9c096c9291d93258a4863218873927ce74e71c94e5275cbf23d649af05e819623748e36929a6a65e48df0098c5109ac6c609a48c78cc9d8e501952d1a2c8c62379f161a29f7d237c8c61a8866e7d048c77269c6a19c9c7920bd6820e295ad))) (q (q (ReplayFast.packedGroup 6 0xb993d247f42e753982762f0a3d666b94da4ba952205e89ea3188ab6264912109ec276523827a3e1833a2f08b320b994e68bfa5da09689e63ab826281aa19e8cd856a67292250b9cf862f8901a3eba5623aba3460b994d90dac1a251b94de52b94e653a91fe2148ee26768e0a5368fce26b819a49f836a21e814e16490e6176943a18f86da09d463f51b88523828ee23f3927a44494e60cb8c620aa8dde27b8b221f5948e1d386ea18fa19d147c036530832e539a29a0b394ea47f86f651b836e3dca3aa44894de53d94da4c2819900dc0360cf8c4e51b851e9ee4c4f8e18c4e21e451f8a6a3862028b2e00894c20cb94e60d593d6536a1f6066851e4a84c4f0cf8b2e0cb8c6231353d72ad906a47f94ea09c90be530946e3dc94f653791222cb828e27b8e825358baea0e53d34f292ea0cb8c624f481762ad89e631353d30cb83560d294c251b930b0fe92a10d2c34a09793094f2e3aa4ba434b3e4886e4c2834a8c252e30d5a3ae3025273404a401490c07651d46b71ada5022834dcf373956e15385366d240db0368275226c89a1ec51ff59a94e91f6c6ce0d487d934ae06a3ed88da21f8f825248d293d7cf962364e8751283964ff4e6b0e383a658e4ac739a8ac5345e5625254cdf6438cd30e496c9333c3a209d4ccb653846a10e9b2529fccd23338cca7fd47fb12a84c634547677ef87fa7e7475709d87661d59431102c40a7164a6b12a8f5d160c58229a997e1a999a129ac67a19d996d033c0ce47f47eb34b85f618692ed112db521129e8d1a0deb26d49eba1fe9d9d034cdb6367857d033de9a03480cd160da7666a8682661427729f93fa09d90124ba84ef29f93fa29a86324f493e21828f7a317832e13b87ea4f792e2a0d886e4f699fa4e444ef4f8832e29f93fa29a86324f4860a3de8c5e68e9392777a83613b93dd09dd3e229f93fa29a93d61fc9142317a4021ec94d209d86321604a7f4f88a7e4f283964f94a7f29f93de4f88a6a42f93da4f493d61fc9c1d29ace864fe966a4f893e631992ea0cb8cde066835629a93da4fa828e3b8882630f89ee8f88bba6548e024f44e874f8a6de4038f7a3ec8e863758de231451ef8a692e93a1d3e245093f64018f7a3ec945a49c8dc68f88dee3a1924247b99ae1af89ed4f9d1424fd4cdf42f93de29fca7e4f88f7a4fe966a3e193de30891424fd832e0d58a6a09c8f960a3825e0cf89ee0688dde4fb93d22048326a0e819a4f98e824fa4a7f318832e4f589e6337835601c8ab631393fa0688f9645093f630d93e229a87e60a389ee37793ee87d950629f93d28f88e027ec4c4f3de900e4e18eee42b8c4d337c17600d801e318817a3378f7a4fe93e229ac32e0d593d6279a5da51f93de5a081760538a6a81b82ce4f656832f58bae545547f2f58ed20cb83563188f86181a01a51f913e5455677027804159cd46e4a8c4ee4a8566b3ef914245f566784982920a29121598c2b68b68342597cca68d6565b0d08ca5595cc223cb8fb1561cb228569585108c4226dc84222c8819a886564f05d8041108c42201d8b222cb8b8e2e58b7a0a7964e04aa6f212e89c9593cb222cb80760a78b8e2de85869ec81760418ca53d7c4b23d7564b67399d230d56472a9985d49ac9c6856926a25089d1590db1614d9b452abd58a1508aad58fd9ce1509a6d58cd64258f96320b78aaf2ab9b01590d64259182de5d356475e1852a6ce564370482de6c2563f15085368e85633701852e700413b018a47209081394a8c5e218c9dde4a8833a53087ee52352a301585e218c99f20d592a25308f8648993b215f52a3178863252387ee777447b11e92a14bdce7a39192f67b0853673e56233298bf247d561f8e191220de561b4fc9401581e82232950eb25a932a01490e9510dbba6e1853e6d14ab3510974a2b5944904bcab204b559375a854e7fe52af1478c3534ad2ae34a4ce3338959214f854e7315593796853675b556f6bf853e6c64d1b33f94012b1de6a7f28536760401336f87c200445172b18d19144dbbe07e9b01004cdbe1458012144550b00d80222c351174459ead160c582249546b4ac854272f52af4ab853e14d9d554abdcbe1539e41231c1f6231483b3d39849099c83a3118ee2891a5f20999281160e3361604b634008b61223c88e7b34f4f3198f4e96a4a0b5288a0a96a416b05aa3b615f45df17787ea13b92ad4eed5ba0e1968d3d3c5f22ffcc66542a7dd2a7ca9e56497ce17c96622ff83965f84bff2a7959255b946a31980392a7d7ce4ee97e255b946a82f818a5f497d6581918a8d6858e2ff8e0e5f78f4e5f688ea8b08a9e22e9ed9581c386598556f581966217c956e56456070e397cd580d2968cd958523bc35601c88ed55bc39a5f353bb0e897cd4d2d4668a852b314b92b14c1cf864d251c335b956d211c81e21151972a79305300cffa30043eb03d83e9043c10e03d8c0a2cf8355454cc0a30d4fff37a82b6a1943273ff83250ddc2420dd4f2373f93b9133c4ce3c84d43) (ReplayFast.packedGroup 6 0x25291422c2463f213863e3f488ca067884221288960f846731828df50c5c1c63758daa32783160918672858a16a665467307183160918dd636a96010c5c35601c8da60718dd23758d9e51d914267542cb67385366b142570d487a5071c9de3748da63758d9e32d8c9e071965285a82ca03c82560cb8352835a5aa0b9c6722cd42cb3758dd23698d9e0719652327a16a36a8ebe0b283320ce835241e83164b7963232f82e656885de574431736981c60b2833241e817e368816e2e69626a0f42cb37581c6327a16a3af89e636aa162665823e49a8d7ea0f42573698daa368882a9d299ea85841c78cd8dd23678da23698c9e3758daa4f989920718eda32d82ca1ec9fba7e59a9e3e9a16294c9fb68359c860959f210b2cda23698c9e36a8dd64f989923678cb63b68dc61d182ca0159e4a858a5328359c3619c9e0a0959e5e3e98c7e798847e95183150b2cc9e32d8da23678dd63698daa4f989921d18eda371853620a82ca0d4a5451d1d142071c1c605f8989071cf0a07189890b2c53620a9d5e0ce83528359c1a744879a09582ca23087454f9cc563168b0a3c2a16a6844b9b2e6899286053e375d9fba14d9e614f7c0524dda45e0fd53db47293614f5c23e06c935e15f816e345928f3c9928d2d4cb525ad53d3274828e00aa5f94f2c78618e53172c89316888a4ee2f68ee62ec49af54989ad4c2d06a96052e3018814e59d52af08f86394a8cc623178881167c59e0d788aa59b4df30a78df20209291407deb66579ec1282cf4e2824bff2ff8a0a6124eb37149c4a1539c051cbc8820b1872d29bc1763ac92e125dca6e079406725d806613742c73a782c6407529b47e8c812c0cb062c0891d32be8266c44ca33288cae36047531d496c549ec17e05b82420c4521b4b592ad1f5d9c62a487d547fd59a3a0959d472d03e81a51bf36da18d444d95a152994143edb722715043152853e7094e9b4108e9914bc52e6d250e770e852e7144e6f4398e6e48650e77ea8e627ad50d739e9fbd422debe7ef8e4a7f24e9b9d18e9a7c150439d1854a14b9e6d3a6c53e77e48e38869f724924893015889214b88e1397ce5e39e9ebd382cf9e30d4d0f8358356098a5d91a2c6b2712466f19b8689313c06a6194a6f3168a6d303c39e0e9955d2f8c28e9d641432faa83a0504b6700d875e09d4a0f861a3d65b349eb0e494d526bdb766d39b0524acef69118bd69dd9021244c78255c490f2b3955502fdbae60480be62c43133b9831119bc66e14c95f5214c02e8e7833d154c55243588d1178c4c218e43af024896a01480e617883ae411466b3178c6292e887e19a47db4488ab519bc66e5fb477325c837e527873119cc67271986a6744467319e8676706466f19c86a219b9e8519cdc5619c9c411d3cc5634346f754696b91bac1b24ba46bb22187d917fe5620ce92966659c9e17f46972fc8695032cfba0328fad1a5c78647e463f2028c0e21345db236887e46f45431509d5a19f9d0d150c6aa19d9f35147c1760648d5d13cc60e18281c10dac36a1a5867279e43df1848616070436b4a69e8d03be06a03b431f3c79eed0c5d83e60e975a611430362c83925a942e75778aa6576427b410957e152854275b41ef5238037070900e3de80360ce86b900dc1c21af89ee09e8bf23ae94e642e8eee4038f7a52b8c5e5308642312832e0ada12600d81ee058865243e8bb28dd820e6a041ef530a1264ef9671070d142070831e0c041c34ba81c227b82e6494a59e32482969068bda2838c1a0cd8332244890e28e831606683de18ea3f9070c1c207b43030c0a85207b89ed0c0d3ca0c0887a0da84f24488b2e07b947e27b44f33188ab681b89fa2e5a5590dad46e53994ae47f94ea537836a6768ab605e94d90c0e30a5878369070c30227b84f207043033bda2360a5830252f831d0c0d1424ba41c33bd941247f94ea450827a07094e62fc82be1e09b9651594c22bf82720c08f86537936614794d63a094da066817a87d91ca1dc86324cb9295147c2be1e09b963bda83a8c79606108863605d81564a544f3450831f42f851d0b9e6da4ba42679008d9e32041ef53a94ae3b891fe09e81c207b9142530a1265398f865048c3a2ee885609682722bf94de09982e6252810653589f23a099528ae94d90b9cc5a0a280720ce80429a0815613c4267849941253a91fe52b948e01c90361b6943a2d9946d07bc27a07094c245094e62ee94ea47f94ae0999412096828a01c8f8640d82ae2158ee20ce8bf2068a77e053957607b86ce803a762329892a834a06a3ba809e2eca3361b6831e3d0992e50e4267849a35a0a4828a4488369070c27a45094e62ee8c3a2c7878e0b994ae07091a650441c353a8f7247f883e3b8a2522a6a246311826607094dd0b9c27a45094e61e394ea2fc851e3bd878242594122bf94de31682e603b86c683e908a3288e990b9c2be1e08ef69ba427b09e82762cc9142539838a504832e00da5d909ec2e6478a07e09e42e709680724508f86)) (q (ReplayFast.packedGroup 6 0x42a909205283ca7e7899e5e9813d052c05e051c57e05587d5034c05e37b8146422405f6fd9d4202e9aae6ac80d26e28062052855a78c88b6431a10640a818e7eb818206e9dce051a60a1279fbe2679f5a3359f9e119805e802418310a849606041bb6ab9ab292281b710c843a7d683767ef418f0349b8a052855a78c9bf622d8e467ef90c640a806275080ba6ab9ab23939fd2063a4f6982a2f60af89ba3fc418f6fd9dce922843206d414b37b80d26e292ae05284ca703414b0349b8a6fd9d420ea80ba4d492ae1789fbe10a84967d68cd63479dce92290aa5da814a3a3950a5199e323c48d921419f9e1e388d6017917a7458e921979cf5052c42a6fd9dce92290aa4599f5a0189d4202e9aae6ac8a0205e8a322879f9e01788f223e9d162558b32761869a73d9c8a0988e9e197a1ea94ca27e01087be84791f5034c0c66fd9b8a07e9bf602380ba450863203440fb1e3a111034c0ba156819a78c938a2908a4a2c49fad02ec0ba0739bf608f82466e29fae02380d24d19fbe25b856e2599b7285a858629f9f9e1fe842a12080527d683f677390563489335034c1ce6fd80ba08f9b8a02382467eb9d4201380d27d684620fd904a424936a7f3814a0639cf61a680fa3a79c8a2e0a00e09882d23f8418f05280ba0349f5a08f9b8a750804e0919fae0739bf602384620fd904a42490462d1a7fa0f39fbe321849a773a48a4209fca07a9e3103ec0ba08f9b8a0349f5a0ba9d4201382467eb81ce6fd808e11883f6412909203ea7fa7ef818a05f816e2ad81de20b95aa82f95b903ec0ba08f9b8a0349f5a0529d4201382467eb81ce6fd808e11883f641290924da9fce73d869a3a79c8a01ca00e098818a05b8fe24c08d0e03e8d4e3c241839229dcd034dd42034814ba0f80b9034c0ba08f9b8a01381ce6fd808e0919fae07d842a18884c670384923229fbe7739e32348896e227908102edebe0349fca02e837a052835e13684d23948f427f4414b02e842a0739bf60349fca0de9dce92290b2418905242a976a0259ebe16881f60639e3205288b606e8a4a7eb81820eb44033929fbd0dec1ce6fd837a6e2808e02e842a7af80d27f285a207d9aae6ac8e564229fae12384a2750857e7d6804e055945e7e780320ba8cea56580de24c904a424a00a36f92ca94c437b02e80d2072c4a642240bb034908a02e9dce0729b8a0d7debe0349fca395891d072c1ce6fd9ebe0349fca16881f611086724bb40bb0739bf67af80d27f285a207d9aae6ac8d3e10780ba0fb862e00a8c9e6e29d4215f851a11692ed06dcf427d6418f0739bf60259ebe0349fca92290b24148e5642281824cc8561060dfae07d84ba12f9f5a6e2945e7e7805292040d30639dce03481821238a05060dfbe7af8c267af80d22a39e326e281ce093818201d9bf638986c206d9f9e2c091a23f79f860de859d06ddebe034818e7738a8e78c9b8a073824e0608e263528e223e38d8611d9bf6023814a16281f6014896a039904684d905a13f81b60d79f863f78896468418311d81ce6fd808e052858a07d8a422bc8aea06e8e964179f9e413805226a40d30639dce3529ebe0739bf615f80d205588023228182148930a072859e9ea886a7e141cb0639dce15f8c8a05580d2148818281888027af81ce6fd930a093859e2bd9f863f791a1063debe0739bf607284021659d4215f818e2228abe013805e6e2a41e7e7488b23388aa7f491be7e1459710081ca0739bf67af859607d88c26e2824e110945e1589f9e78c8052323904643c986a187895600c84ba22248c34ea81c9100c1ca72c8c8a15f41cb0739bf67af85960259fbe10090b241881f62389e3205281ba2908446348948a15f80762d190f241490aa5da81ca7e1890e0909b8a39d9fd23f783ae063861e13f838636180023868c9a23043af0909b8a7af9fbe11181f60eb88c9243c90e7af48e37af9fbe2389b8a309c242243ce7a7eb48e336d9ebe0739bf610090aa42481561468a8e44e9d41073c22e073459b1108092166920d073c22a073890e82f8d4e238814e48891f273f818d2cdc18a9f2490f08a8b367eb8cbe3979fbe3d08032243818a3094cbf073822a7eb9ebe06290d62cd9ebe9078f4235f9b8a05b9f5a00c93260ba846e55741cf08a8b367eb9ebe3958e5e7f29fbe27781ce0628d7e3d0a4767d68032773843e5cc8ace5cf41cf2779fae08a8e5e7ef9f9e0738b35309e72a63c41cf0628f0a07389d23d080329ca93b52cdcc7e4684b0b11d845a7ef9332750491f0909fad232db727e748c3255896a2479f9d225e3663eb8d1a49c48433408a2e45b47a733f87a620ac31645b47a73e8931a0628fc61e6d9964a59225054c15605499964a590ad1d1d46a73943170c58dd6374863e0cb81c63698d9e519914299799d518fcdaa3678dd637481c60c5832e0cc83360ce817e091824208b8fe28cd87463068c263688caa327863e42e888118fc63e0b4884e739946a4ac9e2118fc67218f9ce51d1e182) (ReplayFast.packedGroup 6 0x4ee4117045900641f41171bb984903cc33a8678e9e1ea85fe18e869634340eb30699be59240df062819a037857e3de879a03c80ea28d92de28e8a2a4a58c5e054819695689924ae912a4baa5aa71b90263e989f211f8f6103cc0ea037857e28d818a4ae84f64ba40eb037857e06692963178f7a85340df0629851034cf7a40488962a840bb02e910272040bb02e9c1619e9d0d02ec6a671840970259d221a49d39025c6a62a0406711490e9013d63e53440334459d9d002e4067ae842e74f400345080ba00291a2034804e7e180027f28fde0199ebe00c8d2e0378095019c0027f291a2034804e7e18fde00280ba6ab863618c8e260379f5a03a8ef603c88820b3a83a01982760ba8a5a6e240670b383422fca05642592b604584ca12b911a098806503cc8664ba909605d962103ac88603a8bf20ad91f6596a61103ac2762d983a252840df1df8f2e52d404f02e88aa2289ebe7d6863218d842a13184c212484aa7ef9b8a7739d42348809201382da335908e5118b4620783fd034d1a200280ba40381c1025c5f650a406b26280f23c7a839002c00a7af806a025800a7af80027f28a7208485926e2409700283b27af406b0819bf5002c1ce0029dce01a9b8a0259fae0829bf608c9fbe348856e7508cd603780ba18d84c27d680d290390a24528ade3599fbd037c0ba10a8635025c56e75080027f281ea78c80ba6ab9ab20259bf603780ea04f97a67e781b668540eb26d899e7ef9a227e740df750842a1308c8e1fd9f5a4239d861a683ca7229f9e267999d025c09e29ca39d01ac0027f280ba6ab9ab208581fa7eb9bf6066a3764af8fd631e400b0009fca4ad9b8a0028ec207e9bf5002c0027f292b64349b89000c0027eb80ea01a80ba18e800a0009fae12ca02901ac0027eb800a15b80e9000c0966e280027af8a9a01a800a02e821245087b205280de50e944a22a83960e89f864ff8276849a85212189ee7738bba30e99ae16691e2012805282440df0008096037814b6e29ebe08480ba7d680320ba8276523a05600d40df0028dee12e9089025c00a0008dee02584be4224097025809e0008dee53b9089025c002037800a7af80ba0259dce4418401025dbf67af9e32364806a0028d26025a1a1037c00a158800a0009ebe025d35e100400300280020738555000de32025800a01d814a6e2806a02e84aa12c84827d6823a77382ea02485ae0ff90b2414815e09d80de000a72e01489564929f9d057c0ba07e9bf6053856e2c381ca2808765052e672002406b01a842a025c00a02e814901ac42a0029ebe01a9b8a11d8b0a7ef8562518406b00280767af806a6fd842a37b80ba025848a04f9dce1119fbe26d9fae2459379025c0967d6830a10a80ba00280760be9ebe6ab9ab20579fbe11194e2773415f0259f5a02e800a01d9aae6ac84cd025debe10a847211b843e7ef9b8a9349dcd01ac00a01a9b8a10a80ba0259ebe052c63a15b409710a847664d9fbd01ac00a10a805e7af814e4b8806a0259fbd01ac0ba10a806a98f82b202781362fb9aae6ac84721119f5a77384869a1a3861c3893a91e409764d8009017d2ae15b400b750805e025800a0579b8a027842a6ab9ab253b9fbe10e84660529dcd057c46a1168436063400b002857e025805e02e9aae6ac815e05c9dce060819255d41833c08a661cd81128e14173057805e0609b8a05c9365060c00a7af80967509256877818105cc00a057805e7af81727e1857e0259aae6ac8592299811105cc80a22a81726e292e28e1936505cc21205c415f002857e6ab9ab232e411305783661f09235002c1ba6e280960179d420738182156908e4289e32452800a77380b21599fbe3358d1e359814e02e895625a9f9e28c807a24681122c641cf02e8631072ca3201e947506ec05e027809606e9fbe13294ed06ec0ba18c9d42335805e0729f5a03480ba0f1908e18d8496773800a06e41cb02e8769063debe7ef856677340eb3959ebd025c0ea7ef80966e2805e7eb8e5608c9ebd03ace467eb40d37509cf61a69c8a09892e1025dfae0179d426ab9ab2031804e0349ebe0259cba159818e7739f5a3dd86ca33a8ce67e79fce03a83c273d869a3a79c8a482a09a667a00e09880822d289a2260871a0a78b9e99d40eb0249d4201380ea427418f02580d27af805e7508566773818e06ec55a78c418f10d800a423a46a3398f367f340977eb80d27af9cba0639ab20179aae4ef8dee02e815e025418f750805e1599dce10d804e02e9e3206382ea7d684c618e418f16ba4ae42c905202493a1025cdbe5218346142405f0179ebe0349bf601780966e29d4215f81561f59ebe07f845a02385a237b818242390922d190f6092861e773908a7af803222a935a7e1418344e83ca7ef945e7e7414b1279f59025c05e7af8096034ce567eb40970178dee03481ca034842a017857e0559ebe6fd9d4237b9dce025824a42a90921f583ca7e7945e42240d30179ebe6fd9d4202e80d2773809610b824a)))) (q (q (q (ReplayFast.packedGroup 6 0x140bf0cb8356892809701c8ab5001cff602f8f7a3eba40233f809600190ba3b1940245391ce083825617281b22ff40bf0dd81160338ff60018bea032809604c80be1c440cf02580063fd838a04c8751025c0ce00180963fd837604cc32e0d580723188bea03281b205d8ece3b48ec698d906a2ad914e3e294ca35aa1c9033c0ce1ba80960dd40cf00180962fa8ff604582fa02f835e0b640bf3b18ece4538d6a473893e1a5a0ae3b7830621f88da1958fea02e40973fd8f7a3eba40233f8c5e3ef98f200187b276690ba1af802e3b182664028d9e50098fe612921e473893e4a2a3622a991321ff878e1978346205870608e98921908249001c47e0018ff642e86be37b809663c9906638a40200b8dc624b98fd025c47e00186be42e8f7a3178ff6900802e367a362033809660f820e00880be1bd40cf0018f7a3fd802e31790ba9008d9e8d8847e1af983a08380222d480bf0cba5d9025cff6001802e3de8c5e42ea402367a3621af847e02598460838022913a5da0cb96c1025c0063de8ff63eb8eae9008dc611fa72a5d6402f42e8f7a9008fae33f8ec636540233de8fae42e8bf24b18265003c786a0f40073fd83aa0018f86958800e15a9265003c3aa0018ff6958833a0c2802200390723fd80068348ece0eaa56237590fe3b1914e0ce87aa3e1a44a06c898a2c68d0e2fc83de6939a52251a351008c3aa0018ff615da561003cff60ea80068348ece3b1914e1a587aa3438ff60ea8006958833a0c240070ea8ff6001800e3ee8fae3758f7e35e8f521df887a0ea8116001800e3fd8fae3df8fba3758d7a3d4933e1ec80228cd8541008c0060038ff63eb8f7e0ea8fba3758d7a3d4877e226802d003c00604583aa1ec8ff63b38ec64538caa025898a2c68022003929a2298b8a24892da101802f42980be211a4bd003c0220258b1a26280060ea8ece3fd8ec64538d6e3bc81161ec8f3a1df933e064817600b8a6a15e800e30c96562368f961dc402f0b98f5e0eb402300180221df8879008cff600183aa3b38ec645380961a58d6e32a929a21e840e993865e00b802204c84de15b84e1025c3aa06c400f7f78e767b340070ea800606c8b19001cff63fa8ff60ea811641c80ce0f0800e8c08d8234e81fe43f8ca21ec8096498a0fa91182c63cd8f320bd866a001a3426a5868e66d40070bc80060ec818676f843674843b30a481763b942f71ce82ce1cb42c73288ff6045a30207f90fe3608d3a025a0fa1ec99a63eba0de2bb8c223d282f68d0825e97640978c082e64b691820258fae1a78f4a45a40970b986c63cd8f320b1809665c8719003c00e15c8a2615d8fba3ec8ece3088c163e090fe06481b2254400f0ec8f661dd912e00343c30ea81b226243b30ec844211d9dd90ecdee21149da5033c3aa06c83aa2628b1a18d80cd0ebdf3219d9d51033cff60eb83b20338f523b38ec645340cf0ec8ff60eb907203387820f792da9c39ee239fa1263968b6a21f88da7b443b33fd83ae41c8d4a0f79eea3909ee1033d17e41c87b204f8702429841a17a9e7e7b39b561e480cd0ebe30285f43ab1ec83760dec7f204543770d7836704582db0b687b10d7cff6834a5623b388290d1cb2e10886c6160830637c430b15aa19d0bec7b23fd80ca83482db1fb98b63fe98b10b4cd523eb42cb3208fad083cff69008f7a3eb8cfe083940241d420f08382573fda4023de8fae33f8dd6314a0324438c5e3ce8266351823a1e087062798bb108ecf7a3fda4023758c5e3eb8cfe4438ec6365a362314a03221da1ea0d38239083cff69008f7a3eb8cfe3758c5280c886e21c81b209592da08386be9ce8249095cb1e3fd92da900910e3de8fae33f8eae1ec81b2095820e3b1824a61c9886365867a1e787a2622a2fe30491b1095cff64b6a4023de8fae33f910e3ab87b206c80360838ec60928d9619e864262aa2fe5fe91ba80e98a62769a01092c1b20cba4023de8fae33f8dd64438c5e3b18d962c49a828d4423b3de8fae889833a8e941ff327a4c506dc23a06d81fe75341b706d8a1908ec09a06d9f0908ccd7a43f956907fc54600041df2988ab506ec1ba0009c3214c9c49073c1ce14b9b5d073c53e1529b3506ed04243941b715285a5063c40a1e990ed060dbda14f9bc905cdfaa795853675a415f0e594cd03ce35a28d8a2a09540eb03a9e5214d9d6503ac54e14f9cc1037c18a015c19a05c81b63ec8dd23eb815e03781ba01587b232080f2060405706e817206d8fb205780de0668a2a03a818e95682ca01541bb05c93ce06dd1423e1817205780de066818f00581831fc87ee07098b262d8ae23fe93e228d8fed05cc15e037819a05c8fa63e781821e684f227f970e5cd8689060c18205c8f9e3e9815e0668a2a28ea44618e93ca1df818e01c829e09899ca264418f71b825a44a418306681723e98f9e05786e61e681723e9815e1b990ee098819a18e8a3a01c817a91196220a74173614857d057d1420628a0a45081530628839052c03a) (ReplayFast.packedGroup 6 0x5b860a00e95ba0e1968e0cb8e0e41a97967bc41f32768aa6509815228280060e583a230f817e05b81f2463919246691e266ba3da2d78a520688ab654ba6c25a2415350980066128f4e054967a062918a17c983e4588bca2b3a3d64789192543984227681f39aa81b1054d4266128f4e001838a5698bf29b0817e611815260f8ace07c9842048803e4889cd23a09fee09c927907cd4266128f4e0e295a69b098462ee8006054983e8f591de466a68e2a741535098151061d1962958e32430412b0b189c600f40f304a803d022c176237403f0f180f2083a78600f820e0eb808a50595362f981fd00fc03e06c40f300f81b206180f2573808a0e694c503cc3ae06196aa00f820e0228be6a14a126088847e5ff98be068819a2ee98ba8f591de466a33e0bd81d20c1403f0eb820e02280f22f9822207c830a00f820d07cc20e2f98222061a21221b83b202240f306183ae08380f25aa95360dfa6b60cf40f3022818608381f20be80f20834187083818608880f20d141870229006319826e1e3820e061802e4e1900e0d682f62c592da2ae9f3e13e9ef109bc26e0d1c1861e38c4a083426f022826e0d1818a405820d09bc78e09b818606c8b266ba912a56a9e06566426f0eb8186022969a09b82220d783a22c995c10d7c18652c83ce09bc1860eb969a083808a2f995c2199886e5fc98760f0858e0de420f09b808a450835e0ea808a09b83a257f8b2608394fd061c3be022818609b91420d7c35e08843bf09b81860ef90be63143673e1922e193877e2488c820d943bf09b81860eb96de0ef83de53f43bf0b3826e02283be60743df45083cf08382210ebc3ae02243bf0cb878e5e5837b17781b10d6c08a18685f651c4187061822202283a20d641878ba81862f9808a1de808a0e18be60ef80890d6e29a02282220e584f654d4327403802109bc3aa02283a20d6826e0c985f259f432756a826f0d6808a400826e0de95ce54d832e0d5807209c820e13b816e062918a06c906a57b832647f437b0f3826e3ef808a083837a0f7912a2c9887e2b696990f7c26e3ef94160de91a50f3c08a09b96aa0ece35a37a83050a4d622425426f02291420a4847e088833a0e883960e983b259f94160de925206c818a09b969a5b5860a1fc91621d088262ee88d24558a0d0a4c08a42f82920f19142088808a4e583a609d43c702291420d143c30e694b10efc38e09d43b302295360ebc3960ead142088437f0d180890cfc08a0cf8d550d9cb6a81a435b0e580890cfc386022420f0e9808907fc3a6088408b450822207f96b60cb808a575839e535818a06c80263839396635a72a37282c20cf93be5e592de8cda56d022c32e0d59142022a1260a298824b8a05507fd142088835a0e4820e535808a4aa988103cd2723de80f2405408b0ea8006088a77a6378de60df8c3a478a07e02294d60e496b68d6836609c98e62d0900e3dea1fd022e77a6378c3a2c78de65bf8c462fc93824df8b26043817e05b803e5ad983a07f8d5e63982ae09c808a3b8885648a8fce2d091c62bf8f6a3db8dfa3ad89350eac222477837ea14a6c227a96b50dfc00608898de66b89f2062a7290a4cbf245082220e9847e0ada126a148ffe06889ee52c96628d682f60a4828a4b8957651ca05e1b6943e17983f20df94fe403800e76c437f37782210dee056425828a0de92e2849437b505816e330436784996620688c020bd435f0e596dd0d1c3a2088c35e63098e20d9991e0d180065b6981a0df989a3b8837a57ea1260ad8bf23ff94fa096828a01c92e244886da0bd97463a282210ded8e20d798c20d983465b682d60de939653e437f63883660d798c20d190be5b643670d798c2638a7860df96d90d7c3665b6835e64798e20dfc38657e838e00f94f90dec39a63843670d7991e40398e261587e60d7991e3de878e1ee92da6268642191435f1e398e20d794fa0d996da0cb81b205b817e41a979617798190d9d8e29c498e20d794fa6158bf64aa98990d7d8e20d98fbe0d7878e0dde126884a35a0a292e231a43670e396d90d7d8e20e695f90d1e712001991e20c98560e394fa06281b209b99161fc87421e1860a37297460ef85510c4c192593430b0e994150c1c3a653142fb63083a257342f70bd914264642f70bd96d2636830657c8b260be43070e898d90bec3a653c42f70e598d90bcc5f65d842e77ad9b522589eb10b6c00a767845e72842c74b7a41625b8aae1354257524857d092daa222e9a5108ec32e0df420f2d498e107fcbf20c4402f403802d061c0d206c41332f493d1045c2ea2ad8116579960a22c8dca00041172b38e11033c2ba83d40cb1f9875a7d240670248065001c0060668ff600180ca3dea4023eb80ce0cea2263f180de4b4a19d033c5be8cd80dd032c0ca2df8b7a04587b23fd87f214982d9032c13203290060d940cb04c80ca03341333fd8006834a5620ce8fc637480de04c929a4c84133037a19e4c192d1033c2da61240cb0de87b1001c47e)) (q (ReplayFast.packedGroup 6 0x36e42830a08a4d09dc22628d826615a81da66399764c79ce26d49eb20f2909a41b9a3a7388a360538fa63e782760d4a532299806909ddec67ac8052712a5c20b786b20a142670769976003947650b80723e983562d6a5c20cb973a0e39635089c1da65d800e0538226066942e092ccda7ad4227003822600f89c609989c224e89420788f42277926e09242670038bde2fb824b2ac8c0e36e9eb5089c2e6087c21e0849b81076c22608b81da00f8eda135a04e80741db08b822609289c633b818a076424b08b81ef3408a3a076c1b2071916d074deb67ae895e7ac41c30e495e505ac33601d833a4d8416338f8e327ae41136e39fa225a9fc1032deb22889edd009c9c6135803d004c16e062817e06c8c626bd832e03289d22ad88de3838026074822a2cb835600481620449cb285a92c23268e2e17541630cb80260988b2e1cf8e0e05b817e41a8c6206281b28cd81c6856806a04aa3628c0803a45a8f4a06341132cb8c6205a811215f40cb05b817e2ad822a07480260cb8c6206281b23de89920d5a3624b0816901ac57e05a8e0900dc8861f7400f450800e032819a0ce8356058a06a3758de215a857615ea19e45182620c480364608efe21a86f21c78b4e0709a8e25391c216da5da2fc8912817a8221c687ea529898a6934037032800e058a06a15da0d2066803607b81da0998ba26639a8e01a8249076c1da2fc92e9099c0ca003833a0d5816281a856a86782620c48f86375819a07ba35225281da37890fe2ec82ba4ba41ef032800e058a06a0ce856a9d8a19d076c0ca003833a0d5816281a856a86782620c48176066807242f930a076a3b665541630328176003833a0d580723e181ee8679a7a143855a00d900e3b18ece43f8f2e3ca8c826a382661ae930a058873227994ca0b8426746088622cb841107bc00e0ce83561b381ee21a81c21bc80ca46082620c481760668ed29768bf2588a05ea0886361fa80aa2c6898a6a39a4e1c641ef00380ca451920215aa56207b8035032c63203241ef3cb9e91032c00e0ce80ca0d587a64c68f8601540cb003a06a0ce83563e181ee318860648989ee18c8fc603241ef003914200da06a0c5833a0d58f8607b82664898b922ca89e635e9569099c00e81a803645081ee18c9a8e1e192e907bc00e3e1833a0d593b250b863a1e688ee28a8a0a1fc9a3a68f8c35032d29656193722244057671857e2a4939100dc00e07087ca07b40230d5a58a2e18c09003c0563ae800e523803613d91ed003c05642e900e3de8fae0998d463b18eee3ae86be766800e3178a0a1f994d2008827647b8d0e0e89f4619140232fca2022ec400f01594c200382763ae8359003d1420158f7a40390ba4e184f600b8eee0088fae1b08c4a198800600387863cda35a35294362dca6662034057070914203294ce0a48056469839650340570a480561e18bf2057835d0a4c0ca45082aa53340cb0d1914207082920328a0a09d8d360b140cb0a4914207091a621f80ca0c28a090a4c0561df8346070881a59a914228287e60bd835e0b3a06e5209342053a22a0a4928609d915a1d788d10d7c0561df8ef645092ea2fca742425829247da0fa48280ee52681750bdc0561df8ef60d181c22068f7259a83a209da77a2fca056057a7428c7909627b80c600f920a2ef8c3a17342ab33381c1032d1420bd81c1015c056032887e45081c20aa8396503940a96a830b44a8ad90aac1c245080ca015834652e941e5338bf60d740cb45081c2282805607091a61d582760e881c252a834659a914252e94ce0aa9125015c05603281432fc878205740cb015814203289ed050c2ce3bd80db0cb830a0db40cb070835e09d80560b3832e3188ef64508b320e889e60d5836e533944a682814240e87e603686366d440570d7805645081c23a1875a18480ca1e092e9032cef64ba82be244992618d8bf268d876268c98ee4ea807e8238d8d015d142070805609d8bf21e0815e0329511057e126598859251540cb45081c21ad8e86032815e50340cb22080c9015d1420b592ea45081c2015835e1f983590d7d14228281c10d6c3a253340570b3832e31882d63b489ee3bd914207083a2512835681b89e601c88be8d3903a050910a48d803e0369b7e0159e1d0d1d142070951e33383460dd94210d1d1425478396070433f042803d0c2c32e2f5835605395150c1cbd629b42fb24e803d0bdd4ba0e594090b1c3a252e426fa0e803d088cbde00f420f08f857d07fd58a2ab8ba5054cdce338896e145414b2d28355048cb221089249036c03e03580d900ed4260548a0a00e81220e583a216a818a17c95ad048c03a50981529c78a0900ed4260488152282814a048942600e9862054950e282412300e94260548a0a00183960e8812217c950e56c41232b38a0208381fe30f952e5a1817e048803e6de82a20888eae8e4420f967820d088c27207c81fe0a5820f462952d07fd68a17c95b507ccbba48f403b07c8aa65098152282800606c817e) (ReplayFast.packedGroup 6 0x33b8d060658fc607f818e905852a03340ab00c80660288cee0098cfe3418316813816e315a0be990a2aa2bd803e386822606581129568e4a1eda415028c18a0aa406700380aa00380661839eb200c809a7ae9ce26d483e228d831645b8cfe7b180a22c380722789c49028c00e0538859026ca3633b8829019e33600cc066003885a051809a05a803251380020288ec205841c7183800d05ac0660039a3a0849111026c066003860e68f40330518066003800205a81c6216821272c9d9e7778066051924228080a2072800e065821e00f803216b8afa7b08fe6026416b05180a2019a7562878169087c60e1a040a301980aa003406708780a206280663a59cb2009421f0288002087800a35f8e6d071db5214c9b39019c03e55e827a019896e4d586d5028c24e000818a38380a2027cdca02740a306280022c1803e028824a0588e9632281c5028c292509409f028809e384429372c928d093c24e002817e05b82833b986d9071c1c6065424f4508015092c57e0008c8a058423708d8015019d57a00080660b942276509a9a25a9aa5087e36a005416b956815605a9219076d03e3ed41c714c8e6278b41630589ec23989fc101dc07605b93d9065db520b79eb9063de2e25a9e2504fc21600340a3028960904dd5960e2966d033c96a74d40ab0878249019c27a151896274d400b4068066029800e002805f303973e0e69565002c0a6003805e002800218581da3d082da34f92460934067029800e017800a00091420198dba2fca0560c780aa099a5aa07682363d08f2664d874902acc62849933a49b814e329863668e9c7d019c0a600382d60178ae202a8a02066819605e863a50b885a7ad9b5207286de3b99eb202c9d9e01982367ae40ab029805e00280022fc831e02a8c62849933a0ad926e053863632982360719c7d02ac0a600383920e99142017800a00082662a181da06481763b98235029c00a000805e06281b200480a605b817e37280ce02a962d033c0ce002800206c8dca017818a00480a605b817e0e580aa5cc40cf002800206c8dca017818a00480a6450816e05f974a02acee608d80cd029cdca0298e124069609029c09e40680a33aa98f1027cc66028405f002809e01740a30e886f5027c0024f5818d017c636017914200280a2003857e02782660b18c6e68f895a089409f017800a15f81560298bf2028800284982b64b894ca0278e6e0a2830e3c78975017c0a6450800a028800e000805e02a8266318a1260ad814e4b894ca968809e39b8ca60c38bee263920502ac2c601780a601880aa04d8c921b79022450812e51d94060eda126970941904bcc0a05d827502ad14204185860f6856e2c6898a7ad40a700280a20038062298a2a2a03813e0a080a607792ea3159f722f7934a0bd856e10882e204b82923c780a90bdc5c23c7812e6a999de10e99a90b8deba0819bf10a4c4721139d9d02adf567a3844676e40a3028829204f40a301880a20418c0a64d8356329815605d863a15f40a33c68f3e018813602880aa6ec939d0b6c44a4d18f75093c00e18d885908dcf4281741db003861618d885a7ae8e32076a4767b041db3989b521149d9d071daa63989a39033c00a000818e2fc80ce8158e62358803e071824627389c61c8823633241c72fc83e26d48076114a7b21c89d9d063c24208f8e6d033cbf20029b86815831e03380766aa9aa616183e615b8c9a7ae9d4a23d40cf6aa9aa60f886d209180ce9419c0d002c1da071800a216800e093818e33b8a360aac1b218f916d063c1da071800a216800e0938a362a6931e3718ff60f8817e05b81b218f8f9e210916e0a1803e063a70640682aa0b6860a6d482df25a9eb10b6c03e5cc973e5ce8a12379916247542ab216800e06c86727ae418f2fc81da071800a216800e0938c7228d931e0f8801206c863e2108fa64dba04a3d18d0e06395510a1caf28ed8b9a4a441c7002997609181c607b8025071d976091857606281c606f400b00292ae15d400b4c78286002a2a204f80a60a08c6e0a4c9b626ea80e01881de31d92e90a0e80e00380620778281002c18a09082864c781b2004a04e07b81c63e7916e33b800a0a4860a557962a406838a5cf42930909a3e074803e03f8fe204e893a8d8400b06c800a18083ee76742870439142076a1264c7800e09982c668f9bd2089820a4969eb5089c00a7389a3a6f49eba767820a11982867ad41db08981da65d931e0a48a620f8a81a0ee429308981da65d931e0aa82c668e82920b79eba407a4760b642df33ba5a22fba48e2ea82b24b842c7185800d0aac3e20ee80b2815a4850a4da3e68e9ce202794ee7ae84660b682871279e8d089c1da003814e0898a620279142597826509dcca60d5426739a8a15089c1da65d800e053931e089a15a28e807a2c3856a09982823e9a599099cb22318832e0d5828e4488069089c1da65d800e053931e089998e28d826615a827608499423e782860cba64a01a4287003914228583a6))) (q (q (ReplayFast.packedGroup 6 0xda404f01d805600cc022002800e01d803238587b628d8a2a013809e95694ca693820a658409f28d800e9239a520829965013c00a0714033008803231380dd00cc022313800a00880625198c0a0d580761e68f9e0274023450802201d800600c892651481b60139a2a3e18fae33f83d220a4033008800a01d80320338fc603740cf3f1882a3408cee033403300c802201d8a9215f99c60c8802201d857e6718a9200c8f860594033008807600c8f823e7825500cc022002807600c87b605380d100cc0320038a9215f99c655e825605592d694c921a09a82120cb8eb296a86a649340d3008800a01d87b666580de4a5a6ce01e80cf9638129008c032002800e01d80ce9d5924203a81ce0848021033c0ce280925e00c800a00380768cda16a72c85866dc903e0738cc646d8fb628f80d22be803e25a821203240d33ed8f7a30580763a6842a00c91b689981ce580800a00380d206e80ee08480ca25a932a00f91722d5a38a2fa97124858f1e0818bfe359867e3479e81034c6ae1838cf203240cf05592ca8cd81d9015cfb23ee8f823e1903e095402307e8181002c076002802215f91ca015931a3ed8f7a3dfa0fa15f80121768fd21618ef61dfa6e9028d31a4329405015c00a01d802215fa3220764023008825a0fe402300281564b28fb601d83524c68055002c16e1f38316062916e3408cee8cd817e01d99964a5a4160288f9e008824204392de39e92f6033803e82f812603f800a454820229d8139033d2de905895e074979e73a40a301d809f249806b4508005008e33601d8316062916e3408cee04a80324a5999605b801200880d2990a55a05840233e7a33601d8316062916e34080324db8012008900e91181623438111008cf9e8cd80760c5818a45b8d0233b812a4db80221b0802e586402305f903608b8032062806a0d580228888c2e95e406b01d9296665818a05b80120d48b3e01a83ea027802e058409f45181121c5a00d01dc076062863101dc09e05592ca01d80ce00c80a23458fb618c824640f8f263b4a63603940cf08f8e8d028c09e05587cd027c07646b863208f818a027831606f82aa07b8d06045409f18c818a08f91ae01d8ce202780ce028411700c8172271803e6d0853632b40eb3418829033c24a00f8e960338031029ca3283f40a37959ffa14f9fa9027d346338409b2e59c2d01dc11600f80762b7800d01dc0760268daa05b8519026c09a01d811600f809e33b8d0208f803202880a62589d6214d9e4d029d64200c40a35608031027c0a201d409b8cd8077062811600f80760298e96027933208f8099029c03e0838032373896225b85164d580e9027c4b212b809b00c809a510809e258853e793407701d818a045803e08f815607a80324b28fb69f280a64b28f263ec411718c818a2a6821e003823e045863e08941172a6821e003823e092803208a816e05fa0be001824e0808ebe24ea0722a2932e30a8c2e3738fb60d581168268e663d089c5093cd163fb424b4d190f9089d16e06f9a85080c22609287f20809645092caba2a998f1089c2261fc98ea2b398fd089c202618421f07d8631085c5427e39d321a19f1d081cbb28a09ba9080cace61641ff4eb990a641988e63e99da60341cb578839e641418f098818e3d692323a8419f14482120819ae1065c19608481fa6f741976bb82066d8418f2f5956105ac21207e9be1058c0922208745054cbee00f413f06c800d047c9ae11e938e1159b15044c33a1f840cf6d0853e03340e7271803e56480ce1538cad033d39a7f940a7029896e2579b0e1539b9d029c09e1538e3a75f409f6ee89627fc409b25b895e6e7853e6cf4093024884a067409332c811e06740674a4803d014ced281a403300c806601493460334053019803201480ce1268629014c03202681ea044809e0148ce2091813d014c03202681ea044809e37380660008cf60148ae602489624dd91764158a9a085800e039842a029413f18c8031027ccee02741130198112009409b00c8066033803218c8032091809a3f1800204f9b8e38e9b8104fc09a00c82460298fc6000842a019815204f8e3a7e5413f014800208a824607d84c61268e3a7719bee02485c604f415300c822a09180667e89fb26fe808e029842a1318fc67d793de000414f33b80de20a409b026811200c8632019802633b80a104fddc67d4a47e0ba9479029c0a631f8015044d1ae00c409b02680322b191ae000853a38e9e29026dd46026803204491ae338411338e8001026c0666c2803202680cf46b8025026c0ce0269d39033ccee0339bc208a813d033c202028800d027c0de500406700c863201e80ce019809e062a21a83f8d0a3ed8f7a0048d2a82f80164328009027c18a24640670338032019803e05b8b366dc8fb64b2818a09193560544067033800223fa0be462a6c2027403300c8066033ca3a340882902ac9ca00f406700c80660288cee02a80160098f9e062816e05f80ce0a1803d033c03201980a2) (ReplayFast.packedGroup 6 0x1581d203b812a046813204f816a043813a04980a62c8804e0718c5a476950241a83568269386221805285088da08588c5013c1c605d80ae1df8b220018c5a2998c3603884da15685b65408eee3c78f163ba8f9a005a0ba2f8804e21e81e102bd06a02b40e302c957655682c2038410b05d809a074812604e8b2205a813e04c811a04a80ee01584de139855a0718c5a065814a32a91da36c80b255d8dc203884260b0810a6ec414b02681d2043813203b814a4a741970d4a235029c78608aa12d026c0a6067809a0478291029c0a632681760668196026816a04f81d20468fb6899a2e23de83560718dae2a5a2ae038419f05d807a074812a0a0419734280a5026c13e026819a071409b029809a6c8410b06584de1ca872604241971bf870a042cf9625c409b0748c6205a813e04c811a04a80ee01580a6342810a065809a067873241a8eee3c793f28b88f222a5812255684dd067d1aa4e193f1026cb2e30791220268aaa2a541973bd82ce0a5416b07482aa05a8196856832e3168d0204680ee2c8813a8588f9e4f089fa43f8731065c16a07482aa3168a2e340811e04f812a01580a615d8b2209fa09a3e7a532299819e216819633986aa969824d09fc16a3408a2e3e990e105ae15a15d81d204e82aa3168a2e047813e001813204a80ee015856a05a8a6609f82b255d83320a393c23e8a0b90acc4da05c9dfe7bf9b667409db27c3953a44e42ab04f8a2e071416b00181690a4c26604f42874518141096c25a050411f10a813e0748132046812a03b80560a48616048811e64f8286695999a11a99390a4c42a074813204a80560a4915d0a5dbb23ed4293048813d0a1c70e99541d304f828606681d107cc07a07c42873c3818f01e819a055404f013818d05ac16a44d427f29c81c5015c062015427b956814109ac062074425f3b18106021424f1aa8805078c24e078425701881c5027c3d6027424f44787961e49e11092cad62b0882102bc0ae038404f0138659091e2ee02a404303780e6010424342f814107dc2ba07d423f450819a648422b0ae822908bc1d207180ca0be873108ac2b20c442230888c75078c7d2050d1420788141081cd520b241e307883a2078839e08142130e78011053c14e008803d078c1e24508141078c21207842272f18c6600182a223a8eae25e8d5a24441b72f6a3ae06d421b059965d084c06e0e9821201898a5084c06e0e98c660c0a85262b8c3a2eea12688480062b499ae478a07e8d682720a28b424b88eae81581e621e41e345081e1083c05a29841e307895c9082c3a601b4207004838a5a942032fc88ad07dc0d22ec41e3078806d07cc19a08641e30e9814305081f25ca81e257487860c941f301b98b207c806e62c81f6050a1268848d8a068880a61e98020fc800a06698ca59885d263341fb0be814d050d8b201b81f662c806e05091a607c4143078814257441f70e396ad07cc39a57441e3078806d07bc16606240f742580f607ac16632941e7403a155078c39a62c41df00fa5b605141db0be8a89074c1f643741cf07d8b0d071c1f62c441bf07d81e106ec1f6079412307d8635003c1220034117045800d03dc0f60034013004800d06dc2964c541b30d2a359062c78658841630589a79060c012214417f4679ec905ecc3a07c40a701e80a505cc61a42d416f0028b69059c00a05d4163002834d056c00a3784157255891900fc9ce00f414f26f803d051c9c200f413b241803d04cc99a00f412b267803d049c8fe00f41232bc803d046c97e00f4117049803d043c90200f410b242803d041cd6a00f40ff35d803d03bc99600f40eb26c803d039c10600f40df046803d034c94200f40cf24f803d032cbea00f40a32cc87ad027c00a44f4087002914d01bc00a04f40630028199016cd7e00f40570218d12048a21a3a5805601683723b4a23624a806e8508e7e01d8ed23c3800a0188f8a06c817641a92e901dc00a2dd40630028c16018406f002a21a3b4857a81a405b8868ed20168d123a5800a4088d72354806315e8fb5016e21a3a58d122f4800a3b4913e3d640578868c923a54023008806e0028bfa04180560a2964d015c02201b8bfa041827d008c02201b805a83f8d0a24689862698c9e32686260158fb6018829e0979bb231d92ea3ed8f7a30aa06a38788125949bb5018c02201b805a83f8d0a95c405b88d800a05d806e0a392e22ad80563c392e9015c00a06c404f1bf86f9008d0da261899e01b864a9078ed2008804e2f4813282e404f002804e3ea874e85d817639c404f2f4a0ba0028de2375878a049810a1d39502097831100cd0ee0569b69008c00a3788bd23758ed24a7400b01d803205180324e18076008935e40f8fb681a82ee002891246985d9002c07600c903e3ed82ee3a6a06a0088062002800e0139b722c393124d2a44625590ca12d92ce8d3866e06e805a18380c9013c032472817a01d800a008804e40692ea018800e8d681de296931a02884b63a6a1422ff860e)) (q (ReplayFast.packedGroup 6 0x2280aa03b8eba001821620290ba00b8f7a4e1900e0798d9e3be82ea0bb80fa05f40b3020810e02280aa03b8eba202802a60496c60ca80b203d95e60a9908600b98fd02cc082043808a02a80ee2b580b102ac08a00a803621c80aa02ed14264340ab022802a21c801205c8c6602a803621c80c600440ab2db80a9022c00a0229d9a00d802a5d09142643810e60585ee078884a5b29a420e2850257a402b00a815e02e9d99022c19202240bb020802a0578eba16c8ace04380ba00480b33ae8006403802e09580bd00ac10e00a80ba03880123ae817200180b24039db102ce4ea42e402b0438036049841602c801a00a813a766823a605884a06541277668125057c03660597420fc989504ec17219c813d049c10e00d98165d080e262585ee20d9da1047c08223a80822b2813e06385fa09a9ed9043c10e04280360969142643811e40381e61b38125043c13a057810e317810a0c5811e403802e07982ea87a8125057c25a002813e00d8cd2020813a3718c66001803600498164c3990259980a1056c036337413b0208c660018ace00d81324e18eae3b4990a66b91e281fa2fe09c8259031d662028c39e57a407b002827e04f404309a82f500dc08200d80a201a806e2b5804201e95e245095e666b91de5bfa22a565407b028804201e9142579407b031807a0a3829a028804201b80360e4813a54c95de0b383421f640c7028804201b80c654c914207040c700d8fbe01e80e23e5407b010806e02883560cd832e54c83925798d4e01ea3c5010e77a020806e2b58fbe01a80360568166057839266b91de47996fe461a24601092f25a54043020a05642580c60a28226010415f01b815a058808245081662b58bf21e0a056425815e03182720a2818a0108cfa0994163450806e3ef806a00d98924bca24620f96c64a0832a0ab902e0d881aa604415b4508036641839204e96c259898f904ec08230f89da3f040cf0568ece3ed406709a826e095403702091420028fbe033a77a059825a329813e08a82722b58066380813a64180d600d818a815973e0318c0603940d7020800a04f8ad65988e260959ada035413b0209142033a77a0968166329800a08a827204f8ad601980063ef839205896c2598813a07f41630208ad666b8e8247a815203980d248e830a00f40670208006604980e05e8e82239815203980d281780863d08065033c08202891425798ace30f959638080060028166096813e064839254c824219995be2028ee21b899525778bba0a495e102fc12205c9ef102ac0822b582563899ee900fc03e01480a9028d142028800a4d3813d028c16600282d6318832e0d581923e580a204682423f689e603580ce02f9506049816a156856a4e785d5028c0820cb835609c800a06480122b59142001816205982d6279a5da06081d208b839e07298123108bc288a927649fa07e48e80a26afa3060328d5a07e41630598b2201b914288d8bd60a6839e0e096c60a4951607480d70cb835600281920598fda1998c62046824205880ce04440b713d8fc9020c06e450808202d82d20aa40b702da77a0b640b702091420b08ae200199ae47791e281f825e02091420b0a35a598a12609c82de068a2fe3008eae07982e5020c20a45080060a083a60e682e20028666059822a06485f2598a852849a35a092825608f828a32992e202d82960118e060b1808236680d63d582b23898fde0c042c705481dd0a0c012082c28208291420b1430b356a3050b4c39e0b042cb0e3839a217968d097c3920b24083020815506ed58e8d3a2ae06e41cf09a830901ec05201e81cd081c31608141434f19949033c26280391220504087021825e03f81060b4408702a90660338ece3b180850c3de962239eb50c2c25601482fa019430300187861b680f209a8dd90bdc2fa09540630189f2908bc06208b41cf01881cd055c062055424b0188249053c06205341df01881dd07fc06207f40bf01880bd0bbc062325416301881610bac0628d842e701898f50b8c06258242df01898e90b6c0624eb42cb01896b90b1c0625b942c301898f10acc0625d242ab01895d90a5c062608425f8c0825d0a4c28e1f641430188cb63a9a35100ec0ca0cf80d2050803a00f424703c82450a0c38e01b40f703da055007c01a007427f0e4839e54c414301680d202a41130448141024c78e024403700d8141093c36605042171e392a106cc1b205041e31e3954d074c78e2eb41c71e392d9067c78e2bb419b1e39211065c78e16e416b8678141058ca7a050414b3bf814104ecbb6050413381a814104ac78e38a41270588141047c7ca050411b3e18141043cf92050410b0ce814103bc78e22040e31e3887902ec78e21d401f00781b902be34229740a71438141026cd3219840230188021017e56205040534508039013e762160403b047813e026803a017a852099403b04281d2026812604380561df804e0ce83320d4832e21d865221390e202e8f2e00e404f026810a1df8176) (ReplayFast.packedGroup 5 0x2ec407300280ce450968e5a7807a316800609a80e603c80de58e8c0a00e807209e8c360158f7a02d96f101cc9fa01c407b0089142033968e90696ee5ba82560208079029c0227e59f6e01582fe09640830298bbe02a80ca02c80821ab8b39033c03601b408b002826a03c8089020cd42020402b0bc8029032c18602040c700a8b6202040bf1b8808102ecf0600a40b73b2802902ce2c202040af3a0808102ac8ea02040a73108081028c61a00a409f2b38081026cad602040930e68029018c75a00a40571f98029001c06e0018062015806200182fa02481d600281928d6829203281de083814d024c32e0d5800607689fa02540570888055018c0060be8152018814601ec0de039800a04b40733028275018c00605482fa01c80620534073002817600881b5001c02a001806e01c85f2450a5a5001c02e001405f002a59a9068ed607c4007020802a01b80725988ad6001805e02487e67e0405f020802a0028ad618682860178bce1569ecd017c08200a800a0a180a62b5861a0af878209381220c34007020806e0028ad601c91429de818e2fc9662001888603b87c60af8782046805e01e939e04c809a2e38b2e30781424b88a89026cc5a72389f609e407b04680ce01c87820af8bf231683163e989d6052a18e08c807a02b405f020811a0338ad602f91fa081805d01cc9de020802a01b809a0cb800a2b581660d583a60e682ca01c87da0a48156098961256888ea0479f9615687e605a409b2778055016c05a01b407b2e393a5016c38e00a405700a83a60e3839a55140370e9802b00a806e00d8bf201582b604881ee984405700d8056450815a01b4037450802a01b821e00d807a64395e6016934d01ec02a01b821e00d807a028805b020800601b8ad600a810e00b9386403a29a095855e0719f3d015c0b6043403b2cb831100ac06a020802a043800a00e8c5e3ae90ba00b8f7a1af93864038dee367866202699fe37182ea35192e60158ace01b82566b7812a7cf4057020981263f99064c3892e04580ca00f403b00d80ba020803600a984e00e805a57aa77a1e1990a23a8e820a886a21ab91d20159f4d016c0360e282125b2403b00d984e319800a016803a0278306642409f020805a0328ace30f80362ee99ae478a07e02a809e3ab8b3a8bf9f12239827209195e902ac0361e195ea0e7801238d409f01680ca002810e48c8f5a0278199022c26a01681cd00ac02a02a80b2022817203d8a4617b8135022c10e))))) (q (q (ReplayFast.packedGroup 4 0x3f640170b3a06e0048ef60b3832e000801e0d580da060829d000c05a000400f0038005000c00a04f800a0339142008800200680320098152034803e00e825631696625a38056005808a3c98f1a3d0a1320678b2a07d402700c80020ae801a008914209a8042a1485f2055805608d802500cc00200680ce450803209a800601081b237f80d5010d14209a8006000801a033968e5ba805e5bb81560204033000801a00880d200c803b9de82c500cc00a00080d2008815200f82ba00680ce45080520958c5a598968e00e808a04180863c980fe010807e3d080322ca8075010cc5a046a6d605b939d00ed142095820200280d2054803e00682ba0c68372013800a31680d2054803e07d827a1db8a66030400307a825a07a9142033821a5a38022015800209a8039000c00a05992fe4be80a202680060119eb672196ea06f804a6fb8312156857602381a606b825278a800240c90ce93c403b00281521478023008a1264a9a359008c00a008819200e40230339142008a41a5bb968e02680e6040826a02a963a01880a500ec00a0339142008a41a5bb968e028809a302803aa0280425ba825602080f258e80620489e95010c0720af91423168006010826a03a8ef6) (ReplayFast.packedGroup 2 0x1af9386551952a54f9542371809e66ba3f200a401301a914200580120cb8c62000803605986660d595a25718096068801a58580e23b880be02e811a58384ea0018a669cc8111006c00a064832e0d58012000802e1af81b9005c00a4508ef60b3801200580060198b2e0cb819205d9122)) (q (ReplayFast.packedGroup 1 0x27801a54f8006014a44655099ae47796fe54aa22a042835609c806a02b8036003401b004800201680c654a401701a8012000805a3ae802e) (ReplayFast.packedGroup 0 0x2024806d000d142002805a0048002005954a01a9546))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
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
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z570:=zu 11 0 [10,15,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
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
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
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
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1375:=zu 26 0 [24,18,58] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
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
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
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
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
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
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  intro h16 h56 h70 h78 h81 h87 h90 h94 h96 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31708 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 63 0 [62,47,31] (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z960,(zp true [7,14,21] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R (R Z1544 u14 14) u62 62),(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨bk45.1.2.1.2.2.2,(zp false [9,17,20] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z175,(zb 25 2 (by decide)),Z175,Z175⟩,⟨Z1067,(zp true [7,37,38] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1771,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1771,Z1771⟩,⟨bk113.1.2.2.2.1,(zp false [17,23,63] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z360,(zb 48 2 (by decide)),Z360,Z360⟩,⟨(R u56 Z1214 56),(zp true [11,37,38] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1943,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1943,Z1943⟩,⟨(R u56 Z2796 56),(zp false [20,24,27] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z606,(zp true [14,47] [32] 0 1 (by decide)),Z606,Z606⟩,⟨Z1391,(R (zp true [19,22,28] [] 0 0 (by decide)) u87 87),Z1391,Z1391⟩,⟨Z2090,(zp false [3,17,23] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨bk107.2.2.2.2.2.2,(zp false [23,53,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(m.conC 10 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z995,(zp true [7,19,37] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1586,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),Z1586,Z1586⟩,⟨bk45.2.1.2.2.1,(zp false [9,23,24] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z193,(zb 30 1 (by decide)),Z193,Z193⟩,⟨Z1106,(zp true [11,14,41] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R u70 Z392 70),(zb 55 4 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1255,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1255,Z1255⟩,⟨Z1996,(zp false [23,30] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u56 Z2845 56),(zp false [20,30,53] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1413,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1413,Z1413⟩,⟨Z2178,(zp false [3,20,39] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R u124 Z3096 124),(zp false [24,53,57] [] 0 0 (by decide)),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 14 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1016,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z1016,Z1016⟩,⟨(R (R Z1622 u87 87) u96 96),(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R Z2486 u80 80),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u70 Z285 70),(zb 35 1 (by decide)),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1149,(zp true [11,21,38] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1866,(zp false [9,27] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨(R Z2677 u120 120),(zp false [17,53,54] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z484 u14 14),(zb 62 4 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1315,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1315,Z1315⟩,⟨Z2041,(zp false [24,39] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨(R u56 Z2863 56),(zp false [23,24,54] [] 0 0 (by decide)),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [31,35] [32] 0 0 (by decide)) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u124 Z1449 124),(zp true [21,28,37] [] 0 0 (by decide)),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩⟩,⟨⟨⟨Z139,(zb 20 1 (by decide)),Z139,Z139⟩,⟨Z1032,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z1032,Z1032⟩,⟨(R u16 Z1641 16),(zp true [28,35,47] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [17,20,33] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z328,(zb 41 5 (by decide)),Z328,Z328⟩,⟨Z1166,(zp true [11,26,35] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z1885,(zp false [17,53] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨Z2731,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1361,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1361,Z1361⟩,⟨(R u56 Z2059 56),(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R Z2972 u60 60) u62 62),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z904,(zp true [41,47] [32] 0 1 (by decide)),Z904,Z904⟩,⟨Z1506,(zp true [21,38,47] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk43.2.1.2.1.1,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3232,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R u126 (zu 63 1 [62,61,47] (by decide)) 126),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z982,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z982,Z982⟩,⟨Z1574,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96),Z1574,Z1574⟩,⟨(R u45 Z2312 45),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z179,(zb 26 2 (by decide)),Z179,Z179⟩,⟨(R (R Z1089 u81 81) u87 87),(zp true [7,38,47] [] 0 0 (by decide)),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1775,(zp true [35,37,38] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.2.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z370 16),(zb 51 3 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u56 Z1219 56),(zp true [11,41,47] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z1966 u6 6),(zp false [20,39] [46] 0 1 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2827,(zp false [20,24,63] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R Z613 u80 80),(zp true [21,28] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1395,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1395,Z1395⟩,⟨(R Z2099 u120 120),(zp false [3,17,39] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 Z3080 124),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 3 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z999,(zp true [7,21,28] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1590,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z1590,Z1590⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,23,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 31 3 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1121 u6 6),(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1833,(zp false [3,39] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,30,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z406,(zb 57 3 (by decide)),Z406,Z406⟩,⟨(R (R Z1301 u81 81) u90 90),(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2018,(zp false [23,39] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R u56 Z2849 56),(zp false [20,33,53] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1418,(zp true [19,47,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨(R Z2203 u110 110),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u124 Z3100 124),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 17 1 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1020,(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),Z1020,Z1020⟩,⟨Z1627,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1627,Z1627⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 37 1 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1153,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1153,Z1153⟩,⟨Z1873,(zp false [17,20] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨bk49.2.2.1.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,14] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1319,(zp true [14,26,28] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2047,(zp false [27,30] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2893,(zp false [23,27,30] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z786 16),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1467,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z1467,Z1467⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk109.2.2.2.2.1,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z159,(zb 20 5 (by decide)),Z159,Z159⟩,⟨Z1036,(zp true [7,28,62] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨Z1647,(zp true [28,47,62] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,20,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z335,(zb 44 0 (by decide)),Z335,Z335⟩,⟨Z1173,(zp true [11,28,47] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1889,(zp false [17,63] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨(R u126 Z2768 126),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,62] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1369,(zp true [14,35,38] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨Z2064,(zp false [33,39] [40] 1 0 (by decide)),Z2064,Z2064⟩,⟨(R u126 (R u124 Z2984 124) 126),(zp false [23,30,53] [] 0 0 (by decide)),(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z908,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),Z908,Z908⟩,⟨(R Z1513 u94 94),(R (R (zp true [22,25,35] [] 0 0 (by decide)) u87 87) u90 90),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3237,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R Z986 u81 81),(zp true [7,14,62] [] 0 0 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1578,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),Z1578,Z1578⟩,⟨bk109.1.2.2.1.1,(zp false [9,18,23] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z185,(zb 28 0 (by decide)),Z185,Z185⟩,⟨(R (R Z1094 u81 81) u87 87),(zp true [11,14,19] [] 0 0 (by decide)),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1781,(zp true [37,38,47] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,27,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z376 u6 6),(zb 53 0 (by decide)),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨Z1239,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1239,Z1239⟩,⟨Z1975,(zp false [20,57] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨(R (R Z2836 u87 87) u120 120),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R Z617 u80 80),(zp true [21,41] [32] 0 1 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1400,(zp true [19,26,47] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,18,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u124 Z3087 124),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 6 4 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1003,(zp true [7,21,47] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1594,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1594,Z1594⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [9,24,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 33 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u70 Z1127 70),(zp true [11,19,41] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1850,(zp false [6,23] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R u56 Z2647 56),(zp false [17,33,51] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(m.conC 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1306 u81 81),(R (R (zp true [14,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2025,(zp false [23,53] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨(R u56 Z2853 56),(zp false [20,39,63] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z750,(zp true [26,47] [32] 0 1 (by decide)),Z750,Z750⟩,⟨Z1427,(R (R (zp true [21,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1427,Z1427⟩,⟨bk43.2.1.1.1.1,(zp false [3,23,57] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u124 Z3104 124),(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 17 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1024,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z1024,Z1024⟩,⟨(R u16 Z1631 16),(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z300,(zb 38 2 (by decide)),Z300,Z300⟩,⟨Z1158,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z1158,Z1158⟩,⟨Z1877,(zp false [17,24] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.1.2.2,(zp false [18,23,30] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z512,(zp true [7,28] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1323,(zp true [14,26,62] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z2051,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2051,Z2051⟩,⟨bk113.2.2.2.2.1.2,(zp false [23,27,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z796 16),(zp true [35,38] [32] 0 1 (by decide)),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1473,(R (zp true [21,31,62] [] 0 0 (by decide)) u96 96),Z1473,Z1473⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,33,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u126 Z3189 126),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨Z163,(zb 22 2 (by decide)),Z163,Z163⟩,⟨Z1040,(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),Z1040,Z1040⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z348,(zb 47 1 (by decide)),Z348,Z348⟩,⟨(R u56 Z1205 56),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨bk45.1.1.2.2.2.1,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u126 Z2778 126),(zp false [20,23,30] [] 0 0 (by decide)),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u16 Z577 16),(zp true [14,26] [32] 0 1 (by decide)),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1381,(zp true [14,37,41] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨(R u56 Z2069 56),(zp false [3,6,17] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨bk43.2.2.2.2.2.1,(zp false [23,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z932 u81 81),(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1517 u94 94),(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u90 90),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [6,23,63] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨Z3252,(zp false [30,39,63] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 0 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z991,(zp true [7,19,26] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1582,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1582,Z1582⟩,⟨bk109.2.1.2.1.1,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z189,(zb 29 1 (by decide)),Z189,Z189⟩,⟨Z1099,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1099,Z1099⟩,⟨bk43.1.1.2.2.1.2,(zp false [3,18] [46] 0 1 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z385,(m.conC 3 (by decide)),Z385,Z385⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(zp true [14,19,38] [] 0 0 (by decide)),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨(R u70 Z1982 70),(zp false [23,27] [40] 1 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u56 Z2841 56),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [21,62] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1408,(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),Z1408,Z1408⟩,⟨Z2155,(zp false [3,18,63] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u124 Z3092 124),(zp false [24,30,39] [] 0 0 (by decide)),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 9 4 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1007,(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),Z1007,Z1007⟩,⟨Z1617,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1617,Z1617⟩,⟨Z2478,(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),Z2478,Z2478⟩⟩,⟨⟨(R u70 Z276 70),(zb 33 4 (by decide)),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1134,(zp true [11,21,26] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨Z1858,(zp false [9,17] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨Z2664,(zp false [17,39,57] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z459,(m.conC 6 (by decide)),Z459,Z459⟩,⟨Z1311,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1311,Z1311⟩,⟨Z2032,(zp false [23,63] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2857 56),(zp false [20,53,63] [] 0 0 (by decide)),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [28,41] [32] 0 1 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1437 u60 60),(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,27,39] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [27,39,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 18 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1028,(zp true [7,26,35] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨(R u16 Z1637 16),(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z320,(zb 41 0 (by decide)),Z320,Z320⟩,⟨Z1162,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),Z1162,Z1162⟩,⟨Z1881,(zp false [17,30] [46] 0 1 (by decide)),Z1881,Z1881⟩,⟨bk113.2.2.1.2.2.2,(zp false [18,23,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [7,47] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1327,(zp true [14,28,62] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨(R u56 Z2055 56),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2956,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z2956,Z2956⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [37,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1490,(zp true [21,35,47] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R u107 Z2241 107),(zp false [3,39,57] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z167,(zb 23 0 (by decide)),Z167,Z167⟩,⟨Z1057,(zp true [7,35,38] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z1754,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z1754,Z1754⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z352 u87 87),(m.conC 10 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1209,(zp true [11,35,38] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨bk109.1.1.2.1.2,(zp false [20,23] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u56 Z2790 56),(zp false [20,23,53] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z593,(zp true [14,38] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1387,(zp true [14,47,62] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2082,(zp false [3,6,63] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [23,39,63] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z941,(zp true [7,11,41] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1530,(R (zp true [22,26,35] [] 0 0 (by decide)) u87 87),Z1530,Z1530⟩,⟨(R u124 bk107.2.2.1.1.1 124),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨Z3263,(zp false [33,51,53] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u56 (zu 63 0 [55,47,31] (by decide)) 56),(zp false [51,53,54] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z962,(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),Z962,Z962⟩,⟨(R (R Z1545 u14 14) u62 62),(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨bk45.1.2.1.2.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z176,(zb 25 4 (by decide)),Z176,Z176⟩,⟨Z1068,(zp true [7,37,41] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1772,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1772,Z1772⟩,⟨bk113.1.2.2.1.2.2,(zp false [17,24,27] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z361 16),(zb 48 4 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1215,(zp true [11,37,41] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z1955,(zp false [20,30] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R u56 Z2797 56),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z607,(zp true [14,62] [32] 0 1 (by decide)),Z607,Z607⟩,⟨Z1392,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1392,Z1392⟩,⟨Z2093,(zp false [3,17,27] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨bk107.2.2.2.2.2.1,(zp false [23,53,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z35,(zb 3 0 (by decide)),Z35,Z35⟩,⟨Z996,(zp true [7,19,41] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1587,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1587,Z1587⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,23,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z194,(zb 30 3 (by decide)),Z194,Z194⟩,⟨Z1108,(zp true [11,14,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,39] [40] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u70 Z395 70),(zb 57 0 (by decide)),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨Z1258,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1258,Z1258⟩,⟨Z2003,(zp false [23,30] [46] 0 1 (by decide)),Z2003,Z2003⟩,⟨(R u56 Z2846 56),(zp false [20,30,63] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [25,31] [32] 0 1 (by decide)) u90 90) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1414,(zp true [19,35,47] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨Z2197,(zp false [3,20,51] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R u124 Z3097 124),(zp false [24,57,63] [] 0 0 (by decide)),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 14 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1017,(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),Z1017,Z1017⟩,⟨(R (R Z1623 u87 87) u96 96),(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zb 35 2 (by decide)),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1150,(zp true [11,21,41] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1867,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1867,Z1867⟩,⟨Z2681,(zp false [17,53,57] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z485 u14 14),(zb 62 5 (by decide)),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1316,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1316,Z1316⟩,⟨Z2043,(zp false [24,57] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨(R u56 Z2864 56),(zp false [23,24,57] [] 0 0 (by decide)),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u124 Z1459 124),(zp true [21,28,38] [] 0 0 (by decide)),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩⟩,⟨⟨⟨Z141,(zb 20 2 (by decide)),Z141,Z141⟩,⟨Z1033,(zp true [7,28,35] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨(R u16 Z1642 16),(zp true [28,35,62] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2522,(zp false [17,20,39] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z330,(zb 42 0 (by decide)),Z330,Z330⟩,⟨Z1167,(zp true [11,26,47] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1886,(zp false [17,53] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨Z2734,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,38] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1362,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1362,Z1362⟩,⟨Z2060,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),Z2060,Z2060⟩,⟨(R u126 (R u124 Z2973 124) 126),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z905,(zp true [47,62] [32] 0 1 (by decide)),Z905,Z905⟩,⟨Z1507,(zp true [21,41,47] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3234,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 (zu 63 1 [62,59,47] (by decide)) 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z983 u81 81) u87 87),(zp true [7,14,35] [] 0 0 (by decide)),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1575,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u96 96),Z1575,Z1575⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z181,(zb 26 5 (by decide)),Z181,Z181⟩,⟨(R (R Z1090 u81 81) u87 87),(zp true [7,41,47] [] 0 0 (by decide)),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1778,(zp true [35,37,47] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2574,(zp false [17,24,57] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R u16 Z371 16),(zb 51 4 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u56 Z1220 56),(zp true [11,47,62] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z1967 u6 6),(zp false [20,51] [40] 1 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2830,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R Z614 u80 80),(R (zp true [21,31] [16] 0 0 (by decide)) u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1397,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1397,Z1397⟩,⟨(R Z2100 u120 120),(zp false [3,17,51] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 Z3082 124),(zp false [24,27,53] [] 0 0 (by decide)),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 3 5 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1000,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),Z1000,Z1000⟩,⟨Z1591,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1591,Z1591⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [9,23,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 31 4 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1122,(zp true [11,19,26] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1837,(zp false [3,51] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨Z2626,(zp false [17,30,53] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 57 4 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R Z1302 u81 81) u90 90),(zp true [14,21,41] [] 0 0 (by decide)),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2020,(zp false [23,51] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2850 56),(zp false [20,39,51] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1419,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1419,Z1419⟩,⟨(R Z2204 u110 110),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u124 Z3101 124),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 17 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1021,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),Z1021,Z1021⟩,⟨(R u16 Z1628 16),(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2505 49),(zp false [9,39,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 37 3 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1154,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1154,Z1154⟩,⟨Z1874,(zp false [17,20] [46] 0 1 (by decide)),Z1874,Z1874⟩,⟨bk49.2.1.2.2.1,(zp false [18,23,24] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,21] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1320,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1320,Z1320⟩,⟨Z2048,(zp false [27,39] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨bk49.2.2.2.1.2.2,(zp false [23,27,39] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1468,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1468,Z1468⟩,⟨bk107.1.2.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z160,(zb 21 3 (by decide)),Z160,Z160⟩,⟨Z1037,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),Z1037,Z1037⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.1,(zp false [17,20,63] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z341,(zb 44 1 (by decide)),Z341,Z341⟩,⟨Z1201,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1201,Z1201⟩,⟨Z1890,(zp false [18,20] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R u126 Z2769 126),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z565,(zp true [14,21] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1374,(zp true [14,35,41] [] 0 0 (by decide)),Z1374,Z1374⟩,⟨(R u56 Z2065 56),(zp false [39,51] [40] 1 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u126 Z2989 126),(zp false [23,30,54] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z922,(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),Z922,Z922⟩,⟨(R Z1514 u94 94),(R (R (zp true [22,25,37] [] 0 0 (by decide)) u87 87) u90 90),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [6,23,30] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨Z3242,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 0 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R (R Z988 u81 81) u87 87),(zp true [7,19,21] [] 0 0 (by decide)),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1579,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1579,Z1579⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z186,(zb 28 1 (by decide)),Z186,Z186⟩,⟨Z1095,(zp true [11,14,21] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1782,(zp true [37,41,47] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,27,51] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u70 Z380 70),(zb 53 2 (by decide)),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R (R Z1248 u87 87) u96 96),(zp true [14,19,28] [] 0 0 (by decide)),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨(R u70 Z1976 70),(zp false [20,63] [40] 1 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R (R Z2837 u87 87) u120 120),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z618,(zp true [21,47] [16] 0 0 (by decide)),Z618,Z618⟩,⟨Z1401,(zp true [19,28,35] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u124 Z3089 124),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 7 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1004,(zp true [7,21,62] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨Z1610,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1610,Z1610⟩,⟨Z2435,(zp false [9,24,39] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 33 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1128,(zp true [11,19,47] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1851,(zp false [6,23] [46] 0 1 (by decide)),Z1851,Z1851⟩,⟨(R Z2652 u60 60),(zp false [17,33,53] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1308,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1308,Z1308⟩,⟨Z2026,(zp false [23,54] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨(R u56 Z2854 56),(zp false [20,51,53] [] 0 0 (by decide)),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z764,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z764,Z764⟩,⟨Z1430,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1430,Z1430⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,23,63] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3105,(R (zp false [27,29,63] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 18 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1025,(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),Z1025,Z1025⟩,⟨Z1632,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z1632,Z1632⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,18,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z304,(zb 38 3 (by decide)),Z304,Z304⟩,⟨Z1159,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1159,Z1159⟩,⟨Z1878,(zp false [17,24] [46] 0 1 (by decide)),Z1878,Z1878⟩,⟨bk113.2.2.1.1.2.1,(zp false [18,23,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1324,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1324,Z1324⟩,⟨(R u56 Z2052 56),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk113.2.2.2.2.2.2,(zp false [23,27,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z797 16),(zp true [35,47] [32] 0 1 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1487,(zp true [21,35,37] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u126 Z3195 126),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z164,(zb 22 3 (by decide)),Z164,Z164⟩,⟨Z1041,(R (zp true [7,31,47] [] 0 0 (by decide)) u96 96),Z1041,Z1041⟩,⟨Z1731,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.1,(zp false [17,23,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z349 u87 87),(zb 47 2 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1206,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z1206,Z1206⟩,⟨bk45.1.2.1.1.2.1,(zp false [18,39] [40] 1 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u126 Z2780 126),(zp false [20,23,33] [] 0 0 (by decide)),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z579,(zp true [14,28] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1382,(zp true [14,37,47] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2076,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2076,Z2076⟩,⟨bk43.2.2.1.2.2.1,(zp false [23,39,53] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(zp true [7,11,35] [] 0 0 (by decide)),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1520,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),Z1520,Z1520⟩,⟨bk107.2.1.2.2.1.2,(zp false [6,24,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3258,(zp false [33,39,53] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z992,(zp true [7,19,28] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1583,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1583,Z1583⟩,⟨(R (R u109 Z2328 109) u110 110),(zp false [9,20,39] [] 0 0 (by decide)),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨Z190,(zb 29 2 (by decide)),Z190,Z190⟩,⟨Z1100,(zp true [11,14,35] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1807,(zp false [3,20] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z386,(zb 55 0 (by decide)),Z386,Z386⟩,⟨(R (R (R Z1252 u87 87) u96 96) u120 120),(zp true [14,19,41] [] 0 0 (by decide)),(R (R (R Z1252 u87 87) u96 96) u120 120),(R (R (R Z1252 u87 87) u96 96) u120 120)⟩,⟨(R u70 Z1985 70),(zp false [23,27] [46] 0 1 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u56 Z2842 56),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [22,25] [32] 0 1 (by decide)) u87 87) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1409,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1409,Z1409⟩,⟨Z2175,(zp false [3,20,23] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u124 Z3093 124),(zp false [24,30,57] [] 0 0 (by decide)),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 11 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1008,(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),Z1008,Z1008⟩,⟨(R (R Z1619 u87 87) u96 96),(zp true [26,28,35] [] 0 0 (by decide)),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R (R Z2483 u80 80) u110 110),(zp false [9,27,39] [] 0 0 (by decide)),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 33 5 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u70 Z1137 70),(zp true [11,21,28] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1862,(zp false [9,20] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨(R u124 Z2668 124),(zp false [17,39,63] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z469,(zb 62 1 (by decide)),Z469,Z469⟩,⟨Z1312,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1312,Z1312⟩,⟨Z2034,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z2034,Z2034⟩,⟨(R u56 Z2858 56),(zp false [23,24,27] [] 0 0 (by decide)),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [28,47] [32] 0 1 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1439 u60 60),(zp true [21,26,37] [] 0 0 (by decide)),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2225 43),(zp false [3,27,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk45.2.2.1.2.2.1,(zp false [27,39,57] [] 0 0 (by decide)),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 18 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1029,(zp true [7,26,41] [] 0 0 (by decide)),Z1029,Z1029⟩,⟨Z1638,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Z1638,Z1638⟩,⟨bk113.1.2.1.1.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z321,(zb 41 1 (by decide)),Z321,Z321⟩,⟨Z1163,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1163,Z1163⟩,⟨Z1882,(zp false [17,39] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.2.1.2.2.1,(zp false [18,24,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1328,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1328,Z1328⟩,⟨Z2056,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2056,Z2056⟩,⟨Z2966,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z2966,Z2966⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [38,41] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1503,(zp true [21,37,38] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨Z2242,(zp false [3,39,63] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z172,(zb 23 1 (by decide)),Z172,Z172⟩,⟨Z1063,(zp true [7,35,41] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1755,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,23,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z353,(zb 47 5 (by decide)),Z353,Z353⟩,⟨(R u56 Z1210 56),(zp true [11,35,41] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨bk109.1.1.2.2.2.2,(zp false [20,24] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u56 Z2791 56),(zp false [20,23,54] [] 0 0 (by decide)),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z594,(zp true [14,41] [32] 0 1 (by decide)),Z594,Z594⟩,⟨Z1388,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Z1388,Z1388⟩,⟨Z2084,(zp false [3,9,39] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [23,51,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨Z957,(zp true [7,11,47] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R Z1540 u14 14),(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk45.1.2.2.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3264,(zp false [33,53,57] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (zl 63 0 [62,61,59,47,31] (by decide)) u60 60) u62 62),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z970,(zp true [7,14,26] [] 0 0 (by decide)),Z970,Z970⟩,⟨Z1572,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),Z1572,Z1572⟩,⟨bk45.1.2.1.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z177,(zb 26 0 (by decide)),Z177,Z177⟩,⟨Z1076,(zp true [7,37,47] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1773,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1773,Z1773⟩,⟨bk113.2.1.1.1.1,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u16 Z362 16),(zb 48 5 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u56 Z1216 56),(zp true [11,37,47] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1964,(zp false [20,33] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨Z2807,(zp false [20,24,39] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z611,(zp true [19,21] [32] 0 1 (by decide)),Z611,Z611⟩,⟨Z1393,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1393,Z1393⟩,⟨(R Z2096 u120 120),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨bk107.2.2.1.2.2.1,(zp false [23,53,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 3 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z997,(zp true [7,19,47] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1588,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96),Z1588,Z1588⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1110,(zp true [11,14,62] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z398,(zb 57 1 (by decide)),Z398,Z398⟩,⟨Z1267,(zp true [14,21,26] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2006,(zp false [23,33] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R u56 Z2847 56),(zp false [20,33,39] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1415,(zp true [19,37,47] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨Z2201,(zp false [3,20,53] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R u124 Z3098 124),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨Z88,(zb 14 4 (by decide)),Z88,Z88⟩,⟨Z1018,(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),Z1018,Z1018⟩,⟨(R Z1624 u87 87),(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨bk49.1.1.1.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(zb 35 3 (by decide)),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1151,(zp true [11,21,47] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1869,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),Z1869,Z1869⟩,⟨bk49.2.2.1.1.2.2,(zp false [17,53,63] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z486 78),(zb 63 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1317,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1317,Z1317⟩,⟨Z2044,(zp false [24,63] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨(R u56 Z2865 56),(zp false [23,24,63] [] 0 0 (by decide)),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u16 Z784 16),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1460 u90 90) u96 96),(zp true [21,28,47] [] 0 0 (by decide)),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z156,(zb 20 3 (by decide)),Z156,Z156⟩,⟨Z1034,(zp true [7,28,41] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨(R u16 Z1644 16),(zp true [28,37,47] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z331,(zb 42 2 (by decide)),Z331,Z331⟩,⟨Z1169,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z1169,Z1169⟩,⟨Z1887,(zp false [17,57] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R u56 Z2750 56),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1365,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1365,Z1365⟩,⟨(R u56 Z2061 56),(R (zp false [29,63] [46] 0 0 (by decide)) u94 94),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u126 Z2978 126),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z906,(zp true [7,11,14] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1509,(zp true [21,47,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,20,23] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3235,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u126 (R u124 (zu 63 1 [61,59,47] (by decide)) 124) 126),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R (R Z984 u81 81) u87 87),(zp true [7,14,41] [] 0 0 (by decide)),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1576,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z1576,Z1576⟩,⟨bk109.2.1.1.1.2,(zp false [9,17,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z182,(zb 27 1 (by decide)),Z182,Z182⟩,⟨(R (R Z1091 u81 81) u87 87),(zp true [7,41,62] [] 0 0 (by decide)),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1779,(zp true [35,38,47] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2575,(zp false [17,24,63] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z372,(zb 51 5 (by decide)),Z372,Z372⟩,⟨(R u56 Z1221 56),(zp true [14,19,21] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z1969 u6 6),(zp false [20,53] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2834 u120 120),(zp false [20,27,53] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z615,(R (zp true [21,31] [32] 0 0 (by decide)) u96 96),Z615,Z615⟩,⟨Z1398,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1398,Z1398⟩,⟨(R Z2101 u120 120),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 Z3083 124),(zp false [24,27,57] [] 0 0 (by decide)),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 6 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1001,(zp true [7,21,37] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1592,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),Z1592,Z1592⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [9,24,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 31 5 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u70 Z1124 70),(zp true [11,19,28] [] 0 0 (by decide)),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1840,(zp false [3,53] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨Z2628,(zp false [17,30,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z429,(m.conC 2 (by decide)),Z429,Z429⟩,⟨(R (R Z1304 u81 81) u90 90),(zp true [14,21,47] [] 0 0 (by decide)),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2021,(zp false [23,51] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2851 56),(zp false [20,39,53] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z724,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z724,Z724⟩,⟨Z1424,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1424,Z1424⟩,⟨(R Z2206 u110 110),(zp false [3,23,51] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u124 Z3102 124),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 17 3 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1022,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z1022,Z1022⟩,⟨Z1629,(zp true [26,35,47] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨bk113.1.1.1.2.1,(zp false [9,53,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 38 0 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1155,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z1155,Z1155⟩,⟨Z1875,(zp false [17,23] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨Z2705,(zp false [18,23,27] [] 0 0 (by decide)),Z2705,Z2705⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1321,(zp true [14,26,35] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2049,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2049,Z2049⟩,⟨bk49.2.2.2.1.1,(zp false [23,27,51] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z794 16),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1471,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1471,Z1471⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk109.2.2.1.2.1,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z161,(zb 22 0 (by decide)),Z161,Z161⟩,⟨Z1038,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z1038,Z1038⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,23,24] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z344,(m.conC 4 (by decide)),Z344,Z344⟩,⟨Z1202,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1202,Z1202⟩,⟨bk45.1.1.2.2.1,(zp false [18,23] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2770,(zp false [18,39,51] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z570 16),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1375,(zp true [14,35,47] [] 0 0 (by decide)),Z1375,Z1375⟩,⟨(R u56 Z2066 56),(zp false [39,54] [40] 1 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2999,(zp false [23,33,39] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(zp true [7,11,26] [] 0 0 (by decide)),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R Z1515 u94 94),(R (R (zp true [22,25,38] [] 0 0 (by decide)) u87 87) u90 90),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk107.2.1.2.1.1,(zp false [6,23,53] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3244,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z989,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),Z989,Z989⟩,⟨Z1580,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z1580,Z1580⟩,⟨bk109.1.2.1.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z187,(zb 28 5 (by decide)),Z187,Z187⟩,⟨Z1096,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),Z1096,Z1096⟩,⟨Z1784,(zp true [38,47,62] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.2.1.1.2.2.1,(zp false [17,27,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨(R u70 Z382 70),(zb 53 5 (by decide)),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R (R (R Z1249 u87 87) u96 96) u120 120),(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),(R (R (R Z1249 u87 87) u96 96) u120 120),(R (R (R Z1249 u87 87) u96 96) u120 120)⟩,⟨(R u70 Z1979 70),(zp false [20,63] [46] 0 1 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R (R Z2838 u87 87) u120 120),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [21,47] [32] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1404,(zp true [19,28,47] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,18,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u124 Z3090 124),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 8 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1005,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1005,Z1005⟩,⟨Z1611,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z1611,Z1611⟩,⟨(R u16 Z2455 16),(zp false [9,24,53] [] 0 0 (by decide)),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 33 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u70 Z1131 70),(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1853,(zp false [6,54] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨(R u124 Z2662 124),(zp false [17,39,51] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(m.conC 7 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1309,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1309,Z1309⟩,⟨Z2028,(zp false [23,57] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨(R u56 Z2855 56),(zp false [20,53,54] [] 0 0 (by decide)),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z767,(zp true [28,37] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1434,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1434,Z1434⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk45.2.2.2.2.2.2,(zp false [27,30,39] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 18 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1026,(zp true [7,26,28] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨(R u16 Z1633 16),(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z308,(zb 38 4 (by decide)),Z308,Z308⟩,⟨Z1160,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1160,Z1160⟩,⟨Z1879,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1879,Z1879⟩,⟨bk113.2.2.1.1.1,(zp false [18,23,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [7,38] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1325,(zp true [14,28,35] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2053,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2053,Z2053⟩,⟨Z2942,(zp false [23,27,63] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [37,38] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1488,(zp true [21,35,38] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨Z165,(zb 22 4 (by decide)),Z165,Z165⟩,⟨Z1042,(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),Z1042,Z1042⟩,⟨Z1742,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1742,Z1742⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,23,33] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z350 u87 87),(zb 47 3 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1207,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1207,Z1207⟩,⟨bk109.1.1.2.1.1,(zp false [18,51] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2783 u120 120),(zp false [20,23,39] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1383,(zp true [14,38,47] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2079,(zp false [3,6,39] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [23,39,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(zp true [7,11,37] [] 0 0 (by decide)),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1521,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1521,Z1521⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [6,24,63] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨Z3260,(zp false [33,39,54] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z993,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),Z993,Z993⟩,⟨Z1584,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),Z1584,Z1584⟩,⟨bk45.2.2.1.1.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z191,(zb 29 3 (by decide)),Z191,Z191⟩,⟨Z1102,(zp true [11,14,37] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,23] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z389,(zb 55 3 (by decide)),Z389,Z389⟩,⟨(R (R Z1253 u96 96) u120 120),(zp true [14,19,47] [] 0 0 (by decide)),(R (R Z1253 u96 96) u120 120),(R (R Z1253 u96 96) u120 120)⟩,⟨(R u70 Z1988 70),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u56 Z2843 56),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [22,31] [32] 0 0 (by decide)) u87 87) u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1410,(R (zp true [19,31,41] [] 0 0 (by decide)) u96 96),Z1410,Z1410⟩,⟨Z2176,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2176,Z2176⟩,⟨(R u124 Z3094 124),(zp false [24,30,63] [] 0 0 (by decide)),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 11 1 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1009,(R (zp true [7,22,38] [] 0 0 (by decide)) u87 87),Z1009,Z1009⟩,⟨(R (R Z1620 u87 87) u96 96),(zp true [26,28,47] [] 0 0 (by decide)),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R (R Z2484 u80 80) u110 110),(zp false [9,27,53] [] 0 0 (by decide)),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 34 4 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u70 Z1140 70),(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1863,(zp false [9,23] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨(R u124 Z2669 124),(zp false [17,51,53] [] 0 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z475,(zb 62 2 (by decide)),Z475,Z475⟩,⟨Z1313,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1313,Z1313⟩,⟨Z2035,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),Z2035,Z2035⟩,⟨(R u56 Z2859 56),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [28,62] [32] 0 1 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1447,(zp true [21,26,47] [] 0 0 (by decide)),Z1447,Z1447⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,27,63] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [27,39,63] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 19 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1030,(zp true [7,26,47] [] 0 0 (by decide)),Z1030,Z1030⟩,⟨(R u16 Z1639 16),(zp true [28,35,37] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z323,(zb 41 3 (by decide)),Z323,Z323⟩,⟨Z1164,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1164,Z1164⟩,⟨Z1883,(zp false [17,39] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1330,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1330,Z1330⟩,⟨(R u56 Z2057 56),(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z883,(zp true [38,47] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1504,(zp true [21,37,47] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,51,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z173,(zb 23 2 (by decide)),Z173,Z173⟩,⟨Z1064,(zp true [7,35,47] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1756,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1756,Z1756⟩,⟨bk113.1.2.1.2.2.1,(zp false [17,23,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z358 16),(zb 48 0 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u56 Z1211 56),(zp true [11,35,47] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨bk109.1.1.2.2.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2792 56),(zp false [20,23,57] [] 0 0 (by decide)),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z599,(zp true [14,47] [16] 0 0 (by decide)),Z599,Z599⟩,⟨Z1389,(zp true [19,21,47] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨Z2086,(zp false [3,17,18] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨bk107.2.2.2.1.1,(zp false [23,51,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z958,(zp true [7,11,62] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R Z1541 u62 62),(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk45.2.1.1.1.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u56 Z3272 56),(zp false [39,51,53] [] 0 0 (by decide)),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(R u126 (R u124 (zu 63 1 [62,61,59] (by decide)) 124) 126),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z971,(zp true [7,14,28] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1573,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),Z1573,Z1573⟩,⟨bk45.2.1.1.2.2.2,(zp false [9,17,27] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z178,(zb 26 1 (by decide)),Z178,Z178⟩,⟨Z1077,(zp true [7,38,41] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1774,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),Z1774,Z1774⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z363,(zb 51 1 (by decide)),Z363,Z363⟩,⟨(R u56 Z1217 56),(zp true [11,38,47] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R Z1965 u6 6),(zp false [20,39] [40] 1 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2813,(zp false [20,24,57] [] 0 0 (by decide)),Z2813,Z2813⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1394,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1394,Z1394⟩,⟨(R Z2098 u120 120),(zp false [3,17,33] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 Z3079 124),(zp false [23,54,63] [] 0 0 (by decide)),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 3 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z998,(zp true [7,21,26] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1589,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,23,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 31 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1113,(zp true [11,19,21] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨bk107.1.2.1.1.1,(zp false [3,39] [46] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z404 u80 80),(zb 57 2 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1293,(zp true [14,21,28] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2017,(zp false [23,39] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2848 56),(zp false [20,33,51] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1416,(zp true [19,38,62] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨(R Z2202 u110 110),(zp false [3,23,27] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u124 Z3099 124),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 17 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1019,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1019,Z1019⟩,⟨Z1626,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1626,Z1626⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u70 Z289 70),(zb 37 0 (by decide)),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1152,(zp true [11,21,62] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z1870,(zp false [17,18] [46] 0 1 (by decide)),Z1870,Z1870⟩,⟨bk49.2.1.2.2.2.2,(zp false [17,57,63] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z492 78),(zp true [7,11] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1318,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1318,Z1318⟩,⟨Z2046,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z2046,Z2046⟩,⟨(R u56 Z2866 56),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u16 Z785 16),(R (zp true [31,38] [32] 0 0 (by decide)) u96 96),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1466,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1466,Z1466⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z158,(zb 20 4 (by decide)),Z158,Z158⟩,⟨Z1035,(zp true [7,28,47] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨(R u16 Z1645 16),(zp true [28,38,47] [] 0 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.1.2.2.1.1,(zp false [17,20,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z333,(zb 42 4 (by decide)),Z333,Z333⟩,⟨Z1172,(zp true [11,28,35] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1888,(zp false [17,63] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R Z2759 u62 62),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,47] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1368,(zp true [14,35,37] [] 0 0 (by decide)),Z1368,Z1368⟩,⟨(R u56 Z2063 56),(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u126 (R u124 Z2983 124) 126),(zp false [23,30,39] [] 0 0 (by decide)),(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z907,(zp true [7,11,21] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1510,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90) u96 96),Z1510,Z1510⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3236,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R (R Z985 u81 81) u87 87),(zp true [7,14,47] [] 0 0 (by decide)),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1577,(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),Z1577,Z1577⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,17,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z184,(zb 27 3 (by decide)),Z184,Z184⟩,⟨(R Z1093 u81 81),(zp true [7,47,62] [] 0 0 (by decide)),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1780,(zp true [35,47,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z373 16),(zb 52 5 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1222,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1222,Z1222⟩,⟨(R u70 Z1973 70),(zp false [20,54] [40] 1 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R (R Z2835 u87 87) u120 120),(zp false [20,27,57] [] 0 0 (by decide)),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1399,(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),Z1399,Z1399⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,17,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u124 Z3085 124),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 6 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1002,(zp true [7,21,41] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨Z1593,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z1593,Z1593⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 11 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1125,(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),Z1125,Z1125⟩,⟨Z1849,(zp false [6,20] [40] 1 0 (by decide)),Z1849,Z1849⟩,⟨(R u56 Z2640 56),(zp false [17,33,39] [] 0 0 (by decide)),(R u56 Z2640 56),(R u56 Z2640 56)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 8 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R Z1305 u81 81) u90 90),(zp true [14,21,62] [] 0 0 (by decide)),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2022,(zp false [23,53] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨(R u56 Z2852 56),(zp false [20,39,57] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z732 16),(zp true [26,38] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1425,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1425,Z1425⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,23,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u124 Z3103 124),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 17 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1023,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z1023,Z1023⟩,⟨Z1630,(zp true [26,47,62] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R u70 Z296 70),(zb 38 1 (by decide)),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1156,(R (zp true [11,22,41] [] 0 0 (by decide)) u87 87),Z1156,Z1156⟩,⟨Z1876,(zp false [17,23] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1322,(zp true [14,26,47] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2050,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2050,Z2050⟩,⟨bk113.2.2.2.1.2.1,(zp false [23,27,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z795 16),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1472,(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),Z1472,Z1472⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,33,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u126 Z3186 126),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨Z162,(zb 22 1 (by decide)),Z162,Z162⟩,⟨Z1039,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z1039,Z1039⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,23,27] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z347 u87 87),(zb 47 0 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1203,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1203,Z1203⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u126 Z2777 126),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1377,(zp true [14,35,62] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨(R u56 Z2068 56),(zp false [39,63] [40] 1 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk43.2.2.1.2.2.2,(zp false [23,33,53] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(zp true [7,11,28] [] 0 0 (by decide)),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R Z1516 u94 94),(R (R (zp true [22,25,41] [] 0 0 (by decide)) u87 87) u90 90),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk107.2.1.2.2.2.1,(zp false [6,23,57] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3246,(zp false [30,39,51] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z990,(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),Z990,Z990⟩,⟨Z1581,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),Z1581,Z1581⟩,⟨bk109.1.2.1.1.2,(zp false [9,20,27] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z188,(zb 29 0 (by decide)),Z188,Z188⟩,⟨Z1097,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z1097,Z1097⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,17] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.1,(zp false [17,27,57] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u70 Z383 70),(zb 54 0 (by decide)),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R (R Z1250 u87 87) u120 120),(zp true [14,19,37] [] 0 0 (by decide)),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z1981,(zp false [23,24] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨(R Z2839 u87 87),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [21,47] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1407,(zp true [19,28,62] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,18,51] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R u124 Z3091 124),(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 9 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1006,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1006,Z1006⟩,⟨Z1614,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1614,Z1614⟩,⟨Z2456,(zp false [9,24,57] [] 0 0 (by decide)),Z2456,Z2456⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 33 3 (by decide)),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u70 Z1133 70),(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1856,(zp false [9,17] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨(R u124 Z2663 124),(zp false [17,39,53] [] 0 0 (by decide)),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z455,(zb 62 0 (by decide)),Z455,Z455⟩,⟨Z1310,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1310,Z1310⟩,⟨Z2029,(zp false [23,63] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R u56 Z2856 56),(zp false [20,53,57] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [28,38] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1435 u60 60),(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.2.1,(zp false [27,33,39] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 18 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1027,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z1027,Z1027⟩,⟨Z1636,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1636,Z1636⟩,⟨bk113.1.1.2.2.1,(zp false [17,18,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z310,(zb 38 5 (by decide)),Z310,Z310⟩,⟨Z1161,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1161,Z1161⟩,⟨Z1880,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1880,Z1880⟩,⟨bk113.2.2.2.1.1,(zp false [18,23,57] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [7,41] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1326,(zp true [14,28,47] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2054,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2054,Z2054⟩,⟨Z2946,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [37,41] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1489,(zp true [21,35,41] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,39,54] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z166,(zb 22 5 (by decide)),Z166,Z166⟩,⟨Z1044,(zp true [7,35,37] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1745,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1745,Z1745⟩,⟨bk113.1.2.2.1.1,(zp false [17,23,39] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z351 u87 87),(zb 47 4 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u56 Z1208 56),(zp true [11,35,37] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨bk109.1.1.2.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2787,(zp false [20,23,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z589,(zp true [14,37] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1385,(zp true [14,41,47] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2080,(zp false [3,6,57] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [23,39,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨Z936,(zp true [7,11,38] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1524,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),Z1524,Z1524⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3261,(zp false [33,39,63] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(m.conC 8 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z994,(zp true [7,19,35] [] 0 0 (by decide)),Z994,Z994⟩,⟨Z1585,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),Z1585,Z1585⟩,⟨bk45.2.2.1.1.1,(zp false [9,20,57] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z192,(zb 30 0 (by decide)),Z192,Z192⟩,⟨Z1104,(zp true [11,14,38] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨bk107.1.1.2.2.1.2,(zp false [3,23] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u70 Z391 70),(m.conC 9 (by decide)),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1254,(zp true [14,19,62] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z1990 u110 110),(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u56 Z2844 56),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1411,(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),Z1411,Z1411⟩,⟨Z2177,(zp false [3,20,33] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R u124 Z3095 124),(zp false [24,39,63] [] 0 0 (by decide)),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 11 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1014,(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),Z1014,Z1014⟩,⟨(R Z1621 u96 96),(zp true [26,28,62] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R (R Z2485 u80 80) u110 110),(zp false [9,27,57] [] 0 0 (by decide)),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zb 35 0 (by decide)),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R Z1143 u94 94),(zp true [11,21,37] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1864,(zp false [9,24] [40] 1 0 (by decide)),Z1864,Z1864⟩,⟨(R u124 Z2674 124),(zp false [17,51,54] [] 0 0 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z480 u14 14),(zb 62 3 (by decide)),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1314,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1314,Z1314⟩,⟨Z2038,(zp false [24,30] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨(R u56 Z2860 56),(zp false [23,24,39] [] 0 0 (by decide)),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z776,(R (zp true [31,35] [16] 0 0 (by decide)) u96 96),Z776,Z776⟩,⟨(R u124 Z1448 124),(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [27,53,57] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 20 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1031,(zp true [7,26,62] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1640,(zp true [28,35,41] [] 0 0 (by decide)),Z1640,Z1640⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,20,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z326,(zb 41 4 (by decide)),Z326,Z326⟩,⟨Z1165,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1165,Z1165⟩,⟨Z1884,(zp false [17,51] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨bk113.2.1.2.2.2.1,(zp false [18,27,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,28] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1360,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1360,Z1360⟩,⟨Z2058,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z2058,Z2058⟩,⟨(R Z2971 u62 62),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z894,(zp true [38,62] [32] 0 1 (by decide)),Z894,Z894⟩,⟨Z1505,(zp true [21,38,41] [] 0 0 (by decide)),Z1505,Z1505⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,17,23] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3211,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z174,(zb 25 0 (by decide)),Z174,Z174⟩,⟨Z1065,(zp true [7,35,62] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1768,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z1768,Z1768⟩,⟨bk113.1.2.2.2.2.1,(zp false [17,23,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z359,(zb 48 1 (by decide)),Z359,Z359⟩,⟨Z1212,(zp true [11,35,62] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z1939,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1939,Z1939⟩,⟨(R u56 Z2795 56),(zp false [20,23,63] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z605,(zp true [14,47] [32] 0 0 (by decide)),Z605,Z605⟩,⟨Z1390,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1390,Z1390⟩,⟨Z2088,(zp false [3,17,20] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨bk107.2.2.1.2.2.2,(zp false [23,51,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z959,(zp true [7,14,19] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R (R Z1543 u14 14) u62 62),(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R u56 Z3273 56),(zp false [39,51,54] [] 0 0 (by decide)),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
