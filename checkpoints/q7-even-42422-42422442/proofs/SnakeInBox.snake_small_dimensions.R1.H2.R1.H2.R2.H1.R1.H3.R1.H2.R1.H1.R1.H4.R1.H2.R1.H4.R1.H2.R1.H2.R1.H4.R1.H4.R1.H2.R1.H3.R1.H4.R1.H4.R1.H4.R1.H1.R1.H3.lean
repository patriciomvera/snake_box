import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1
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
private def s15546 : Store4 := (node (node (node (node (node (lf 57349) (lf 93696104730989123407757334) (lf 1925227) (lf 3441021)) (node (lf 113811198697611) (lf 7969930299079227113608) (lf 9445818463007429755056) (lf 10201169944)) (node (lf 1466531) (lf 1745107) (lf 70926889590881) (lf 131954818023496)) (node (lf 34637770743847) (lf 778319) (lf 3408201) (lf 1062946276330831892))) (node (node (lf 1597579) (lf 2039993) (lf 68726792429613) (lf 548908)) (node (lf 3422724115) (lf 12249124497688531386436) (lf 1117027414004498644) (lf 123155906297886)) (node (lf 15503646887) (lf 103367511432038938879508502) (lf 3514795) (lf 136353669906516)) (node (lf 105015240155279) (lf 1892581) (lf 3391829) (lf 9003074047650059616292))) (node (node (lf 9731907717) (lf 12819292335) (lf 132507192090831) (lf 15033172035)) (node (lf 12282159239) (lf 44535523156041) (lf 113643749955258445950943288) (lf 16643981356)) (node (lf 1044936280432230564) (lf 8120967257) (lf 3227943) (lf 936823494652624904)) (node (lf 26941189365777) (lf 7852564517) (lf 3490145) (lf 8781695107665167712298))) (node (node (lf 1187973) (lf 1026937276495052932) (lf 111225898279995991999184976) (lf 9664151568)) (node (lf 86441664369572064459407374) (lf 62127843385361) (lf 114852675792889672658419804) (lf 123157516910646)) (node (lf 26941055131685) (lf 1007709) (lf 3162419) (lf 7674701293364533772296)) (node (lf 12282388627) (lf 1908841) (lf 3482023) (lf 9445795929609149972560)))) (node (node (node (lf 548875) (lf 9076653869361651826838) (lf 16846266603) (lf 3383707)) (node (lf 7600842263877932630150) (lf 8560262142083443753096) (lf 9224480056519836713138) (lf 131951596797976)) (node (lf 1315106069256880132) (lf 1744981) (lf 17249018097) (lf 14227767372)) (node (lf 34637770711055) (lf 106390194929471084095537232) (lf 3375437) (lf 1062963868517138452))) (node (node (lf 1122437) (lf 11584834533905444192282) (lf 16108069098) (lf 1335354)) (node (lf 1243006692703223812) (lf 1695823) (lf 2040055) (lf 11677319212)) (node (lf 12416508069) (lf 1777815) (lf 3359007) (lf 15033401440)) (node (lf 131403384971431) (lf 1925351) (lf 3359063) (lf 8707800042780114944038))) (node (node (lf 110511187435657) (lf 565315) (lf 132507191861423) (lf 16643981347)) (node (lf 3825410057) (lf 53331750412361) (lf 141303956283625) (lf 109962840309806)) (node (lf 1400875) (lf 8120901657) (lf 3195179) (lf 6494019600652427411464)) (node (lf 1369121227842879504) (lf 16443613413) (lf 3309923) (lf 8707691961886615994416))) (node (node (lf 43432789811215) (lf 13893181639) (lf 141303419363565) (lf 116557896908816)) (node (lf 104464276177038) (lf 114912858284177) (lf 14020088513050675347548) (lf 13422362682)) (node (lf 11068532859376786292772) (lf 614427) (lf 3359031) (lf 8781587002582412951560)) (node (lf 1466533) (lf 13282196222757368004680) (lf 3252619) (lf 1466533)))) (node (node (node (lf 1335429) (lf 171531867463734) (lf 16040943819) (lf 10200834072)) (node (lf 10035389090457605750792) (lf 13893197963) (lf 68727597867109) (lf 10603560990)) (node (lf 30239724199943) (lf 102762974726248130400632852) (lf 141303889133792) (lf 1015884)) (node (lf 91277957943850287122169894) (lf 17181712592) (lf 3490125) (lf 6789167521225479897124))) (node (node (lf 2617368583) (lf 1564735) (lf 62129856929871) (lf 1335372)) (node (lf 10268893331) (lf 100949364644900102929432590) (lf 2023655) (lf 1080963973643681836)) (node (lf 15637815463) (lf 2023575) (lf 3490079) (lf 927851479636213832)) (node (lf 105015105872015) (lf 1925315) (lf 3359067) (lf 7674638261661448142890))) (node (node (lf 1138699) (lf 1613893) (lf 16040911023) (lf 1335420)) (node (lf 118759605084310) (lf 53331750395977) (lf 9187586568371679461560) (lf 131953073193006)) (node (lf 90068884478223274941366282) (lf 14564368537) (lf 3391789) (lf 8707628889501600137224)) (node (lf 132503030849681) (lf 1892455) (lf 3228009) (lf 9445795912016963928112))) (node (node (lf 113809185431691) (lf 57729796874311) (lf 132507057856689) (lf 9664692240)) (node (lf 6509764625) (lf 132506252353737) (lf 17248936127) (lf 15033172026)) (node (lf 34637904994347) (lf 16778936522) (lf 3277113) (lf 765702099425329172)) (node (lf 2007205) (lf 16712016103) (lf 3449251) (lf 2007205)))) (node (node (node (lf 1335431) (lf 12416639129) (lf 9224444023324234301610) (lf 10940039198)) (node (lf 114908697059465) (lf 59928551710789) (lf 16712114419) (lf 109961766567966)) (node (lf 10847144912192639614982) (lf 134154714497220) (lf 3219847) (lf 136353267253326)) (node (lf 131403519221931) (lf 876647) (lf 3440975) (lf 7010555471708161441828))) (node (node (lf 1122313) (lf 34638307647519) (lf 62129856700463) (lf 14228414548)) (node (lf 10671546515) (lf 1071971074416656526) (lf 70926621122617) (lf 13825065004)) (node (lf 15637815461) (lf 5973385289) (lf 3227941) (lf 1153025966802100286)) (node (lf 8781505959783715651750) (lf 1876069) (lf 3375457) (lf 9445561721537805353002))) (node (node (lf 1663115) (lf 1026937276696404162) (lf 62129856946225) (lf 9664036880)) (node (lf 3959676955) (lf 53331750395921) (lf 8389615675) (lf 109963377180726)) (node (lf 128654538793122) (lf 16711885001) (lf 3359023) (lf 8707655911099364409352)) (node (lf 63225878470707) (lf 16040927463) (lf 3375473) (lf 8707800055974254477374))) (node (node (lf 113810124972175) (lf 99135754527527676485861384) (lf 9445818464107210014928) (lf 95667712540696)) (node (lf 352291) (lf 1080978823360086160) (lf 140753999085758) (lf 13422395464)) (node (lf 26941189316623) (lf 6241820749) (lf 3522875) (lf 828755793682972692)) (node (lf 31339772796967) (lf 16712081641) (lf 3219847) (lf 31339772796967))))) (node (node (node (node (lf 155653) (lf 105015642841255) (lf 7315742763) (lf 3473789)) (node (lf 96217938911367) (lf 8560226109437932765320) (lf 1990771) (lf 113259898847256)) (node (lf 1351717) (lf 1728707) (lf 70926889525345) (lf 136352864600136)) (node (lf 25841409253391) (lf 778271) (lf 3424585) (lf 936849882931986452))) (node (node (lf 7158066364012550996100) (lf 16711622809) (lf 68726792233005) (lf 1597484)) (node (lf 115460667523219) (lf 12249124504285802504266) (lf 2023543) (lf 131951999451166)) (node (lf 15503515783) (lf 1777875) (lf 3522833) (lf 14228095060)) (node (lf 131404458762415) (lf 1925349) (lf 3424597) (lf 6494019617145101828134))) (node (node (lf 10268778629) (lf 12819292319) (lf 16175194343) (lf 15033983072)) (node (lf 1253401) (lf 53331750412365) (lf 113643749955258445950812216) (lf 1015852)) (node (lf 1044931881714614408) (lf 6510288921) (lf 3260711) (lf 1062924286098046984)) (node (lf 62125695688749) (lf 6778560549) (lf 3514795) (lf 9445777894319919530026))) (node (node (lf 9664807044) (lf 1630279) (lf 111225898279995991998988336) (lf 109960827043856)) (node (lf 10671538318) (lf 62128917192721) (lf 14020102025499227619436) (lf 131953610063926)) (node (lf 59926672416811) (lf 778267) (lf 3195187) (lf 7674728314962298044424)) (node (lf 16308953267) (lf 62129454243913) (lf 3506545) (lf 16308953267)))) (node (node (node (lf 77978150488493595035746308) (lf 1515577) (lf 15906726091) (lf 3244417)) (node (lf 1187857) (lf 1663051) (lf 2007157) (lf 136349643374616)) (node (lf 10773348923200854310916) (lf 64327135043605) (lf 17249018081) (lf 15033172044)) (node (lf 61027123585063) (lf 140752589619408) (lf 3391821) (lf 1153035862406725652))) (node (node (lf 13221568645) (lf 11585104751532957909034) (lf 15906717924) (lf 1597498)) (node (lf 2080579607) (lf 100949364644900102929465414) (lf 16712130743) (lf 1080959575597105196)) (node (lf 15637733541) (lf 1728663) (lf 3408159) (lf 136355548954736)) (node (lf 105015105904783) (lf 1990887) (lf 3408215) (lf 8781695105466144456742))) (node (node (lf 13490069641) (lf 1614019) (lf 16040943823) (lf 16644333688)) (node (lf 101715094462601) (lf 62127843434569) (lf 141303956283577) (lf 11677564974)) (node (lf 32438747504683) (lf 15101272277) (lf 3244331) (lf 6789167505832317108232)) (node (lf 1369155862660497452) (lf 15906676901) (lf 3342691) (lf 8707718983484380266544))) (node (node (lf 43433863553039) (lf 15503794375) (lf 132507192107217) (lf 123154966773776)) (node (lf 2080579601) (lf 132506252353743) (lf 14020102025498824900700) (lf 622650)) (node (lf 1351139265060642858) (lf 1007643) (lf 3506487) (lf 9002947931467330224136)) (node (lf 2007219) (lf 13282196226605860044872) (lf 3375481) (lf 2007219)))) (node (node (node (lf 1597573) (lf 1405189058262908952) (lf 16040943787) (lf 10939990040)) (node (lf 9731956873) (lf 15772246155) (lf 68727597867093) (lf 95668115193886)) (node (lf 10846928735012479320070) (lf 1098997070630109380) (lf 3162371) (lf 116562057658446)) (node (lf 97318524510375) (lf 140752589619408) (lf 3539277) (lf 7010528450110397169700))) (node (node (lf 9597689991) (lf 34638576148527) (lf 62129856929839) (lf 1597516)) (node (lf 10671562903) (lf 131405666967755) (lf 2023607) (lf 475180)) (node (lf 15637733513) (lf 1108004269683425430) (lf 3244321) (lf 950373879711924232)) (node (lf 131404458746023) (lf 1990851) (lf 3391835) (lf 9002803834970951778346))) (node (node (lf 2885804043) (lf 46734412161093) (lf 16040714415) (lf 1597564)) (node (lf 972878684850667656) (lf 62127843418185) (lf 9445854497302006923448) (lf 136351119769646)) (node (lf 90068884532267569981440010) (lf 15101272265) (lf 3457325) (lf 9002776794681489833992)) (node (lf 16174686353) (lf 7449944167) (lf 3162479) (lf 7674728341350577111096))) (node (node (lf 87420906365063) (lf 99135754527527676485877828) (lf 141303419347153) (lf 86871619387416)) (node (lf 158331687862288) (lf 123709085524113) (lf 140754267586798) (lf 16107044922)) (node (lf 26941189349391) (lf 6510321749) (lf 3359035) (lf 792723697592205332)) (node (lf 134152768077988) (lf 136905372803301) (lf 3473785) (lf 134152768077988)))) (node (node (node (lf 1597575) (lf 16711622839) (lf 68727060930637) (lf 13087522846)) (node (lf 14026940553) (lf 59928820162629) (lf 16712114405) (lf 10603823134)) (node (lf 88859811120685952352403462) (lf 974937) (lf 3252619) (lf 13825441870)) (node (lf 105015240155303) (lf 942183) (lf 3457359) (lf 9002803831672416895012))) (node (node (lf 40133852274697) (lf 11732412989545260630046) (lf 13503521126143666995278) (lf 14228676692)) (node (lf 12282159251) (lf 1071971074416623758) (lf 66528306077753) (lf 14227767340)) (node (lf 15637717129) (lf 8120901717) (lf 3260709) (lf 1071984262045827155)) (node (lf 8781442908838841073806) (lf 7852597349) (lf 3408225) (lf 8707718980185845383210))) (node (node (lf 11476787339) (lf 954873085387358340) (lf 62129856913457) (lf 95667175669776)) (node (lf 3959644179) (lf 62127843418129) (lf 2056435) (lf 12214435894)) (node (lf 1053937981793255562) (lf 14564270233) (lf 3178801) (lf 7674647250169005228040)) (node (lf 11289920815357227327522) (lf 15638257831) (lf 3408241) (lf 8707800059272789360708))) (node (node (lf 113811198713999) (lf 114912455598217) (lf 9445818464107210014896) (lf 100065759117336)) (node (lf 1351843) (lf 8855446076609906933904) (lf 137455464202430) (lf 113263120072776)) (node (lf 61026184060967) (lf 8389369941) (lf 3162431) (lf 936842186350477332)) (node (lf 65424767508531) (lf 16175145161) (lf 3375485) (lf 65424767508531))))) (node (node (node (node (lf 548869) (lf 7010591510958326464662) (lf 7449960491) (lf 3506557)) (node (lf 113811198828687) (lf 8560262138234951729288) (lf 7852679219) (lf 116558433779736)) (node (lf 1315075282931302404) (lf 1990867) (lf 70926621089889) (lf 13422788680)) (node (lf 61026049810471) (lf 1843297) (lf 3457353) (lf 1062950674377408532))) (node (node (lf 2483200005) (lf 16711622809) (lf 131957302051044) (lf 13087653934)) (node (lf 46730922074131) (lf 12249124504285601153092) (lf 8121147507) (lf 136350046027806)) (node (lf 8486322024707295297670) (lf 1777863) (lf 3178773) (lf 131956428636256)) (node (lf 131403519221903) (lf 1990885) (lf 3473749) (lf 7010528451209908797478))) (node (node (lf 13490004101) (lf 12819226783) (lf 16175194319) (lf 16107462768)) (node (lf 1677893641) (lf 62127843434573) (lf 113643749955258445145505848) (lf 100067235512366)) (node (lf 1044936279761125512) (lf 8120901705) (lf 3326247) (lf 7674584199774221926408)) (node (lf 62125695688721) (lf 15906709733) (lf 3162467) (lf 9003074050948594499626))) (node (node (lf 1171471) (lf 5302198343) (lf 111225898279994892218925104) (lf 9664299024)) (node (lf 12751986838) (lf 123709085573321) (lf 14020102025499227619420) (lf 12214829110)) (node (lf 59926403964965) (lf 680011) (lf 3227955) (lf 8560226073697495678984)) (node (lf 1089971177395601554) (lf 66528037642313) (lf 3178869) (lf 1089971177395601554)))) (node (node (node (lf 1106053) (lf 66524279136281) (lf 15906726059) (lf 10939924496)) (node (lf 3288473615) (lf 5302231115) (lf 68727597867123) (lf 10201563160)) (node (lf 1876133) (lf 102762974726248130400632900) (lf 17248952545) (lf 16107044940)) (node (lf 61026049777679) (lf 15101264080) (lf 3440973) (lf 1099008059235991572))) (node (node (lf 1613957) (lf 11585104751532957909018) (lf 16108069092) (lf 13423108168)) (node (lf 3691192343) (lf 100948774286038799349235726) (lf 2023667) (lf 1116988373152940076)) (node (lf 12416589991) (lf 2023623) (lf 3440927) (lf 16107143280)) (node (lf 131404458746027) (lf 1892547) (lf 3424599) (lf 6789194546121779052586))) (node (node (lf 13490135177) (lf 1630403) (lf 16040943791) (lf 16643981379)) (node (lf 101165338640520) (lf 62128917192783) (lf 9445854497302812360888) (lf 116559910174766)) (node (lf 58827831877675) (lf 14564368585) (lf 3260715) (lf 7674611221371986198536)) (node (lf 11879702673) (lf 16443547845) (lf 3178857) (lf 8707746005082144538672))) (node (node (lf 43433863667727) (lf 1646665) (lf 132507192107185) (lf 131951059927056)) (node (lf 6509813785) (lf 123709085573265) (lf 17249034479) (lf 13825065018)) (node (lf 1433647) (lf 104576584825608356753915930) (lf 3178809) (lf 9445669789237164769288)) (node (lf 1515685) (lf 13282196226605860028488) (lf 3408249) (lf 1515685)))) (node (node (node (lf 1138823) (lf 171531867463704) (lf 16846250155) (lf 10201096216)) (node (lf 11879456911) (lf 1053955576127045770) (lf 68727329300565) (lf 100066161770526)) (node (lf 10847144912193109418018) (lf 118761551708356) (lf 3187075) (lf 123159127523406)) (node (lf 105015240155307) (lf 843877) (lf 3359055) (lf 9002776810074652622884))) (node (node (lf 11208302727) (lf 34638576148511) (lf 62129856897103) (lf 13825761358)) (node (lf 10268893319) (lf 1071971074416656582) (lf 2039929) (lf 13422362668)) (node (lf 12416589989) (lf 1777753) (lf 3178789) (lf 140746078969876)) (node (lf 131403384938639) (lf 1597603) (lf 3490139) (lf 9445525692740786323498))) (node (node (lf 1171595) (lf 55530505183301) (lf 8855513644349823500462) (lf 83572547584016)) (node (lf 972878684850667656) (lf 44535388905489) (lf 9445854496202495295672) (lf 11677958190)) (node (lf 129204361715851) (lf 16711950553) (lf 3506477) (lf 9445498652451324379144)) (node (lf 131953275027600) (lf 7047274535) (lf 3244399) (lf 9445615772429915291704))) (node (node (lf 113809185431687) (lf 99135164195684672269221896) (lf 141303419347121) (lf 783709901133545496)) (node (lf 303139) (lf 132505178546321) (lf 140754267586750) (lf 16643981370)) (node (lf 61026184060971) (lf 6510321741) (lf 3391803) (lf 1062939679260966932)) (node (lf 1499191) (lf 16712016101) (lf 3506553) (lf 1499191)))) (node (node (node (lf 1204363) (lf 12416639129) (lf 68727060930605) (lf 360483)) (node (lf 114910844559497) (lf 100344827939109294114947140) (lf 16712114389) (lf 113260301500446)) (node (lf 12282355879) (lf 974931) (lf 3293443) (lf 123159530176596)) (node (lf 97318524477583) (lf 876611) (lf 3490127) (lf 8707691955289546227748))) (node (node (lf 110510650499207) (lf 1432179319744348190) (lf 13503521126143666995246) (lf 15033172003)) (node (lf 10671546503) (lf 1071970524325265550) (lf 70926621024313) (lf 15033172012)) (node (lf 12416589961) (lf 5973385241) (lf 3162407) (lf 7674485120582419595272)) (node (lf 8781505959783715651726) (lf 7047258149) (lf 3440993) (lf 8781505956480817807402))) (node (node (lf 13624500363) (lf 1026930679425286276) (lf 62129722695729) (lf 100065222246416)) (node (lf 3959644171) (lf 62128917192777) (lf 2056427) (lf 113261912113206)) (node (lf 128654337392778) (lf 16711884953) (lf 3211569) (lf 7674674271766769500168)) (node (lf 11289920813158002606098) (lf 16040911015) (lf 3441009) (lf 9002947964452679057476))) (node (node (lf 96217938911371) (lf 128106595131529) (lf 8892402629997261095088) (lf 10201022488)) (node (lf 1368227) (lf 1080987069898621072) (lf 2105473) (lf 116561655005256)) (node (lf 61027123601455) (lf 8389369933) (lf 3547567) (lf 1062942977795899412)) (node (lf 34638441930791) (lf 16712016073) (lf 3391869) (lf 34638441930791))))) (node (node (node (node (lf 90119) (lf 9076653869361651925158) (lf 16040960235) (lf 3539325)) (node (lf 6420178585566483398790) (lf 8560262142083443769480) (lf 16443662515) (lf 123155503644696)) (node (lf 1315106069726666786) (lf 1728659) (lf 1729453183464243296) (lf 13825065036)) (node (lf 61026049810447) (lf 8657838161) (lf 3490121) (lf 936856480001851412))) (node (node (lf 4630683653) (lf 34638576115755) (lf 131957302051044) (lf 13087719478)) (node (lf 46730922074117) (lf 12249124504285802504260) (lf 8121147447) (lf 10604216350)) (node (lf 11879637157) (lf 2023641) (lf 3227925) (lf 136354475212896)) (node (lf 105015105904807) (lf 1876163) (lf 3490133) (lf 7231889380094826070054))) (node (node (lf 10268844169) (lf 105015575691422) (lf 16175194287) (lf 16107724912)) (node (lf 3825410069) (lf 44535523155985) (lf 113643749955257345633878072) (lf 11677417518)) (node (lf 1044936280432214152) (lf 5973286937) (lf 3162411) (lf 7674593206973476683784)) (node (lf 62125695672337) (lf 15638241477) (lf 3195235) (lf 9445795908718429044778))) (node (node (lf 25840603766799) (lf 4899528711) (lf 132507192107241) (lf 113259361976336)) (node (lf 12751986830) (lf 132505178595529) (lf 14020102025499227553884) (lf 927841584031563830)) (node (lf 59926672416805) (lf 1007691) (lf 3277107) (lf 8707800026287440527368)) (node (lf 1515699) (lf 13282196226605860044900) (lf 3277173) (lf 1515699)))) (node (node (node (lf 1138821) (lf 171527639580696) (lf 16846282987) (lf 13087408144)) (node (lf 5435957263) (lf 15772278987) (lf 68727329415253) (lf 7822320290746845429784)) (node (lf 1368103) (lf 102762089264516544363790356) (lf 141303956250849) (lf 16643981388)) (node (lf 91276186993368266130636814) (lf 17181712600) (lf 3457357) (lf 6272640672762163413028))) (node (node (lf 13221798021) (lf 11585104751532957843482) (lf 1957999) (lf 13423370312)) (node (lf 3691241495) (lf 100949364644900102929465358) (lf 16577880247) (lf 12214255660)) (node (lf 11879637129) (lf 1630359) (lf 3473695) (lf 16644014200)) (node (lf 131403384971407) (lf 1990891) (lf 3490135) (lf 7010555475006696325162))) (node (node (lf 7379382255801213173892) (lf 1663171) (lf 16040911055) (lf 16644595832)) (node (lf 118757524684936) (lf 53331750412305) (lf 9445854497302812229816) (lf 123156980039726)) (node (lf 90068884532267570048622626) (lf 16711885013) (lf 3375405) (lf 8560054936911655288840)) (node (lf 16174686383) (lf 15369543845) (lf 3211625) (lf 9003074054247129382960))) (node (node (lf 87420906365067) (lf 57729259987013) (lf 132507192074417) (lf 136349106503696)) (node (lf 6509813777) (lf 132505178595473) (lf 17249034431) (lf 14227767354)) (node (lf 26941189349415) (lf 2056395) (lf 3211577) (lf 9003074032256896827400)) (node (lf 2007225) (lf 136905372803303) (lf 3424633) (lf 2007225)))) (node (node (node (lf 1204359) (lf 1515703) (lf 15772246187) (lf 13087473688)) (node (lf 14026940559) (lf 44535388921925) (lf 13724918087124272316500) (lf 10603675678)) (node (lf 10847144907794593103878) (lf 134154915848402) (lf 3195139) (lf 131955220676686)) (node (lf 97318524510351) (lf 876645) (lf 3408207) (lf 6789194542823244169252))) (node (node (lf 11208351879) (lf 34638576082975) (lf 62129856897071) (lf 13826023502)) (node (lf 12282175639) (lf 936862535504150670) (lf 70926621122665) (lf 622636)) (node (lf 11879620745) (lf 6510288981) (lf 3195173) (lf 1062953972912513086)) (node (lf 131404458745999) (lf 8929278100447367282850) (lf 3318163) (lf 8707691958588081111082))) (node (node (lf 1400971) (lf 117111478853765) (lf 1974385) (lf 86871082516496)) (node (lf 118759605084296) (lf 62128917192781) (lf 2056315) (lf 12214288438)) (node (lf 95668988559498) (lf 15101272217) (lf 3522861) (lf 7674638242969750470664)) (node (lf 1466419) (lf 7449927719) (lf 3285391) (lf 8707800052675719594040))) (node (node (lf 96217938927759) (lf 99135754527527676485877768) (lf 132507057660081) (lf 10200907800)) (node (lf 319523) (lf 132506252353681) (lf 140754267521214) (lf 1015866)) (node (lf 34637904994343) (lf 8389402717) (lf 3506491) (lf 792726996127137812)) (node (lf 34638441930803) (lf 136905372803273) (lf 3187075) (lf 34638441930803)))) (node (node (node (lf 1335435) (lf 1515673) (lf 62129722466349) (lf 1335340)) (node (lf 936845489248256136) (lf 12249052440094493458500) (lf 16443547861) (lf 116558836432926)) (node (lf 15503581351) (lf 974919) (lf 3350935) (lf 131955623329876)) (node (lf 131403519221927) (lf 106994141370981130044981282) (lf 3375445) (lf 8707718976887310499876))) (node (node (lf 10268778631) (lf 105015642808479) (lf 16175194347) (lf 15033720928)) (node (lf 12282224791) (lf 1712209) (lf 113643749955258445950943320) (lf 16107044908)) (node (lf 828759099600830600) (lf 6510288969) (lf 3211559) (lf 765686706262409224)) (node (lf 1450033) (lf 7315693605) (lf 3473761) (lf 8707746001783609655338))) (node (node (lf 1187979) (lf 8412670170696942895236) (lf 70926084153393) (lf 7379517363785671557136)) (node (lf 1302559) (lf 53331750363153) (lf 70926889558125) (lf 116560447045686)) (node (lf 1053937981793255562) (lf 761931) (lf 3326257) (lf 8707691939896383438856)) (node (lf 11289920815357025861650) (lf 9076870068535266164902) (lf 3457393) (lf 9003074071839315427408))) (node (node (lf 113810124955787) (lf 8560262142083443769540) (lf 9445818464106941382832) (lf 109961363914776)) (node (lf 1400995) (lf 696403) (lf 70926889590897) (lf 123158724870216)) (node (lf 61026184060943) (lf 794719) (lf 3375433) (lf 1153014971685486612)) (node (lf 34638307680295) (lf 9150666052579048063176) (lf 3416479) (lf 34638307680295))))))
set_option maxRecDepth 524288 in
private def p15546 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17a429c83ba830b040400083cf0e9a079c0db80370e8e06143f180cd0ce906de0008101079e1d3404a81d508ae1014004874501ea022415483e90ece0efc08385350bee174c0db8747040610ec1e8812487d3079c3ae847508e21db43b284bd0d8207ac0c543cf80ae105a10ac00d00c50076080801c82eb05d429e40f989520cca000c761000200243a28765077a03e429b85f90ade079c3ae81eb0ed612ec108c7e30429060623a842881f300243a280f501f20422000c1e70eba0404004874502621d1c0fe8181000208421ddc0090e8a03d40f5876b0e820f040128108872b00dc092400181ea15b42b885f70bae14f429d811502260e540008108875f079c3ae84bb03d61daa1d5c405036d0e8e3b4873d03d310140c3805302a10416004874501ea041209cc73d022f00c40c180f50746045c1ca8399020e04e40f443a381ea14f429f85f70bf214d42a48107072e07a2082c127020908460f3845d0eb907a6029818302a106de0c283d7036d06261ac83fd09a105f60c981950e8e20543b041758bee14d408441738732046a09cc1390a69035e18580d682df152c2f48539020d053e08083a9075e049400b81e4805f04040b6802f003b005400e812507560792017c16d0202053c0928017006e079439e83af02e600ba0a7c16d07520f740af876902ea1d3209ac10100121d140b081670e9a04ae3b3812980ae2002093c0090e8a03e6012874081af1d8c016880c805f057c3a6400980120e6406b8127005e05f40fa813507761d6a017c16f01ae1d3400484050ed2100c3b3839902561d94094875d0746049c3ab81e903e21d6c3b583bb097607dc3b081b308161aac356846903150026004839b072a05bc095876502521d7406b874d01f2049c3ab81e903e21d6c3a0876b014212ec0a7817102fa1d840fa818903ba158428a85cd0bca00bc1f5414f82de04a43ae812b0eca07c43b584bb03d21d6c00483d30ed20e8c0a7876103661aa20c5c4cd064e13520a7c16f02521d7406b874d01f20e8c0c581f7029e08441e78546801307a43ad800902fa07d41ddc0d70e9a03e40f887410ed60284242880b07d100260f4875b02de04ac3b280d70e9a03e41d181f10e821dac24283bb07d214542a385c502a200241cf43e982de04a43ae812b0eca12ec1dd85cd0bca0fa4017c49704da00ba0fcc5e90ba105f60b780d70e9a049c3ab80fb02f906260b780d70e9a049c3ab81750ed204ac205876482fb05d40b987690e7a0f7401b87ea82df07b406b812702de1d1c3a680f90eba05f40f4875b03f2045429f85190ac6035c3a680f90e8202840ee8485031106de07c853d0a8e045c003815082fb049c3a383d70ed20e6406b816f0e9a03e41d1817d029e05440c580530ec21cf40db86a888fb03ac107417d8eba05f42a385150ada11763f1820e82fb1d1c0be875c84271da40db873c82ef10143b440f78a26002a06bc05701ae1d8407b8747034e05da0bec1f9042503de02b80f701ae1d840f6875d0746049c3ab817702da06b40d5873d102e14f428a855b0396206422c417781f6055a06bc1ed0eba049c3ab80fb1036145429e817d0e8e03dc0bb81fd102a045408983d70062035a0bec17d08fa015c1d181270eae03ec22e86b1103a0474402445d82561d94093875701f6117422d87670ed210340d4815a903b1aac08e86b088fb07b43ae81f7042505f602b881b0a2a14f40be80fb02b905f60f6875d024e1d5c20684130ed211f40be812b0e8e03dc0fe83d70229206e1d181270eae03ec2ad80571036115c0e5816d100b05f4402481b80ae0e8c09380fb0d7e206422c841302b9206607d8800902f05b440a80310ec2205c08b481181ee05b408a811703fe00c43b081ab0e790e8e093875701f620441d183cb0ece058c3fe874c902f0f5c0d68768902b05b407b81fd022a044c1eb80310ed206bc39e4811824e1d5c07d873310221d9c0b1874d1027015c02e815d082a0dc2408c73308131024215480f811a1cf2406c309061609843b1480b8a2a15840ee48098bee1582130c24b04c1201e26d84888b9717e42ae451b8a36150228fc39f0a3e172a22fc403029d102e22f84f10ed91026204840b06e104d63a6875702de05c41018760824f049c09a418b844e084a09ac135031307c43b5418183021d340b6818b0312035a402c15b08261da21e7c5f70ad900be184830b0ec6092c01783cf04bd200e125802f079e0982400c40d02b904d63a38135042707a43ad41398bee151a09ac1350eba07e407b84850e8202840ee85610a2a15b409c876509761f8c10947ff8a7e17e42b147fd80ae05723fdc34d062d105e0ca815680bb105c02e815c81af1cf43b4805b01ad10b61a5838c885310a41d1842c8ff303e40188183022d14a630485288fef0c8c02e83708f1f17cc2c2c5e10b0905be3a3875702de1d32287c35305e60e32039c07301c510461aa850f071d0a2607b80f501f21e3a08cc3d502310a0e14483250505103e208840f06e11fd62dd83ed8bfe16821f5c3ed072a0faa3f9c5ff0b751fc6146829e8fdf0a4415e459d81f603f40a245218a4216723f6c2690575035e209815e819b035c19480cc8fd706d409247e98692083426147e78d4a1c9c077866e8fcb1a9439380ed0d151f8e3a080c70eb911663b4876708b21d5a02cc05906e1) (q (ReplayFast.packedGroup 6 0x1fea0cfc5ff0ae9066e17f8253061906663048568832f17b42614195889a06120c9c6090b520c820c2c4ad09620eda0c0c351062d05f61788353071505de2f0859a82eb0bdc1c84173868a0f942624171867e0b741c4416f86aa0e3a0afc2ef0575054e18f827682a3111415a414f89ba136c1db413f860a201a09cc301062d04d620d84ea82630c04189412d8b861702095c2450253111c27c402f87e600ba093c44d08a20eda08dc49909360eda08cc35d01a101ce05e8072822f0d641fb84d2822b0d54089c50b071d042e2ff85fc821309e4082c5a101eb17fc2c040d78be2168a028c0b301a100c63f985fc805f12a41f783b709ba10fc27940258b8614c200ec5c10b8617d200bc4a9093a0d3c2674009869a0c52002c4b309e9000e000875b00121d1407a80030eae005c002816102ce1d343b3840d0e820094050801d021214d42fb856103be121409c876a803b000c3ab80090e8a00140b3876702c21d3420683b90855001600e8017000a1d840b680010eb600bc3ae81f7020a14d429b85f70bf215ec2b7847d047500be00b80010eb600243a280f503de1dac1e084850e820094050810b03be202429a401d80061d5c0b681c9030a041200bc0050ec200043ad82270e9a03fc3998812800f03fc3fe4003800a1d840b680010eb600243a280f5002e1dac1e08485000e089c3a681970326066439e87470ed200c40ff83d7023614f429f85f70bf214d42b181dd00060422003c0010eb6005c3b5848500121d14002876102da03d400e874d000e1d1c0ce80d70e7a014c0a9854b0bd215940ed81f7025a1d72003c01d0e9a00043ad80170ed612140048745000a1d840b680f503fe076c2b385d70a861534017873d034a1da420283d7000d00be029803102e6054a00ec0010eb6005c3b5848500121d14002876102da03d40cb819303321cf43a3876903fe00c41eb81db0ffe046a00bc0090e8a00bc00e83bd0eca0efc00b8766805f10041cc80510ed200bc3b38107879211b4213405180021d6c002876101ae1d1c0ff8399073a10040b680090e8a03d4202874d01fe065c093873d0062046c29f85f90a2e0574028800b01421d0206bc193033e05dc3a6401d800a1d84000875b003a035c0ff8747033e1da41e981310ec9035e002876102da00043ad80090e8a03d406b87690332067c0d2874d0e8e1cf4113803100a6054c2a585e90a82044a06bc39b000a1d840b680010eb600243a280f507ae1d1c0c9819d0e9a1cf4113805302a6152c2f4856503b500be002876102da00043ad80090e8a03d40cc819f034a1d343a3873d01ae07fc018854b0a36046a00ec01d0ece00143b0816d00021d6c00487450e6600bc2fc854901ae1d3407f881281af03d4113816508bd00be29f801d0ece00bc0f7875c805f00143b0816d00021d6c004874501ea05f43a6822702ca05bc22f401d800a1d840b680010eb600243a280f5024e0f2400b8765003a1d34113802f0e8e067439e805302a6152c2f4853900121d14046c0f5021100be002876100021d6c093816d00121d1407a81ff02ea045200ec0050ec205b4000875b00121d1407a819703260664206873d0e8e1da4213803103fe115c08c85410bd2175421e401788e210a2003c11b000e054a002c0090e8a03d400287470336069c0d981b10eae1d343b4873d02c2035c0f4400580121d1400e874d000a1d9c0b28016800b001400bc01d002e1d32002c01d0e9a00043ad80090e8a03d40b087570342068c39e8769080a0f5c3fc853d0a7e17dc2fc85350b8e00bc3b583c1090a0424002839e805f1ccc1e48408803b00043ad80090e8a03fc0ca81ad0eae1da41eb88110a7a17dc29a810502ce04aa00bc1050a6a17dc00487450756045c1094001801200040f3813f0252041429b85f90b9e14d42fb854700021d5c0f3810100121d1407a808d0ec2080c0178135029e0074083815f0e7a1d3402981e902a21da41cb839908061d9c00b8147078a109209ac08d0ec204a408285350bee151c004874501ea069c0d981b107461d32083c181028d02360f3800900021d5c08381f5005e04a408285370bf215740e48101011a051c0c0880e8253000409a8756811b00043ab810703ea00bc08285370bf215740e581c9011a1cf40da81b6811b00040468756820f00043ab80090e8a040407a817102da07943a681a902521d9c22c83bf02ce072c0c2810683cb05c40b680010eae00243a28161020a14dc2fc855d039607240db81b5101d06de22b842908b105c60008757036e1d340b881e70eba00243a28161020a14dc2fc855d039215bc10785350bee15ec075823c836f015c0808156830b172c29b418187b60e5209cc3c90855035e2a585e90a72041200bc1e70eba115c23484670eda1d9425e83e6800300040f3875d020200243a283cf0e9a005c0b2876703d60eec3b585370bf215bc0c0876d097208443ae4017820200041e7874d00121d1400b819b034204e43a34017820200041e7874d00121d1400b8769030a015439e81170e8e080c00e4017800204041e7874d03ce00243a280170e8e045c39e809503aa11bc0a2401780020404004874501ea080c09883dd0eca04941de83af002e041c0f2853b0e820e9424184870bae1dac2f380d7092d06160808001079e1d34004874501ea061439e81e90a96) (ReplayFast.packedGroup 6 0x1b0c08983550d8213fc25241138002196433b80f10d7a0e3c27e86bf0d8612b400086590cee03c408986bc87330e6427044af88da0a9a256c6c1094b124c1e084310bd90f0633b80010cb203ac34886c307820c1c07282430d5d10c6236810b086110d615f80010cb20b8c17086bd086a1ad2228c05500c504d609a86b688830bac35b86b904a60994228830c886b0d4c1c640bf817e038a218c37b0d6e106c1f9c2a306ce13821e7c1770a5d078e19684d282af12bc0f18156851f016403141e1851e110415a4105820a0c3205dc0bb03c108f6106823c87830ca405f83c10a6d095613282ac841f00ac12d415389260f940a94001841e100c10780010d6e1afc169850f0d69030606084ac841f000415f86770d7a083c0e986b705a20b0c35a86b90096095404f43c98fea0c32107c6bd0002083c35f425580f20f220e4c04b06b20ff41e74001800214c417b86bf05e61ad429e86c10d6e0bb435c86770116188430e86c30852072404d841b04aa09de064874284ab0d1c146837d083614ec35d834b09fe0f941f985ed08da0a8a0e4c41b09fe0df41f2828d04ca0d1c06380c504ee15fc2c083130b0a07fc23685dd0be60aac14e8465098a10e421a843104aa129428a81c88a7b0454298453b84a6089c14e853988fa169229bc3070d5d14c633b86bd0c46187c00080ed0d220f5e03983d688c30aac23085278a42178a291c46d0fe1125e13980f505390f5e030809700be0f5a1d1c0b90045050e20d846280830ca407140018cee050c00083a3019210b435d850f0e82010424b4001828619dc30f86230d7a032400041e183c2028a28dc3cd04b9132e27e818a892f1ad418486b704b6094c3c343a38286031c33b4143828619dc21686bb067a0e8c360850f0d6a0fa4361842d0d76124c1bd8497097b06a418644978a1e0e4435a84fd098e0f941edc50d0d7d0e8e1aa838c8287050c33b86bd0c3e188c000c0ed00021a420a1c1430d8219dc35e83430072125c35d83db0d221af435b83750d8614041c485b90b7607fc08583a303a6027c03280790a361ae435a8265051a0ab224bc6bd02861b0433b8343092e1b0c1b9850109260e243fa8310892f031433b43db81da19da0a1c143062e1aea000c06100e6017c1ed802300020f2e05c80a28287050c1e5448180820f6a228c10504e90f2e18486770d6e08843f1804100961ad412d82530fa5050e01c86770d7a0d0c06280ed0d221af4361837702860e2422886bb069e1e0c3c584cb02710e8e35b86bd0d860ddc35f841b0746139a0a1c6c300e613f428186bf07f2074c0d3809f090211fc221843f092e10ac1e5814288a316ec1f68227097a1ada005c00b08a1147608e82088a27144c25f451b8b7611b41a683fb079e0a0c35c86b704a21fc228cc3e504f1145e2808493060d145628f855e8a270c7c13944d5851a0aaa266c11d03b512f612882530d6a0ff414144bb84d209fa25cc02b062912b605d802287570b1420d829d055607fc2c4439586ba0eaa1c5c50907150aa61ae839483cb0ddc0f2423b84760aa2017c509005d081e1738206892f03f43f542ad87020ab2188c2ff06210c3617f830c87130dfc1c440e187060382158c38105610aae1c082aa855f0e0415744898afa155a243c57d0af10db62e1836c8877170c21d44858b86161a241c5e90a4d11f62f0858e88e317842a943218be20c82237c5f10bdd10f62ff843c88db17fc2c5445f8bfe1542226c60908991176304857288b318242ac439f8bee0e7a07bc5f701ed0e7e2e2839e88a317241cf436d8b6a0db2226c5b106d910f62d9836c864316b4190443b8b5e0c8220bc5ab064105c61bf8170861f02cc0724307894e1fa2182c35b061d0026180800884b3092c12c425f8496097a0abc3050911028e18380a2824b03f409240ff81fe055a18cc30106310c561808314852b093c14a425b8496096a12ec24b04b9056607f815882bb03fc0ae415b81fe056a09fc4ad027d017607f805c881b018402f840b804602c4067440986a60e3a202c35305e20e32201c2f7080314341c843f3898e0f0436143ef89ba136c221802f0236062a11fc0bf047e03a21f5c4a909a50c5e1a78301062d0fa612986b687b701cc02f809307af008c05c80e287a70b5c20d87e0879f09a41748286862f127418b43c981da1a421e0c4930d760c041de43bf874613921dec48b062d0eee05682008773017c01143af86620342199c26906650eae06880cd066200e426883e104f10e960cf852a87471364359439d8c0a0e6e2e1859087330814302439784ca1fc413a80f581ea162a1cac4a904460e2e26784d3093200ba0f2c3410a02079427242198bda12fa0e5c21903950c4e2f885828207040c0f9430f8166012406742a9888a13cc27b832d0966091c03d815e847b129c26240058486001211dc44500f213cc196815e844f0bfc187421384ca09da108c4650bde17c42ee420f85ae1ada005c00b0b6e1472103c26902a108162e185a6840715f429141ff8c1216520fbc5e10bbd07d61948331099d07a617387ec83cb130c0eec1dd0bf9077e0d484c283030c040c041dd8bfe17b20edc2050662081a0a9c153097d072e05b81b786a203420dac2ff09260c420d9c357035b02dc10c80d083530fb42f641a7817e090c07241a581c6026406741a38602))) (q (q (ReplayFast.packedGroup 6 0xa722c7c2ed05760c941c642bb80f6114c15d458b82720c542458251098e1e3c1394587869604e22a6c2f50a99160e176804180820e3225fc379097d15ee128857a8a730df429c415d80b60572084c339021108f61a4823c87330dcc1cc453b869214ea2bfc17105ba16fc0fb846483bf124c0ef830c85570b2413282aa87570a341be83aa8607194c280864e81f30c0c126835d01f115f625786048af70d2c098457984960c561a583148503092c126835305e6012c14042e789260b9a024c2f5009115d62b987b702ce1eb22b9c16102ca1f222b8c35106290126125824d00920d6c140456f85de0546127824d02a109fe125824d04fd15a61db85690a06194a2b6c0ed0c3515a632183b689d7141432142b78c66094c31d407180e20a4415b44bb8a12054a1ccc33707110b9e1bd83990621050e16d814284570b9c25d422984560dac114443187e210c2271c1c70acd0d86271836109d5159e20e84628acb03bc32a45638e521a9c076868c80af015c07f43d386ba134a157c439059a0aba17ec2d7059a0b743984099856a0af404c82fc878f140c1e9427d84fa0f1c015825e88170ce420544b1806e12c22b0c3f509a1157e01583c704fa09722aec7950f42058c3cd401d803a1312209c41302b1156e1a5838e8ab30dd41c4452f89b20792296c37505ae0e22258c12509620f7427d436586ca0aaa0bbc52f02ee14b41c1806904ca0c841b282ac89ef111c27c84f7064e12c418a8139079a053a2abc2bb01d30cbc0744553830a13e205ec0e501720ca405e80e7062a015401680228aa31364272408980aa02220cac4f5032a13da04fc481013d1536025809e8a970ca419782848a93059c3c9428380960a0a05cc0b901c90ee603083b88a8f130c0ee84ea8a870a34157454186de13da1d1c0bd074514fe03b80e68a7b0bb41c8453b86760d14347440d881a13121c9c35305e60e4a29cc4d90836139a29bc08501cd0f3e1e780e088170de4129840a835f0db4302415d81fe05740d784dd09f514c621184e685070fec17a82828a2b01ec04f44d586e60c4225fc253044d12be0968388895b130c00ec01d07110efe12983be894b0bac1c8428784a612ba12bc26905ce0a1a004c25700110fde24984c284ff0d641fb827e87df12a427a83ef09f1003e007804e87b30ce429d43cf879e0ac20d2c3d9029d00e60a784f2800300e40d284fd000211461ab838e889f0fe40c541a9889e112c1db407f80fe038a0d2c1a500720004065c357062a04e41e681a9019609720d4c35702720c54216827b03de03320d2c00100720d5c1c7800103521a44059803906ae038c1c681a5019e00a422844418bf6138221ac06904a906a60d486c288170c3429c82a6877f0de43f88539061906a635d86b7007206a419d850b0d8106a6000803906ae0e341bc83bf0d720b9417586b50d7e094c205831f086a1b0424983e5061a06a425f440b800200e41ab838d077e1ae417586bf083606cc35780af07060de417f843508821b041b38493094e13840858416877f0a341c1837905fe00e4205850b0d82124c1df86b30bf6121e26c844c888300e400081b30d5e02bc1ab838d057e0e0c1bc82ff086a1b0428684a70d7e064c20d8589054510d62858038881b10ec2fa440b81b21aca200c21f01a102d624386068073000401c80b507b70d4418a8139079a087c066804304b90aa610f80cc819700b418a40b5807200041a886bd016a0344154840c816b00e40008351062a095c35e80b50092032c32c806300aa038c1ed40b5807200041a886bd0c3e188c06780b50166102c348805f0801104613482b4807f00fc05a80ce87d711bc189851287d300fc05a8410855301240664261851a113212dc02d04b500e613084fd00721af4000861f0c461b0c28082a90d81089613284d481070d741fc822509a501f603e80830045098601c82610d6a1af435d8373066e1b0c35b82d104a60e242dd83ed061a000430f862309261b041ae822307150e5628483ea871712a41c54047808e03320a9c4a909e500e635e82610d6a1afc16e86bb06e60cdc00086c30a0605c42de846f072a1b041f2849302a6131c01c820b01990e5635e82610d6a1afc16e86c30a061aec1b981710b760fb419b85bd06260fa4000830d0916088c1ca443187ea0eda0a9c31308de054a208c35d044a034a1dec0b301c5098600086bd077a0134130440d81660f6c32c40d581660352130c00106b6033c0598691081a0d6c067832f05020a1c1e3802d04c1103617a840087b703bc34843bd8d7a1aec19b86bf077a1964171837307b61b0428283890b761b0c2498430880303bc32c43db8002013419643c187c212fa1dec00106b6187c3118049019e02d420641a581660692196c22301990bc601a8140826b0cb415e411386020c54016828e8213094c1bc8109044d000600086590cee03c435e8113057e10d41ed83908227000432c867701e21af40898335067a0d1c1c686bb0d6a0bc409a41138cee000432c80f10d7a1b0c08984050d6a0ef435d8355869604e418a849f06a90ef633b80010cb200ec07886bd08221b041bd849308821002089c113026a1aea1aac02d04b904d600086590cee03c435e834b071e13f418086bf0d861adc1be83170d820ef41e085ed021604d2089c6bf0cee000432c80f10d7a) (ReplayFast.packedGroup 6 0x10bc1ea822708fa180c1f5c1bd0cf90f56145828d0d060b94208431f82121a3414386890836096c32a82db063e19fa143c1090d1a096c143867c863f0d542e68684863b0b541468434854f11b421183f3087a0a84245857b0d090a1e20281090caa19fc16a850d04261a0c146806904ca0ab42cb82990ab61a1212dc1090d1a0df4287867f08061a2420d825b0cf2163c34183eb0d0a09cc33e84d90b221382139c28d05a618141cd82a284b70424287867f08061a2416983e50d1a106c1be8001038611942ec85db03fe146c34182ed085a0a1c342423d85b6071423142018966090427d412989660904094410984020422113c2db083e0a8a084c34901be16b42878705054e1c8c1bc825308061cb4169810907ca089c18f82730b020c4c23685dd0002107c232829d03860a3436a858f0e35066e26c837d0cd2066c17f84930b3e035c2438601051a1384333841b0cda084e28684a483370df433486630926066a100c34901be03ac1ea82010426168c3348493047a0002109c50f0806000406480c70692108c10982e709b21bcc08486e88427108c37786fd0e3e06f416983e50c0a180c24281f70426119438981c30b1e1b32100c0df01d60f541be82010b4619a417f8493053217b418385af04b610141a985a70b52106c146844084b719a42d8825b0a4e094c2d3850d042e1f5211ec2ff06fa037c21181bd0882181414682050b520c341a982530b610806287840307520df41a480010852108c0de86050c02081423782010dfa0bfc249830d088208f4183829705da1b6410b87d684030ea40de860303ee180423785fb08460df410084930e3e0b4c1f2817308ca0c740e184870d9a0a342c787128403108c11e831b0b1e0f9410043d5885a0c542c382bf04a2122c2ad850d054e168c2d384d90836174a1d4c6ef0de6149c374423d86fa151c1b0831d0c0211bc263823d051a110437983e50dd108f638b83e50df5080637986d101b208dc2974007800e1a1a0dec37d0b8d01ee24984e4800f06f439483a90de20df410686e1096a031c075866b0002171c2fd82410966001c03d85110e6a121a0dec729037a1b8437884a706fa190431e80ab0692036426c82350002108c2e385470bf61804248848d0a52066422e846f01c20804117823d07aa053428f85450ff106f639483a900021ca437880eb0cd614c429584d901b20df40558349070612d421185c70bf6181422e84c301c208bc03281490966090403d836d0e721cdc288846908ea06f2261c7290de214c42f684d901b20df41c184b5046212cc03d836d05fe0c7438e84c3098a122c0d186ff07ca001c392407b85160a3438a845300f613e415c851087531bc406c83a90d9e0004297c4d906fa14ba298c4d906fa042c29880008a370b1403685b68573111415c4007839e111c00343a98de208dc36743a187420ea21ffc3a7075a0ffa14cc38301b2136414c4515838e16d2084c0c701920422235c46b09e51096174851486bf0d2c09c851b0629097613d84b904b90a9e287835485430a841af82a6837309dc0dc41b5867606d21d4c3a90849175e3c680c50edd09de06382768bab052c0b545d386fa0a9c1ce84e08ba312cc27c444189b2121c22041b98f0a03143af4007896613ec26e811d000e06e2243c383090d173e16185588b6716cc26142b985de0ae2224c44900f60ae22e6c4930815172e236829e85e30bc40a345c9852e0814186426b84d60f7a297c5c7029614ba2e3c4d90a610bc6178804e8b2b0b4416c865e8a5f02d4117443d89260fca14dc4230545077e21e81df0e4a0c3c1ba829b04861b8c2538341071216f4237872d0b8e130c10580510b360d4438083c90e3d0a6e16882d90e020c1433641df887a1a2439281df0e0203c433682d10c8e191425a80010a221cb4214842307ae1f820efc7250d121724371820d094e1cb40ef871f0346122c29786f283bf0834253834106ea145c0ef85f5025a156414d85948b93069c21e45c580f2038a21ec43d0e59087603282bc81a70874069443d887a171c39285c50b91171e24985c706a21c7a2e4c34106ea1c041e483db0e3d171e245849302721c7a2e2c59b087b1c9435180ed0d110a6608583ed06fa0cec249830d053210f21e4c2d104a60f241c44299853213821f9c10b08da0df421183f28b87052c11745c183ba0c6a293c4930979118e21c85b70a4e118a0a1c2db087216dc29381428b6f10e42a1421184221312185c7df0f120c2c3ed45b585b6107c15384650736178a2d9c1dd09c116c6331867f01d61a622d7c6950cf603ac32e45ad8d4e1a3407586708b571a7c03486688b53199c34180eb0d39169e34486a301d619b22d1c67d0d2e03ac330455d9006051a260c57106a2146c09c432b8aba0cac0b381610f890cae3e781650f650c8e191832b01a10ebe19383ae887b0bfc1bc843c820b0414139431b89820c6c263410985a60f9408444bd86f20cec25e45958926165225ec3e504a612f4263448781b2121a173c33b05cd147612084b3016e087428e4047843e011a040c0810fdd16861ab809b0719166e02682a8844f0d240b983e50bda17cc1f68585044e031413c43eb858a0a3420d83e507d5118620d83e505a60a3413284608b2b0cec2a3435386a60b941c645918916161a1f5c34506fa124c12983eb0b1a)) (q (ReplayFast.packedGroup 6 0x165c1568187031a1e9a12dc253067a10040cb80c504b509fe17a827e86a312a4284812a826312741a88130858b0cf420d837d051a0b14132825307b20a742c68313018a09d21d5c26504a60eaa10ac4ff08c100fe27f803e80ab015410a8088882f0e04160826505fe0de41298523082d10561bc825e835f06bc29c43eb848a14fa18ec33b09260c72082c33904a60b041328104834b12a41f581a509e9097e129825e878b0f142338426820f101c083441180e60ee2207c029009d100620082f2847f01dc11f42a188460a8214dc28d053510062cf81ff032d0efe1ce84e6826b150409a4359895206221a2c34509260efa0edc35909a5040608080fd03b500be017847881d3091404284fb06de03a415e40b181620fb2174c2e90a021414396438d8442113a191c253054103462cd83da819f033c09e80d085f3001c395405988a214341ab838d043e011c2cd840100860c8c19782f900b2018c02a87ee881b091418744058cae001c332429586fa0a6a02cc4ed00b20a541b8440384a61c0a159c6c70d2608d43624295881e0acc14a43fb812a038a1fbc39d09d10cfe19f82d1037a00c6018855887e713642e1402f805e136c25d438d86ae0e321f7c0b307db088c08c435f89720d7a1cbc2c30ab20e5c2dc43eb895213e21eac3030c85034e28080d2879f091422980850aad0a7e0198088815311b414f40a1814202a21e6c6730aca1a1a00fc01f0022018a00ec341003900d60a38141006a049202dc05b01fd0a7e129829e87830364057823501c10ea61ae84ce82b310540ac439787020dd4130436780f2160a199c32f01c5020e254850901050c7e36a85030da10c261bb850305610bf619b84d485e70ce425f427d8a120fba12fc2c1072d04d609a84f883c70c940f1402b84fa00ac12f83cd09a10bae34685030d110ba639785030e550a4617e82910e010876174821c85cf094c28c42e5846e1b5a164c2c90cc60b8c38042d588e611aa164c2df05ba19b215cc42f09c50ac626c841d09cd0a4616e82908087087c021425b8b320c4c12d42a7842e047214cc2dd05ae1be2148c2c90e2d0a1e16886c884d3001c385426383a6153210ec2690575002610e8009008e1a3212ec0070e21096e13282c104e9002610e8009008e1a02004c009070a001a12bc3e5051a089a10ec21d01da1ca4061825b0e2101c6165826500da01c210ec0c3001208740768263050e002428780070df20f9412e825709260d2426c82910bda131c063828f05cd0a4626c849306f6042c272425d801210b417682f3057e0d2c0768263050e0d2400386f90e0e0f94132858b01da00241a5842d04c60a1c06380c90b0e0c54147849f04ba10a43a1428f883a0002143c0070e1909ce1a4820d094e1032131c4030011095e0038708847713d42798447048d087612d86ea84130364060c4d9018100260238008818308dc0a5841d045e02d42734071846e10e41e7403d80960fec14181d30ab9002610e8681043a022c153834106fa19f406c803d0d0a002433d8001041208d42e3852f0096181433c812d039a0e2421282c30d0500f61a0837d05fe124c14c85bb0732000421185c70882172430240098cfa185c309834106fa0c0405d80010412171c0d18009069a1814300848b025a11bc1c482bf05ae0b0c0ef868304d201c40608023066600f425183c104ad087610e808b01da0a9a104c37d041108960e1857e843b03b438542098cfe0b441c485bb02160fac00041b586760fda01fc493007d06ce1178065021e05240dd419b85720dbc11d4043808603320cbc2c10449047608e84b3048208220bbc37b036904262cc82b081a70ddc1a084ac81970df42738367053900fe1698262800f001c06980cb0212001c06986ef01b206cc36f8235015e129c1ab838d0e460df42cd86fd068a05dc38f841b007e0bb4389800104e606f201fc6390c760d5c1c6845105f2087c200803f0646033419780b10086008c148828f00aa13b415e4177857e037c17b82eb0cd21c4c2d5817701c104260038047000e034c084833b061219c4330859b03350426069800708a214341bc810909261cb42cd870504a60f9428a80008213042404580d3000e1144286837905fe0d5c1c682bf032e082c0688323065e0b54172841b04c60a1c2cd82f90dd2136422084e1051617ec1b884ed04390b96000859b0846102c38042d58e5a098c16a428786f20bfc36b86d908820d4c14686dc84c70de412983e5050d065e08480d3000e1144286837906760bfc1ab838d05ca065c25e841b04c60c242cd83a8832f0cec37186f3094e0a640cb42e5800e034c228850d0e5a12f416ac59b0e09098e26c84410b660a3425386dd05ca1b62084c0d30366001a069c0070b361ca41be82a7000e0e0c37f834505aa034c37084a7015e0f6c38e82ff04a6124c084830d050e1c542cf83e503261c9413184450de2087629480af01b208d424380e105160872069c0070dfe0d14394837d01a61c741298493061a035c30086f10e521c74249837d0aa1034e1a884c10972034a143c345050d0a9e153866a81a702dc069431d894e151a153c047000d04261bc82c7051a094c18e85cb0b2d001e0848006850f0c342d283ed0b0a17b4289422784ca125a084c31f02121a34143868904b6195400082db06fa042415385db09c6) (ReplayFast.packedGroup 6 0x672172c38506c901ee1f282e500f50dae38780090d350d96202866e86bf10a416581b8869b0bfc045434b894e0eea173c43907550b8606287668227161c0f781b880070b8401d800303aa1d5a065c46d0216032a00fc5790696044c277801f017909be0a5803b030e1d2212ec25d0d4d078637787090e2606f41ce815a832709bc0c9419d85ce19ca0c2c37b043101ee1bd807a806f11dc0ce803703c210aa07ec0fd02420612168c403066505160a282d105861bea143c6cb050e1b3a14fc093053d0056343820d0dc1003e00a800e868b12641d441458dfe0b0438a408981121912027c04f02890cee26e84db0ad10ce6254831c811318fc2818650806f00dc04443338e161c3c2808710863b056427941a9889606a42b4864685d30c74174872709fe1ca2191c3a301c50b3e0a083dd0069051e1678146824313740a785530242047c12343218482174201cc325064e0f7c01c425f8076097a18ec2e90e490c0e338866f0a0219aa180c339082d09a613486a085f31c2c38e82530dfd0bc617c870c85cf1a04003868a85cb124c2e0429b8d0203ac33241678dea002434b41638e5e0024353416182c6059c0b0829a85c7002433942d78d0a124c34542d58dde1bd424986f6859f00a417842cb8596107420f871085971cb4211870c858f1cac20d870e858b10dc219839e854705ec2a1402f8a1200ba11ec49b047905760d5815c850b110c21f8445003a0eda12ac37b063900be142802e849f0b041a241b7830207bc0db424d848a0652125c24509ed08061468200830b061416a4223849a093c151419584960652098c22306ba127409880cd075e0b12100c2c104a9040612082010202049a162c55f09a10af612882a4843712ac10d84d084c30e0413042b785b20b3c37341e9888a07a205cc60308e205aa03ec245017e02e400e807c81f70ca40724021849e0082008c01901fa004407d859d0282074c027412788a600740934173829e054a054c381094e08341f282cb02e609942f580a903fe0d9215ac2ef08910a0626c828085670ac405ac0b507e50ab624583a885470af400e42158e46140c38f402d805a152a0afc439042901e622280790666057a142c24d049e0ad400e4163855a1dca073c163050901f603e80e6850b0a143cb416585460592157c2d30645032606480c5018e1d2a064c73f01921de202dc05b01c505960b2879882c715d43c881630f390ab60b381630ee905963e581650f5d0a8e151879f02c21eea151c1630a910a6e0b28780850b15cc3d641678efa1ddc0b3877083b712a40ed428385c615f2140c3f3083a11742fd84e884ff0b6c20d826c84e70f3413980f101d61a8211cc2b304fe08cc11c869684ff0b9434a4273879a19ac076865681130254044426d86d20dac1df82a28063140c018424b89b61374093855280630b5c0188538847f1a6c045869c8043093400e818d0042111415e41ab8356016a11ec2210ac107163718689041a1caa051c0a30045021e18083708043006c010808683831c14129872282870b4c0a1406b838a01aa0adc37d02b504161bc8104835f0d2c1af412b86ea04aa0cbc407078905460a8801c831b15bc00e4187838200020a1c33b05cd01ae0358142830701ac11e407780ee016a0b6c4ff0fa1056e163829a823b1a9c084c69f09261a92074c45301d102fe1228536803b007431540a9815a09ca045c4d907020a340d7404985820a34132819700920ab200ec08b0c1e00740238616809306340bf81870f450076045860f009218dc125801d0c8e0a0c31780a90c8618cc17b864f04960ecc1d382c10ca610b431d82b70942124c3ee40a98c8e18cc12582830c5e194c181833f00010076045860f0092193c13f808b0c1e0ec4010801d07d6056a00ec08b0c1e01243278349017e047431384a7041a007405680a907d61892054c64f0c4e129c22b863707620eb400d816d024a1154084401d8092193c31b82810c8613ac16680a90039042621c845707020ffc31787c10f561cec13282cb03060c84084411d817e115c045860f0092193c31b83b100420eb408e826d07fe09fc11f862502b6115421c87c10296000213fc61b001213fc329407181b201c208ec0490c9e022c307862f050213ac0d3827e817f022c30780490c9e18dc125824d07c20f9431782810096190c27582850a960b341a6863b0c660e6414685b903fe0b143138217023a189407682af0c36019405f42c5873216f423785170ca509fe004861a8117022c009802100c50866272810b043102a61ba863280930124054827f05890e5e2848128858b0454321427f81e2185a095c337079102a630781150c86012430b856d022a190c31983750c6e09fc31784a90092185c1d88021075a006c0d382c50a1204ac312815b024a18cc1258317015218ea162c6530c6618dc31780490c2e191c16283170c7509fe0248617022a190c1a1863707620ecc1da83ad074e09fc3238569059a194c1bb83890b76042c18480008093012408a860f080203bc32140f981de186a024c1150c6e194c319828d0c860b0c12583b107660ed41d683a70ae218ec1cb856901f2191c05980490c360f643174397849615c431d833705fe13641cb80d908030fbc30d43d986fa0bfc1298339090e16242cf829d09be0c32054c28d04ca0b04129825b0152)))) (q (q (ReplayFast.packedGroup 6 0xda42458493054a1c74033c25106310166211837d09d10156245849303021c72019c37d0846001c31f803304961c5438e815b09260fda005c23501b2019c00583f280a7181416f84ae808b0ddc1418308807f031c3db4033848a114c0428134803f03fc0ac87f6801f114c190400b874a0f02003c07d00160004007853d02ea0e4c0b7855b00b2001c39087030d4a1c6439786f50e5601ac0454007801e01641c882bf071e0cd429e8175072605bc2ad83850596007c03d86a30de61c5c38f870100d6001a00fc72303821c1438d872d06f2095a005c001008a01f40078055001619b42ad8409022a19a4331803f0cdd002e03e804500aa108c00784510ab60e44204838f022a0afc19a801f0e421c0c324864d0dea1a2c39582af0076094c20581c70b1a164c24a848f0626035c101848904f209d4179809102d60f8c13380a7014a014c0a6800a803f003c1c882bf022a10242ad805508460e1400f803300f7035427f800680671c7c2e68700803f003c1c78329064e10242148451001a038c0728093006601ec00f868880f7071c0b64055801e11442ad8409022a19c439682cb0d1a1c8c382872f00760abc07a8142808b0004007807d071e0cd408a855b02fa084c228804506fa015439087190e061a2c12f866e80ab108c0078391057e156c0be821300aa19a433186610cce124c129807a80ab108c0078391057e04542ad817d042611441c280550b62027400380eb012d0276084840b0d3d0116007807d0ab6114433880450d190156007838f0652084c071809300a901ee26c828d00f5025e33e868300d61a12049c24501f60e3a03ec00f0722045403e80df01260bdc388870f06d613fc386409388a20a6a03ec00f00fa016434d407d801e0e3c1948115081211442ad87090e22199437c868100021bac34d870f0076069c00680e5048a016c24986db0d9608340a5874b03de1d4a03dc37d07ee0a72022c00f02fa1c141a3804480d70a3416083d880b30e3c19480e3012e0e42022c03b0e46003c20a84a50e3501060908038805b09040ca402989260dec0da81dd0aa1007e0ae81d50e021bcc368826f0001003e00f8029001e1684285850f0cfe1a0427e8385033a1a2c1b386830a1a0fac344868d02be19e2014c00f003e13f41c2850d0a160164344868d033a184c32a8681001a0d4c341806b0cf200a403e400f89fa142c016800f01be0dac1c2850d05e2143c004870305a60104163801f008a10a40b3820f0e42022c1298092801f142c286802d0a1e010400f84fd008a003c1b580d50d45003e007802d803e00b418a807b035d00b628584fd0a1a007c020809d01d600b204ec0410a1a13f41c2866d0cde19a41b281a70cba08340b0402d8002030c016869f03c20d4c006402d8596030c17f837b013a02a434d8697005a0d4c13f823e81530dec17f80c3034e00341a980a90e1e1bd417287188153124c1b086050c020e6c23783070db6056c36e409d8e561a8c0d386e30152095204dc55106c21074379409385da1f6a020c7110a1a1cb4020850f0e0a0b4c1a3801f008a00042148723041e0b2c1bc82530fb6027417687cd0e360a34132825b08b6125a020c50b0ce21434061801f09fa0e14089800d06a61c6c000872d0e221944165818300821b52022c50f035d003e00f809b001d0106022807c806706840ea401983e204ec268400d801a006c207400f81260102006c40f001e003400c8033064501ee13d842c805b035434d401f89fa1434016801f00f6142c02c872b001202a40d386a280f7142c28684fd005a007c02c816300f5035634c86a5007e1a7a045c37d00120364390834d0e3101ee2878385033a1a2c0d3835501a9007e016820b0a1a13f408e807b0a16069c00f81c5041601ec0d381630d1619f432a868d0d021a1406a837d05fe0d4c13f808b0d05058e000820b06bd0476286842900020b2c01684fd070a142c02c82770339044e12e872e81ab14ec346867f0cfa0b5c33d868509b20f94253818481531a2410686e280f70d5c06a402d8a1a13f4285802d0a1e01ec396872b00121a8c0d386e3094e08441aa871e80f700b42878355005a142c28684fd0a1e0164000807b07d60d9c0d384290596044c397868d0dca1c1436a871b087202a2089c01d00e6047408981b903ce0f2c1dc86350c7218c4127862c82271c8438186d30e320b9c387407b8002143c02c816302ce107426c811300f61a94390870301b20bfc1bd82b10bf61814102836b08520b4c13082f30e320bb4170407b8a1e002434c807b0d3d044e171868a805b142c28684fd0226069c016872d0e561b8c2538211003e1c7a108c37b092606d42f6810b0aa21bca016c113034e142c27e802d0ce219bc32e8161003e19a20b0c28f04a900b600081c700b20dc43468113034e1b94285872f094e0d24328850d09fa1c4421482cb05b608441f083e503721c140f68161048a01f401680e486e3044c00f8001038e107408981a700b2142c28684fd023a10a40dc81ef03da175c16a8161017e078417f837b09261c6438782e584fe022a0b0c1d500ae05840628758823b1a2c34282550cf5044e02c850d0b4e142c27e82e500b216b400080590a16143427e8385083a0474214811303390476000841d00b2142c28684fd06e210a40dc81ef01d604742eb4371870a) (q (ReplayFast.packedGroup 6 0x5400040258002002600a80090e5d0056012804700121bdc00a802507d61b540a581a70dca08cc25380070e520d04346820d015a00cc02680790e361c44161828d0b9e16e40cc81ff0696043c0e9805300920144151405380ba01dc0ac8263010e1c141808722809301243d882f50e09013600486f70daa052c00385110e5a016c3dc81c30f6a1dfc09e80c50ea900ce0048015004a069c372868d0dee0fac36a814b046601cc3298651000e1ca427e82e900f2016c38d871105860a340198051009a01bc02987050402165c0cf806104520e8c0eb80a280a30834032817902fe098c1a587050ad61484155403387d6016c0194025802a009405983bd081a010c154829f00fe018a012c007001219c439480f10d1900560048015008e007e0038562802b002400387290d4e03bc3384009803e002400387270dea009402880b3060a0ef42e287030e1e019438c8423002a0cfa028c01f0012009437a80070e4e1a2c1a1805100aa181409680570e5601e438c85cf0e1d015e018870e80ab1bd40de870e80a3001c00487270d16007c37a802507d61b4c0a584fd05d2016c03c871906660b0c2118051002a014e17a804b0e9a03143bd4015800e0ccc146872705861bd426c83770e0608042cb846d02160a7400a84e8809b074c026405183a6193c3258065009b0f5c04f403383a60f5c3d840258012007c37a866f004a1034369814b030e00cc02c870e80670024337801f004a103436981870dea0c3c11880070e4e0e1c38780298296108c0b5854f0aaa11741cd83f306d20a52012c0090cde001c39380f10d15007e00380090fca011c3f3401584a20b4424583190e4100260048047003e002400a8025016610340db80330d9a014c377814b030e00a2019c34106ee00cc302812d0712013433082df0b361ba2026c0b301c610340d380330c0a08140bb834106ee124c186802704a2092409683890c0211bc2fd845d08b203940d580650462166c15480c3000e013414381bf025e04dc0a583f3031e0a2411480dd01b6028429280f70222165436d404d81be030c003804d050e052c11480a1090614cc07982df05b21be2026c49306b6014410581ef03da06d418d832b094e0f84214865d04560ada019c49306ee15441b084230dd5007e0048047002a002401280330682013402980ef003d014e0688668809b0d04026801f8b36007a026c49305fe0d041bb837f01de198432e84d90aa2036425380af03ca0864302836d0876082c0968205019a0e24186804d04e20a5c37c4033802a0d040048025035a072c28e835b003e03bc01984930cd1007e1bb801f0cae014c34c403386ee03bc32d8661046e154406c80b4803f1a5c0de869a802b00240128015081a007a014c0590e11007e00386f1008e001c367814b00da19aa00ac025000e09a2004c0330012069c02b80150682009403a818d00f2007c376867d0dae1bac2e782c3094e083421185bb01a6032c245806705a9007e1a08377000e007c21181bd0c0a1804096846f0712173c0a286830dba083412a830701221c4a00fc4d900e61a0431886cb0db6052c253820d00520794384848b00c204e4194801f00be120402a80a280eb00cc0048057002a0d0401280070a2210a4165805b0f8e01d431586290dd61bcc1eb83c680eb052c36580310da1016e209805b06620c72004c0570066005401281670682001c00486190c361a4c34d814b00620cfc0de81df0d32181409685cf0d3a111410381e906de017403a83b9017608e412384b1012a1ebc3de817b0f49015e0198015004a0fac02b816680fb0ddc18482cd0af9015e1f5834100121a6c19f81bd0d32181410e812d0b9e1a72019c015004a015c03e80328117023c0c7407d80fa13640d3808b0caa197433284a7041a108c19f825503ca198c33480918916068a045c37701e219ec34086790466108c16c826d0a5d021602280f10d11015e00a8025006602fc02b807d8cfa01ee078866080af0d041bb8057037a181409683890b9e0b6433340578d0203c43324015804a001c34383490de2015c03d86cf00121a840d386e1002a129c11980290e161c7421181bd06fa14bc2a3860506d2122c1cd82bd063101ee02b8007004a0fac00486a080af001c37880250cd6015c367814b00db061c3858059884602e40de4057800e1bc4321863f004a00cc12281a70dc200542538029017a1c72019c00704e5009600382e907aa00cc02380070a021bc431f8687004a1a841f580730d9e052c24083b900ae0f2c02ac1e70191009628080070d0e1bc427e80d901560154367823707e615dc01280e100ca01b40cd871480ab1404003868706921bc426c84fd0252111c0e886e1002a1c2c211837d00aa1c7403e85fb00b2122c03d813905de0c9415d407d846a0364294819908ba0f040d9834a80f71c54146848b096e0c640d182510dfe0514113405586fa036426c800705fe124c02c85fb090e098414582b50e2900ce003850107aa0ba427e83030066001c03d80550de2136435080d900fa1b3c11b83f308ba17ec02c870a80fb001c02a81290dc2001c37884d90e1601642fd86050a520e6c1e0815b00ca023c38a81e905420f6c17c407b800e09cc019c1a70dc21c2c00386f109b2108c1be80330d9e052c0c3823302d6153c2aa847108ba0e6c301822f00b2) (ReplayFast.packedGroup 6 0x4e2b180530025009e30b862b0ca6014c3234017802a001c3f2400d834e000e006800309fa005400387270e5218fc32186e1044212a400b871d06f6009c0c584d30916126424d80290d42000437880d9046a00bc14281270e4a0a04367402f8082054a014c007001a00543938221000613f401381db0dfe12a4269818b03e207ac24d84990d0e1ca4321863f049a0f2c37886cf0002052c0148457050a141c0a9833902e600e430584dd07a207e4215845708f6074c097866b00761d443a7842107cd00a631f82210316126c321824d0d9e1bc40a586870e521c9401e841d059e104c083803f0ef9009e0068007002a1c9c00184fd0442005c38e86430c7e1ca41f883fd07ea06940b986ff004e1a84378824708a61c54035870a804f001c00680150e4e0fe4392800309fa0fd431f864307e205cc1fe8221002e1ca412686f10d9e00040cb8413083a052c17c82590f7d003600184fd004a0884254800d004e00a41fc838d022e0e5424c849b00220a140a9862b008100a600680030dee140c3794027801a009400184fd044212a437b867d0c5218ac28186f307f20e3408b838b0932126c0f581f1050a0f2c0b98039024600bc0e9807a801b009400184fd044212a4003800d004e126424d81f100360fe408b823b0022137414284f9048e073c0a0847f08f603f40d88222804f00cc00dc2eb0026140c2b1401381da1a8a006c0030002009427e82210952003434686170c26140c34483f9071a045c1a8827d0716126424d81eb03e219fc33c8231050a0f2c0b98039024600bc0df81d30caa0b7c0148680801b000c01284fd044212a4003800d0932126c0f581f10796009c1fc811706a20044142803700360eb4009818d024a013a01bc4fd06a20ce41fc84a9022e00441ca800102e600e4091802f03a604bc1a880370296032201bc0f10cb500be008802e804f126c24c848b09fa088400b84a9042a022401385030ca6093401b865307c20fc41fe843102e61c14225871b020a1c42013c4fd0442005c10a849b0932122c2548647049a009c01bc4d3065200f401b82ce807b088425484d30652076c12681730072048c017803787f60752017c3b9028d009e32383e107e20ff421881730e02112c38b81050e19003600084fd0442005c003803303160d640fa821501120fc41fa800d0a06194c382824d02e60c7c209819702961c4412c82cb04a61efa006c007011213f4323870102e610bc078866d0b8a1c5c12d870c8007009c00a80070e4e1ca434386e1044202b418b80010de21c7426c82ff067a0dec006848b0932126c0f885510bf61814301845d040a11c4188830d014e029401780030d4208d406c822f04e6031c0a481cd01ce0be401e8428805f117422c8001000e18f4320863f0d9e08cc0a583f304520d8c06e81d9005e1c941fc8509050a076c19c80490dfd00be20e81c302d20f0c046853501ee04441628190800712a400386430c7e09141a88127049a13ec00184c9029e047c135400d800e1ca400a8727062e1c741bd82ff0de2136400082210c8618fc0198725056217ec294845d001a1a8411a80d9090e0f04116822f05660a2c032827303ae0524367813f005e04340f9402f839a049c0dd811f029e0edc2148418801b001c39480150e4e0c5c38e837b00021bc401987250562180c238841d095208840c480030d9e070c2ea4003800e1c9437f80010d0e0fac074866b05f6071c0068002804f009c37b80270cfa009c000800904420c5c377802f091600dc1fc850903b61ba409586ea806f0d0c1bb86f301361814096838902e214b407882cd0dd2015c330402f86ee12a4110818900661ba437982dd083a05c42dd85bf021607dc27384d7005e1b1c0e1856708ca10bc21c83e109f61bb426882470652171403d402f86ee05c42df81f705ba00bc018c0ed0d2d00be12283eb09f60ae43304027800200241108317004e1b943468723005e00c424580f10ce21c440958705007a00da024c7b90f8607ec0c9403780960d7a018c6d5046600040a583170e460dcc2548221031200cc382872d02e2070c2dc85bb08ba117c11481d70596040c0b4402f800e1a34078856307d619c2013c00100120c5c1bb84d9009200bc30a86110cf219ec342804d029608cc19b85fb0c0a116422e812d040a08bc114838901ba036c06c805109160bf418680270142149424180f70a6604440798187011500be000800900920ddc2548221068601542458499093607ac2a88605025a03b41c480f1057e00c402c83f90a12045c0a8839503c60044194827d050a091c017847f007200dc071405981e2191c32286a30cda0f2c2084031868600c403e80530cca015e0e4870680ab12a41108189006600040298701067e1c32029c34306ee0c24302812d05320e22024c377062e01243098685066e0134302812d07120afc02884990936049c02a8689039e014a02ac0310d0101462548221031200cc33f82dd0d1101361bb83090aa21a24245803280930ddc00383430092122c24c849b0aa2181409680ed071203c415f804d04e618640e6812700a21a8c029c3f90a1211fa028c0310d35013625483eb06a203a4336807d0ccd01261a18377095208840c48033010a03b402483090c0a04b41c48171057e0a441e78698809319b41f586a2806714241c64015896a))) (q (q (ReplayFast.packedGroup 4 0xcbc067400f81f2183a006c00307de0092002c4e909fa0ab2001c003042e001c0028025001e004c38e872906f6005c367800d0d42004439280010de2036411b82810566122c2654017842e12cc1538241002d004e0018005004a001c00680110036003400980310cf9004e0008003000a00940068011001e004c3468685009a1a241bb83370c0a011403e812d0caa1a0c0b881c90cfd004e0018005004a00340088013003d004610b84b30a120e3408b8011072a0e5c24c849b00420a140174017899a0ca40f584d080270d0c000800704e603b4351805300fa072434e400f893a0d3c10d400580060054003801309fa0074393863f0c861a1c37883f107fa0fd41fc8173029e1bfc0078725000a005c36786a1035202ac0388714803b000c0098007004a0fc41fa83f9000a006a007c02d001e0072002c08909fa090c00281a50676191a009c003042e005400380130e4e1ca431f864307e20fd41fc814f0e4a0034350831700021bc438e80d906f6005c08080c10d9d005e24c815680270f840018007001a005c1fe83f507f200cc0148001004e00b400940338c2603b430c4029801a005c26483f907ea0ff41f883e10006085c0038001004e053c0ab8101002700a4009868d0ce61a2433c8377041100a637b86f30d8e1ba41bb841d0449) (ReplayFast.packedGroup 3 0x3419680190002011c11e8011048e08e40ea801309520fc40a784fb032e104c0b24011800600941ae80b107d2010c01180470b360b2410f84a9065a00641f6832f026208f4003801709a2006c24c812709f600440a74017843e12a41ae802b0002011c11e83f10266053c00e801702e6020427e84c905f610a4165830b0e460784334401d800212a427d81a508a6065c26482fb05961ea43eb87d9061607f436f401b80060d74254821f09a20f4c277823d002e006c08d811f07be0cbc08c401b87d202c4021802308520a4c0aa8418802f12a42788345024d004e167803509f60e840ac816480230d7408f83df0282)) (q (ReplayFast.packedGroup 2 0x340018015000e087c00787270e521c9437086a109520e0c0578047062e0004378866b0e3a136406c823500160bfc1bd86cf000a17ec294844d01c20a2c03483ed065a166c38a832f08a60262002c4d9083a0014158400f801a000c023800f0c3203bc306400f80060034023800f0006087c01284a906ba) (ReplayFast.packedGroup 0 0xa000c0008083001100160018005016e00041f68008800b)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15546 : (runProg 6 (evenMask 217) (s15546,get4 s15546 0) p15546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [40] 0 0 (by decide))
  have Z6613 := (m.poolC false [30, 53] [40] 0 0 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  intro h16 h32 h70 h78 h84 h90 h94 h102 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 Z714 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s15546 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1385,Z2681,Z3876⟩,⟨Z342,Z1885,Z2892,(R (R (R Z5013 u32 32) u96 96) u102 102)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u109 (R u107 Z2129 107) 109),Z3276,(R (R Z5757 u32 32) u96 96)⟩,⟨Z1159,(R u45 (R u43 Z2393 43) 45),Z3653,(R Z7234 u74 74)⟩⟩,⟨⟨(R u65 Z30 65),(R u90 (R u84 Z1454 84) 90),Z2752,(R (R (R Z4331 u32 32) u86 86) u96 96)⟩,⟨(R u1 Z414 1),(R Z1966 u6 6),(R Z2993 u126 126),(R (R Z5272 u32 32) u96 96)⟩,⟨(R u84 Z971 84),(R u43 Z2225 43),Z3337,(R (R Z5776 u32 32) u96 96)⟩,⟨Z1182,(R u113 Z2506 113),Z3708,Z7484⟩⟩,⟨⟨(R u84 Z179 84),(R u127 Z1616 127),Z2816,(R (R Z4571 u32 32) u96 96)⟩,⟨(R u107 Z558 107),Z2050,Z3074,(R (R (R Z5470 u32 32) u86 86) u96 96)⟩,⟨(R u84 Z1037 84),(R u43 Z2248 43),Z3501,(R Z6758 u74 74)⟩,⟨Z1204,(R u49 Z2531 49),Z3762,Z7624⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z1782 u102 102),Z2861,(R (R (R Z4849 u32 32) u93 93) u96 96)⟩,⟨Z750,Z2068,Z3179,(R (R Z5667 u32 32) u96 96)⟩,⟨Z1096,(R u45 Z2300 45),Z3553,Z6857⟩,⟨(R u90 Z1283 90),Z2628,Z3830,Z7839⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),Z1411,(R u113 Z2712 113),Z3881⟩,⟨Z349,Z1889,Z2942,(R (R Z5017 u32 32) u96 96)⟩,⟨(R (R Z907 u20 20) u26 26),Z2155,(R u127 Z3295 127),(R (R (R Z5762 u32 32) u96 96) u102 102)⟩,⟨Z1165,Z2456,Z3671,(R Z7279 u74 74)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1487 u30 30),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z4514 u32 32) u93 93) u96 96)⟩,⟨(R (R Z480 u14 14) u26 26),Z1996,(R u127 (R u107 Z3031 107) 127),(R (R (R Z5421 u32 32) u86 86) u96 96)⟩,⟨(R u84 Z1017 84),(R u107 Z2230 107),Z3460,(R (R (R Z5781 u32 32) u96 96) u126 126)⟩,⟨Z1187,(R u113 Z2511 113),Z3716,Z7553⟩⟩,⟨⟨Z185,(R u49 (R u1 Z1688 1) 49),Z2823,(R (R Z4577 u32 32) u96 96)⟩,⟨(R u16 Z582 16),Z2054,Z3089,(R (R Z5542 u32 32) u96 96)⟩,⟨Z1042,(R u43 Z2252 43),Z3519,Z6806⟩,⟨(R (R Z1222 u20 20) u32 32),(R u113 Z2553 113),Z3773,Z7648⟩⟩,⟨⟨Z309,(R u107 Z1815 107),Z2868,(R (R Z4862 u32 32) u96 96)⟩,⟨(R (R Z776 u77 77) u111 111),Z2082,(R Z3183 u30 30),(R (R (R Z5708 u32 32) u93 93) u96 96)⟩,⟨(R Z1117 u30 30),(R u45 Z2310 45),Z3572,Z6871⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z2652 u20 20),Z3854,(R u94 (R u90 Z1338 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R (R Z1435 u20 20) u26 26) u32 32),(R u113 Z2719 113),(R (R Z4081 u32 32) u96 96)⟩,⟨(R Z376 u6 6),(R u109 Z1931 109),Z2957,(R (R (R Z5212 u32 32) u86 86) u96 96)⟩,⟨Z953,Z2178,(R (R Z3316 u96 96) u126 126),(R (R (R (R Z5766 u32 32) u96 96) u102 102) u126 126)⟩,⟨Z1170,(R (R (R Z2485 u80 80) u110 110) u111 111),Z3677,Z7413⟩⟩,⟨⟨(R u1 Z100 1),Z1572,Z2790,(R (R (R Z4558 u32 32) u96 96) u102 102)⟩,⟨(R u107 Z542 107),Z2021,(R u127 (R u107 Z3042 107) 127),(R Z5450 u86 86)⟩,⟨(R u84 Z1022 84),(R u107 Z2240 107),Z3465,(R Z5789 u102 102)⟩,⟨Z1191,(R u113 Z2516 113),Z3733,Z7572⟩⟩,⟨⟨Z194,Z1731,(R u127 Z2831 127),(R (R (R Z4582 u32 32) u96 96) u126 126)⟩,⟨(R (R Z614 u74 74) u80 80),Z2060,Z3102,(R (R Z5547 u32 32) u96 96)⟩,⟨Z1065,(R u107 Z2272 107),Z3528,Z6814⟩,⟨Z1237,Z2575,Z3795,Z7684⟩⟩,⟨⟨Z330,Z1843,Z2879,(R (R (R Z4866 u32 32) u96 96) u126 126)⟩,⟨(R u16 Z795 16),Z2092,(R u127 Z3246 127),(R (R (R Z5712 u32 32) u93 93) u96 96)⟩,⟨Z1150,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z3585,(R Z7189 u74 74)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R u84 Z2663 84),Z3861,(R u94 (R u90 Z1351 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u90 Z1442 90),Z2731,(R (R Z4214 u32 32) u96 96)⟩,⟨Z386,Z1949,(R u90 Z2976 90),(R (R Z5268 u32 32) u96 96)⟩,⟨(R Z960 u20 20),(R (R Z2206 u74 74) u110 110),Z3320,(R (R Z5771 u32 32) u96 96)⟩,⟨Z1178,(R u49 Z2495 49),Z3683,Z7426⟩⟩,⟨⟨Z141,Z1589,Z2797,(R (R Z4566 u32 32) u96 96)⟩,⟨(R u107 Z551 107),(R Z2046 u111 111),Z3065,(R (R (R Z5466 u32 32) u86 86) u96 96)⟩,⟨(R u84 Z1028 84),(R u43 Z2244 43),Z3491,Z6625⟩,⟨Z1196,Z2522,Z3758,Z7596⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z1778 u102 102),Z2844,(R (R (R Z4803 u32 32) u86 86) u96 96)⟩,⟨(R u45 Z634 45),Z2064,(R u45 Z3115 45),(R (R Z5663 u32 32) u96 96)⟩,⟨(R (R Z1090 u86 86) u93 93),(R u107 Z2276 107),Z3536,Z6825⟩,⟨Z1267,(R u113 Z2602 113),Z3826,Z7804⟩⟩,⟨⟨Z335,Z1863,Z2887,(R (R Z4969 u32 32) u96 96)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z2098 u102 102),(R u127 (R Z3262 u111 111) 127),(R (R (R Z5753 u32 32) u96 96) u102 102)⟩,⟨Z1154,(R u45 Z2334 45),Z3596,(R Z7217 u74 74)⟩,⟨Z1362,(R u84 Z2672 84),Z3868,Z1362⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1397,(R u49 Z2688 49),Z3877⟩,⟨Z343,Z1886,Z2893,(R (R Z5014 u32 32) u96 96)⟩,⟨Z883,(R u109 (R u107 Z2139 107) 109),Z3278,(R (R Z5758 u32 32) u96 96)⟩,⟨Z1160,(R u45 (R u43 Z2395 43) 45),Z3654,(R Z7251 u74 74)⟩⟩,⟨⟨(R u65 Z34 65),(R u90 Z1455 90),Z2754,(R (R (R Z4332 u32 32) u86 86) u96 96)⟩,⟨(R (R Z455 u74 74) u77 77),(R Z1967 u6 6),Z2999,(R (R Z5273 u32 32) u96 96)⟩,⟨(R u84 Z972 84),(R u107 Z2226 107),Z3399,(R (R (R Z5777 u32 32) u96 96) u126 126)⟩,⟨Z1183,(R u113 Z2507 113),Z3710,Z7489⟩⟩,⟨⟨(R u84 Z181 84),(R u127 Z1617 127),(R u127 Z2818 127),(R (R Z4572 u32 32) u96 96)⟩,⟨Z565,Z2051,Z3075,(R (R (R (R Z5471 u32 32) u86 86) u96 96) u126 126)⟩,⟨(R u84 Z1038 84),(R u43 Z2249 43),Z3503,(R Z6760 u74 74)⟩,⟨Z1205,(R u49 Z2532 49),Z3763,Z7626⟩⟩,⟨⟨(R (R (R u70 Z296 70) u86 86) u102 102),Z1784,Z2864,(R (R Z4859 u32 32) u96 96)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),Z2069,(R Z3180 u30 30),(R (R Z5668 u32 32) u96 96)⟩,⟨Z1099,(R u45 Z2305 45),Z3555,Z6863⟩,⟨(R u90 Z1284 90),Z2634,Z3831,(R u90 Z1284 90)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),Z1413,(R u113 Z2713 113),Z3889⟩,⟨Z353,Z1890,Z2946,(R (R Z5018 u32 32) u96 96)⟩,⟨(R Z908 u26 26),Z2175,(R u127 Z3296 127),(R (R (R Z5763 u32 32) u96 96) u102 102)⟩,⟨Z1166,(R (R Z2482 u110 110) u111 111),Z3672,(R Z7282 u74 74)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1488 u30 30),(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z4516 u32 32) u93 93) u96 96)⟩,⟨(R u43 Z519 43),Z2017,(R u107 Z3035 107),(R Z5427 u86 86)⟩,⟨(R u84 Z1019 84),(R u107 Z2234 107),Z3462,(R (R Z5783 u32 32) u96 96)⟩,⟨Z1188,(R u113 Z2512 113),Z3718,Z7558⟩⟩,⟨⟨(R u84 Z186 84),(R u113 (R u65 Z1714 65) 113),(R u127 Z2827 127),(R (R Z4578 u32 32) u96 96)⟩,⟨Z599,Z2055,Z3091,(R (R (R Z5543 u32 32) u96 96) u102 102)⟩,⟨Z1044,(R u107 Z2269 107),Z3521,Z6808⟩,⟨(R (R Z1223 u20 20) u32 32),(R u113 Z2555 113),Z3774,Z7663⟩⟩,⟨⟨Z310,(R u107 Z1818 107),Z2869,(R (R Z4863 u32 32) u96 96)⟩,⟨(R u16 Z782 16),Z2083,(R Z3184 u30 30),(R (R (R (R Z5709 u32 32) u93 93) u96 96) u102 102)⟩,⟨(R (R Z1119 u6 6) u30 30),(R u45 Z2311 45),Z3578,Z6872⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z2653 u20 20),Z3858,(R u94 (R u90 Z1340 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1437 u20 20) u26 26),(R u113 Z2720 113),(R (R Z4082 u32 32) u96 96)⟩,⟨(R u70 Z380 70),(R u109 Z1936 109),Z2958,(R (R Z5225 u32 32) u96 96)⟩,⟨(R Z957 u20 20),(R Z2202 u110 110),Z3317,(R (R Z5768 u32 32) u96 96)⟩,⟨Z1175,(R (R Z2486 u80 80) u111 111),Z3679,Z7415⟩⟩,⟨⟨(R u65 Z115 65),Z1583,Z2791,(R (R (R Z4560 u32 32) u96 96) u102 102)⟩,⟨(R u107 Z545 107),Z2025,(R u127 (R u107 Z3044 107) 127),(R (R (R (R Z5454 u32 32) u86 86) u93 93) u96 96)⟩,⟨(R u84 Z1025 84),(R (R u107 Z2241 107) u111 111),Z3471,Z6006⟩,⟨Z1192,(R u113 Z2518 113),Z3735,Z7576⟩⟩,⟨⟨(R u1 Z206 1),Z1742,(R u127 Z2833 127),(R (R (R Z4584 u32 32) u96 96) u126 126)⟩,⟨(R Z615 u74 74),Z2061,Z3103,(R (R Z5548 u32 32) u96 96)⟩,⟨Z1068,(R u107 Z2273 107),Z3531,Z6816⟩,⟨(R u84 Z1246 84),(R u49 Z2576 49),Z3818,Z7748⟩⟩,⟨⟨Z331,Z1858,Z2880,(R (R Z4927 u32 32) u96 96)⟩,⟨(R (R u16 (R Z798 u14 14) 16) u32 32),Z2093,(R u127 (R Z3258 u111 111) 127),(R (R (R Z5713 u32 32) u93 93) u96 96)⟩,⟨Z1151,(R u45 Z2330 45),Z3589,(R Z7190 u74 74)⟩,⟨(R u90 (R Z1357 u74 74) 90),Z2665,Z3862,(R u90 (R Z1357 u74 74) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u90 Z1443 90),Z2748,(R (R Z4216 u32 32) u96 96)⟩,⟨(R u70 Z392 70),Z1955,(R u90 Z2987 90),(R (R (R Z5269 u32 32) u96 96) u102 102)⟩,⟨Z962,(R u43 Z2213 43),Z3322,(R (R (R Z5772 u32 32) u96 96) u126 126)⟩,⟨Z1179,(R u49 Z2496 49),Z3684,Z7432⟩⟩,⟨⟨Z159,(R Z1593 u32 32),(R Z2808 u63 63),(R (R Z4568 u32 32) u96 96)⟩,⟨(R u107 Z554 107),(R Z2047 u111 111),Z3067,(R (R (R Z5467 u32 32) u86 86) u96 96)⟩,⟨(R u84 Z1031 84),(R u43 Z2245 43),Z3493,Z6677⟩,⟨Z1197,(R u49 Z2524 49),Z3759,Z7608⟩⟩,⟨⟨(R u65 Z232 65),(R Z1779 u102 102),Z2847,(R (R Z4816 u32 32) u96 96)⟩,⟨(R u45 Z637 45),Z2065,(R u127 (R u109 Z3143 109) 127),(R (R (R Z5664 u32 32) u96 96) u102 102)⟩,⟨(R Z1091 u86 86),(R u107 Z2277 107),Z3545,Z6833⟩,⟨(R Z1276 u26 26),(R u113 Z2605 113),Z3827,Z7819⟩⟩,⟨⟨Z336,Z1876,Z2888,(R (R Z4992 u32 32) u96 96)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2100,(R u127 (R Z3263 u111 111) 127),(R (R Z5754 u32 32) u96 96)⟩,⟨Z1155,(R u45 Z2335 45),Z3606,(R Z7221 u74 74)⟩,⟨Z1364,(R u84 Z2673 84),Z3873,Z1364⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1407,(R u49 Z2694 49),Z3878⟩,⟨Z346,Z1887,(R u49 Z2902 49),(R (R Z5015 u32 32) u96 96)⟩,⟨(R (R Z904 u20 20) u26 26),(R u109 (R u107 Z2140 107) 109),Z3281,(R (R (R Z5759 u32 32) u96 96) u126 126)⟩,⟨Z1161,Z2435,Z3656,(R Z7253 u74 74)⟩⟩,⟨⟨(R u1 Z43 1),(R u84 Z1459 84),(R (R Z2781 u102 102) u126 126),(R (R Z4384 u32 32) u96 96)⟩,⟨Z463,(R Z1968 u6 6),(R u43 Z3002 43),(R (R Z5274 u32 32) u96 96)⟩,⟨Z988,(R u107 Z2228 107),Z3412,(R (R Z5779 u32 32) u96 96)⟩,⟨Z1184,(R u113 Z2508 113),Z3712,Z7493⟩⟩,⟨⟨(R u84 Z183 84),(R u127 Z1618 127),(R u127 Z2821 127),(R (R Z4574 u32 32) u96 96)⟩,⟨(R u16 Z576 16),Z2052,Z3077,(R (R Z5522 u32 32) u96 96)⟩,⟨(R u84 Z1039 84),(R u43 Z2250 43),Z3506,Z6787⟩,⟨Z1211,(R u113 Z2549 113),Z3765,Z7628⟩⟩,⟨⟨Z300,(R u43 Z1789 43),Z2866,(R (R (R Z4860 u32 32) u96 96) u102 102)⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z2080,(R Z3181 u30 30),(R (R (R Z5670 u32 32) u96 96) u126 126)⟩,⟨Z1102,(R u45 Z2306 45),Z3557,Z6869⟩,⟨(R Z1306 u93 93),Z2645,Z3842,(R Z1306 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1423,(R u113 Z2714 113),(R (R Z4010 u32 32) u96 96)⟩,⟨(R u16 Z361 16),(R u45 Z1892 45),Z2947,(R (R (R Z5019 u32 32) u96 96) u126 126)⟩,⟨(R u90 (R u84 Z924 84) 90),Z2176,(R u127 Z3298 127),(R (R (R Z5764 u32 32) u96 96) u102 102)⟩,⟨Z1167,(R (R (R Z2483 u80 80) u110 110) u111 111),Z3674,(R Z7288 u74 74)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R Z1489 u30 30),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R Z4554 u32 32) u96 96)⟩,⟨(R u43 Z522 43),Z2018,(R u127 (R u107 Z3037 107) 127),(R Z5428 u86 86)⟩,⟨(R u84 Z1020 84),(R u107 Z2238 107),Z3463,(R (R (R Z5784 u32 32) u96 96) u126 126)⟩,⟨Z1189,(R u113 Z2513 113),Z3719,Z7568⟩⟩,⟨⟨(R u84 Z187 84),(R u113 (R u65 Z1720 65) 113),(R u127 Z2828 127),(R (R Z4579 u32 32) u96 96)⟩,⟨(R (R Z612 u74 74) u80 80),Z2057,Z3100,(R (R Z5545 u32 32) u96 96)⟩,⟨Z1051,(R u107 Z2270 107),Z3522,Z6812⟩,⟨(R u84 Z1233 84),(R u113 Z2556 113),Z3793,Z7669⟩⟩,⟨⟨Z320,Z1837,Z2870,(R (R Z4864 u32 32) u96 96)⟩,⟨(R u16 Z784 16),Z2084,(R u127 Z3239 127),(R (R (R Z5710 u32 32) u93 93) u96 96)⟩,⟨Z1148,(R u45 Z2312 45),Z3581,Z6873⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z2654 u20 20),Z3859,(R u94 (R u90 Z1344 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z1439 u20 20) u26 26) u32 32),(R u113 Z2725 113),(R (R Z4083 u32 32) u96 96)⟩,⟨(R u70 Z382 70),(R Z1939 u102 102),Z2963,(R (R Z5248 u32 32) u96 96)⟩,⟨(R Z958 u20 20),(R (R Z2203 u74 74) u110 110),Z3318,(R (R Z5769 u32 32) u96 96)⟩,⟨Z1176,(R u49 Z2490 49),Z3680,Z7421⟩⟩,⟨⟨(R u65 Z117 65),Z1584,Z2793,(R (R Z4562 u32 32) u96 96)⟩,⟨(R u107 Z547 107),(R Z2043 u111 111),Z3052,(R (R (R Z5464 u32 32) u86 86) u96 96)⟩,⟨(R u84 Z1026 84),Z2242,Z3488,(R Z6229 u74 74)⟩,⟨Z1193,(R u113 Z2520 113),Z3739,Z7577⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z1743,Z2836,(R (R Z4741 u32 32) u96 96)⟩,⟨(R Z616 u80 80),Z2062,Z3104,(R (R (R Z5549 u32 32) u96 96) u126 126)⟩,⟨Z1084,(R u107 Z2274 107),Z3533,Z6817⟩,⟨(R (R Z1251 u86 86) u96 96),(R u49 Z2579 49),Z3821,Z7753⟩⟩,⟨⟨Z333,Z1859,Z2881,(R Z4952 u86 86)⟩,⟨(R u49 (R u1 Z840 1) 49),Z2094,(R u127 (R Z3260 u111 111) 127),(R (R (R Z5714 u32 32) u93 93) u96 96)⟩,⟨Z1152,(R u45 Z2331 45),Z3591,(R Z7198 u74 74)⟩,⟨Z1360,(R u84 Z2669 84),Z3863,Z1360⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u84 Z1447 84),Z2749,(R (R (R Z4329 u32 32) u86 86) u96 96)⟩,⟨Z398,Z1964,(R u90 Z2988 90),(R (R Z5270 u32 32) u96 96)⟩,⟨(R u84 Z967 84),(R u43 Z2217 43),Z3325,(R (R Z5774 u32 32) u96 96)⟩,⟨Z1180,(R u49 Z2500 49),Z3686,Z7449⟩⟩,⟨⟨Z174,(R (R Z1597 u32 32) u63 63),(R Z2809 u63 63),(R (R Z4569 u32 32) u96 96)⟩,⟨(R u107 Z556 107),(R Z2048 u111 111),Z3070,(R (R (R Z5468 u32 32) u86 86) u96 96)⟩,⟨(R u84 Z1032 84),(R u43 Z2246 43),Z3498,Z6742⟩,⟨Z1198,(R u49 Z2526 49),Z3760,Z7609⟩⟩,⟨⟨(R u65 Z239 65),(R Z1780 u102 102),Z2853,(R (R Z4839 u32 32) u96 96)⟩,⟨(R u45 Z638 45),Z2066,(R u127 (R u109 Z3145 109) 127),(R (R Z5665 u32 32) u96 96)⟩,⟨(R (R Z1093 u86 86) u93 93),(R u107 Z2278 107),Z3546,Z6842⟩,⟨(R Z1278 u26 26),(R u113 Z2614 113),Z3828,Z7821⟩⟩,⟨⟨Z340,Z1879,Z2889,(R (R (R Z5002 u32 32) u93 93) u96 96)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2101 u102 102),Z3264,(R (R Z5755 u32 32) u96 96)⟩,⟨Z1157,(R u45 Z2337 45),Z3620,(R Z7223 u74 74)⟩,⟨Z1365,(R u84 Z2674 84),Z3874,Z1365⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1408,(R u113 Z2708 113),Z3879⟩,⟨Z347,Z1888,(R u113 Z2928 113),(R (R Z5016 u32 32) u96 96)⟩,⟨(R (R Z905 u20 20) u26 26),(R u109 (R u107 Z2141 107) 109),(R (R Z3289 u32 32) u63 63),(R (R (R Z5761 u32 32) u96 96) u102 102)⟩,⟨Z1164,(R u16 Z2455 16),Z3658,(R Z7272 u74 74)⟩⟩,⟨⟨(R u1 Z44 1),Z1477,(R (R Z2782 u86 86) u126 126),(R (R Z4476 u32 32) u96 96)⟩,⟨Z474,(R Z1969 u6 6),(R u43 Z3009 43),(R (R (R Z5275 u32 32) u96 96) u126 126)⟩,⟨(R u84 Z1016 84),(R u107 Z2229 107),Z3415,(R (R Z5780 u32 32) u96 96)⟩,⟨Z1185,(R u113 Z2509 113),Z3713,Z7494⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1619 u93 93) u96 96),(R u127 Z2822 127),(R (R Z4576 u32 32) u96 96)⟩,⟨(R u16 Z577 16),Z2053,Z3078,(R (R (R Z5532 u32 32) u93 93) u96 96)⟩,⟨(R u84 Z1041 84),(R u43 Z2251 43),Z3517,Z6800⟩,⟨Z1217,(R u113 Z2551 113),Z3767,Z7629⟩⟩,⟨⟨Z308,(R u43 Z1793 43),Z2867,(R (R Z4861 u32 32) u96 96)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z2081,(R Z3182 u30 30),(R Z5680 u102 102)⟩,⟨Z1108,(R u45 Z2309 45),Z3559,Z6870⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z2650 u20 20),Z3847,(R u94 (R u90 Z1334 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R (R (R Z1434 u20 20) u26 26) u32 32),(R u113 Z2718 113),(R (R Z4012 u32 32) u96 96)⟩,⟨(R u16 Z362 16),(R u109 Z1930 109),Z2952,Z5023⟩,⟨Z936,Z2177,Z3307,(R (R (R Z5765 u32 32) u96 96) u102 102)⟩,⟨Z1169,(R (R (R Z2484 u80 80) u110 110) u111 111),Z3675,Z7398⟩⟩,⟨⟨(R u65 Z71 65),(R Z1490 u30 30),Z2787,(R (R Z4556 u32 32) u96 96)⟩,⟨(R u43 Z531 43),Z2020,(R u107 Z3041 107),(R (R (R Z5444 u32 32) u86 86) u96 96)⟩,⟨(R u84 Z1021 84),(R u107 Z2239 107),Z3464,(R (R (R Z5786 u32 32) u96 96) u126 126)⟩,⟨Z1190,(R u113 Z2515 113),Z3722,Z7570⟩⟩,⟨⟨Z189,(R u113 (R u65 Z1723 65) 113),(R u127 Z2830 127),(R (R Z4580 u32 32) u96 96)⟩,⟨(R (R Z613 u74 74) u80 80),Z2058,Z3101,(R (R Z5546 u32 32) u96 96)⟩,⟨Z1064,(R u107 Z2271 107),Z3527,Z6813⟩,⟨(R u84 Z1234 84),(R u113 Z2558 113),Z3794,Z7683⟩⟩,⟨⟨Z328,Z1840,Z2873,(R (R Z4865 u32 32) u96 96)⟩,⟨(R u16 Z786 16),Z2085,(R u127 Z3241 127),(R (R (R Z5711 u32 32) u93 93) u96 96)⟩,⟨Z1149,(R u109 Z2325 109),Z3582,Z6879⟩,⟨(R u94 (R u90 Z1346 90) 94),Z2659,Z3860,(R u94 (R u90 Z1346 90) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u90 (R u84 Z1441 84) 90),(R u113 Z2726 113),(R (R Z4084 u32 32) u96 96)⟩,⟨(R u70 Z383 70),Z1944,(R Z2970 u26 26),(R (R (R Z5258 u32 32) u93 93) u96 96)⟩,⟨(R Z959 u20 20),(R (R Z2204 u74 74) u110 110),Z3319,(R (R Z5770 u32 32) u96 96)⟩,⟨Z1177,(R u49 Z2491 49),Z3682,Z7424⟩⟩,⟨⟨(R u65 Z126 65),Z1586,Z2794,(R (R Z4564 u32 32) u96 96)⟩,⟨(R u107 Z548 107),(R Z2044 u111 111),Z3063,(R (R (R (R Z5465 u32 32) u86 86) u96 96) u102 102)⟩,⟨(R u84 Z1027 84),(R u43 Z2243 43),Z3489,Z6613⟩,⟨Z1194,(R u113 Z2521 113),Z3756,Z7593⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z1772,Z2840,(R (R Z4774 u32 32) u96 96)⟩,⟨(R (R Z617 u74 74) u80 80),Z2063,Z3105,(R (R (R Z5653 u32 32) u93 93) u96 96)⟩,⟨(R (R Z1089 u86 86) u93 93),(R u107 Z2275 107),Z3534,Z6823⟩,⟨Z1254,(R u49 Z2588 49),Z3823,Z7755⟩⟩,⟨⟨Z334,Z1862,Z2882,(R (R (R Z4956 u32 32) u86 86) u96 96)⟩,⟨(R u49 (R u1 Z846 1) 49),Z2095,(R u127 (R Z3261 u111 111) 127),(R (R (R (R Z5715 u32 32) u93 93) u96 96) u126 126)⟩,⟨Z1153,(R u45 Z2332 45),Z3595,(R Z7215 u74 74)⟩,⟨Z1361,Z2671,Z3866,Z1361⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u90 (R u84 Z1453 84) 90),Z2750,(R (R (R Z4330 u32 32) u86 86) u96 96)⟩,⟨(R Z404 u80 80),(R Z1965 u6 6),(R u90 Z2992 90),(R (R Z5271 u32 32) u96 96)⟩,⟨(R u84 Z969 84),(R u43 Z2222 43),Z3328,(R (R Z5775 u32 32) u96 96)⟩,⟨Z1181,(R u49 Z2505 49),Z3707,Z7464⟩⟩,⟨⟨(R u84 Z175 84),Z1615,(R u127 Z2815 127),(R (R Z4570 u32 32) u96 96)⟩,⟨(R u107 Z557 107),Z2049,Z3073,(R (R (R Z5469 u32 32) u86 86) u96 96)⟩,⟨(R u84 Z1036 84),(R u43 Z2247 43),Z3500,(R Z6751 u74 74)⟩,⟨Z1201,(R u49 Z2529 49),Z3761,Z7614⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z1781,Z2858,Z4840⟩,⟨Z724,Z2067,Z3169,(R (R Z5666 u32 32) u96 96)⟩,⟨(R Z1094 u93 93),(R u45 Z2299 45),Z3551,Z6844⟩,⟨(R Z1279 u26 26),Z2626,Z3829,Z7838⟩⟩,⟨⟨Z341,Z1884,Z2891,(R (R Z5012 u32 32) u96 96)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 (R u43 Z2103 43) 45),Z3275,(R (R Z5756 u32 32) u96 96)⟩,⟨Z1158,(R u45 (R u43 Z2383 43) 45),Z3652,(R Z7226 u74 74)⟩,⟨Z1371,Z2675,Z3875,Z1371⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15546 ok15546)
