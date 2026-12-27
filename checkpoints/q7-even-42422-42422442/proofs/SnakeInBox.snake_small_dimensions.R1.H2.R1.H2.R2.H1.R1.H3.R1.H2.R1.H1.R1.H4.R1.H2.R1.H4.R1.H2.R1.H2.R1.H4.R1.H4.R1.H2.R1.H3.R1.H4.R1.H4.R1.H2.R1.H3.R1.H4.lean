import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s27790 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 57349) (lf 57349)) (node (lf 26941189349391) (lf 7600923344060025405484) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560226109437932765320) (lf 7231970431693979353102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104396091627)) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 16174817457) (lf 9298239977124063477814) (lf 16174817457) (lf 16174817457)) (node (lf 1080987069898670280) (lf 8707718976887310499876) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192074449)) (node (node (lf 1237127) (lf 954868685058244672) (lf 1237127) (lf 1237127)) (node (lf 138001528610995) (lf 8855446074954330406990) (lf 138001528610995) (lf 138001528610995)) (node (lf 137453719142602) (lf 9445777894319919530026) (lf 137453719142602) (lf 137453719142602)) (lf 8523833403)) (node (node (lf 11208532105) (lf 9297978751853001097240) (lf 11208532105) (lf 11208532105)) (node (lf 35738222010417) (lf 7231862342004387381256) (lf 35738222010417) (lf 35738222010417)) (node (lf 15638241445) (lf 9445669817824467091516) (lf 15638241445) (lf 15638241445)) (lf 3219847))) (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 61027123585039) (lf 8264961095818015064110) (lf 61027123585039) (lf 61027123585039)) (node (lf 12249124497688531386436) (lf 7010528441314304147476) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 69826572574767)) (node (node (lf 113811198697611) (lf 1080953530968047640) (lf 113811198697611) (lf 113811198697611)) (node (lf 16443220147) (lf 1008908579568877626) (lf 16443220147) (lf 16443220147)) (node (lf 8117540287063797563540) (lf 7674638259462424887334) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9445818464107210014896)) (node (node (lf 1548437) (lf 123158389325900) (lf 1548437) (lf 1548437)) (node (lf 12953559227) (lf 950373879711924232) (lf 12953559227) (lf 12953559227)) (node (lf 1040479) (lf 9002857881465015205936) (lf 1040479) (lf 1040479)) (lf 114852675792889672658288700)) (node (node (lf 90067113590792198824411146) (lf 8855301930079440338968) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 140750441922748) (lf 6936768480020026228744) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577847527) (lf 9445795923012080205892) (lf 16577847527) (lf 16577847527)) (lf 3195157))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 131404458746027) (lf 927837185985052718) (lf 131404458746027) (lf 131404458746027)) (node (lf 1071971074416656582) (lf 9445579723841686962196) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1080995317645164718)) (node (node (lf 1225023082331226120) (lf 107214061273134) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 31339772796967) (lf 8265069192104676802624) (lf 31339772796967) (lf 31339772796967)) (node (lf 1630359) (lf 6936768498711723900970) (lf 1630359) (lf 1630359)) (lf 1675407238955302996)) (node (node (lf 352291) (lf 138551552360572) (lf 352291) (lf 352291)) (node (lf 16980091053) (lf 950363986388828202) (lf 16980091053) (lf 16980091053)) (node (lf 876611) (lf 8781713125362212110384) (lf 876611) (lf 876611)) (lf 9445872513899808129212)) (node (node (lf 8633913991695749628042) (lf 8855364980474223640600) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1026930679425286276) (lf 8707709954294892953608) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16175145189) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3178869) (lf 10134610055) (lf 10134610055)) (node (lf 4362477615) (lf 7379562420672666271798) (lf 4362477615) (lf 4362477615)) (node (lf 62127843418185) (lf 8560081973902582349860) (lf 62127843418185) (lf 62127843418185)) (lf 70926084186193)) (node (node (lf 10268876933) (lf 1135007172595253302) (lf 10268876933) (lf 10268876933)) (node (lf 171527639580696) (lf 1080973869248512072) (lf 171527639580696) (lf 171527639580696)) (node (lf 15101272217) (lf 7010609518202224869418) (lf 15101272217) (lf 15101272217)) (lf 2023655)) (node (node (lf 15369347237) (lf 7379481339386699038744) (lf 15369347237) (lf 15369347237)) (node (lf 12953575611) (lf 1071972722408276028) (lf 12953575611) (lf 12953575611)) (node (lf 1597603) (lf 1153035862406725688) (lf 1597603) (lf 1597603)) (lf 70926889525345)) (node (node (lf 130304007577771) (lf 8264925065921484406828) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729259970569) (lf 6936642382528994508814) (lf 57729259970569) (lf 57729259970569)) (lf 16846282987) (lf 3359031)))) (node (node (node (node (lf 90119) (lf 3408201) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 9298023798844391161900) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663051) (lf 8781496933888400261134) (lf 1663051) (lf 1663051)) (lf 132507057823917)) (node (node (lf 1663115) (lf 783715955561054232) (lf 1663115) (lf 1663115)) (node (lf 11289920815357227327522) (lf 864793388137316410) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1728707) (lf 8560226089090658467876) (lf 1728707) (lf 1728707)) (lf 132507191877809)) (node (node (lf 1677893641) (lf 1008911876090257472) (lf 1677893641) (lf 1677893641)) (node (lf 1126004373065261234) (lf 8855446078252865290324) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8389402717) (lf 6936777509209513541680) (lf 8389402717) (lf 8389402717)) (lf 16846315707)) (node (node (lf 15637733513) (lf 837753098675372056) (lf 15637733513) (lf 15637733513)) (node (lf 70922862567473) (lf 6936723444023752441864) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443547845) (lf 9445777904215524180028) (lf 16443547845) (lf 16443547845)) (lf 3449251))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 97318524510351) (lf 8264979110216524578862) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028331806735) (lf 792714902036152340) (lf 61028331806735) (lf 61028331806735)) (lf 110620845065368920025317422)) (node (node (lf 13892968591) (lf 83571339714584) (lf 13892968591) (lf 13892968591)) (node (lf 12684927125) (lf 900825483691229248) (lf 12684927125) (lf 12684927125)) (node (lf 729159) (lf 7010609516003201613862) (lf 729159) (lf 729159)) (lf 1990771)) (node (node (lf 12819030159) (lf 1135020368882270286) (lf 12819030159) (lf 12819030159)) (node (lf 12685107373) (lf 950352989795991572) (lf 12685107373) (lf 12685107373)) (node (lf 141302345441489) (lf 9445588746434104508464) (lf 141302345441489) (lf 141302345441489)) (lf 141304224768245)) (node (node (lf 90068884532267569981440010) (lf 8265042148516679974936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 565315) (lf 8707655911099364409352) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 8781713142954398154832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195173))) (node (node (node (lf 1613957) (lf 3342697) (lf 1613957) (lf 1613957)) (node (lf 131403384938639) (lf 8265096203806836424750) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071970524325265550) (lf 765702100364902436) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 70926084202605)) (node (node (lf 12013707411) (lf 1080971124630487086) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 8265096213702441074752) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288981) (lf 8707655929791062081578) (lf 6510288981) (lf 6510288981)) (lf 16443662549)) (node (node (lf 1400995) (lf 7084324427007554584600) (lf 1400995) (lf 1400995)) (node (lf 35738356244527) (lf 1062965521945559082) (lf 35738356244527) (lf 35738356244527)) (node (lf 1990885) (lf 8707709977384637136946) (lf 1990885) (lf 1990885)) (lf 115457138711704186634747998)) (node (node (lf 59926672416811) (lf 8855392002071987912728) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302198343) (lf 7674701293364533772296) (lf 5302198343) (lf 5302198343)) (lf 1974505) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446957) (lf 8855301946572114755638) (lf 62126769446957) (lf 62126769446957)) (node (lf 7583965261) (lf 846766893926121508) (lf 7583965261) (lf 7583965261)) (lf 70926084153393)) (node (node (lf 1220741) (lf 900827140340645946) (lf 1220741) (lf 1220741)) (node (lf 34638710399019) (lf 1008916276150272072) (lf 34638710399019) (lf 34638710399019)) (node (lf 761931) (lf 8707709972986590625834) (lf 761931) (lf 761931)) (lf 17249001717)) (node (node (lf 10847144907794593103878) (lf 8264925054926368129048) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 105015911309487) (lf 1153035862406848592) (lf 105015911309487) (lf 105015911309487)) (node (lf 7852597349) (lf 7231979464182001549372) (lf 7852597349) (lf 7852597349)) (lf 17249050865)) (node (node (lf 11879686309) (lf 7379517379178834346028) (lf 11879686309) (lf 11879686309)) (node (lf 114912455614661) (lf 6936723447322287325198) (lf 114912455614661) (lf 114912455614661)) (lf 15772246187) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637770743847) (lf 8265096202707324796972) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893197963) (lf 8781587005880947834894) (lf 13893197963) (lf 13893197963)) (lf 9298240007368016167084)) (node (node (lf 1417355) (lf 878304192119652376) (lf 1417355) (lf 1417355)) (node (lf 12550856883) (lf 8855301948771138011194) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 9445777891021384646692) (lf 48933972254741) (lf 48933972254741)) (lf 141303419347153)) (node (node (lf 5973155865) (lf 1135012670153392192) (lf 5973155865) (lf 5973155865)) (node (lf 35738222026797) (lf 1135023662786642004) (lf 35738222026797) (lf 35738222026797)) (node (lf 15101305045) (lf 1062946276330897456) (lf 15101305045) (lf 15101305045)) (lf 70926889607229)) (node (node (lf 15637815433) (lf 8855274908481676066840) (lf 15637815433) (lf 15637815433)) (node (lf 8657575985) (lf 765686707202113544) (lf 8657575985) (lf 8657575985)) (node (lf 1892455) (lf 9003083068043453907004) (lf 1892455) (lf 1892455)) (lf 3293449))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 131403519221927) (lf 864786791067549742) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929432590) (lf 8707655917696434176020) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192058063)) (node (node (lf 5435940873) (lf 837764099630121004) (lf 5435940873) (lf 5435940873)) (node (lf 103366039732372) (lf 900825487046672448) (lf 103366039732372) (lf 103366039732372)) (node (lf 1777875) (lf 8707709970787567370278) (lf 1777875) (lf 1777875)) (lf 16443662515)) (node (node (lf 12751913102) (lf 1080987066810892384) (lf 12751913102) (lf 12751913102)) (node (lf 139100906021037) (lf 950373881590972452) (lf 139100906021037) (lf 139100906021037)) (node (lf 140752589652176) (lf 9445615768031868780592) (lf 140752589652176) (lf 140752589652176)) (lf 141304224719085)) (node (node (lf 102815948431499) (lf 927825091357147160) (lf 102815948431499) (lf 102815948431499)) (node (lf 1613893) (lf 846751500763332616) (lf 1613893) (lf 1613893)) (node (lf 1621353597059760200) (lf 9445795942803289505896) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (node (lf 8781442908838841073806) (lf 1008901982499110958) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 8560054952304818077732) (lf 62127843434573) (lf 62127843434573)) (lf 62129856913489)) (node (node (lf 1243006692703223812) (lf 107214061682734) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 855784546461073558) (lf 8855446067257749012544) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288921) (lf 8707664936990316838954) (lf 6510288921) (lf 6510288921)) (lf 16443547861)) (node (node (lf 1315106069726666786) (lf 7822194189957278826520) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 69823350956079) (lf 950362887279837232) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990887) (lf 855787287454646328) (lf 1990887) (lf 1990887)) (lf 115457101795695841518534718)) (node (node (lf 33538393350181) (lf 9298167903037351002136) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503843527) (lf 8560226073697495678984) (lf 15503843527) (lf 15503843527)) (lf 7449976939) (lf 3457327))) (node (node (node (lf 10268778631) (lf 3391869) (lf 10268778631) (lf 10268778631)) (node (lf 11879702701) (lf 1008906378532192310) (lf 11879702701) (lf 11879702701)) (node (lf 7584096337) (lf 1153011673150717988) (lf 7584096337) (lf 7584096337)) (lf 111225898279995991998988336)) (node (node (lf 1237015) (lf 1080971125435793466) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 1080977167783411788) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007643) (lf 8707718980185845383210) (lf 1007643) (lf 1007643)) (lf 140753999134952)) (node (node (lf 11745419399) (lf 6863008534118911098904) (lf 11745419399) (lf 11745419399)) (node (lf 864796144299327662) (lf 7674485120582419595272) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7315693637) (lf 7674728343549600366652) (lf 7315693637) (lf 7315693637)) (lf 141304224686273)) (node (node (lf 15906250925) (lf 8855256905078282829868) (lf 15906250925) (lf 15906250925)) (node (lf 114912455598217) (lf 8707628892800135020558) (lf 114912455598217) (lf 114912455598217)) (lf 68727060930661) (lf 3277117)))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1335429) (lf 1335429)) (node (lf 61026049810447) (lf 1008900882987483180) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162629) (lf 6936723450620822208532) (lf 59928820162629) (lf 59928820162629)) (lf 1135039063399366828)) (node (node (lf 5301985295) (lf 107212584878104) (lf 5301985295) (lf 5301985295)) (node (lf 16308986035) (lf 1135009369000869946) (lf 16308986035) (lf 16308986035)) (node (lf 102762974726248130400632852) (lf 6936741474914936373286) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419314353)) (node (node (lf 118757524684948) (lf 109964249628744) (lf 118757524684948) (lf 118757524684948)) (node (lf 1423172670715281452) (lf 1135039055949430896) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1810645) (lf 7674692308155511570480) (lf 1810645) (lf 1810645)) (lf 70926889361469)) (node (node (lf 127554490237064) (lf 864774696439644184) (lf 127554490237064) (lf 127554490237064)) (node (lf 141300197744817) (lf 7674611221371986198536) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927719) (lf 9445777905315035807806) (lf 7449927719) (lf 7449927719)) (lf 3375377))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 105015105904807) (lf 8855301942174068244526) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967695) (lf 7231970434992514236436) (lf 131405666967695) (lf 131405666967695)) (lf 1080995317913796814)) (node (node (lf 401417) (lf 878304193596047406) (lf 401417) (lf 401417)) (node (lf 1098981675118133396) (lf 1080969471202000960) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1728711) (lf 9445669805729839185958) (lf 1728711) (lf 1728711)) (lf 2007157)) (node (node (lf 6510092313) (lf 123156242088032) (lf 6510092313) (lf 6510092313)) (node (lf 16980123837) (lf 950356289807319082) (lf 16980123837) (lf 16980123837)) (node (lf 942181) (lf 9445669811227397324848) (lf 942181) (lf 942181)) (lf 139104664527037)) (node (node (lf 6862972516324592599178) (lf 1134990677303197720) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 97926681115943859833552900) (lf 7010609499510527197192) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16175145191) (lf 3260711))) (node (node (node (lf 9597689991) (lf 3408241) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 7084387493895012302902) (lf 1450033) (lf 1450033)) (node (lf 62128917192783) (lf 792723698129174564) (lf 62128917192783) (lf 62128917192783)) (lf 62129856716849)) (node (node (lf 10268876947) (lf 927848737836482614) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974220062870) (lf 1080969472141819968) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777877) (lf 1044928579018096682) (lf 1777877) (lf 1777877)) (lf 16980549845)) (node (node (lf 1417381) (lf 774702707247513624) (lf 1417381) (lf 1417381)) (node (lf 69823216672815) (lf 950367286131720252) (lf 69823216672815) (lf 69823216672815)) (node (lf 1925315) (lf 1098981670956531768) (lf 1925315) (lf 1925315)) (lf 70927023841345)) (node (node (lf 11068532865974057410602) (lf 1134990677437808664) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 57729259987013) (lf 9445669789237164769288) (lf 57729259987013) (lf 57729259987013)) (lf 16040960235) (lf 3162419))) (node (node (node (lf 110511187370117) (lf 3359103) (lf 110511187370117) (lf 110511187370117)) (node (lf 132504104607919) (lf 8855392018564662329398) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353737) (lf 8560136017098110894116) (lf 132506252353737) (lf 132506252353737)) (lf 141303419363565)) (node (node (lf 10268893319) (lf 105564055633984) (lf 10268893319) (lf 10268893319)) (node (lf 105016045559987) (lf 123153758814284) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056413) (lf 8560226092389193351210) (lf 2056413) (lf 2056413)) (lf 140753864818904)) (node (node (lf 127005338427527) (lf 7600878297068635340824) (lf 127005338427527) (lf 127005338427527)) (node (lf 35738356228145) (lf 8707529810309797806088) (lf 35738356228145) (lf 35738356228145)) (node (lf 6778560549) (lf 9445615774628938547260) (lf 6778560549) (lf 6778560549)) (lf 17248821441)) (node (node (lf 8707709976289488486564) (lf 8264979109117012951084) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311039013001) (lf 8781451897892126474254) (lf 119311039013001) (lf 119311039013001)) (lf 62129722466349) (lf 3375425))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 90117) (lf 90117)) (node (lf 61026184060971) (lf 7822284272944942678060) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262138234951729288) (lf 7674692289463813898254) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057873069)) (node (node (lf 2885804043) (lf 3506559) (lf 2885804043) (lf 2885804043)) (node (lf 1080969475564880044) (lf 1080963974583681078) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 131956429430984) (lf 9445588739837034741796) (lf 131956429430984) (lf 131956429430984)) (lf 132507192074417)) (node (node (lf 1499287) (lf 954870336271843392) (lf 1499287) (lf 1499287)) (node (lf 138001528610987) (lf 9298167932724164952142) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810525) (lf 8781713122063677227050) (lf 1810525) (lf 1810525)) (lf 16980599027)) (node (node (lf 15637733541) (lf 819738703521300504) (lf 15637733541) (lf 15637733541)) (node (lf 4362575929) (lf 7674584199774221926408) (lf 4362575929) (lf 4362575929)) (node (lf 16443613413) (lf 8707908141265799938108) (lf 16443613413) (lf 16443613413)) (lf 3252619))) (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169870) (lf 9297978763947629002798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249124504285802504266) (lf 8707628896098669903892) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 62129856700463)) (node (node (lf 11745222791) (lf 1080971123154092056) (lf 11745222791) (lf 11745222791)) (node (lf 12013838485) (lf 9298239979323086733370) (lf 12013838485) (lf 12013838485)) (node (lf 9003002018649834406036) (lf 8707655927592038826022) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8892402629997261095088)) (node (node (lf 1810581) (lf 954876383787122766) (lf 1810581) (lf 1810581)) (node (lf 106115557187757) (lf 936823495659749384) (lf 106115557187757) (lf 106115557187757)) (node (lf 1843297) (lf 9445579739234849751088) (lf 1843297) (lf 1843297)) (lf 114852675792889672121417788)) (node (node (lf 90068884532267570048622626) (lf 9298023787849274884120) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1153027620231151792) (lf 7231916385199915925512) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040911015) (lf 8707908152260916215888) (lf 16040911015) (lf 16040911015)) (lf 3277077))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (node (lf 131403384971407) (lf 1008901980485681198) (lf 131403384971407) (lf 131403384971407)) (node (lf 936862535504150670) (lf 9445669795834234535956) (lf 936862535504150670) (lf 936862535504150670)) (lf 1076488969238724782)) (node (node (lf 1204243) (lf 954870335063883822) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 8855365002464456196160) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023575) (lf 7010555475006696325162) (lf 2023575) (lf 2023575)) (lf 16980549875)) (node (node (lf 417827) (lf 6420241640352802766872) (lf 417827) (lf 417827)) (node (lf 2072765) (lf 950367284923760682) (lf 2072765) (lf 2072765)) (node (lf 106994141370981130044981282) (lf 9445795912016963928112) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9335178535360133824700)) (node (node (lf 1417261) (lf 9298086838244058185752) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 8781496930589865377800) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638241481) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3195253) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446959) (lf 864791189114060854) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436448841) (lf 8707655926492527198244) (lf 5436448841) (lf 5436448841)) (lf 70926084186161)) (node (node (lf 1253525) (lf 1135014320695902262) (lf 1253525) (lf 1253525)) (node (lf 171528109367320) (lf 8855365006862502707272) (lf 171528109367320) (lf 171528109367320)) (node (lf 1777865) (lf 7231970447087142141994) (lf 1777865) (lf 1777865)) (lf 2023607)) (node (node (lf 1368103) (lf 783709903146827800) (lf 1368103) (lf 1368103)) (node (lf 106115691372719) (lf 1153037515701092412) (lf 106115691372719) (lf 106115691372719)) (node (lf 8929278100447367282850) (lf 1062977062656868408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 70926889525313)) (node (node (lf 11611234469) (lf 8855220876281263800364) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874249) (lf 6272631653468280750094) (lf 57729796874249) (lf 57729796874249)) (lf 16040943819) (lf 3178809)))) (node (node (node (node (lf 155655) (lf 3424585) (lf 155655) (lf 155655)) (node (lf 34637904994319) (lf 864785694911365164) (lf 34637904994319) (lf 34637904994319)) (node (lf 5302231115) (lf 9445579720543152078862) (lf 5302231115) (lf 5302231115)) (lf 139104396091565)) (node (node (lf 11476787339) (lf 878297595049787416) (lf 11476787339) (lf 11476787339)) (node (lf 11289920813158002606098) (lf 7600923351756606799930) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990867) (lf 8707800041680603316260) (lf 1990867) (lf 1990867)) (lf 141303419347177)) (node (node (lf 3825410069) (lf 1008913531800387648) (lf 3825410069) (lf 3825410069)) (node (lf 1126004373065261226) (lf 9298167936022699835476) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6241820749) (lf 846773490995888176) (lf 6241820749) (lf 6241820749)) (lf 16846250171)) (node (node (lf 11879620745) (lf 7600896311467144855576) (lf 11879620745) (lf 11879620745)) (node (lf 8657575997) (lf 7674593206973476683784) (lf 8657575997) (lf 8657575997)) (node (lf 16443547813) (lf 8781713131959281877052) (lf 16443547813) (lf 16443547813)) (lf 3514795))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 131403519221931) (lf 9297996778346138517550) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929465414) (lf 6936768486617095995412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 110621361574202983892762670)) (node (node (lf 927837190347636870) (lf 89620399243288) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 16443220133) (lf 8265042170506912530496) (lf 16443220133) (lf 16443220133)) (node (lf 974937) (lf 7231970444888118886438) (lf 974937) (lf 974937)) (lf 8255348851)) (node (node (lf 1228942) (lf 113262784921678) (lf 1228942) (lf 1228942)) (node (lf 1548475) (lf 950352990869733412) (lf 1548475) (lf 1548475)) (node (lf 1153045214430691536) (lf 7674728336952530599984) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 141304224768237)) (node (node (lf 102816082665643) (lf 8855337958876459368472) (lf 102816082665643) (lf 102816082665643)) (node (lf 1614019) (lf 6936777487219280986120) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 9445795929609149972560) (lf 1908841) (lf 1908841)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 131404458745999) (lf 9298113871936450363438) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 6936741473815424745508) (lf 1712209) (lf 1712209)) (lf 62129856946257)) (node (node (lf 12013723795) (lf 1135002774548742190) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 8855392024062220468288) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 8781442906086034505770) (lf 5973385289) (lf 5973385289)) (lf 16980549861)) (node (node (lf 1466531) (lf 7379472332187444281368) (lf 1466531) (lf 1466531)) (node (lf 69823350956091) (lf 1071972721200316458) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876163) (lf 9445579740334361378866) (lf 1876163) (lf 1876163)) (lf 115457138711704186634616894)) (node (node (lf 33538124898341) (lf 9298113859841822457880) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181639) (lf 7674728314962298044424) (lf 13893181639) (lf 13893181639)) (lf 16175145161) (lf 3375405))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 7583703085) (lf 9298023804341949300790) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192777) (lf 1044925280483213348) (lf 62128917192777) (lf 62128917192777)) (lf 62129454063665)) (node (node (lf 14295408773) (lf 107214866579514) (lf 14295408773) (lf 14295408773)) (node (lf 33539064487979) (lf 9298239987019668127816) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007709) (lf 8781496949281563050026) (lf 1007709) (lf 1007709)) (lf 17249001705)) (node (node (lf 10847144912192639614982) (lf 8855220865286147522584) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12819325111) (lf 6272532570977943535624) (lf 12819325111) (lf 12819325111)) (node (lf 7047258181) (lf 8560145037491505184828) (lf 7047258181) (lf 7047258181)) (lf 17249050849)) (node (node (lf 130304007577765) (lf 819749695282135084) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614601) (lf 8781397854696597929998) (lf 114912455614601) (lf 114912455614601)) (lf 1941613) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 1106053) (lf 1106053)) (node (lf 25841409253391) (lf 9298113870836938735660) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772246155) (lf 9445669792535699652622) (lf 15772246155) (lf 15772246155)) (lf 1080994218402152620)) (node (node (lf 1417349) (lf 878307490654584856) (lf 1417349) (lf 1417349)) (node (lf 12282388627) (lf 9298023806540972556346) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 8781713118765142343716) (lf 64327135043605) (lf 64327135043605)) (lf 141303419347121)) (node (node (lf 84628054252196339615170568) (lf 1135014321366990912) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723839311931) (lf 9298240000213807661152) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980386013) (lf 1071953475719856176) (lf 16980386013) (lf 16980386013)) (lf 70926889558125)) (node (node (lf 96768164659336) (lf 9297996766251510611992) (lf 96768164659336) (lf 96768164659336)) (node (lf 96718788228421268288241712) (lf 6936741458422261956616) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449944167) (lf 9445804925813288452156) (lf 7449944167) (lf 7449944167)) (lf 3326217))) (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (node (lf 105015240155279) (lf 7600923345159537033262) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967755) (lf 846758097833099284) (lf 131405666967755) (lf 131405666967755)) (lf 132507192058031)) (node (node (lf 401423) (lf 878304193461829676) (lf 401423) (lf 401423)) (node (lf 134153036513444) (lf 927847081589702720) (lf 134153036513444) (lf 134153036513444)) (node (lf 1777863) (lf 8781496947082539794470) (lf 1777863) (lf 1777863)) (lf 16577880243)) (node (node (lf 12751913102) (lf 1080987068958376032) (lf 12751913102) (lf 12751913102)) (node (lf 16980091067) (lf 1062965521542905892) (lf 16980091067) (lf 16980091067)) (node (lf 140752589619408) (lf 8560226095687728234544) (lf 140752589619408) (lf 140752589619408)) (lf 141304224653533)) (node (node (lf 129205167038635) (lf 954846689524023320) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734412161093) (lf 855758700152291336) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621357445551800392) (lf 9445804950002544263272) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 9298239972726016966702) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5436465229) (lf 8707628904894762926116) (lf 5436465229) (lf 5436465229)) (lf 62129856913457)) (node (node (lf 10182981044251920580612) (lf 878304194132918326) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1107989974220161190) (lf 9298167925027583557696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973286937) (lf 9445534699940041080874) (lf 5973286937) (lf 5973286937)) (lf 2007269)) (node (node (lf 10773348923200854310916) (lf 8264916047727113371672) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 34638576148527) (lf 950373882396278832) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892547) (lf 882808885621522488) (lf 1892547) (lf 1892547)) (lf 2105473)) (node (node (lf 59926672416805) (lf 1008889887871205400) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893165191) (lf 8707800026287440527368) (lf 13893165191) (lf 13893165191)) (lf 7315742763) (lf 3178801))) (node (node (node (lf 110511187370119) (lf 3416479) (lf 110511187370119) (lf 110511187370119)) (node (lf 106114751783085) (lf 1080963973643862070) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085573321) (lf 7010609514903689986084) (lf 123709085573321) (lf 123709085573321)) (lf 111225898279995991730552880)) (node (node (lf 3691192343) (lf 1135014320964337722) (lf 3691192343) (lf 3691192343)) (node (lf 94902964506261946789871642) (lf 1008922871206674508) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 104576584825608356753915930) (lf 9445588743135569625130) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140753999134936)) (node (node (lf 15503581351) (lf 7084369463003828371480) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 6272559592575707807752) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 8560172059089269456956) (lf 7315693605) (lf 7315693605)) (lf 141304224555201)) (node (node (lf 12684992677) (lf 7084387488397454164012) (lf 12684992677) (lf 12684992677)) (node (lf 119310502109321) (lf 6936768483318561112078) (lf 119310502109321) (lf 119310502109321)) (lf 62129722662989) (lf 3162431)))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 1597573) (lf 1597573)) (node (lf 34637770711055) (lf 1135001672554086444) (lf 34637770711055) (lf 34637770711055)) (node (lf 59929625468997) (lf 6494019607249497178132) (lf 59929625468997) (lf 59929625468997)) (lf 1957999)) (node (node (lf 9961593105863866925062) (lf 927848735823216664) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8929061901273685835922) (lf 9298113878533520130106) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134704738771141) (lf 7010528451209908797478) (lf 134704738771141) (lf 134704738771141)) (lf 132506789224625)) (node (node (lf 972861642219094152) (lf 927851487487967304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11658900736126696767532) (lf 950352988990685192) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2072797) (lf 8560136023695180660784) (lf 2072797) (lf 2072797)) (lf 68727329366077)) (node (node (lf 127555161342088) (lf 7600923333064909127704) (lf 127555161342088) (lf 127555161342088)) (node (lf 141300197728433) (lf 8707628889501600137224) (lf 141300197728433) (lf 141300197728433)) (node (lf 16040927463) (lf 9445804926912800079934) (lf 16040927463) (lf 16040927463)) (lf 3457297))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 96218744414351) (lf 9298023799943902789678) (lf 96218744414351) (lf 96218744414351)) (node (lf 113813078204559) (lf 8560136008302017871892) (lf 113813078204559) (lf 113813078204559)) (lf 1080995317913796782)) (node (node (lf 663561) (lf 864786796906020910) (lf 663561) (lf 663561)) (node (lf 134153036398740) (lf 1135012667535753280) (lf 134153036398740) (lf 134153036398740)) (node (lf 2023635) (lf 9445777892120896274470) (lf 2023635) (lf 2023635)) (lf 68727329415253)) (node (node (lf 794689) (lf 123158389571680) (lf 794689) (lf 794689)) (node (lf 12953559213) (lf 950357389318963242) (lf 12953559213) (lf 12953559213)) (node (lf 876647) (lf 8707908134668730171440) (lf 876647) (lf 876647)) (lf 9445872513900345131228)) (node (node (lf 8633913991695816810658) (lf 83571340050456) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 125907571875973) (lf 7231970428395444469768) (lf 125907571875973) (lf 125907571875973)) (lf 15638257865) (lf 3309863))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 35737416622125) (lf 8264979114614571089974) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223439) (lf 6936768495413189017636) (lf 6510223439) (lf 6510223439)) (lf 70926084186217)) (node (node (lf 10268876947) (lf 1008913531129298998) (lf 10268876947) (lf 10268876947)) (node (lf 35737953558553) (lf 1135012667670364224) (lf 35737953558553) (lf 35737953558553)) (node (lf 14564368537) (lf 1062942977796014122) (lf 14564368537) (lf 14564368537)) (lf 2023543)) (node (node (lf 15369347237) (lf 6715398552731947221016) (lf 15369347237) (lf 15369347237)) (node (lf 11732417495893935570990) (lf 950373883201585212) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1925283) (lf 1153024867290284088) (lf 1925283) (lf 1925283)) (lf 70927023743073)) (node (node (lf 11068532865974057410596) (lf 6715398563727063498796) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 57729796874309) (lf 9445777875628221857800) (lf 57729796874309) (lf 57729796874309)) (lf 16846266603) (lf 3195187))) (node (node (node (lf 13490004101) (lf 3383707) (lf 13490004101) (lf 13490004101)) (node (lf 12953460909) (lf 8855446061760190873654) (lf 12953460909) (lf 12953460909)) (node (lf 123159329751240) (lf 8707709969688055742500) (lf 123159329751240) (lf 123159329751240)) (lf 132507192107217)) (node (node (lf 12282175639) (lf 107215269232704) (lf 12282175639) (lf 12282175639)) (node (lf 105016045559979) (lf 1135039055815114828) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728715) (lf 8707800044979138199594) (lf 1728715) (lf 1728715)) (lf 2056315)) (node (node (lf 127005875298439) (lf 7822239225953552613400) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362592313) (lf 6272631650169745866760) (lf 4362592313) (lf 4362592313)) (node (lf 15906709733) (lf 8560226102284798001212) (lf 15906709733) (lf 15906709733)) (lf 1157563658807279808)) (node (node (lf 1433647) (lf 8855274919476792344620) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 846754799298215950) (lf 128107132035209) (lf 128107132035209)) (lf 68726792233005) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 34637904994343) (lf 8265006130714777223212) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262142083443769480) (lf 8560136005003482988558) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104127639725)) (node (node (lf 1171595) (lf 774708756306296856) (lf 1171595) (lf 1171595)) (node (lf 63225878470707) (lf 1135007170112225334) (lf 63225878470707) (lf 63225878470707)) (node (lf 696403) (lf 7674728330355460833316) (lf 696403) (lf 696403)) (lf 141303419363537)) (node (node (lf 12282159239) (lf 1008911876090232867) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 1008919574685155406) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510321749) (lf 9445795908718429044778) (lf 6510321749) (lf 6510321749)) (lf 16980599019)) (node (node (lf 11879637129) (lf 7084387477402337886232) (lf 11879637129) (lf 11879637129)) (node (lf 70922862567481) (lf 8560027915313891016712) (lf 70922862567481) (lf 70922862567481)) (node (lf 15906676933) (lf 8781695117560772362300) (lf 15906676933) (lf 15906676933)) (lf 3285391))) (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 97318524510375) (lf 819750798149206062) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124504285802504260) (lf 8781415872393642328084) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 69826438094895)) (node (node (lf 13892706439) (lf 1134996726496591896) (lf 13892706439) (lf 13892706439)) (node (lf 16443138213) (lf 1080966173606936634) (lf 16443138213) (lf 16443138213)) (node (lf 9002984002601856041108) (lf 6936777503711955402790) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9445818464106941382832)) (node (node (lf 1810621) (lf 1008919579315667022) (lf 1810621) (lf 1810621)) (node (lf 12953559227) (lf 1071972718918615048) (lf 12953559227) (lf 12953559227)) (node (lf 8657838161) (lf 8560145030894435418160) (lf 8657838161) (lf 8657838161)) (lf 114852565098911132447113276)) (node (node (lf 90068884478223274941366282) (lf 864774699795087384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 140750441922736) (lf 7674638242969750470664) (lf 140750441922736) (lf 140750441922736)) (node (lf 16577781927) (lf 8781695128555888640080) (lf 16577781927) (lf 16577781927)) (lf 3424537))) (node (node (node (lf 1220741) (lf 3260777) (lf 1220741) (lf 1220741)) (node (lf 105015105872015) (lf 8265069182209072152622) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416656526) (lf 6936723459416915230756) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1974385)) (node (node (lf 3422724115) (lf 1008901984982138926) (lf 3422724115) (lf 3422724115)) (node (lf 31339772698647) (lf 9298086860234290741312) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108004269683425430) (lf 7674638261661448142890) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 2007283)) (node (node (lf 1351843) (lf 6715389545532692463640) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 950373881993625642) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 9445804919216218685488) (lf 1892581) (lf 1892581)) (lf 9445872510601273245884)) (node (node (lf 26941055131685) (lf 927825094578389016) (lf 26941055131685) (lf 26941055131685)) (node (lf 1026937276495052932) (lf 9002857859474782650376) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1908965) (lf 3260715))) (node (node (node (lf 13355835527) (lf 3277173) (lf 13355835527) (lf 13355835527)) (node (lf 7583703087) (lf 7600923349557583544374) (lf 7583703087) (lf 7583703087)) (node (lf 62128917192781) (lf 8781442902787499622436) (lf 62128917192781) (lf 62128917192781)) (lf 62129722499121)) (node (node (lf 14295441557) (lf 864793393975787578) (lf 14295441557) (lf 14295441557)) (node (lf 1531963) (lf 8855446071655795523656) (lf 1531963) (lf 1531963)) (node (lf 14564270233) (lf 7674692304856976687146) (lf 14564270233) (lf 14564270233)) (lf 16577880247)) (node (node (lf 10846928735012479320070) (lf 7600842268271616311320) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953575607) (lf 1153035862406750288) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 1099008059235991608) (lf 1876069) (lf 1876069)) (lf 70926889394241)) (node (node (lf 12684992683) (lf 6863008545114027376684) (lf 12684992683) (lf 12684992683)) (node (lf 99135164195684672269221896) (lf 6936714440123032567822) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943787) (lf 3211577)))) (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 61027123601455) (lf 900814488574951468) (lf 61027123601455) (lf 61027123601455)) (node (lf 5167996939) (lf 7674728318260832927758) (lf 5167996939) (lf 5167996939)) (lf 139104127590573)) (node (node (lf 13624270987) (lf 878301993096364056) (lf 13624270987) (lf 13624270987)) (node (lf 11289920815357025861650) (lf 7822284280641524072506) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728659) (lf 9445669804630327558180) (lf 1728659) (lf 1728659)) (lf 132507057856721)) (node (node (lf 31337759285257) (lf 1080969474624847936) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126003273486450858) (lf 1008922873220038740) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 8389369941) (lf 855780690384846896) (lf 8389369941) (lf 8389369941)) (lf 1135045111048913082)) (node (node (lf 15637815461) (lf 7822257240352062128152) (lf 15637815461) (lf 15637815461)) (node (lf 4362543153) (lf 9445480638052814864392) (lf 4362543153) (lf 4362543153)) (node (lf 15369543845) (lf 9003074060844199149628) (lf 15369543845) (lf 15369543845)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 837765196658720814) (lf 105015240155303) (lf 105015240155303)) (node (lf 100948774286038799349235726) (lf 7010555462912068419604) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507192090831)) (node (node (lf 122889) (lf 83571339976728) (lf 122889) (lf 122889)) (node (lf 16443220117) (lf 8855337980866691924032) (lf 16443220117) (lf 16443220117)) (node (lf 974919) (lf 7674692302657953431590) (lf 974919) (lf 974919)) (lf 7852679219)) (node (node (lf 1556630) (lf 1135023665269669972) (lf 1556630) (lf 1556630)) (node (lf 16980091067) (lf 950356289404665892) (lf 16980091067) (lf 16980091067)) (node (lf 123709823844560) (lf 8560172052492199690288) (lf 123709823844560) (lf 123709823844560)) (lf 141304224768189)) (node (node (lf 96218878664843) (lf 9298059816646293913624) (lf 96218878664843) (lf 96218878664843)) (node (lf 1630403) (lf 7674647250169005228040) (lf 1630403) (lf 1630403)) (node (lf 1621357445551800420) (lf 9445804936808404729936) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3260709))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (node (lf 7010555477762724118670) (lf 8855446057362144362542) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523156041) (lf 7010528450110397169700) (lf 44535523156041) (lf 44535523156041)) (lf 62129856946225)) (node (node (lf 945853788350218387) (lf 1135014320159031342) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 105015642841255) (lf 9298113881832055013440) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 9445525692740786323498) (lf 5973385241) (lf 5973385241)) (lf 16980549845)) (node (node (lf 1351717) (lf 774702703892070424) (lf 1351717) (lf 1351717)) (node (lf 35738356211759) (lf 1098994318964588586) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876131) (lf 8707718984583891894322) (lf 1876131) (lf 1876131)) (lf 115457138711704186097745982)) (node (node (lf 59926403964965) (lf 954846692342661144) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503794375) (lf 8781532959386884407304) (lf 15503794375) (lf 15503794375)) (lf 1908937) (lf 3457325))) (node (node (node (lf 4899151881) (lf 3219847) (lf 4899151881) (lf 4899151881)) (node (lf 7583834161) (lf 864791192469504054) (lf 7583834161) (lf 7583834161)) (node (lf 6510223433) (lf 1062939679261130788) (lf 6510223433) (lf 6510223433)) (lf 70926083956785)) (node (node (lf 1745045) (lf 927848738104918074) (lf 1745045) (lf 1745045)) (node (lf 33539064422427) (lf 1135017065716875336) (lf 33539064422427) (lf 33539064422427)) (node (lf 1007691) (lf 9445579735936314867754) (lf 1007691) (lf 1007691)) (lf 17248985321)) (node (node (lf 88859811120685952352403462) (lf 9297942723055982067736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819325103) (lf 6936615357632695353352) (lf 12819325103) (lf 12819325103)) (node (lf 7047258149) (lf 8707718990081450033212) (lf 7047258149) (lf 7047258149)) (lf 17249050817)) (node (node (lf 12685025453) (lf 7600878308063751618604) (lf 12685025453) (lf 12685025453)) (node (lf 119311039013061) (lf 6494019603950962294798) (lf 119311039013061) (lf 119311039013061)) (lf 68726792478765) (lf 3195197)))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1138821) (lf 1138821)) (node (lf 61026049810471) (lf 8855446056262632734764) (lf 61026049810471) (lf 61026049810471)) (node (lf 1053955576127045770) (lf 6936714443421567451156) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1135039063399415980)) (node (node (lf 11543855236) (lf 900809545872900120) (lf 11543855236) (lf 11543855236)) (node (lf 16308953267) (lf 864793391492759610) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 9445795905419894161444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507057660081)) (node (node (lf 84122707067016) (lf 105564056043584) (lf 84122707067016) (lf 84122707067016)) (node (lf 68723570860077) (lf 1080987064327864416) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843421) (lf 7010609521500759752752) (lf 1843421) (lf 1843421)) (lf 70926889558077)) (node (node (lf 127555161342116) (lf 837753102030815256) (lf 127555161342116) (lf 127555161342116)) (node (lf 106115691421873) (lf 7010528434717234380808) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047274567) (lf 9445831947411052724284) (lf 7047274567) (lf 7047274567)) (lf 3162383))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 131404458762415) (lf 7822284274044454305838) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858300559) (lf 855765297222058004) (lf 114912858300559) (lf 114912858300559)) (lf 132507191861423)) (node (node (lf 663567) (lf 1008900885470511148) (lf 663567) (lf 663567)) (node (lf 134153036513428) (lf 954868679756578880) (lf 134153036513428) (lf 134153036513428)) (node (lf 2023641) (lf 9445579733737291612198) (lf 2023641) (lf 2023641)) (lf 16846315699)) (node (node (lf 532505) (lf 1135030262339436640) (lf 532505) (lf 532505)) (node (lf 12953559213) (lf 1098994318561935396) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 8707800048277673082928) (lf 843877) (lf 843877)) (lf 141304224653501)) (node (node (lf 102816082649227) (lf 1008889885857775640) (lf 102816082649227) (lf 102816082649227)) (node (lf 97926681079912863791333380) (lf 936823494652919816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1621357445551784008) (lf 9445831971600308535400) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3342703) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715618958) (lf 1080959576537169966) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412361) (lf 8781415881189735350308) (lf 53331750412361) (lf 53331750412361)) (lf 70926084202577)) (node (node (lf 1243039678052057092) (lf 864791194952532022) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1107989974220161174) (lf 1008911878103760960) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 846770192461004842) (lf 15101272277) (lf 15101272277)) (lf 2007253)) (node (node (lf 1315106069256880132) (lf 8855211858086892765208) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 69823216705591) (lf 1062965522348212272) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892515) (lf 1044938474622779448) (lf 1892515) (lf 1892515)) (lf 70927023841393)) (node (node (lf 59927477755949) (lf 9298239960631389061144) (lf 59927477755949) (lf 59927477755949)) (node (lf 15503777927) (lf 8781587002582412951560) (lf 15503777927) (lf 15503777927)) (lf 7449960491) (lf 3211569))) (node (node (node (lf 13490004103) (lf 3473789) (lf 13490004103) (lf 13490004103)) (node (lf 12953460911) (lf 1135007169977614390) (lf 12953460911) (lf 12953460911)) (node (lf 132505178595529) (lf 7231970443788607258660) (lf 132505178595529) (lf 132505178595529)) (lf 111225898279994892218925104)) (node (node (lf 10268893331) (lf 107214866989114) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550665770) (lf 1080987063388209228) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810643) (lf 7674728333653995716650) (lf 1810643) (lf 1810643)) (lf 135256306680024)) (node (node (lf 15503646887) (lf 7379517368183718068248) (lf 15503646887) (lf 15503646887)) (node (lf 35738356260921) (lf 6936642379230459625480) (lf 35738356260921) (lf 35738356260921)) (node (lf 7852564549) (lf 8707746011679214305340) (lf 7852564549) (lf 7852564549)) (lf 17248952545)) (node (node (lf 15906218149) (lf 7379535393577343860780) (lf 15906218149) (lf 15906218149)) (node (lf 128106595131529) (lf 7674638246268285353998) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930637) (lf 3277119)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 61027123585063) (lf 7084369475098456277038) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947140) (lf 765693304271880212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856929839)) (node (node (lf 11745222795) (lf 1008895936929988632) (lf 11745222795) (lf 11745222795)) (node (lf 12685041829) (lf 8855446063959214129210) (lf 12685041829) (lf 12685041829)) (node (lf 134704470204565) (lf 8707628905994274553894) (lf 134704470204565) (lf 134704470204565)) (lf 141303419117745)) (node (node (lf 118757524684936) (lf 113262784528460) (lf 118757524684936) (lf 118757524684936)) (node (lf 1423205656064114732) (lf 950362884595482632) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 794719) (lf 8707709976285125509168) (lf 794719) (lf 794719)) (lf 114852675792889672658419804)) (node (node (lf 127555161325704) (lf 7822284261949826400280) (lf 127555161325704) (lf 127555161325704)) (node (lf 106115624304816) (lf 9445498652451324379144) (lf 106115624304816) (lf 106115624304816)) (node (lf 16577798375) (lf 8707800059272789360708) (lf 16577798375) (lf 16577798375)) (lf 3522833))) (node (node (node (lf 1122437) (lf 3228003) (lf 1122437) (lf 1122437)) (node (lf 131403384971431) (lf 864786794422992942) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717199) (lf 8707709960891962720276) (lf 131405532717199) (lf 131405532717199)) (lf 8855513644349823500462)) (node (node (lf 5436219401) (lf 878307492130979886) (lf 5436219401) (lf 5436219401)) (node (lf 1499191) (lf 105561572606016) (lf 1499191) (lf 1499191)) (node (lf 1728663) (lf 6567833617236861780010) (lf 1728663) (lf 1728663)) (lf 68727329300565)) (node (node (lf 303139) (lf 131954482593904) (lf 303139) (lf 303139)) (node (lf 16980123837) (lf 116009885696042) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 8781695110963702595632) (lf 942183) (lf 942183)) (lf 9445872513900345131196)) (node (node (lf 8633859947400709554314) (lf 7822347312344609701912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1026937276696404162) (lf 7674692286165279014920) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1908967) (lf 3326247))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 3288719405) (lf 9297996782744185028662) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 7010555471708161441828) (lf 7583965263) (lf 7583965263)) (lf 62129722695761)) (node (node (lf 1220755) (lf 1080963977066709046) (lf 1220755) (lf 1220755)) (node (lf 1405158271937331224) (lf 927851479636213832) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 15101272265) (lf 1098971775351849002) (lf 15101272265) (lf 15101272265)) (lf 8523800631)) (node (node (lf 1351813) (lf 6862972505321892069400) (lf 1351813) (lf 1351813)) (node (lf 106115691405495) (lf 1044951124644003900) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990851) (lf 1062953972912341048) (lf 1990851) (lf 1990851)) (lf 70927023743041)) (node (node (lf 103915728511147) (lf 6862972516317008347180) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535120437257) (lf 9445795890026731372552) (lf 44535120437257) (lf 44535120437257)) (lf 15906726091) (lf 3227955))) (node (node (node (lf 13490135177) (lf 3408255) (lf 13490135177) (lf 13490135177)) (node (lf 16174686381) (lf 9298167919530025418806) (lf 16174686381) (lf 16174686381)) (node (lf 131955422773448) (lf 8781496945983028166692) (lf 131955422773448) (lf 131955422773448)) (lf 132507192107185)) (node (node (lf 1237139) (lf 927847087293972544) (lf 1237139) (lf 1237139)) (node (lf 103916399648939) (lf 138546921832524) (lf 103916399648939) (lf 103916399648939)) (node (lf 2056403) (lf 9445669807928862441514) (lf 2056403) (lf 2056403)) (lf 8523849851)) (node (node (lf 8486322024707295297670) (lf 8264961083723387158552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 70922862583865) (lf 6493992579054663139336) (lf 70922862583865) (lf 70922862583865)) (node (lf 16443580645) (lf 8707800054874742849596) (lf 16443580645) (lf 16443580645)) (lf 3187075)) (node (node (lf 26941189349415) (lf 7379562415175108132908) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769540) (lf 1062927584633225230) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 110016824881924623630630956) (lf 3178821))))) (node (node (node (node (node (lf 548869) (lf 3375433) (lf 548869) (lf 548869)) (node (lf 26941189316623) (lf 8855301941074556616748) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443753096) (lf 8707709957593427836942) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104396091621)) (node (node (lf 1400971) (lf 878296495538143256) (lf 1400971) (lf 1400971)) (node (lf 11289668611578869858322) (lf 7379562422871689527354) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1745107) (lf 8560172045895129923620) (lf 1745107) (lf 1745107)) (lf 141303419363505)) (node (node (lf 1253401) (lf 1008911880586788928) (lf 1253401) (lf 1253401)) (node (lf 855787295844221098) (lf 1135020364251758670) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6510321741) (lf 9445804915917683802154) (lf 6510321741) (lf 6510321741)) (lf 16980598971)) (node (node (lf 15637815463) (lf 7379535382582227583000) (lf 15637815463) (lf 15637815463)) (node (lf 4362575921) (lf 8707601867903835865096) (lf 4362575921) (lf 4362575921)) (node (lf 15906676901) (lf 9003056046445689634876) (lf 15906676901) (lf 15906676901)) (lf 3350935))) (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 105015240155307) (lf 7822257252446690033710) (lf 105015240155307) (lf 105015240155307)) (node (lf 1695823) (lf 9445498659048394145812) (lf 1695823) (lf 1695823)) (lf 110621361578709332567834670)) (node (node (lf 113811198697607) (lf 1135014318682636312) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443138197) (lf 1135009369135480890) (lf 16443138197) (lf 16443138197)) (node (lf 9003002017000365523092) (lf 846767993437749286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445818463007429755056)) (node (node (lf 14765490324) (lf 1080977173353726030) (lf 14765490324) (lf 14765490324)) (node (lf 139101174472891) (lf 950352989393338382) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471084095537232) (lf 8707718983484380266544) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 114852675792886373586534460)) (node (node (lf 90068884532266470469812234) (lf 900803493458673688) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 140750441906352) (lf 8560081958509419560968) (lf 140750441906352) (lf 140750441906352)) (node (lf 15503777959) (lf 9445777915210640457808) (lf 15503777959) (lf 15503777959)) (lf 3178789))) (node (node (node (lf 1351813) (lf 3309929) (lf 1351813) (lf 1351813)) (node (lf 131404458746023) (lf 9298086850338686091310) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071971074416623758) (lf 6494019616045590200356) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 62129856946281)) (node (node (lf 10134659219) (lf 1008913530592428078) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 927847084810944576) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 8560081977201117233194) (lf 1777753) (lf 1777753)) (lf 16980549875)) (node (node (lf 1368227) (lf 6862963498122637312024) (lf 1368227) (lf 1368227)) (node (lf 35738356244535) (lf 1044951123436044330) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925349) (lf 1062947375842525234) (lf 1925349) (lf 1925349)) (lf 70927023726655)) (node (node (lf 33538393350187) (lf 8265096191712208519192) (lf 33538393350187) (lf 33538393350187)) (node (lf 1630279) (lf 9445579717244617195528) (lf 1630279) (lf 1630279)) (lf 16175145161) (lf 3309867))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 4362477613) (lf 8265006136212335362102) (lf 4362477613) (lf 4362477613)) (node (lf 6510223437) (lf 9445525689442251440164) (lf 6510223437) (lf 6510223437)) (lf 70926084153425)) (node (node (lf 10268876933) (lf 878307492936286266) (lf 10268876933) (lf 10268876933)) (node (lf 34638710399027) (lf 9298167929425630068808) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777817) (lf 8560136020396645777450) (lf 1777817) (lf 1777817)) (lf 16577781943)) (node (node (lf 10847144912193109418018) (lf 7822203197156533583896) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575599) (lf 1153037517043269712) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 1153051255569743928) (lf 7315726437) (lf 7315726437)) (lf 70926084087873)) (node (node (lf 15906218155) (lf 7084369473998944649260) (lf 15906218155) (lf 15906218155)) (node (lf 99135754527527676485861384) (lf 8707601871202370748430) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846250155) (lf 3277113)))) (node (node (node (node (lf 548883) (lf 3391821) (lf 548883) (lf 548883)) (node (lf 61026184060943) (lf 1008900880974053420) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772278987) (lf 8560226076996030562318) (lf 15772278987) (lf 15772278987)) (lf 1135039063399416036)) (node (node (lf 13624500363) (lf 837759151089598488) (lf 13624500363) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 8265006138411358617658) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 1744981) (lf 8707908128071660404772) (lf 1744981) (lf 1744981)) (lf 132507057856689)) (node (node (lf 3825410057) (lf 1080971125838446656) (lf 3825410057) (lf 3825410057)) (node (lf 1548349) (lf 9298239993616737894484) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 936845484885475376) (lf 8389369933) (lf 8389369933)) (lf 2072701)) (node (node (lf 15637717129) (lf 8264979098121896673304) (lf 15637717129) (lf 15637717129)) (node (lf 8657575993) (lf 6494019600652427411464) (lf 8657575993) (lf 8657575993)) (node (lf 9003074085041038983332) (lf 9445795918614033694780) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178761))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 7379562416274619760686) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 7674638249566820237332) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507192090799)) (node (node (lf 3288457225) (lf 107212585287704) (lf 3288457225) (lf 3288457225)) (node (lf 16443023509) (lf 9298059838636526469184) (lf 16443023509) (lf 16443023509)) (node (lf 103367511432038938879508502) (lf 8560136018197622521894) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846332147)) (node (node (lf 1556622) (lf 1135023667417153620) (lf 1556622) (lf 1556622)) (node (lf 12685107373) (lf 950362886474530852) (lf 12685107373) (lf 12685107373)) (node (lf 140752589652184) (lf 8707746005082144538672) (lf 140752589652184) (lf 140752589652184)) (lf 139105067245805)) (node (node (lf 129204361732267) (lf 900803496814116888) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663171) (lf 8707664918298619166728) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040712) (lf 8781713156148537688168) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 8781505959783715651750) (lf 9298167915131978907694) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 7674611236765148987428) (lf 53331750412365) (lf 53331750412365)) (lf 70926084202601)) (node (node (lf 1220629) (lf 95668451393582) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 954868682575216704) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 7010564482205951082538) (lf 6510288969) (lf 6510288969)) (lf 2072821)) (node (node (lf 1315075282931302404) (lf 7600833261072361553944) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 69823350956087) (lf 1153037514493132842) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925351) (lf 9445588747533616136242) (lf 1925351) (lf 1925351)) (lf 115457138711701987074490430)) (node (node (lf 59927477723179) (lf 8855446045267516456984) (lf 59927477723179) (lf 59927477723179)) (node (lf 13490512007) (lf 9445615746041636225032) (lf 13490512007) (lf 13490512007)) (lf 1925227) (lf 3506477))) (node (node (node (lf 9740205143286557491204) (lf 3375485) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11216124835161333678124) (lf 8855337975369133785142) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7583965257) (lf 1098968476816965668) (lf 7583965257) (lf 7583965257)) (lf 111225898279995991999184976)) (node (node (lf 14295408773) (lf 1008913531397734458) (lf 14295408773) (lf 14295408773)) (node (lf 67624059232299) (lf 1008919572671742028) (lf 67624059232299) (lf 67624059232299)) (node (lf 614427) (lf 8560145027595900534826) (lf 614427) (lf 614427)) (lf 17248887001)) (node (node (lf 12282355879) (lf 783709906502271000) (lf 12282355879) (lf 12282355879)) (node (lf 12819292335) (lf 7231763262812585050120) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 9445588753031174275132) (lf 7852630117) (lf 7852630117)) (lf 141304224686305)) (node (node (lf 130304812916909) (lf 8264961094718503436332) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035269) (lf 6936741461720796839950) (lf 128107132035269) (lf 128107132035269)) (lf 59930564993069) (lf 3244349)))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 1204357) (lf 1204357)) (node (lf 61027123585067) (lf 9298167914032467279916) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928551710789) (lf 8781388850795878055956) (lf 59928551710789) (lf 59928551710789)) (lf 1135037413930598572)) (node (node (lf 1171471) (lf 89620398833688) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 1080966172667117626) (lf 12550824083) (lf 12550824083)) (node (lf 102762089264516544363790356) (lf 6494019617145101828134) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303419314385)) (node (node (lf 972861642219094152) (lf 107215269642304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723839311917) (lf 1135030259856408672) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980353237) (lf 7231970450385677025328) (lf 16980353237) (lf 16980353237)) (lf 70926889492541)) (node (node (lf 1044931881714614408) (lf 7379562404179991855128) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 141300197744829) (lf 7231889363602151653384) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047274535) (lf 9445669818923978719294) (lf 7047274535) (lf 7047274535)) (lf 3293455))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 131403519221903) (lf 8265006131814288850990) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 1062930883168108564) (lf 114912858267791) (lf 114912858267791)) (lf 131407143362735)) (node (node (lf 5436219407) (lf 1008913530458210348) (lf 5436219407) (lf 5436219407)) (node (lf 134152365310100) (lf 1008911876090331200) (lf 134152365310100) (lf 134152365310100)) (node (lf 1777815) (lf 9445615762534310641702) (lf 1777815) (lf 1777815)) (lf 9224480056519836713138)) (node (node (lf 794649) (lf 1135030264486920288) (lf 794649) (lf 794649)) (node (lf 1581245) (lf 950352991003951142) (lf 1581245) (lf 1581245)) (node (lf 876645) (lf 8781587024572645507120) (lf 876645) (lf 876645)) (lf 139104664527069)) (node (node (lf 129205167055019) (lf 1080947480969445400) (lf 129205167055019) (lf 129205167055019)) (node (lf 97926681115941660810297348) (lf 1062924286098341896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175145191) (lf 9445804952201567518828) (lf 16175145191) (lf 16175145191)) (lf 3227943))) (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 1135002772065714222) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5436465225) (lf 9445498667844487168036) (lf 5436465225) (lf 5436465225)) (lf 70926084202545)) (node (node (lf 1243039678253408260) (lf 878307492667850806) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1107986125593821334) (lf 9298239982621621616704) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368585) (lf 855777391849963562) (lf 14564368585) (lf 14564368585)) (lf 16980549861)) (node (node (lf 10773348923200854310916) (lf 9297933715856727310360) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 69823216705583) (lf 130856044576824) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990891) (lf 1062952873400696888) (lf 1990891) (lf 1990891)) (lf 70927023841377)) (node (node (lf 59927477723173) (lf 1080947481909264408) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 9002947931467330224136) (lf 1646665) (lf 1646665)) (lf 7181262891) (lf 3244337))) (node (node (node (lf 10268778629) (lf 3506557) (lf 10268778629) (lf 10268778629)) (node (lf 16174686383) (lf 9298086854736732602422) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353743) (lf 7674692301558441803812) (lf 132506252353743) (lf 132506252353743)) (lf 132507192107241)) (node (node (lf 1253527) (lf 900825489529700416) (lf 1253527) (lf 1253527)) (node (lf 94905178124558541550600218) (lf 1135030259721961548) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810635) (lf 9445615764733333897258) (lf 1810635) (lf 1810635)) (lf 140753999036632)) (node (node (lf 15503515783) (lf 819738700165857304) (lf 15503515783) (lf 15503515783)) (node (lf 4362592317) (lf 7674512142180183867400) (lf 4362592317) (lf 4362592317)) (node (lf 7852564517) (lf 8781532987974186729532) (lf 7852564517) (lf 7852564517)) (lf 17248952513)) (node (node (lf 15906349229) (lf 7600896322462261133356) (lf 15906349229) (lf 15906349229)) (node (lf 128107668971721) (lf 8707655914397899292686) (lf 128107668971721) (lf 128107668971721)) (lf 68727060930605) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 7822239238048180518958) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249052440094493458500) (lf 6936741465019331723284) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 69826572574799)) (node (node (lf 13892706443) (lf 1008913529116033048) (lf 13892706443) (lf 13892706443)) (node (lf 12685041813) (lf 9298167921729048674362) (lf 12685041813) (lf 12685041813)) (node (lf 9003002018649834406084) (lf 6936768496512700645414) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445818464107210014928)) (node (node (lf 118757524668552) (lf 123156241842252) (lf 118757524668552) (lf 118757524668552)) (node (lf 1423205656265465900) (lf 936823494854443016) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 778319) (lf 8781496952580097933360) (lf 778319) (lf 778319)) (lf 114852675792889672658419772)) (node (node (lf 32438747504683) (lf 8265006119719660945432) (lf 32438747504683) (lf 32438747504683)) (node (lf 1153027620231151792) (lf 792708304966385672) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257831) (lf 9445669822222513602628) (lf 15638257831) (lf 15638257831)) (lf 3178773))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (node (lf 105015105904783) (lf 8265042160611307880494) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532684431) (lf 8781496937186935144468) (lf 131405532684431) (lf 131405532684431)) (lf 1080995317913600174)) (node (node (lf 663601) (lf 900827139535339566) (lf 663601) (lf 663601)) (node (lf 34638441930803) (lf 7822347334334842257472) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023623) (lf 792726996664057898) (lf 2023623) (lf 2023623)) (lf 1675407238955417700)) (node (node (lf 319523) (lf 138549404876924) (lf 319523) (lf 319523)) (node (lf 1548461) (lf 950362886877184042) (lf 1548461) (lf 1548461)) (node (lf 942187) (lf 9445777897618454413360) (lf 942187) (lf 942187)) (lf 9445872513900345000124)) (node (node (lf 8633913990596238000266) (lf 8265069170114444247064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 954873085387358340) (lf 8560136001704948105224) (lf 954873085387358340) (lf 954873085387358340)) (lf 16175145189) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3506545) (lf 13355786375) (lf 13355786375)) (node (lf 62125695688749) (lf 837769594705231926) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395977) (lf 7674638258362913259556) (lf 53331750395977) (lf 53331750395977)) (lf 62129722695729)) (node (node (lf 14295408787) (lf 1080971125167358006) (lf 14295408787) (lf 14295408787)) (node (lf 171528109367350) (lf 1008916274136842312) (lf 171528109367350) (lf 171528109367350)) (node (lf 1843417) (lf 1153014971685601322) (lf 1843417) (lf 1843417)) (lf 2023667)) (node (node (lf 1876133) (lf 7084333434206809341976) (lf 1876133) (lf 1876133)) (node (lf 106115691405487) (lf 1062965523153518652) (lf 106115691405487) (lf 106115691405487)) (node (lf 1990819) (lf 1071971067906097208) (lf 1990819) (lf 1990819)) (lf 70927023611969)) (node (node (lf 11879686315) (lf 7084333445201925619756) (lf 11879686315) (lf 11879686315)) (node (lf 57730333745221) (lf 9445804897225986129928) (lf 57730333745221) (lf 57730333745221)) (lf 15906726059) (lf 3277107))) (node (node (node (lf 900803497552822404) (lf 3441023) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 132504104607917) (lf 1008906380545622070) (lf 132504104607917) (lf 132504104607917)) (node (lf 131956429430990) (lf 9445579732637779984420) (lf 131956429430990) (lf 131956429430990)) (lf 141303419363561)) (node (node (lf 12282159251) (lf 927848738507571264) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276715) (lf 9298113889528636407886) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056395) (lf 8707908131370195288106) (lf 2056395) (lf 2056395)) (lf 8389615675)) (node (node (lf 11879637157) (lf 8855256894083166552088) (lf 11879637157) (lf 11879637157)) (node (lf 4362592305) (lf 6936714436824497684488) (lf 4362592305) (lf 4362592305)) (node (lf 15638241477) (lf 8781587031169715273788) (lf 15638241477) (lf 15638241477)) (lf 3195139)) (node (node (lf 34637904994347) (lf 864785691555921964) (lf 34637904994347) (lf 34637904994347)) (node (lf 7969930299079227113608) (lf 1071934784022183950) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 110016382146554406048989228) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p27790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17545ea4e138aae18ea06ac08516e20354708c0b3174927c604381b893c7278c0b789f09c1f08ec03181bd0a9e05f233fc59b0cfe18ea706c8670fdd381628d87429bfb04fc0fd816702d20b2402b8bc9047e2dc26fac1fb027e0b0c0b381650b32015c5ea824316e12e5e32985ac824b021c19581251bee06fc591c5e70a012c7e1a181250f12185a509c0b316e10ee61d4857509260ee2431c86b0fb11d1617483188e7b1cf427c874490c30eac1e2406980d21312426c85310c9208e43687d4902f2f545b8808b0c811e1e3c3884c900321ac3d947838f061eda3fec5d303451e3630787898bb6177428047858bb218ea3c0cb99174a2f340ff82cd17910b8617e82e08efb1ed4355c86d0f8103560bf80d4858b08940dd40d581aa2f5c16286aa8d830314143456f8e721842253c2110efa2e62162c4a7179203545eb856f05ce0b122b7c6c10ade2e623bec1fb043a086c6fa456f971607a45da84a717920b0c06a8bd7027e15bc5bb8145010e06341528bd1175a165c06282870fb61e043da816703f608740de85e517a91b065da84a717922e2c16180d517ae04fc2b78b7704220ba40c682a517a22eb42cb80c502ce382414344a781aa2f5c25382ab177a2f4c3608b99039e174c5c5813f0ade2ddc5da82a5175a031416082eb050e1f743c187c31bfa069a360c0d517ae2e2c2b781e9176a05141138047031a0a945e88bad0582021c5bb8bad018a165c09f8b21037a06e42ac85e505ca2f5414387db0f021ed40b38407043e01445b8802d02520332253c0d517ae129c355c2ab177918ae6e080d0894f03545eb858b171604fc2b78b7703d22ed40a28b210d56129c5cc818d054a2f445d68597018a0b0417582870fb61e043da8ae30c562dc41b983de8d570c3c06a8bd70b1607a40a28b210d260e143158b990bbe089c0dd81bd0606023c28087370c2d18ae06a8bd7171604fc2b78b77176a0a945d680c505820bac14382df0fb221ac3f144a78bbe089c30881bd0e6e1cbc6f842c5854a2eb206acb8b01aa0b140c68bd0858b07a47028bad176a0b0c5e4829d177a04fc2cb82c50e1e1c6c38a8bd317b2161c1cc86930c22173c2ec85df17aa2e6410a83df16e2020c57187b50f021f040d4831503490f7e1198282858f0e0c4a442c58b2e15a42b78b770ffa16c41eb88630d8221843be87b3176a15a42b78b770b2e1ff42d883d710c61b044328785100216b416382c50586013c1ef8bca809f0eac027858d07810f7e2b78b7707ae218c0f485690d722c8c58f8b2107520ec401c83df07b20ee42578823104a1e343c4882b102e21fc253862b17a6106c2fc865b0a4e284c5ec876b142118ae42788390c8a165c2b4813f1646161c30985cf0bb2177c2a18bd517322e5c355864f15c61d2c315840b0859218e2478493179621161d5804f0b1a0f0a3fec5690ade2ddc420878110c61b04247849317961e861d5804f0b1a0f12170c5df037d03565c5856f16ee06345e885690b2e0354247849317960eac027858d07860f5c2d888450f0a1f9c17040d5971606345e885970ad215bc5bb87fd17960eac027858d01aa16c41eb83c081ab04fc41f88410efa1e043d987a1080e000406a47fd831a2f442cb8569027e15bc5bb80390ffa19142d6883f10821df43c087b30f42101c06ac00b01a91ff62b78b7700720ec41d4818d17a2165c0f48569027e1ff43be87b302ce0b843f287810ffe218c1db8e0d0d810b861708bb49c1b07a47028bad0e1e38345e9871b053a2ef2706c5870c2217642ef8b968ffb0ea42b487fd107e21841dc85ad0d8217d4387861517a5129e28c84a69c1721ac3df4e05976a0b0409f86ad0ade2ddc062828b0fb21df43f182e19b820b822b7c1e9176a15bc5e9858702fe063415482a3055e2e2c5e88bbd175a2f5c09f8597058215a43568e050e1e1c545ec86930c2217642ef8bd5173208541758167051238263da8e0790da1f6a2b7c2a905460abc5de8bad17ae1c6c2b78e058d5a050c5da817f031a2e2c5e882c10d7e21843be87b30fb2101c005828a9c07135c700c519094537fe11381b89bfb07a40408dfb808e0252425c84b1bf3219c3d54df78bd2023c0df483d8f0620f42a14df596e22f5404585e50379186628884d50a5907de0fb86158c2a151c30c4ae38282015c109816895bb37d456e8ae108a62b8a56ec46908ba2b721c2cbbd17b20e145da4df588de118c22b8af09be701542cb81689be3023c2804def866e0e9a6f6c08b0bbe07025e6cb8b174a07f45cc4b97972e08545ea83db17992e5e5cc83db172d37ae136826112d537a624384d50989379e26f87750a5d379617f829b0aae07026f1c5e7037937862f186389bbf0c3438587090ac5101e2cb816a8803101c25984009bbb0eac24e85890789376e1d5858d01da0f122f1c5e30bc214026ecc40f0a0217842244dd789ca04726eac82d0b6b21cc40e45b38b6a14d42d94dd390e620b26e8ca7b0bea29f26e7c40b083d206e20884488f171e2c40d43318e0e06ac198830a9b9b0f2c22346418bca070231fc6410a9e18fa6e5c4e70239047e0de85e70bd2140208ac11f096e04526e4c5930baa18a26e3c24902f93716302860d0ac5370e328864b1b0537065bb810b176936fe5ea8bd30c9a2e926dec0890a0136ee0a0821705d2068a6dcc13d02a5) (ReplayFast.packedGroup 6 0x21ac3d9822113e60ba45cc8e57058a06e4716808b059e04ca110c14b1c72053c3d588670fde2ed41ba80d506fa06641c2822117a6399c3a28b988443052c71c814f0f56219c3f7822117320ba47354221850209d406a837d03322f441c2814b058a06e42f28e2d01162f5415e8b710c8e08844f1449d81aa2f241be819913e237d45e980d517062f442b6849d0f5221b43f28bb5053e19fc1b98dc105c519fe5e882a101aa2e0c2b6849d0f4e21ac3df867f0f5221b44208e7b1cde1bc273dc385050519fe06a8b83027a07ec112822f17322dc42e9867e9cdf03545c1856d0c8a1a1c2d6859317a937d61c28df493e303545e4837d03320e140a589f117a637d66fa8e698d261cd430a4e678bbe0b126facbc917b20df45e880d5170615b424e87a910da1f9473e8e68893b03545c1813d093a05521bec385176a052c06a8b83030e2e2c16184a71cce37d45de8e7b17b20df47374e7b870a1a641cd8e7b01aa2e0c09e816702ca166402b8bd516e2394611b82829beb052c1c284a7176a0b0c06a8b83027a38e40a787a710d61ecc7288167173216646fa8bd50bca06ea73ec29f1b8139ee3d9886b0f4e39e606a8b83027a0a8414f8bd716ee15dc01b81549cef21ac3d3814e9ceb168c5b88e7380c605f271cc0d51c722e0a734cbb506fa0b8a733c13d0fc61f9c43588530f661eb40b381650a6a00040aa49f181aa2e0c0e68b99044a27c21c2c1ed0709398e2ea8e1a870b070c5de8bb5029e1ea443687e5070a041c1c182e29c972f545b88e3b8baa086433fc083034918ae315817c870b052c1c28b8b0cfe018c11781df1732070c5da81ed177a053c3d588670fde18ac0be82cd17920dd43a2462b80c6053c3d688530f461e9c43587bf0aa2154c0ba85a317aa1754734814b01aa2e0c09e829b05ca069c040800d005a0114315467f870a2e2c71d81df17322dc433f81fb04322f542d1827d0c751e5632d8ad68cff077c5cc8083070a2e2c71d81c3029603545c1813d03da2ef433f822d059a053c3d3886b0f7e1e540d285d30baa2f4c5ea867d0b4618f40be842700a2026a0a7c0d5170604f40a7467f838603545c1813d17920ba40d087c310ce1eac0a8857303e22f4a1c2c1df1732070c5da80d5170619fc1c28e4396e21aa602b8213027a1aa40b485350a7605447258e6c8d5304f43d987b510d621b43d387c102a214dc736467f81aa2e0c0e1813d17920b0c0f68bbd1ca221ac3d3814f82a2389c0a7857317ae0f145e9438581aa1aa40ef8b991c862f5471d81630cfe07b40e180d5170604f41c281f117a615cc0a887a910da1f94737467f846619fa721c0d51706070c09e85d5042a166470d816710d61ed43d3886d0f8206940018e628d5308cc13d81631c7603543548e4317aa19fe33f81989c872ed406a8b8303be2e640e1813d0baa085470d886b0f4e390c4af8383177a05440f7857317a5390e06a8b83027a37040a882a71c851aa65ec827b057a2ed406a8b831c76077c5cc81c3071e39cc6e086a905ca0be45de8e671c4e1c543d6831b0fe3214c3f846a98192052c06a8b8305361aa4358829f17ae2ef42bb8e270e2a1eb442686be9ce72ed41c7823301aa058c4af821504fa06645ea8e718b3618ea737c2df1769399e1538bd69c77070c0f881ed17a62ef471d82bd1ccd39b604182130349399e06a8b83027a15cc5da81510f56219c3f787a910da1f941c182dd1b820a9c5eb871b063d38ee0e181df1732399c5c58bb501aa2e0c09e81f117a615cc0f68bbd02a21e9c43587b30f7e38ec5e487ab10ce1fbc13d82711cd60b941b84e6b976a0e0c18c4e1b842a386a734c0c3019218aa70dc5991c3518ae06a8b8316ee00dc3154e3b858638ea733c0d5170607c45e9857303be2e640e1813d02a207b45de85cf038603545c1813d0f4e21ac3df8e67034e0b947324e678f5221b43f28bb503da2ef42a7814b01062dc4031822f02fa0af41668bc906ea0b7a732c5cf01aa2e0c09e81a7034a0ba40fd8bc9059a38b2731c1c301aa2e0c730c13d029d397e28884a29cbb1b8c72dc4e30b9a1bd272cc13d043a059a72bc225044e2e2c6fa8bc89c8f022c7234e558a361cfa729c86b0f4e0552728c7b30f7e38ea727c0d51706072c09e8dbb03422f54041823716e1393629d816c9c97382c3d34e4983e21852401c8291005391e11481bc9c8b1c3c30785450c75390e2bb8bd69c8320043d34e3f8a36049a71cc1cb03ae2e645e980870bbe38e271ec05702d938ee10882e90346068429d800902d938e60ef81be9c6f0f3c0164e358752124c1db4e338baa38c60d18e2f8f86219c3d581509c5b052c2a7855702fa007c14d4dbb8baa36ea715c7a9104609ba710c14b03f63884714c01d004a05f42a8829a9c4307ec0a58e2902fa007c031829b16e2155c1008e209c5307ec2a785a303822f541018b9885c3052c06a8b83038607140e98b9917a6021c170449d806e37ea1e2c58301aa2e0c017803b006e2f2c5bb83ab093a0f12713c13d0aee0542712c7bf0f66068c0d0853b001205a2711c7ab10ce1fbc18c4e2183822e6270fc6450c1d387626b84c49bbb04f42b681568df301346ee46f18de212d437c484390ce210a6fdc12116ed03560ac80d51bf5386e0a087b30f7e05a400481a49c332f541258b709c2f1f0c3c18ae29c2b)) (q (ReplayFast.packedGroup 6 0x184402b82c90c8a1a4c2038bd90f6e1d1c43388510c4d0b160038bc9005e2eb406a8b83027a0b140e58b99045208945b88b8b00ae0b2424e8406858f0f140038bc903f600bc5d680d5170604f41058bbd058a072c5cc8229044a2dc45c58057059212740b642c5805e2eb406a8b83000e2f2417381fb027a055c3d3886b0f661efc0d182cf17322e2c11482c91c7a2dc2105c1ef0d1e1ce430a41a782da00240d4400781aa2e0c09e8007171608b411c8247048a2e945cc8bd516e207141c08e3a800f03545c1820b1732001c5e981cd034d001e162800717790b161058b9901aa2e0c0e581a6800f001c0d3c20b034e2e62003c20b173200bc5d680d5170604f40e181c5174a08cc11a8b7117aa17542cc8ae30f661ed4435886d0f4e20ec1628bd70aee1ab40aa80070a850b165908583163d083639c8bd6841700bc5d680d5170605241138241174a2f542cc8dfd0f6621ac3d3814f03a2074c5de8bd305f60bf20d3c14f0f4e21ac06a8b831cc61aa470c402f834e0354017819283ff011401641a7834e08340a787ad10a621943d4886d10821e9c43587bf005e2e940a580d5170604f40ff8bc9059a38841628e2d0e8a082c0e08b711732020c71d81a517aa14dc29d853f0ba6168c5e9817d058e007c0ce829b0af61ac45eb860f0e1e1afa162c1ff179208340a787a710d61efc06a8b83027a08e412382451c962e62105c385033907fe06a802f174a07fc15e820d0296082c0ce8385142508360178ba501aa2e0c0e882e11779082e0178ba5034e07fc15e8e21176a0de40a787a70f5221ac43687bf0faa09bc1058b99058a2dc4124820c858b00bc708420b834e00bc0a5823d05fa36fa0ffcbb5005e2e941bc81a701aa2e0c0a5813d03fe07ec1628b99047a0bf45e98dbf0ae6074c137820b02a10bf62ef808703ce06fa162c1ff03f62ed40178ba506f203545c181c5029e1e9c3d4886b10da1efc3ea826f041a0924509420d8c8a2e9406a8b83038a2f546df8dbb0cae2ef45ec873503ed07fe5da80d5170600bc5d281ff17320de40e2814f0f5221b43f282de83ff2ed40178ba506f207fc04381a7005e2e940a581b90c8207040e185df1b7e38ac0a7420b90461ea20ffc1a7005e2e940a5820d0416205a0d3cbb501aa2e0c0178ba505ca069c5e4837903fe2e6417e8bbd03a20b123c0c2c30b3239621c2c59f1ce507fe5da802f174a069c5e4837905ca03545c1813d038a07fc1c2814f0f4e1ea4435886d0f7e38943ea81a103462e2c13780830b9e168c3228b71049218ea315c7390b06185a1c2c1a7179200bc5d281ff01aa2e0c0e282e5027a2f542ea81a307031f0c43387ab029d069e17280d5170600bc5d2813d05fe0be45cc81c5029e1e9c43587bf034e2f5410185d50345069e06a8b83005e2e945cc81c5029e1e9c435813d034e07ec1238e251715069e5da80d517062ef40178ba5173207141c0814f0f56219c3f7831b0f5221b442087a710d61efc0d385cf0a6e14ec2e98bd31c8a0b1e32286770b5a2f420d3c02f174a03545c18b99038a052c09e81a70346020c5e687811ce90a7e32785ac805f00bc1c2814b01aa2e0c163867f173218ac71c81cd177a2f4c73c829f0f5221b43f28e6917b22ed46e0838f05c518ae0a58385005e0b1c33f8b9901aa2e0c315822d0466390c5c5462b8c56277c5ea462b805e052c1c282c70cfe2e643158bbd072a03544f182830d0606624f1c02f02960e14163867f173218ac5de839513c5277e017814b070a0b1c33f8b990c562ef41ca82830baa03545c1813d13be2f4c2b981510f4e21ac70d8b8b13c70b341b849df8d261a3c15086f08cff021c6ff462b829e1e9c43587bf005e18ac11a8e1513bd18ae33f8bd3029e1e9c435802f0296278c4f38bd50baa386c5c582cd00c618aa4f3c0d50bb219f431d85a30b3606624f1c67f17a60b1c0a787a710d61efc0178385029603545c1813d16e2020c3548b8b059a399471d8bd50b4619f40be801f053615243094745829638a233fc14f0f4e21ac3df802f029603545c1813d0ba6277c3a2801d0102021433f81a493bf03545c1813d03f608cc0d2808316e11d161c2814f0f56219c3f78bb5012a01146e08115070625344a4831f0bea0a044aa44a780260252163c02f05fe2e6406a8b8305f22ef40e582e5029e1e9c43587bf070a04f425381a101020b1a253c02f05fe2e6417c8385029607ec253801d010a19fe5b8821904262f545c585a3059a05f2253c0d517062ef40e582c7976a025402283611b82045416342218b4619f431d42178b061cfa017c221042e03545c1832b177a072c5cc8221042e0e145da814b01aa2e0c09e82fd010e2ef404a81d7005e01245e98bcb0bbe15e40de8e57093b394c3d942cf83f608947278b98842f085c1b9822105ca0b3a1bece0d0f550b3e1908bbd058b388c0a7421784420b945e48385029603545c1813d058a2e6410b8b8b094e39dc7124217858a2e6411082e501aa2e0c09e818717a215b410b81fb046238cc5ea421781aa2e0c5e8856d058a2e64110829105ca2f240a580d5170604f4167817d0b462f542ea82171c610b3e031806702650b161108bc9070a2ed417e8bbd06ea053c3d3829110d6279c3d98e5713be0d64505422197920e145da814b01aa0df40cc849d177a0dd471c814f0f4e) (ReplayFast.packedGroup 6 0x202e434880a90f3181c43c476f8a261dba43cc6010ac5219e43d852110f21d2a3eec8670fb92f5e3718bd18d9e1bca5e6c7010a420d5436e874a90431b8c37b4807902a201a24bc485092d1fce26c87f28ff720d4410479d8ff61e7240ac87b102927c6383832d0d9e1cfa3bfc707065a1dfa2d3c1490b4d1dbe3b789f09797150442b47f3890e1fca42dc85d10b52f2625b84c30de51fce36687f2976b11d46e647db91021f4642e87d083ff03740ff40ef81de1f6a4f9c10302650b4e243851901da27ca168c2d109860b4a5d6c6d90945208e27080fb10452e2e19b812696ef121c70147eb90e61faa590c4850766125258fc03d01291f8643d87e08e73145407b84e1025a04ac29783970e72049a24ec5190939284e2438e0093e7136c25149f188f2137429549e781c6278e28d8343024d277e440881990ba2062438c77310cb144c297446b899e11ac2934851813a00b2419c4e70de6130c411c0e3023116fe2db85bf103b1c0c39f473b89be0f122dfc5bf0ac61804382873a902f130c3fcc36102591fce28b84a28fdf121c72f47a590d21e923efc6e10dbe158a3edc0df00591f6628d870706661cfa0b6c16d10f11f5624384a28f8b15ec308449f890e127a3e0c83510651efe1e784c48f6f1b1436985628f670a4418347ab8a361d023bfc29106111d1e27381188e7304740428059080d1cd61b282888e43139c0f246c18a2a049a315c4e30b8e1bda2e7c0f501f200b2170c4df05c1169e2ef81bc8adf20ac2a0c87b10f114fe14882d48a6f148436e834f0e9514d60718126893b039409344138dba0d3c0ab440781c2036401643c58a2a14ba1c0c3cb08090de6439887085c314543bc852e859f0f9c164c81d058f21cc40442c589ce0832146c36b0513040c09641578a421bf43ac81570e96095e438887310f9069e26f81a6841b03dc08c420b9ba621c20f2c0fb0231077636186cb0ac5069e289876b0a5d05b643d87f882af1d640aac6fd0e41054e2098500829f1364379402f8076054a008c5a70b4a1312003c5e50c7500160178bad01aa2e0c09e8005174a004400381c3038a074c0e88b9917a62ef42ef812116ee00dc062814f02aa1e9c43587d9051a1ab43158bd6829f00145d280d51706001c0e98bd3038a2e640e88bbd0386177c2b28577041a185a003c011000a2e940038bc903f600bc5d68bb5057e0de40a787a710d61fcc1ad41258af6184a008c007179200bc5d682f1173205241738bbd03ca2c840924005800e2f240fd802f175a03545c1813d00222f5c2bb86ad02ae0bc45cc8229044a08ac5b88b8b17aa015c164859902da1ecc3da886b10da1e9c3ed828b000a05520abc02f175a00445eb86ad01aa2e0c0038bc903f604f40ab8b99034e2e2c11782c516e2020c0d487c310ce1f7414482bf1769069e0ab8b99005e2eb40088bd70d5a03545c18007179207ec09e82c905121f7c42987b90f8a07745b8823717aa17542cc81a683bb020c02b8e4d0351055e0178bad00222f5c35680d51706001c5e481fb027a08a4112822b16e22e2c5ea82c900ae16641448e0902d9004606a8b830022055c2b285730ada2f4c5e8868f03ba07840f7c5df0c2507760088157000e2f240178bad01aa2e0c5cc82f103ba2dc41178b8b04160b243e1886703dd082e0038bc9005e2eb417880d5170600440ab856d17a215cc5e981fb1c9e082c5de41ef8a7204f40f741dd800e077406a8b830022055c2b68bd1012e061c12b41dd8022055c29a8007179207ec0178bad01aa2e0c09e822b046208dc5cc8b8b16e20bc41648057010605b43be81a88023001c5e481fb005e2eb406a8b83027a173c29d82c517160b240088bd5045608dc0ee8b9916e22f4c17880570106160c33e816d0f6a21b43e081a11c9e070c2b78bbc802300bc5d6800717920b145c582c90a7615042e781fb01aa2e0c09e85d50ba22e645e98149045207841e28b7100ae05b43da886d0efe0b1c17282e7037e2ef40408011018a0ab45bb42c783f603545c1813d058a2e2c29d802f175a001c5e482c90baa2e641148b7100ae05b43da886d0fb614fc14442c5844a08c470a8b9882af001c5e4802f175a055c16282c9171608c45ea8593030e2f42162c007179207ec0178bad01aa2e0c09e82c517aa08ac118823717322e2c5b882f100ae020c0d487c310ce1edc0b242c58a7a001c5e481fb005e2eb406a8b83027a16645c58225045e2e645b882f1010606a43e1886703df1f7414441dd800e2f240fd802f175a03545c1813d045608c411b8b9917162dc416382c900ae1f0c3c1816c82af07bc5e98007179207ec0178bad01aa2e0c59082c510da1ea43e087db058e2e640a4815705ce2ef40ee812482af00bc5d68007179208945c582c901aa2e0c09e815703ae2ef43608dfa82af00bc5d68007179208945c582c901aa2e0c09e8287000a055a163c13d05e207343fe42c58f6a07bc5e98bb5000e2f240fd802f175a03545c1813d1cae2e6417881cd1c5e1ff20f7c007179207ec0178bad01aa2e0c09e83c50b060b1c5e882c5177a07bc39c82cf17320bc41708b8b045e2dc404181a90f86219c3d580d517060bee09e815485c3001c5e4802f175a0f140fd80d5170604f4164849d02cd0b3e0038bc903f600bc5d680d5170604f411482250456177c5b88b8b17aa))) (q (q (ReplayFast.packedGroup 6 0x5040e2802e86fb072c0e88ccc863f05441be831e9deb141423888669de7182c04a486790ce1472778c3b3092d3bbe3e0851c8b4f079c2d34eed80da044a775c3cb08ea10126ebc07d01f6375a774c2570e95219e433882a9dcf138c2e383fc9dcb005403f4ee384ca18843394ee1811600b23fec08b0ff93b7e36786f09dbb15ec39e4edb8b56096433a4ed981162e0a76bc5f508453b5604381bc941b119c2368a0c9da70ebc2804ed18b7a36ea767c5c50de13b361d98d709d970d5c7374ec982de0652763c17103253b162e686f69d8736e4760c8050f613afe3a983c49d7b13841e24ebb8b921bc275cc58507813ade04f812a9d6b025c0954eb3807a3a1a24ac4951c8e1092758c84908453abe40684229d5b1b74257887e9d57136c072851909421f542c4811500ee0f02754c4bf08093a9e1e584409d4b01241df4ea389ce37d4750c4e71413172437b4531941214c2721c5050992117c1d98e429d3f04cc74ec09d014600b2147c063051d14c61628530865b1c1c19687429d371b7471d4e998b8a158a74bc0f702553a5627a81269d2720644184e9181ee0472747c57f1d1b0124430411781ee045a742c0e302293a0604f80a5080d397e27684229bf70f2c23f4a0b8bb2184a504c0e30a61281e02e8194940b01247324a03903222043a745318a6237ea500c3430e810b3e1d9850b059e125a298c1a70a61252606789e2901301147324531929204dc50285151012112c74285310eea281a404c949101213345014809929204dc50285151012252409b8de7140927fe07684a093fb01241e048099406252409b8a0509be28044fe8a07129204dc50285150a5e1d4c504850d14161bf440486b913fe0ecc2fa8dc1892a370438e48099412252409b8a050a2a14bc50586fd0ea601b428689ff076617d46e7880910fa0f9c2d586f509861b6c7404dcf901e1092500ca07129204dc50289ff0a2a137429684731402102c2978753141217d428685cd14161bf46e78e5f1d1a1c7435c86f49d1b21bc43a881510b610bc05986709cbf130c36d812b0e92025c72f88809d0b112c238846f140a3a144fe4e8b8856277c3a44e89814a04aa743c08501293a1628a8e8389ba14b2740c12d068a1d2a73fc0971cfb040c0954e7b884613b438e4e7982ea1b9c2d44e77808601fa739c3330e0e39ca73ac05900fd1efe03087be9ce71d0439f85010b0617743094e6f8c421d32736c6fd0e9139ae2018e69897e1bda372c6e5052a1ada733c4ed0e9139966de809490ab135442a4e63881e18b42204e5f903210ba164c03f00fd0a4e1f382c9092903fe07f82928be317c438e4e59807a025400e807e887b178c21e84149caf0f2c2214c118c4602646084e53879210b2727c5ad104a2102726c043077d392e2c186f4909f137c3ba8532820b0414427452b89be1dac2954dd59baa1252723c811103d391621889df0e99390e24b85b5105a14723c5c78b10bd38f607e802c9c771bf43a54e398bea19c2719c4b70255383e707840285270a4c0664e318b120f02717c4df1c5714542964a038946280a714c0fd019938962bf83c09c47102c2154e2185220b42707c4bf0de93796371817c9bb718841ac874e9b8f05bc168487b8c3e10aa439c5cd080121b637186f490d70f2c1fe4869807e010c250485d80be131242ac5110a55214e35c85eb0e39213e07f802c9093205440645bf8ed216fa08fc149023d20ee0238dda9073052c6f2402f8af200ba3fec1491c1d19fe0ef867e8a4f04fc736451f82821ff20b2c13f02c90a3e0a38dc68287050c147428b82860a2a143c143050d05a609f816882cf04fc0b341a5828206920d0c1410341068e0a081a2835305040d443b587520ed21dbc3a9076d054609e8150885b147c2164499890a126224ac4850929147628e85268e9714843a5474d8a421d323a4c5210e911d4629087508863147c218442b8a3e10aa217c51f085d209643688248fff21b43ff47ed90da1fb23d4c86d0f51204642e88108f9b21743e6479b90ba1e6a257c869095d203e439880e89e721ec27947e990f61fa23fbc7f710a920a63fb8848900b1fdc402479790521e5a3c8c8290f211fd642987f48fcf214c3f347a390a61e8a2a1c86b0a85209e435884e8a8720e42a148259076150a279c82709e512be41284ae9c37165c0b5c13f02d511ae28e846a9c3303dc096474f8a421d3a410c4e710410ee601c83b8870b051c1c24e15828238ea6f6c1491c8d378e0a48dec970705246f14641829219021dec3ab07790f0e1d583c28d6f122c35b40cd891a03320bec14702f906e60a481b88943121c25044a5890e129220ac3af08290efe1d583be87830eac1e041c1829207020ddc149037506fe0a481be837b05240de40d581aa2e0a14dc14b0535384607d8dca93e70dac4f942fd82920bf26fbc1491bed383628a84dd0a5d38263a9873a9c07145426e84790a5916fe28d86cf068616fc3784e01868a04b2251c4d90945170e28d84e30d9e0d0c37986f10e7e1b842e18dba8947146424380ed0daa128a6ffc36d025d37f61a1873e9bf7252409b8a04975b146424380ed175937d626181189ba70f2c2624dcf8c36187c50083cb08e6110427b852c906b21dc409c835102537063fd8876858f0f246e783e5058e203a6dfc16d072536ee38287030ac5) (ReplayFast.packedGroup 6 0x56404a50218e02119c43340c7818e04b280fc13713a9031e0978085018d37ee2018dfb0801407637e88669bab2eb47de840088bf117c1d98dd50a39406e22284490796120a710c145056106d60da8047007a06725d6c4d717590bde0cf82f68f17188c710878b0ce1397e23486231c421e2c71c4e218c463c5a42cc85710b21504407874b09d713ac72f436986d2388280cc5f90bf62a8a42fc81310bd405e6318eff1991351e6ab8cdb05d6351a800c0e320012f9e6038be703962fc26a6d01719e235341758d6ca02f405c67482e719a1405e17882e91a9140561d6848909893c26012848d1e11404e2fc8670a0231e840ce500f844e089416c4df5896a37d2806c14b028e0b5a396c51b0e5a049a6a8cd171a42124c6154d0d9a1a0e0c1bd838d1a2934368068d0d070e3542806c37f06ee342a805cf170f1619ca804c61f13bf1d3c4ef8f16a00f0aec15886b105354016050881aa0072f2c3384535865614d20dac1b503560252800c07d02293ffe1b6812c83ff07fc4f14ffd8a320cac076812687270c4413483929ff71374239852c9ff3040c1b7812c9de3142c77840c78202031c016442b8eb610aa787c50f1e1d0b3e26582ce887b13dc21e4fab828e3eaa6edc6dd1bb53fde07e812a9fdb15b40a84eff838a3bfa7e0c3391fd93d762828fc085eb1bf417a477f8bca3d7209ec36b0efd00be09e802e8cff052433f4ff581ee1fe2278c4d509e114ae289852a89db187c276874c9e6b111c22283d31e693fce42d86749c3b121c70e443d811a10f27f8c70108553fbe1898f0e9fdb1db47f5c6cf0e793fa667d8d35038e35f27f3c777074d3bbe77788769fcb038c3904f5b8a323d6a1b1c36304a93f8e26a8511093d27fe26a851113fd3f860ac82ba9fbf1c342804da59b4634cc3268da49fbb18ec2244fdb8eda1b3c19e873d03e20e9a7ecc2811faf17240cd4fd588c612527e9cf6103f1246e14083a69233146c1d784890e0e140222ac455089e117c48d4455923a115448c4f5b89b63d6a7e8c81110613b9e1d583ad1dcd3f361a1873c9f871d4c2b18fc30ec21d9c3ad89411f9a245a7e7c3431ca93f3636786f106721f6478e87351ea60e9c7e5c18d05653f2626c851909413f1626c84a081f7139c24483ad0dc603ec2624fc38ac63f0c485875d12753f0e2b18fc31f920e547e24fc98ea624ec3aa893704f6191436786130e793f1e0c686f09f8b1d4c19b83a09f87158c3a983a7067a24dc3aa893a882310442214fc18992147271cc4691c7121ae23a886a89e3144425042f58eb214da179c2f509e20bca74cc5bd1d311c9e1358fbe8e3f1c7c27587269f7f17dc3384f6b811617947b545a7810e169c1af82fc8027004c00e80949f7b01247ddc58510c12336319862f0ac5232e46588cd0ac53ee604385a69f6f052c0a4830c9be704fc6f94fb59c820bea793cf270b593ec67d882fa9f67021c0dc4a1b942e1d7c50d4fb18f221eba7d7c54f0c252c6658c875f16253eb61b1839c9f57154c0bc802c9f53017402c82509f4f14e41454fa58ba60692523c61f148d3e8e52a87570eaa29327d0c7650eb229427cfca370eae28f27cece411f111afe2bb86ad0d7d3e6e0bd82d69f3301547c34f978586059a7cac7670eba1d8c58b4f9380aa05aa7c8c5d503493e3e2b686530b263ca40a84f8d8ca63e2e2c985ae9f13015c10f8f878b3205a27c2c6451ecd3e0e02b859702d13e061eb847a9eff022c3204f7d8dee1bcc2db87b69ef705a47bcc5af1eef20a43de4f75855e049a7b9c4e70ded3dc6045823b03793dbe0198db89edb0fc40274f6b848606f25e8c76d17a13da6312874c9ecf17643074f658c620f442204f6387ea15fc02183c29c1f138c707449589961252765c7011d9510ae22c861f1ec61d2425584ad0a3a3a4c2154f639102220c40c87c1085612a428e487b8c3e21ec36e8a029ec3021c0e045c58b8a1bd27afc0430afe0fd41e04f5d845606f27adc0e509413d6642d8830998f16142c4873c98c331846738c79038a346a630cc61038e07446284c6198c2072c6634f578bca3b527aac2bb1ea7032414d4f51821201ba7a7cf4f1ea232040ea8c729ea307440e98d6c9e9f317469381d71a293d3611585e503750a3e2d1828e9e97144426a852e9dd7119c23889b68b97172c7754f498a0e14727a3c50708ca14727a2c0a5013e00b27a1c47b1e831a9c21c86a09e7f051c0a281968c7b154c2ac863c9e7b135c7754ed98b7218cc35244ed89da10aa184ced90611214678f8f2f025a04bc075810110a13cee27c830a9e7305cc2d44f37802205f279ac41100593cce26b84049e6315ec0cb4f2f8a3204b478f84b7020204bc2508085009200b2796c08501553b5e2348ed69e570bec794c5af1e4f20a43d84f2586c20e8a791c70110cd3c8625b84c108053c7e07e812c9e3b146c19e81269e371e444234f19887211fa78bc40b085d3c560d583069c7b040471e487b88c2102c1e4887a9e270d9c0984f11858e203440a80ad08593c3e37f85f50e453c36054812e9e17155c3094f09882a1402783c325024d125628583b309293c161a9819f19e53c0e2fd8722999f0d4c0cf8cce9e0307140e981d119d13bfe0e581cd1a393bf630581f89df711d4352456f8e9e15bc28e4ef98a0a1262167c461059d3b762be8edc9def)) (q (ReplayFast.packedGroup 6 0x16ac3784c7198e2072c0eb8cdf21be359a635cc6b0396075c66c90df1ac50ed676183b498df0e541598c6f04f627840e581d719ba359486fc2ff20751c4e0a783990de2231c46287131f8f293c51fcfcf0e0a3a62389c3150de70d8451442cf8e7a355c3898a4e829f1ac4359839507321bcc0a786f121be138c52485ab12d228fc7e382bb019e0a04526806d059e290a7e3c3991f8d0a4e23183b3052544fe3168ea6a27b1dc448d50ab806215a41f08493076e42ac2d8513b80663e4c7208db8a273082431451378c3e117437e8e3910ae44d640a85411c4612b43a4435d86ba0c841d0513386c20e82898c3211d0a06441d3502b86ce40aa063c0e9018d44be1b3839ca25b082c7a442f78dfe0c5417b4e6f8dfa39ba895c5151bcd44a60ac8e9903290cc61b683308a7f1b8c29f45cfa24a024c04885ce9c571384715512781ee44960718746a247399c415512186d638622cec73f0de21bcc2ce8dbaa23f363c63f81cd19d91446288886909e14476369857b0de10d7e37e87550e9106f60de835f037d446e11b9119887218fa70bce170a4d445e125863ea18343045688ad50eaa2b4a88ac57f0785444e20c83dd076944460e186129f3b3e7417d510d839a4432887c44908f944362b98db90f4e382c2e98526982b305401b803b1871305660a803918e915de2bb803705f5442e2b682faa1db0b0487647c98f7a1f24004c16900120692884c7592191441e3aa8e389e1b0d9c786510580b23cb2804c4512011440e06280d09bf743ec6fd8482a2032f1c1f08d78a1ff0f3420150fd8052006c04a4019804e006404a50fb89c6137c24150f980761ea43ff802f0bf20ed287bc40f089143d600f8025015536de329865f1b6d280e2288a02a1b30d7c86c50f38c3e399a878c08b038143be0ce819500ba05f2876c80110c63e4c29e828a8373022c0dc50eb8ace165c1f1865d0b5d43a62b58df321cf0ed43ff87b4a14315e485050e581ee3a14759812a971714640768b8aa1c7179c0df4e67902a150473350e189be14ca86fc4e70de5437602b820702d106ee2f381baa1b7146c38383330e81436613983230739399e218842f095a399a86bc3e10769068604181a08c830bfc32050b3a1662aac2378ad0904704d4298453586e604d44a18e190a6a208c1b850d58bd206f2832ca950c3e2a42588d0650ebe1d945885065959a1d5c5674aed95da1d5c3b28ab09fdf14243b0909a9df31d8c7f74ef189923be2716c4cb1de11d162f49064859b0b3411c82ff0e8a38b40e04dcf8a16373a739c51b1ce50a4e2658292858f11341634ff18eb63fc27f7c50f1fdd434e1e884489cd312cc73450bba1762762868c63708912bb6557875f15d9433e1e89004a19b1b8437b50cb8b761bda864c6fd0e45431e2e4819ca18b1b3c3ec50c38e9e12b427650c1a1822b6c3b08ad8a1831d6c3ab8ad6a17f1d5c4d150bda176275c3b089d8a1771d6c85cc75713a942de3bb839ea16b011c8454ed389123b4a859c46d08e22ab2858cb5b03962d12710c14b1c4142be246848b0535426e37f85f7213542b66ad8d67039e337a053c1730329028605080a6a1571ffc420501384d6404a07fc0dd01fd3f862fb826b0ce9280e30f8a031c450d061a08fe0a15300cc853c57305f542962b98150a1471fdc3de50a18f520bea84fc0ef16ed42760a58149060d0f961e4844d07c90ca60ac81ab065207e284dc3150e45426602c802ca12f08640d440e780660bea03bc07701ce0452840d081105942563cf80d08a6b145429a509383620c327f1cdbd0829107620e8fe30e3942463fb87b089d717ec2758f02a11f216c43a508d80fa172a845c1e3206d42260e18e64a10f0cac0934393881211220b6c16d07253c0e28783171e051f6e3ed8222a10b17a420a508390ee204c2114e37875a38da840c3790e3d39ee40783791cf506de383830b066206dc309478b88d209943c5507f876210821b4c16f06d141f623485f908453f8e1d886b91fc541ee0e28c7ea0f31bf437f8a94a0ef37c408f502d8a1e40b2131d07704c609a44f05077949a096c50a507582e2065a40fc819103d41ce0be83d10b46112282cc54520b13f7e2ae8559075e3f7a838c193070a06727eec553075a15641d78fdc87ff100c34683fea0df078430a501187e20fbc80843bd877e0ef402780430afe06723b9c33d0ee60e9a836c26514a141ae04381be9eab3d5415950698a8e152438647ef8a9a156c30944f189aa1fbc71884f0a0cf16244fe5065811e0702785c5491e1513a60e88c94884b177c0df4421884213a42124c3796f230da7f9cff310e9417e82f85850a021c2c3074e2587de3892831c2750739418621a8500a0bf16142ee860ea0bb25847fd8964a0b709ec1d350598a9e183a82bc71b1b614156357870ca0a70f3c03a8402a0a307d430a4b798216043c5bc504f821630f20f5c1eb0c2941360ef9036a097162474650498dfe1bf4552504784ca2882822c26512d1410e2a485570c1d30de61b8109176d410618a898ea07f0cdc48d503d879e101281dc5df037540e626b85caa06f021c04a503599da33340e88c56a067146428040a7814e00b2503ca07033940c60cf8ceca05b1bfc816502f8c06158a503ca0700fd40b618a8f02a05709e41d150298bf6108a813c27b0129409609b89a0a047) (ReplayFast.packedGroup 6 0x1b3c862873505360ad407188d888ab115447682e1124a3fd446cc13711351156251892305c2249428284c90dfe1cd446c892b0dba0d543ab8867123a112c22a84651dce249a7b8c6e30206405277ac7310c1d3ac627e84c4909717442b985fd10963dba6b2c5df1ee1292e0b78282949329441a48aa094572b1c3118a3c944f182481747c58f121f1250fc56907c200e2217c5f50a1e102c2288a1f1d6210ba50fc5f50a1e02cc71c885f0845053e1b28367029e287c8939158943f0d9c0a78a1f224e455a50fc34506ce287c0a78b8b207e1d5c74d88830f8228ac8938a26945704dc0a74a2792d6259c2388f5c829f287c1708367029e1434524414f868a287c1b382e114a240fc526875506ca288436e8e3b10fa0de41b08a290dfe1c3c84d85350676290c2fa871d0d72053c82181f51ea9053e19d814f02b20aec15981f90122037441c4a1f97160b8481f8367143e2934529813713ce25aa50fc2e106ce287c5288a57026e279c4b74a1f86c20d941b3834522ba1d6c50f8a2b14463bd45254a1f8eb60d841b2836708e2289c6b28a1e944f1d6c8af8bcd144e35967ae86cf1062216c6b2515f9102216c3678d649deb1c0436e84c91de945761708367029e293c8adc76d06720e9a403cba1094f02cc5b6442d810a129c79643e587920ecc20583e5100e10b281fc777207d456609b895aa2af04dc4b74a4997162922792c4c910cd30ce7928c33021e2dd2792c10b02122ec2190c3211e492a0630f913488b3116430f8a8097af1dac26f8bd6856f142c15b5155834e255a8a9c5e30c85285e371915494131b8c504495792ae454c50b4957a1ca04dc4ab44db89c2136a2e5c4e30b95455626f87751411454e1708531026a449c4ab50c38a82205430f845d2185454603e8dcaa29b11442fa86fd2212187c89a886e9d5f1bf428785f508d23aba8a4c0f71ffd252e893894a9d5f102c30f91351d5d252e8a4914d1295453e0548dfea2930b848a4914d129a14c409c85151ff6253c13681a712ae44dc4ac514d85c2208a8a5c237046a04ba720ce411be545261708e030a6204d44aa4e09828e05140ca41399c1204e250dc38f1a150b3e11481b882870fec24141398286279c09c4143828614c419b8a1b0ea604e40a1853122921d1c3908115031e03d41679006a293038c09c4a1b82721d4c7b980e31be916fe07c811c8b6f1b842db86f6827304e42df813712b21d5c4ab45bf827228640a185310ea6285c3aa903f14290e9613c8367074904e609c8a1b0a6228643ae8a15116e22d42df4139943614c43af8138a28f0d641aa89dc94371d4c19c83a70502286c3a98339074e0af43678fc10de23c2c7e587d919eb3d4c0c682ba943733d450d9145826e251267ac75306ca0ce41d04a1b8e6a27ba428c03519e920f664f8bf3042633023eec36710a10b1e0228126856f0ecc16342938a160a4a0a1ca1b0eca1d6450c4139827225620a0d0550e1a1ad415b400f828206a43e187dd107a003c0a151438bb219f43094a55947229343af8a54a28315fc4fe51318b2e015c1098c0ca2470434018806ea1db164c2d7883f100208546f94f778b2e16bc7bb8ae2a1bf209c3144f7985ca0a6a71ac59707c200d42b890e91be617e47bc4039807238d286bc0c521d93dee2cb80571ef52dde1f88cdd00fd0f0602483c116ee2182092c68f0249428675e8482a0af428442050298b2e3032800c0431d713c6e2d88f1b00dd3c4e1eb807e9da31854309851b0e0a36f2735c4e31cd5391627186e31d890ede2bc83b71d8200ba6e9ce3d098910862fd842097a318947224a83881640a2540d1231eb927c628989f094f717347e34a798c4a1d4228bc5170a0129ce07b8f1294df130c5e84a69876634aa4bfc6cf06861cf47e7911d1da21bc246fc73914d204d4893897e8e731ce44bf82e1026e29ea46ec4e31ba51ce646e88df14de1ce453d4a6f81ca29e4539900114de0b1454180cf1502390a26dc0e30419039607284db04192a063ab89e715013f8e660839919d93f1e27184049dff052c0a382d099eb15ac86b40098b32175410a80088a4f20047058ae30a76149a607cce7195e084c6024c0d82d23ddc2d64b71981e2dc41f08c0c973333d41f08b989dd30f846424edb8af6183a755cd9319da085465a40db81ea036c3a34dc39d3a08fc78f4db581f23a226b3c6cf1d75359619c876d1f821bc41d385eb1db5358e1d98420811b02340554d598a1e40a266fcfe30a01337675583be99b3051c0a4825098e3178c219841493c31a74141453593c214d4637c2e10a611c7e38f8dc31af6191c6be471f9afe361432e8d8a8de71bcc7808eff19811bce62d8c7b0392312a2cec4d90a2e16720a7c14f0de50b3e27380e3226237d437b414f859e053c6378a510e021b740a786b9068a09ec14089e1149a0c542fb87551dd21c7a637c6cf149d31ae89280f5053528fe0718e8503160ac2389d0571b69053e1cc86f1031a0e54159814f0e2609ec4f042cf86ca28820a7c3990de20b3c1ca82bb0732053c0c88bc7021e038c4b4414f872a0acc0a78399118e23141408a4d18de3f1a167cc6b072a0e646ad82b3029e0b3c66c8d550d1e28fc5268a4f18df1d5452842cf859e3562635c3950566053c1cc8c6f04f62784638871519b2293c6358399147f231c4628a3e99b3)))) (q (q (q (ReplayFast.packedGroup 6 0x14f41198383021e02ec0378b4507ae0f845a3869b0632070c5e982830c2a0e6443284828a7b0a1c1608b3b02960b7c6d38b1b01722ce216fc4bd02550a1e71187a710c62004448814d05be2cfc1438e6f0a7a2c6c02a8f9302ca16645a58e93164e081c6e74e939d26373e59c839503da373a749ce9308721a0431f4e93963602f45a2453d9cde064459c8e9302ce059429e800b00ae0a2c5938b3b0296369a749c20704122c9c5a580591e5a10e405f8b449cdf07ec0b381650b32015c5a5824b164d0a1e0b184bb097a2d1c2cb8e1b1f26059c0058057163607ec5938da70296403459d8287032a0b941ca837085bf388c3d687e707060b7a733c7b110521ebc3c88487009239bc5a28e67168e3d8c88a8b1b07ae00cc02a810f00dd39be02484871c4a2d1c1df859707ae16c2733c4871f7a2d242cb865d0b59388e2438e23090e397e2bc857316863ef45a44e2385f6054401d803716862ca47de8bd302422cfa6e7c683050536de58d8da7807a12242468085213130465e98b33039e2caa5e9c1d703962d22590c4b10a012a0e2cc8f890c53428c31448eda1ae1e3a468c59300660f8c47648cb8d3a120a464c5450a8e18ea463c46d08e22b82461c487206523062658b20917f11a42388ade887712e421d8500917b166489d488b87ae3ae20d1c5d5042a068a3bec5d5042a3e643be81a4909f0c0c280474b8ef61bb43a1472d84c209b452646fb8df634f432d8d408df719243278d3a8a97231c014854b0db711dc427454b918e152c17088bc8a9700a446383ad075e15642a9863b088211cc45f88c10896234446483ab0aba152c3ae81351116145475e8f5b0db63b4c461887d0766142c26585b5092e373c06785f50e5a232a36dc0f709c2405436d85151c323b4c1a286fb0e9529be1f08bd2918f231c5378137111629ce0a78e1894df231c09d88bc86370b7c18d82bd1ef12476042843900c624724f8c6891e31250601a90e8925315e487c48f584ca23d21dac03b076911562878454876f00ec1db451189aa1442492c325226524862b89112923719a46db445f8a0e117a469c1c911a515d63b589f0881f103c89f40398aea00e2320c2410c81240e7ee8028887b13ec21e408f811e421247fc08f21a923d604c8e5e91e71144805478b88d2404a1dec0990f1501a680883bc80cf05f4033806891e31b842cf8f7291df15b401b88ed9e523982475c10d00dd23a628c8860876b15e41da48e780923ef47998eb891a708040418fa491731404448c4bd0259158677589cf08d226d2276c1b9025d12862b98f6e893f0424617445588a62a0a227c2431efd10be3b183511cdd0ca61388328874b369c6d586471b590ad630590da836f127c15784a080571ddc48d4029805623fc0db88ef0052442444f4029826a00a20dbc02911fe06dc47a91091dcd06de47681a7056a44240db83a5026a229a1d2c75d04da44dc09a8898836f14546f38135114500a601482e1036d0c9e3aa8eae836f44ac26f82b5121e069c48983c50ea6245c30f842f11f500a6015890b005623fc477893b06c20ad40148023025e02ac0db861f064d06de1b0812f012e24ec86c88b7036e0c9e49983250e9106de2ac855d0ac2154c2a5845d1f86399c42b9013124103ee2278507095612b428e8e931c4500ae0148023112200ac07d8ff506c2115449481b7015604cc25b8a6e836f0d84193854b036e3f0207dc02b112204ec48c8912805723fc8ab88ff11ea224447984ed0ed2157401580fb0536234c45c80fb124a0e92276c52311fe0eac1d6847f09da23a427185cd07f9224647f82b51122239c47588f1085623d2473c891056a442409b88a3113210ac457489191fe00a40118455117204dc09d902f11252056271840288ab205447f845522ad2056014802306c20c940978749015510ae283840b0dfa10aa3a4c777205518f630f86dd0e9113b62ae85610a96148c2ac855311fe23c47e182b508b60f5c2408137112218f4276882b0276115448144ed879215742b0854b0a4615642a98fc308b620542768941086122e609d88e689db150440a84e7012e3dc453988f511a613b4473463d91fe23c415a8029004622e4055863d1821455e09b88909283187c47a44ed869e13b2491c9230ebe1d944a049239246244a884c029004640be74b914901553ab62ac855d1d594026380835510cd3f7e6728cc503a2313a44dc75d11353b9e09a88ae9d5b1c347694bff84ae44225fccced1a4607246c74beb868a3862481c3ab1eba3d6c481492b826e242a493c4e31d89247612480aa91ff449c49588ff026e226247fc92b11fe449c48e81371125247649582b5123a449c493850708163fc481f813711451ce639a873888bf132422f4339867244f2495c91d0aba0b9447f890b224e0ad4493802b066e1cd414d88db12421b741aa8925025e0e8404b87530eee40244994925856a156401485530046053c1b380990c4a190c055817d124924a609b88a6924f22bc09b893a924b2fe45ff82c117d5115607b8029004611521d2c029004603dc1d280ab0261248e3ab8916923b0b9447648ff827604d41729127113e23b62448515034e3f7a44dc34b113523660798ead1799226e380861f0e990ad615a88ff224e04d444d44559c3204ac1b380aa856b157401582e1066e249422a89290eda) (ReplayFast.packedGroup 6 0x449c4d94ab5956a04dc5794ab5960e388c3bc8ab49c4704d426d89b2960f0b8455a81351d7a26ca523c455106a3c0a406c08f109d0cd619a8fd2836f013c0db441d8c3e1bf428785f5081644d4406886f083910ee21d8b070c46295a21dc621148d045e2708116811b019425c850108760232709c1dd0e792fee66a821317f538064d290bf133d314e5888ac8988f3f7c62981cb188d314e6298c769b9f1c1c152830c9b6f2e840e58b8e9ac712cc25a85a898c723341274c539fbe071c62f4c4799ca071468c437da06a0df483d8d2286fb0df40e38c66983b0eb41d7844100511bce3798c1d188e071c0ea8c52988f318c0e78c46983b1bcc78081d7202d303604382fd21c61d02460c50b1181233631a802911992f4e27f8f651b752e5e1038c98972315142a386428a2f121c28b4b739d3a04ba590c4611ac521c62898b2110e12d3e5a7810902162e425a7cb73021e30720dcc1b902552d362ec86771ce12d2e3ad88de969309ec1ce4b47823203d48034b4588e219d25a1c76121752d0604f881a967f15447094b3d90ae19c259dc4711ddd2ce63108ddb166f2f2c71c46b78d223bd214cc2990d6d2cae04c8bd09653137c2964b2785ea095c7814b1b82060dbc74f4b099c7a3a240ff494183ba36ec7e748ed8976178c3ef48eb9d321bc245cc08b0155224621c847c90cb15147d7486395ca0ecc5844851809223a23cac7610f2921360fc86f3027121165dc8b9305e22eaa401c5971c2d1f8e6b787e31a951f9e0a38149049d1f8e1788cec8f2b11948968f0e8417082c38e478f80ae165c1038c0c851f0a3c65a46bf8426086465945fd8b0e3cc22b4c5f51fe63be229ec23f0371059e104816683e708240f944b18fce1ee2102c2051f2d0be621c8685222d0aa633d8f66853b164c2b48b96848f168c123817c83e70b040b3c59902cd046e1018f9081cf039c595811b0bfa2ce40a282f882372cf408d80e7165614f425884bb05561bd208dc0e716562c6c2fe8b390a7a12ec25e84b103e60aa40c1829d1652046c59b82d71676043486b82c10fc6251413382dc8a7b17f459c853d01ce2cac74a818f0d7d1e1632290508d7f039c59584bb09620abc37a45fd8bfa2c6c0738b2b0d7e0abc594803102fe063459b8b3d168e01542cb878516860f84475878f100205ac16082a516751e1602a80e716560abc5948031090e21141eb82a511d623b459d46bf8bfa039c5958487169a1afc0bf818d166e2cf45a385690f422d1c2cb8b1b00aa039c5958b4307c216c441f880102d60b041518b3a8d7f2cf42fe8b1b165200c40738b2b090e04340bf818d166e2d1c02a85970ad242ac5a1884507ae3c6a2fec0e703162caa073c0e7167914ee348860e8913165c86e439580863eea1bac56d0b2e16ba18dc6811e310c661048f9885ab1ed43d4910a853f390417d4287827614c208ec3e11281039e1438b3701ce047459c8147053e2c9c05c8db6853f02bc0c48b1a823b039c59c8287166e051c08e82f9163507b62d18784823b039c0a6806b0339039e1438b37028e122c24480e71696168c0c28b1b006604741b981ed0bb2158c2b282fb0f5a1f9c08782e283db07b41438b37030a2c6c019811d167e2f4c73087ad109a1fc43f38b4906e6122c246829f16860b545a6871b0d7e0c6c59d42d5890e412a14fc287166e039c5a58185163600cc0f68b3f17a639843d788031692248416a411d83da2cfc1c18287166e039c5a585a3028e122c24484bb096204742ec85630af6392a08ec287166e039c5a58185163607b459f8bd31692061c5a3811d053e197416acb45123a218a14fc287166e061458d80331cc21ec43c3857310ca14ec2fe411d897207b459f8bd30a620a1c59b80e71696061458d811d0d0e061c5a380331cc21ebc4018b49090e12c438d8b4d053e412c5a1840307c22ab214fc4870bea21448258b42823b2d2459f84fd09ea2d3c3a08717030e09f43ca8b4681cf0a1c59b84bb0962061c37b8287166e186c0738187168e164c0c288650c8e2d2416a84b909f6110408e81f113c1047627e84fb09ea0c62073c287166e06140c38b1b168e00cc2b6859322161ec441480e7053e2d3a073c287166e061c5a38185163600cc88587b1105215b407382d503da2cfc27e84fb09ea0e0c08e8319873222e208ec593147a2b1c3118ad90b5e1a741f18b4481cf0c6430d82d503da2cfc1438b3709f612e425e84b106ea2d3c07384410d3a0e0c0c28b1b023a043c4af86211341039e18c8287166e0e545a3859301ce224430f818510cb15b4432489185aa07b459f83831465039e1ca8b470b2615b41438b370c42039a432cb1b00663c9c8854395850e061c59b43758ea60a1c59b84bb0962061c37b4319850e2cdc18c8b4107322d3c0c38b470ada164c32780e78b5a21040c287a901ce2c6a18cc4bd1c010b5613a81ed167e0a1c59b822d09fa0c2c245848d05aa05bc14d42d596820dd425d84bd16760b5417382bf14b107b61438b370632061458d8865072a07b425d84b1030e02ec5a289e10ded0e5625e8395025921961178863815a2c9a18ccb39063214f605c8b1a86332ce41438b37028e0be66d380b3164d0a1e2438e5f1c461ebc3c887ad0fe22244245848d0962399c5a1803b050e0af41608b3b02960a6c17282f9167e0b7c6d38b1b00aa)) (q (ReplayFast.packedGroup 6 0x686147902700a633745e890c51ab61cb458281a10f8f04d44be41a1a05e0b6c4e989b516722742029c42703860b940fd80a90356302c67681a101061f0c3e38df90f2e026c000805300ae2f1c65a81891b1205646ee8c7e99bb2f445688ab714ce28dc832826515aa18846ed888110b638e43388ad30bd6436a5e8c28f04f60c8256fc4891969218e1bf8d6e8b87120c66e8d811af22b7c4318af4851f2d8c739903280ef170c03b83c521c2145475e8e03096e135423b8127025a04ac75280451cea2f1c147823301450a3e09380451cea2f1c7968063196a028c5e38d790c8a1a6c344867f1b12364c67691010ad643b2051c0b91a4501de03b8ff900ee07ec2e182771a46028c7988d6f17a202a4125823f048a364c676828f19692f466058277070b02cc69140a384ee348c8158ad5156e241c4858a8f14ce0d545e680b31ade21f44408c0b06f2206404e80a90146092c0ff8ac1017e02e4569844d1b022f1c28790c9155617ac1fd86a0851f17542cc8267017e02e43e48d81178e20a423d83d707e20fec6bc8d890ad63e32107c1c3012901de2e180771a460e141078e41017e02e46c08bc700b200f479684751ce901de2e18de317a20a3c107813500ee263c13e82cf206101de6eb8077206a11ec6c04077813e09f403b809497a30a3c107873515aa2adc54783570e0239044cf8bd11fbe2aac036827d20f52f4604b8ac1206a277c2568bd09fbf2a3c04f840f038233b413e90849bc7170c1c2ce7d041d0a3e10787351c822c12107cfdf211a348c1d1814f051e33b41078de3089e1a846c98385202d083e605820f025542361408fde841f040410782071b26091c65a5035817644145e35031a062254a80bc2091969179e8808d888b872d8c2e183c521c2145475e84b709ba049c096812b008a021473a9017112202545e380a9014a41846c981c30bce33b482d8371057a02e469181e903e23b1463f8d8f0ae6212c45e870f196a3ab40a380ff0059179e2f390f09d8b070c0f481f118fe363c25086470f4e36244008e0b030e40d22e1d0270b863b1457a908d211e36042318e4515c9423e2e18ec5211a3914241508d95a23f7c0548e9720db04d44e74ec59d8a360456f908d0b8641946eb81350ac12b7e8368adea11b170c7628d811fbe02a405a8c0aa0db118445f506588d22ada762c48320ca02a487d8ec49e633cc48368aa09d8b04ac2618ec4a0db0d1c53f50658b863f7c081906502562c1478c8d930c422b5409a89d2a0cb170c7ef8dd709053f7e1b88d6f1492423c7ef8a36a05f0b6c89389ce960b28dc09a8968948b2c143108a44960b2c143118a508b87170c813c47f1b02409c57a84531601409e23f8d8108d240ba2e1c5c31b0202fc05a80bb1a46302c5e3809f007a409a2e1c48320ca24c449985c321320e9a832cf0d0e6a41948368d6f1fbe424a836d08d029d41968368d2320ca426613d9032a12728a41aa8a20a11f2a8453f835314a142363108d930872302c0958101048e32d4109820719da348c13d8f4ca10b28dc0cf8530a0f739645e35065927224ec4bf5057830a32d2147c1fd0402080c1475051807a399281ac009196940ce30a8e891b1d40be23f8aef08ba360256fc48315be11bc6c0501795ba11f46c050118a1e4322591c0b318151d163a28b229d1340445898e8915ed40562b39028a023404450a85f5141d404e2f3870c940f00f450350118bee17ec57a4a458c3e2912805c3591d35401e80389d50bf626da803c5f70bf226e27f9cff30bee17e455d4ff395ae17ec55c441d933210744cd421184223302519cff30c42187c5194ff39586189451c4fe7a0ca2a2a7efc35706b2296a20ec4510839277e31284530132277a7eed08f0e4509fe13f8fe6877b0ef44c54fd38732342a7e7c5f513313eee0ac827d032d0a3e6c9828f18153ebe35982989f3715e417d4f298a1e3ca27cbc599227131c627d8c709e6b307479a45c58da6171258acb1521813e560198ddc85331c2414c4921806a2482712c0491c49103e23a840e9da302447684f918d12446a2cec6cd0b393dfe84e80c69efb00dc82b4f298eb2453251fc337147d31c627b8c7094933ca45244f7b8ada3dea7bccf0b0e79370e0a48dc29ee738dc2024c638022318a7b2c429043e2a0a7adc06d17791136205844c95e70eb41d78af29ca705bc0cc444d889a394a252c6d509b227f42524b118f6e3aea586cb0d16221d645854d678ed2359a72dc4c31cb521ee1a7887a961b2c445864f339ec2213275bc4430051297e2fa8eb6849b051c0a4824c8dcf1e2430843e5899611341f241b3836606c42b1802d0dce3e6a512c4e521190d363ef8f7c86930d3452f8349144928b61a8834f14410d361a6834714593cc61a7834b14b53a4e13e8e9290d7171c4354f2986a20d2c5144f1b9e361d643af8a7c9e372a143b28a7e9e1f27643b289d2967b117430f90c316793c063ef86f49deb0d441a7895a9633424c082417582ea065258acf9516321d943ac8b149ddf21d43e681d89dcf16142004eb980f6065a75bc4650ce13abe75b80a50059217e3c5885f20f93a4e2e4815921dd3a262fc89569ce3216471c4e6f807a100a733d01b08fd397e6ab81d318d139062e488209c4716042c586f4960f3ee41be4af3889200a255ac4c3096e172437a49b3956a) (ReplayFast.packedGroup 6 0x3b4404a411b8236360405d8bc682372f1c63f807703e209642f5852316c6112c34a848308fe392443283d70796109428d8ced023636242b6820d0c3627c42ec91431816331c6bc8403098e18ec0fd8231196a3ddc08e8671056b3d647a3420d978e392428d811b1b1207c41068583198e365439f8d7909fe406c0428095008a3104147c5771d82287a106ce490a3607c45b187890c25046e0f88b630f12049203bc11b00ed068633d8a0a8237011c0fa81a11a4501de5e38d23056a2f1c6918c7f0066148c03b8d890ada046c1eb82fb0ada1ec441480af1f1a302c2938d92823731fc2b68bc71a46120c33d8d93060e35e48808f8d107e210440087a9005e02bc0e1837d1816359418c8cb480ef31fc691857b0d1a01dc0e1828e80ef38946bc85790a461a3424183d7089617ac7b783b7076a1e9c2828f5d1002382c41680af101e302c2118527081a364c08d831919da32d411d8fb8806b014c01a831b031631fc6c7803d209a33b40e6852300ee127403b8d81007a413467681cd07ae17a46bc8573041a21043d48150893b3604506827d094101de01e904d19da07342b985d3070a362403b83d707e235e426a802f1b261ec441487c680ef0e146c484830d12364c2c9803d209a33b40c2827d196a025470b8076870b1a6c0a1431b806a014c18d8d8f1a46148c1c28d810cca00f48458ced17f2174c24e83d7031e36242b385ad0b85127629183851b0212840c786a6870b348c01e908b17f20e141eb83fb0b962c8a1c2c03d211633b46918d8f090611ec24e8c0b031e234c6c487c30f06060456f431b9b1e348c63f803500a60c6c1c285fe8e5b02dc60545ff9a4602fc6c045e988320ed21c2c3d703a60fc41fd8d791b1200bc32f87b1105216ca18dcd8f1a4631fc0e9831b1b020e1435384a188ce231a1c2cf5f1af2106423683b48637148c241847b1b1e348c63f8427063606d41c28c0a863719140e98f5f0d0235e46c9802f0ba21e9c4138f970147062465a4035814600d45e38d8f031a36240f48047209a025467680850ba6302c18d817f196a084c71a8d790b1a011c474883b024d0c6e0bf8803196900d60518053008e00d40e1903717f100d66918bc70a4600d415a8d23178e0c6c1eb84a10b97363c6c485671a46197c0238085012a078c67685d30b5a32d448e8d930d423e342c9820308fe20fc21390de8b5b07f42cb85af10521f2218dcd230b5a2f1a0dacf43090500d66918bc71b1e0ad46918bc70942148c5e381b507ae38946bc80350636364c2e5805506321eec3c885fe836b1284241847b063619142138d930ba206d42e5c183196906d618c90a31f2d028e5e38053036a028a2d6c48308f63d04250c0af18150ad605e8d80836b363c63f81b5039a33b404381c30efe364c2b98bc70a460ad41eb84a11b0241340228049188235e42d68d891efa1f1a2d6d04d009235e41eb80870efe364c34d847f084e16b47d98925050516b62e881fb045208946058cb515063e2449487b48943073467681c3089612840588c0a8943021c3bf8ded045217a4753842c856b363c2b98523056a36048268483008a01246208d791efa172a190c7a921510ad6043877f056a35e4024904c856b0ad46c98d8f0c96112c20c892115c2201434f8793209a1e1c0228c40836b31fc2b98bc70a460c846c084a10e5a1ec471288291b1216b41eb81b48b5b360429184830c8a1a246c985930b591cb66bc8d810ae62f1c291802f0f5e1ec43c888290b96120c1eb872d008a31043c38d89036b1f1c6c989f103691f1e3238f8a8f0f061c65a8d5b00aa448a396cd791b02148c5e38573005e1ec441485cb09060f5c23f83cb0e5a362420184e51b02148c0568c0b010a27c409d8137012a364c13d864713411cb601787af0f2200cc396818719691cb602a85ff826e01ba2e5c6450d361a246c48d9307c23e2a190cc7f0b9635e40248573178e12843d8878708ce11c482683210bfd172e63f8573178e00cc76189208b87060465a45278cf63c6226ac9f1030a302c65a85270f4e00ba212c1e120de39cc7a6903b200a109224ec18f1e810c862e98cec860f16144fe42b587c60f746c491411af10a3e30985df06f908361eb8191030a0fc46c48cb51b0219741ba41b5815a302a0d1cdcf0fb106865e38095015e01de0428c0a80a701dc0298ebd0a2a2d8c1e290e1096e135426e828d024e3a94096812b1ffe02140228e75012a068423b827d015620340318fbb02b21a340fc41a183862f1c6bc82e516c611f488c80a5086a364c4278ced0172348c0f48ec518fe15e401787a70f62382c41481a3196a061c0be8d890b2244042d7405380ee0a340d08077041a0db4815864504ee348c2e48d89051e014c29885c904ee3aec0da8307054a0df2029cab703f6070c029826f15821f5c22988431b023e042d9428f84ee348c1b68862841b068403b820d05020c82106c1a100ee083451b8a671216241c55b8ad506b21b744ef8ac1051e3a5c7408ea2851f2adc53383590dba277c560890b120e267c14782b51cb23aec315840f0dc21eda15acbc700da172c555428f94ce0d642e482b515a6143c74d887d06f2055435c86f0841b068403b91271ab63aec35c90c506f61f1c16d89d3136a274436e850f02ad068603b828d00ee068407b849d09ce08348a880e10b85))) (q (q (ReplayFast.packedGroup 6 0x17bc2fd862909ee023c7e28bb50b9611ec21380510c5e30046bb8a83195518be2d083b3161918a6314847b1e4204c2314c449098204c2167c5c90d3e014c0ef8013209a00f402482cf033211062a7817d1cd6282423d84b321ed0b3e0ef8fb3209a00f40cc828d0ff9018647f82cf088201843fc44419172110426087f889ab13546598c9904322fa22b5c27d0031135626a86bf042a302226acceb043e2fba253ca4108b6290a21ecc75039a338a18dcce5039a31da121cd7f043e300a100cc45039a32620dbc3e11ef506d639d800682b71e4c3aa875d1345001e1d38023000e00043148635005218bc0db880c800f0e9c00380238f0e0002003c3a7000218a401185c91fd6001a028caed15cd001e16a8007036e200c68e8d1b0ace1a9c3228b51036a138c23a805104023cb421e8843085a1efc27c815b11d901463228d1b07ae16cc42387911c8a168c0c0817d1742342c75d8e6b00a21be48918c2a836b347468d85670d4e19140da8bf304020604253420197e6327c41e80572051001e68e81b7109a316c2f28573000e07ec11e82410486327c5f9805704020c6c68d859b12461cf436586c31c260e7c227431b8cb640a2100c84d000e08f464f824317e6015c12081fb1a3a316c2b985e5036e191431986350052384c8148d1b07461a042e38d190b96450418d4007800e172410044a7815a2e82100c2011c8a1fda0dbc14502922132011c6290002008c0db444f9f861dfa011c56b00450e160e48cd48047146c3a085e121b6213479982410746146c86d884d181a024c3a085e11e6608f41208087089e0524253870309fe008c49081a70efe04ca011c59b1d32173431c8023075a064c1c28442894f146c3a087030e7a129c26a8035828a00d226ac4a70c6a00a4319851b0e82178439e884d02920772253c73d0a361d042f090db09aa3cca0dbc001036e129a2c0c1450de2160437b44a78e76129a003cb3f109a05242f28f57000e154c2d1912892470e8c58a49218cc619a46c1480d8c662c422d0c5e90766314a0dbc3a7036d16062c588ec836f18a400085a1101a1a9c2e3800121c2172c2c089fd036e0e44469cc530bd2118c766480d8c52203431a80290c5e18cc00085a1028a2c42406c62900021684406847502b210b431588c7898604aa431c6e30c55210e796905311861e82406d12b000218a434081b5101a04e41c8825d0849203616a85a1008e051404888059c7a04aa16ac923127624dc3ac82d49007078c7ab45a19006168431a8029109a090c120823d010e052434088051d7204ca402c5a10c6a44ac23d45a18b42200e2e486a6826738f409945a1909a1794401862b08ea168432148038d02080216ac923121508063e488210fed07f61008bef03fa2fa2100c201172d02de16a80b68fef06542d190ee8faf00f473a807f00b604aa3e4ca0703391e1e7f58b148c530004314873b0f0d1eae1d989aa8f2726843ac89d48f0f3fac253477f921e24f43af89328e5b1d5c80f45d7820a0b5a2e5c5d70b9518a62e486a08bff3e8c52945e995da2aaa2ebc5d715f21d6457b45d78eca1d7c57e45cb95762af43ab8ab6836f136428c81b68b8707743ef86f7096616a22d6c2af186d15ae39e84d5855e278a263c5d11ec9129e1d38b14893b021481144299c160022212cf9f1475103605c84a6816f2db405b8bbc876f0f5c23e43b58b26166465740b38166301a1c2d0a100fd0dd62d2817c86330c6468c40bd817a35f218dc4191a2d0c660588bf285ab02f40578c02841b030c06842038b3218a47cc41a5815a2fca0a1c10d2205047676e8dbb0f55046e11585e500a5028e2bc803b00aa0f748738f86810300ec7ce407787c643b2029c1df1da900d62c588cc8003014c01a8077000202040c58c7e81032d8c00081f100ee00f404a80a31b120224042904d19da02046c0811b0cfa392425088650a36395c6f0411b9b02302c6c986510852175410c8a8320ad028e347857b1da1020600081f100ee00f404a808518164134676852316c61a541c2811d1c9236246638d79030a00ec65a859705aa2b8a000c077000207d40c78d89030232d42c38d23007a148c5b1908b012a33b40428ed103fa302c32284890f7a1fdc04080b71b0102060c78d890b0e3db40d08d791b2615ac6e48f77084e3e02000c07701023604691803d00020254042872c800301dc0408d8118fe348c01e81c303ce024467680a31b1219ac0a183d7023635e41d58fbd0b0a23a400081a5196900060fe8000834b051c02e80ef024d00062b6859706ea20fc42088010f5205a40008db8828740046bc83db0235028e0f38ced03863d7c6bc80a31b2619dc25083d71ebe35e408dc4670769028e77b87a71002382c00480a2810331fc691803d0bd6148c22581a5206e0254676837d0102021408d8c0b1b26080433d8a0b0906185466383d702850696291844b0bd6070c0f38ced0236364c33d8f190906302c1eb83f10402020c0a1cd791dee0edc1da87a70a0a3d74705882d034a203c2eb84228237046c6c4856d02860f5c1f88f8d1af221043d48ef68287080c08d8d890ca611ec80084271af237248488ef682371a340a1407796c601dc0f8811b008e06342c3817f1b12450c6c9811d1b0219446c98cb5008e422c04a8ced1d5602142ea8c0b08522a0a08ec1f10d2a) (ReplayFast.packedGroup 6 0x1c2bd81ef0119193e0438b1e859f36ec72a424384ea3ee20f5c6550c9d023604681eb03160e9c12141eb8cc2066c36582cf011a07ac00346cb9dbe1986121808d031a0e9a167cfd90487023439682cf0486001c36580410cc11cb61678b1504863f5a365c1fd04a21092167cedf048617241678007011a19b6023866084870234003818b0cda2c5434a827704861092336c08d031a3b7a330c1f51d0d193e68f864f1a35195632b86691b09192628d8e64884f017c224408d884e02341d345818b0219543368d1e8b03346432b8d7e884f109c0468193032a160401e85cd224e01fa213c08d0b920652046c08d084e192413d80070cc21efc7244661811a109c324800715e609ec04687ef12fe3922324c0070bd307c414144d58b9a012473744278bd2023413a8233162a135409642179cce109c27b84ff042d17a604682750bd22c522ffc6c31ef117a609584d58d9e2f22213c6130bba399a046c4d5010a001c34a868f04ee09f4140808d0b6e1d042e580950f26012401e851910e6109c028862f07c635ca046cc1d084a1e1c30086070fbe10b428d8bd30e7e02342d481dc8b6f3bcc0228e3e89ab09dc14084d51ace10922d2cb2f16a20714073424384861d020dac1b5026e05a20dac72d03690b3e0fe8251059d160602c8fa903fa0b3e52a82cf0ece1d7452844a783c63eca18cc59f0b4a23c449387c8816f02dc18c8ba088833f1c028440d904223c40be41bd837a0e8a0d2c807081a069221ec3d709050e3e05d8d7c86eb016c42e41fd83fa20f21aec05f1ba50b3e51e875b146d090e05d8426836b04dc4eb4169968627443aa89d2811f42e44eb40239b0619246c24007800e008c0bf80070046062c0f48047031a023c85a90fd012a021404481691cce43ec6fd85810b1a23a20b4c007011e000433085e91cd2013c221843d15ba32b46be8d711af633946018567071d0476327865b1b15008e0da800702d2023c2418023023a09ec0098e4506ea249a0dac00702d2023c23f84830796008c08e8273046208bc73390050b6d05a60038001011e0474011816904f6061c0c285a10272004c42680531f66153c1ae817c82d309cc112822f059e04e208ec023000e09ec3cb808f0002001c09c811d007a413404a819104020214044843f0882129c2cb81b521f6120c1f88e670dee0f5c25d86e10b6218ec41f88410bc620043d4812302d2305417d8842836b10fc2538e690402198422190290c7e135208ec0010272023c00381990b9a120c8a0811d0d96046c18d821b036a0f7445f411da1fa00640038797011e008c0cc85bd023a173424180010272213408d88ff00c211142ff8add04852136241884c918b33546ab81cd18d1213618d80bb04351e5e003827500451d066568ce5042a35fa333c46f117d008e04780228883015402b821b1d661102330c6611afa196c6bd46618cc2199c6c146cb8d9635fc3248d7c8d9719543308d8a8c6b018c45c42cf859e0c6a2f4c18b0b4339a453d405180a217a2213cb93084e2f0a252cc7d039a33aa121c243195910f65c48bc1177e2eec5b68b930ae244c21c7c3e11eed0b1e0318f2c836b10f46ba408f836a0a04047409b813635cc1f18bba81370f6c1ee8bbe811f0b1c0da817f00020b1c0da81e9008e023c08d809b0d061a240c58277012a021475d8e690b160abc53d84a5009e172c21288d3071e2fec65342c7836a0a0416342cf816a1102163c001036a023c04d8683023609f413b813900260b1c0c285a302fa282472284d9059d129e2b3856d18f510fe31a8d82858f09f409c811b04021a2418d801921fa09dc04d86830b961094163803d012a1bc40428441042633a420c843d20ce162431588e911d90b1e212813906360b1c042842d012a10fc022804914f61682163c2010882084c0588b9281371cf428d8f750502026a10dcb7f178207345c9409b8a361d042f0873d04fa43f400c809b0b46077204dc27d04ee046c28d87410bc21a0c34482c70272080418d801921fa146c3a090db0e7a1914220805704361b2c3668e1317a6412c2c884a702d21eec3cb809b010633a420c8ce28137114c04d421b8402110402b8c0f1086084c10d85970ada33a43538371057a3a5c70d87bd105216bc87583d71cb22e4a421cc4b188a084c5f247bf810a02540228f1c86370c6c6be408f9fd6023a3c9c4d5058f02141634787919e23143af88ba8da33614673821918091afe05680b500091a9e6708c73039a35b2314cb0d18a5023e0da8281011e011c0da81e9012a0214826800102fe09dc314408f836a09dc0474201840232c231acc79039a339a167cea5059d023e0da8281011d16de27b82c7858e0252220c681180d023e00081b50b9218d4009801921fa04e404786a7084a135422084e31c8a16dc0be4441884a135475d81850d3e419c22082cf09b21b443ef86f68d4f172434f8139010a10b404a8475008a00f402485a19f920b3e2e582cf1b062f046ba83e10b42014657680510eb22ba2167c43d0bf60b3a340cbe5039a2fba31ac27d036918a626a84248bdf2e4c5e1821916d910962128fa1149e1d7c52b4427842a2e22167c62f00a106de09b89a4811f00040da82810b921a7c8268049007a01140ef8645059e07ec1148227044a023c6c18c7b178235d460381b71961023e2e581390c8a)) (q (ReplayFast.packedGroup 6 0x45e1a181db066e1dd4206812103ee0cfc08b89a1186e3fcc298444f9c7a04b2220ca33145510361a1877503b60cdc206833f0881111e7e789a28883137c74885150a6211041418233025612f426184471fe6113a1d6c6151fe60eb2227cbb7015a2ff2206c32b068600842948e19066e076c3ba840d15b6269419f85310bee04840fb8c36881b0cfc298812d098612f41448e190a2a17143738121081a113c7f98c36889f26141aa8972881b2ecc09081f7022a1032223c7c51c961b9a206cc35081a3572220c26b173e04840fb8c291a22103608485f713450ebe78f8b72875b048461b40f18a421bf41d6834b081a252c4a8894f09960f24242861f11362cac43f8881075e206436e843101e212ba206c34b0dfa09b42fb8b3d137a143484d886f0a8210bc29b89651ff225e21d6c6fd128e26344c582498bee09221d1c50d213509262868fdd0721076e124875307460cfc1958515061e2ca4225813509463a141d685f50a2a076c4ac8995139a1bfc77c8a4710ee27144098ffb164226ba0edc26d0bea3a1425185150dfa0c64794886f10ee21d42a088130f9a216c21785370cea0ebc0ed905d1ff225e47fd897483b716ac0ed43af928a3fe44a141db8bea2c840ed897b12ce053472943ad937625344c489b30dfa17dc286872310de1504765853712c63fe44bb43ab82422de21d1c2490eea1d4c195904909460cfc28a8e851652112c09a89c9136e25547818a4710ee27044098ffb0f5610821cfc2f5069e0b6c6df43918c3e117439343198bea404216ac54f0aa21c32167c6251381092674282208487117487940f181e23ad2110c13506861dd43a9832b043327644ea8993043221f440789b906961454136833f094645544e59007167a2c844e18ffb135908665e68ecb13023fe44b641eda05a20d422a41eb867e14c20dec50f1365008628a812d096e14b2008c5151c6614b2000c001000f00440f6827d0042001c0f581bd030e44747348695045e0b1c731861683d7001c0f681eb037907b6010801103da06f4003822f0bd107b6008828103da0d941d041ed802209ec01081bd000e08bc031886502f907ae04285b681371ab47274011843200840de80630022172404d818103d9014602885ca813700442e481bd000e19b40ce401b8136090a008c3a7162a00840de8219049206041d38063031210343788147000e006c0f5877f007a02146d387c91c7a08842718010849308640de824920e239140ce8007074e2d342418e11072216048598aad1eb62682124c02103060b3a10cc1bd0042051c0038249048a05cc10c8189030207ac1cf803d010a369c3788221089e3bcc36f82d5144e0252110cb150efe1b0c39787371b8a399210cc021037a091410c8221033a17342e484831a1a42cc5de80b91a3108860de866d000d086601081bd048a0e8a0f6c3191bca113a0dec02103da061401081ed00ba06f40c4840d03020c643e48e4502f9006e02e8189081a1bc40c081470bb2168c3fb81dd1c8a006c03f42178a8a170a0f6c1a504420a0400386950042061c734821703da06f421284411f72239c2f786d107c20862110c1a503da001c58a827b0c29085e01081a5037a001c2ec822083db359c0f681bd000e17a405b86130042051c0038dfb075616142ce8fbc83db06f40108007075e18ec3788e69033a1b3413d8fbd042e21cc0f6844715ba2ef40568c02842f240c2a98216837b0eb413b85a50caa06f22d2c275075b195401081a503020eb4463844f9d4218ac3e443ad8caa00840d286f1000e44740c08173028e0e9c2278af3162a0eb46dd87370d8637142ef81390b4a4142227d11d028e17642278b1480a318bc02846558042001c0c381890c261a3405b4613804206240c385cd0c2518ee0108187074d184e24180b68c23121c7de45c38a9e185a227c6f1075a1b0c22742199aee300410c8ce28aa7051c2ec85a311922cfc2b143af83063b7a1d6c1dd0de109562298467158107be0f3864e811b38843db4021811a07bc0038021169a0954167c3a7037b3b7c58a402184aa0e9c01081ef162a023476f80070bb2166c0548638804307bc58a8255000e02342ec911d1dbe166c2e683ad03ea120c0c981bd1d2e00f403f8021059d0eb6046800703de44745054255811a07bc00385d904aa08dc31d85550aa62cfc46483ad04f623ac367861084ab0eb40f78007011a095446485d904f6184431d855512062cfc36788ea875b07bc00385e904ab02340038271223a450a121cd7b177a0f846b841ef83de001c046867d074d07be003824303ea07ba121c2431d66023400386770cfa066a121c007011a19f412a83ad048610921d6c08d000e07bc0a285d90cf606f44064255800e023433b8ede84873ee40fe41ef800e023433b867d032907863ab8910837b0eb41d78eb6811b001c04681e703c207bc003808d0bbe090c04581bc8487169c12a8fb883df07bc0f081eb0caa001c04685df02922c543bf85c283c3001c046824303c1170e88e85c283c31954003808d03c22c542ef82fd0c26160c3ec46558caa42d4046401d803a3b9232ac08d000e079c003808d0bbe195430b85831d75195632a81ef000e0234305864f032d195600386550119170e2e186f08cab177c13b8052859f077416741ef800e07bc0f3808c87230e4450d41ef8b92) (ReplayFast.packedGroup 6 0xcdc1108155026a0cfc02d839e82ab05b4110833702aa07ac02d899f0372299c2518ac902ae1d4c266850d06aa03cc36e89070dfa0c3c2e482771d76110435c86c5055623340ca86a102c617ac392886f10ee1f843fd82cb021612620abc05b179a21f41bc902d156d05560dc83370442055412d84ee82ab088419b81b902aa05b41728371026a128c02d8a2d061e25f44e386dd0a1a055c35c8ab5025905560dc8337044205b402d81eb084e267c51b8a67067e0cac1a5825d06e205543a98ebb055a13b4111415580b6128c56484cd0a1a121451b819f06560cfc48289090dfa19141878bcd081a21f43f5837905e6055439182850d7a17b47d985c9075a33ba0dccff9066e08840dc8267884e04d427741b984420cdc19f816d0372099c02d83aa84cf04d43ac805b061e25a4133819f056e26d20dcc32b067e1b8c02d81eb133e28dc0cf81030b920cbc3a988631d760ab415082ab05ae1f240c281b9169d0cbe02d8a37033e097418782b7156d096e2138759065e016c187832b14b6096c514439f8dfa254c4cf897d136a1d64593425b84b60e7a1a5c2e506aa2924533422182760882143c137128d0886110832b066e449c2234221867e088419b828684d3116c5594221a24e0882124c5a30d49088e1a9819f1842330c75d82a119ae333c08682c1172a061464d4221826e0cdc110813b1349088609b8221066e1d5c111887d06f240b409d899884470b9409d81f6844304dc7fc8337061e04ec3ab895f033e097415b899882db016c124822102da0cac54f416da24e088402d8249066e2b4c19f8957162e0d2c58a8701162627441118a7d05b605b429b42238442016c1248337162a2b4c589833f12ae2c5c02d82231ff2293a111c26906961884765819f11021f4473f82228443449c02d82490442274c19b813515a9109e02d842689df016c195898e8443449c124805b066e08841d1d06d15a1088602d8337065609241108a8f04c704d44c742218946016c19b8b15067e092427782211ff204d41d18a6710de0d542c0422184920cfc19b805b162a128c277877b06560c3c288837109da1654131834b073e33cc11089ee8b2b14c451b8f0514cd1446124833f066e016c58a84a309de040c096812b068a025c2888ecb0c4221f444083790fa20e8c1318223033e208a1d1c53107462b22288c33700b62c12277c05b061e254c4e3899f0bee1434864886f0a820bd4765897d1ff225a2124d1270492138619b81370276268a124c2491fca138409d83372049138627082491fca0cdc19584ef0276111a277c337067e04ec3ab85311fde21bc2a08ecb1ff204dc4af44e189c20cdc09d8ad889c3092402d833f06560cdc3bd813b0ec214242988a951fde21dc3e0846b1c8a2ac2124c13b066e0922268c7610eae2a92124c249224e0cac223c1371309092619b805b162a0cfc8938531036e40941728fef10de15040fb84d104910cbe02d832e88831b4c767441d8ec21072213c32b151d10767ae8f591f7d102636286e4875b165472743ab9046254a197c33f065627e217bc13513a107660cf85fb03b21f2c3e787e910260bdc2778d5886333f4422a42b78bf63bbc81642498a122cec7f74221833e288210cc45308aa212478b41438eba21ea018c0310285050626582b680b7016c39d412195621d5455741178ec62762078c15b1349016e02d8e2b09c2145408b832b0eea1dac078814108f903c608b807d00b704840788515066e045c3a9830f1332269426f859d07560c64437887710ea1504409885b04421074287886904320cbc0fb86e300b63fec03f4219866e048407889990a2a045c3a9853120fa08643c54221866e0484078859d0ed6111c28a8753061e0cfc19582490a6108667fd84090c3601fc73a84268243045c09080ed13fe0eb428841218656086419b80f120f20c3c3a9870f02420cfc2988ff3037a1c8c0838221022d06f628681bc844314c428a886f10ee21d4409885b044209ac594844b1f7e1454594844b0a8241e43eb8ffb03b611047fc85a508aa2b1c5e68a648b4b2af45e68a628443145455c87d708aa3fec561421986860484083833701e22b6c55d8ad70a2a045c3a9833f094614c4566850b04322b147fd8e588433102c30f885e8243041c2d240f18eea045c1a1832b01e238ac10c812081e30884195833f01e2045c3a985150fae0f5c7fd894b026a26544dd89c50dfe291a110d1270441169608b8e030fad0b7e3a6874f0dfa1c0436e8a5c81e30d0c0784095812a399404282de8433045c28a84e102830cfc89280e3097a1304261803d012a3994042881b0bc241540a0818f0de9048603e847c81e3449c10c8515022e1f5c26e852d0896380c7fd83d706561d4c187833f0946252c09a9007024221dc40980f1136e11544e04219822e1f5c701832b0ea604d410c405f8c6e3ce202dc05b00be37a22cec775134116062a08e9a8aa72ffc17a43ad87e218621d5c76b1345048637e8f030241076e54a8a891fce44d45454117867e045a090d0c90a1a26ca08bc1db066e04843ba811713420d0c1d68530822f076c19b8531022e048428a87750ea60c3c1a1832b1fe6185425183ab049326944d182491ff6265c4cc899d063220d4590440d8a422362124c9a5134626144cd899d0e0209220fbc985179a25ca090c4e11d21))))) (q (q (q (q (ReplayFast.packedGroup 6 0xce219bc12f1e1a025c19b89ec867b00ac09c8ddb1fea451219cc02b1fea04dc4a142ada1ca0ce41b9802b0992141409c873506122514236851d105615045e68947055a0c941b0839c867300ac264850502721ce436e830912aa3fd453989fb06ae17ba184c137005700ac637802b22aa0c2428a805b02720ce419e8313024e379c09a8887128e2554142828d06da251429a80fb12990cf6015851500b6049c19c8309067a14d41a8802b00b6252c1eb87d7075e140c09a83730a2a016c26f8de71bd614bc296828312aa069431082f91a3d140e0638bb900da221a276cf1f04b604ba1d7c13511090cf60158515008a037426f8de70a5a016c4a583d70fae04d444388851d3a04ac40281a5098202248a5910e8673136c0154309826a449c4ac402b8056208c2b042df97161442015c2df12ae43944a9830913f222d445b81391432055428180e9075e14d40158a1504e6283a16fc735067a0c2436782df22b60ce43b684ec86130c242b0d12712a5140e50c830913f2278c4ab86ff02aa049c281873513de04e45e6887d06f2158435c871d00563a222b0ca0f13c6255c45a88b702720aec02383af1d0e14d4095827317921ddc50a43098ac20c244f7456190460af40aa88b706c20a140978f071e7642d432787fd124a0aec376819886d30d841428f1c86130da418445438a124072288c5430a22284428a805b024e038c09a89508a8714446378a108a23439409b8950875709641d5845889c32fe40e381d51a09128688f84a1192a073c62b44a18396075c682440d881a34cc69d864b1a791036206865d0ca23502206c40d1a6911666d286590cca36ba1d5c6530cd636a21c8c6570cc636ba19dc1cf17c5097e12f8621033e3b2c1ab87da866b2d3c61b81cf18650c8e7d986f2863f022c08f42e39cbe342a167c4510722187c42b866e858b0b3c4b5427f903a0cfa033cfdb00cd09ee250827a80cf1cd4033427b8cce2b942318af484e73b2c3108265166d019e170806681f717d4234835904ca188436e8e70811f0d644ef40678676019c139827f11be023c53f88db14fa29c451085e11ba217c423486210ce2215c2a08ecb0646296a047c067067609fc0478a850b02170c19d827f11be09cc511862114ea238447180931fea3a5c07b82c508b2036407d8eaf14ed07ae13286210441023e0338137067609fc46f84710ec209cc047827b05c617d40f5895b12e2099431090031d9507ae70c8a73068a0994310900303d50b8e893897684f73fd44468322811f449c4c140678676070c1b9808f066a2c5c36e827304fe2bdc5278b1308d20d641328621224e0b8c54f87010ea2220442d827b20b605643a980671dc619c43fb856718ca0c7c68f433586760eac083827304fe0b8c13d905b02b2019c877854f20b20cd21d5c08f067609cc13f83ab224e273c0b489b512d2411459c43ab93a624ec49c85ce811f04dc047833b04e609fc89384a312da229c4ec90bb0b8a272c1ac83230dba13241d54459867609fc0498e1914e63a5c07282c5068a171406c83ab09521324497892d161e26cc7a28a0315fd0eae1ae8aa320422bea1aec47108b1023e19d84a3011e449c13f813704e61bf436e87570a12158417183ab06aa2f3479188811106132442d87c112ce0d744e442e386760d845a4422388e24022047c137067609fc8938273094614241b989cd115a22a44578561137625bc04789d709920c8c7a485f504ca265441688310dfe0de442d84e10e3a088c71c86bb0b26187441285430fca1e9c13d912712de09940e182e31c4e056462c43ab8dba25744c683ab1e490d763ab84710c4209947ae9107136509ce19d8273225d082e2fa820b1e8d07063a281c0859316f4866419380ea40f2038c0710b7d019e2e685bd0dde1bb4375842705760acc19f90af0aba019c0c9801d059214441ae45f1a08e237a2f7c46d1e4517b615d80c9056517a637084e3219505a60b489ce8b4b16943aa8aa08bc3237c3aa8a7e8b8b141c28289b28b8704dc4c045b78b8e3bea2d2c4d1153916860ab8d888b3b353c1758cf28b2b055c6a54499899a1262191c0930ff2130425e84b7102e0c8c1b0909d0122374a047c761011d16065a58a848ad3055415d885303f114de0aa90628a23010401f82ba89df18942b744ed855617fc67a44e18d7a17c222cc6210add111e38188cc884f052c0a282b2875f0d9c1d7440d8c8e34da1d6c6dd06b229e21d5c35906a626521cfc75714d907860f0891486130dac18443978d9e1c0c382833f1d32057c780430982aa0b5c4f9829106110e462288a8086971d541c841698c8a05a203bc65100ed0d0e0218b76867f05547aa43378eb61162197c5670f8d0cae1cb8fd2861f055485b42f3847618d2163c22f058d0b7e3b68ede85af05543d942cb80b61b0215cc15505710aee0aa82ba8567055415942b182aa0ac215bc1551c410ab61408530836705240d941e583ca2d1a155c1551f950a863b18568850b0cac7bf426785323a6437a425b815200a474e422384ca2d12110c76114bd07ae31082de837317342d0416d954e1d6c5514007800e348a0abc753000d05561a1815500b6055c0b6912713a105b602d815702aa0cdc09a8ad282af449c2708155a24e055402d822113a604d40aa822100b60cdc56a4155a24e088419b82670372) (ReplayFast.packedGroup 6 0x22843b685be84471ce44db83a30eae019c11182571321088e1d18eeb136e1d5c28486fd0dba22841b0822312d60d6443384c9018e15644e4422380ce22841118f0d1392270418c8f5c8f0f0b2c081812b01be03ac0428de900ca00b23bfc13b13411dd60aa80008387070c4044657838641aa015c657005502560e18094863f070c18f47679e2a00aa2b4c5690055019e033802a842f070c10b475183863a1a1efc1c307bd004e0e180128c93070c324464f8386193a3a7c1c30f7d01860e180608343070c0d0474d9d2600aa0d9c1b30055186630c802a8e93070c6064745838621923a0c1c320ed0d061a0802a8e5b070c7d9453d838614f22e7c5cf00551c960e18a4a885b070c216412583860492391c1c314151bce0e191428ddf070c50246eb838639422b0c56100551b9e0e189e086630cc401546e58386438a0ddc1c303751b7e0e188fe8033070c00c4329865200aa36dc1c320751b460e18f0a8d97070c3f746c3838640da360c1c31ead1af60e18f6a8d77070c72c467783861ff233ac1c31bd919be0e18df68c2f070c5c145358a6a00aa302c605005507d60fa802a83c7078c01541e983d200aa0f8c1f10055079e0f3802a8127024c01541df83be00aa0d7c1af005506b60d6802a82b30564015428383860a0a301c603005509f613e802a8c2b070c30a460d8386185a0dfc1c3037d1826306802a8a6f1824015416182c200aa08fc1c3023d09c6138802a835706ac01541b1836200aa1d1c2e1066d076618a825d03b10cde1d183370e710d4e0ab8d5a866f0e8c19b8367066e14dc1d1433782aa19bc58983a300ce00ac526825d0cea273c33b8a9d1f660c541a983368cef019c1b0812f050a3a1c30a8e89007a30da33ac4ad074519be49885bf0eda0e8e89383a28cdb05540ab466b82aa049a333c6e91d6112b603390e4866f067c19b8ce088a7114c4ef84ad165519962f886f48cc7039c33181c7038a2cba331cb5103962cb2289c5130e8519866548bb91ad235ac71a8d6c8cbb073c6614659839e2e3a214c8010851195e0ac82b08cab055c6c7464b82461402086c10d0c7b3ec403742d98bca14c2050c6e3020a0b62014c029014118ee0148f44872f00a41cb42678052099a046c0290119175e01485d68c6b00a46e9462f80522012099c02902650d36014834c8c3b00a458841b3805206ca30cc0291631184e0148eae8c1700a458445ff805225022f8c0290fbd17be0148b1a8bc300a474f45cf8052289a2e1c02910f116fe014897e83bb00a40ee45a5805238f22c0c0291b85158e014909e8ac300a4894428580520a12063c029018d03be01480ee83ff00a40ff4105805204122aec0291d3115660148f2e8a9700a46dd454380521eda203c029080d14ee0148dde8a6b00a46e245318052158a016c029005914464078b20858b0b144eb4257979a095c81645058a0a323c0e58cfe8a0b075c0e78c508a07071c5bd432380ce0c8c01544e185fe0e72268c4e70de9113e014844e82db1384268816c89df41044e844e18b4a2a7a22ec8df0bf217dc53a4169a17a05a222dd019152e17dc54c43af966214021c6c3af071a114c22d8af4875f1174234847115dd0e36580846715e10e1e714825a86e71b8c1b843698c1600aa1a8cefd00550ce61998338867b156c2a6852d0a7614ba0fcc1f90de600aa19cc7071f6d0cde0ab8fe281230244015408f8dba023a192c02902923b8215ac1571add088615a8220861f05541be42ad82aa0ab216fc2df070e0e346ab42df9a3a0e0c688402985be0cdc19c8325061e1b6c0144339826e0cde89382df112600a418786db06710c3e16f9127061e224c19b81a706710cde187912705be224c45188a70ec60cdc19cc13b113d0cde45380290ab2157426f85151ee23b4c44c888d115e1c348a780fb0a950c3e19b830f0a2a137c16f8029078a069c7b88ead0ea6453c2a58135122e244c46b80fb11f50cde16f8135121d0c9609a890a861f0b7c09a892a8613075c63342df80ce43f2156c4e117f233340e78d42850f0e2c0ab413980ce0974015c02b026e439409c895884f31e8482582ba84473c3401487dc8273088c29882df027214c4111c13b0055082e2648505041504e639a82230272255c48c83688273088c7fa82871056150413c86dd064a04e48058e6d0612250c786894f0c3e1d244aa4287805604dc09c802b1eba088c01584671fea253213cc22306123fd44a2422384460ab40158279061e27ec4fa833713ee289414343378dba00ac26485050272116c19b835909dd0cde0158a73050d0c3e13c802b0a0a132436e813906aa3c8c233813721ca253213cc223005604e446f89e504f23d7423389ea84f31c0415689e9091e04e4415854104f2276c1ab8f690e9a27b430d84750eee138c2e3886b0d3e0e541c0427984f20d9c187422380561324282813904462794238851d1056150476589db029e0cda111c33912ae1bf411186dd00561324282813908e214742a1882b228e1504786863d13ed0ce611188b1116600ac2648505027211c428e882b0a82376c78e814f018d088e36e802b0992141409c8222855b055419c87350056141409c82ad08d620ac2a083511bb62f3419e89dc86a304e44f28ecb13b60cf60a7906286731cd4015850502720ab4235882b0a820c941b0833d20c6)) (q (ReplayFast.packedGroup 6 0x355c1c2832a8d5b071c5cd46539fd202ec5d44641833e351c66882c11939138661181c718610d8e05f8d1c864734746c186531b150b760aa806105ba0e74030815500ce021c27086b105fe0b3429e864106460d8c35644e184fe1382356c01705351386030815503f21384030815503f2019c19186570aae3eb47aa400f8d5a003a1a4c7731dea0d221d1c4b909160e8a12ac255156d1e2613682228eef18ec31742cf8dfa17d416745e18b4a17823b9c95f130a0d5c4d245818b023fda39ec2770e790b2627382c88ee3176c386476181c60ada1e9c145029207e200fc01f07a638dc23e4757808e1d420ebc7eb094a073c0eb8c548dcb1c1c372421b84361fe40eb81cb173517fe2ff860c8e871b8c26f86f68e7f32c46748c072262360a2cfcc0517d2167c71a8c008e67055c6c785a11af232d471a8bc68de73ef41fe46df82ae31dc34e8c7e894b12943f546178d361a74378434d89ce0d32305ce1904663a5a2f2c155037516fe0aa8b7e8b7b018437345a78bca17640fc400782aa001a093c51b018e049a281c0910126182a27ac0910c5d135602c802c89631b3c21385be873305543a1404b82b20e6402584fd09ea0252222c09100590e660aa8e948603156c30642d78f9e07442818b7c84ff10fc18082d700ce40fc30a84270e8a161c2a586d10a621774391804704fe1dcc2d3851b02aa14042ee87511cce201c2228b5a860309fc21f85a705ae055418083a684ff10fc0aa8067207e185428d82d70732109c3a2873f0a96161c3ec836504fd10fe0aa83a1887e01841d0443f82aa0e7216bc155087e1cc416b83a6888b1e2407381c716a50b5e0aa843f0a36049c0aa843f0e620e842d3858300ce1bcc397851b008a0abc22285dd0c021e2443882d701ce072c3a888071cce2cc2222c06702aa10fc2c1913d222110fe033903f0c290b763bb806705ba0c04398861486030184033815505ba10fc1cd8663073a0aec0e1872b088a41a418082b2888b0e6c3c49110887f1dc4030806702aa198c16e839d00ce0aec159812303861e24180875687371ccc30a42dd80c209d60aa81f880c3135403087e5101209d41cd8067050212c43b08e4905ba1cac28d843f088912c614084d500c212c4404839b00ce16f43a88e49007a0124439827b063513563f284b10732019c097812d086e12dc46584d50ea110fe27d843e84f3021480d40618962202413a839900ce052436f80870236185c461812f018e0184327827905761a743768dfa8fd311fc3fe47618ec20c6a3f2c27507321fa403344b187321f940334071880e139c03842dd91921c8a0b2c055021e0b0c16e84b102c920261cc8067008e1d44097480788960e346e6827a900b04dc1114761816a0cea353c0e305751a063b086a686772f9c34081d706751ff61c6831b86361ff40e781d7189d1ff667d81cb19151fe65bd81cf170d0cee19d8be68fdf0b2c02287508fd7340c6c581cb19251fa60098f2d025d1f9600c8505818e0b2a21fc1c3024d009636f884f004906ee282843e804b1b7c0dd8500802f009400b820e8423084468a47618ec2073c0e58c808ec331340eb8cf08647019c36d83228e7b233435044f98e7e13e439e474f9c5a391c59046b5808a1b0a050ceff01411996213866484171d8410542218ec20882139c75504e516f63a780668b373d840fc41758b7a05d2182c6b50609144e0a3859a85b3052416c405b80b6144a3f0c14b0d6214c23efc047041e07d2324c64906d10186030806683cb05540f2408d82aa02320a0c0b9028113e638185c2861b13e418647dd826a26ba309c5a50c5e037430947db810a1f4605287c48f9f36dc5be47ab8f562e8a2cfcb6d039e2daa124c59f04911f3646287cd1892075c66d47cd8396073c6364305860a404a3e5c7cb165a2ccc0ea8b2e8f971f2c0e881d716a91f2e5af81d316a11f1e60880e716be0734597471b966a2ccc38d8b2e80733b0401c47c581d2037401644f181de13c23dfc7c50f8e1efc5be47c783a607545bf47c597522e1c0e88bc08f7f075c5d047b78c9e065a3d9c1d1190d1eae0e88b808f2f0744642479381ba03a4192478b8baa020c84b459b810a018c01642d98b360b62015c29100551dfe37184d08eaf1ad4386439f94d60e7c533473980c63cda32ec4290f4d113629b8c630b9d0f9612d862e8213133428583e507661134084881f092d03ae075848701de156631780650c691166261837302590cce3838333061506fe2f281be881b103422c8d27038e33c222cc1d50cb910366b68ce1039234521d5c40d0756197c22c45098b921a8a1d1c5a90a610c6615782a51c510b5e0ab8b62858b04ec19b42578126113a111c22313ad06c671186d30565041616b81b10209088e12b83370632095c11189a1058a264445083370596031c1b6896b051a237c1a786dd019e14543ac900b165221f42da8ffd139226dc4ef8e2d138211cc4d542c584ae0cdc45082cb018e0b9411183a306e2040c0958085008a145402d89a1034e1b8c26f89d5165214bc18982f90a1200b43098065058a2d842624509891a43d421b863487470cdc165804511423fe446f83a3012218bc275c0dd04b50e8e19b82cb008a14544db822313421d440958011096e112c2978753179a21f4407837909d60c660d389d484af1dfc111c22313aa) (ReplayFast.packedGroup 6 0x20a414e8d8d055e30f41528d490582031414585390f1d022e0568c068103055401b804701022f040aa80ad180e021410781e88103062c01bc155019207e401b808116be03d408c81471962022c049851281170bcc21a8f1f059a022c0918e28828f055406480f5023202041e98d1d028e35b416f81551a3a0824033808103f200dc2258b5f01722f0402c9105086a022c1a18a310a2a146c28c81231aea055c51b8a3b146a30f4249849121023d220a3c155068a02e45e08f1f08b904660aa80f5019207e468e8037010231ec30d81fb047608fc6588d6d06fe04643da88010f521f4c017826f1aea3894191411982aa34742cc82051aad03d6064815503f2347432780b91781022e045884f038103260aa80f501922f0401b808118f6046430281df0f4e1ec46748829085232c40a38063030e360c2b6859304fa16c40aa808507ae0f846ba8049077e13c4241411982aa046403082e10ca904660aa82830dce1a6c32a819908ee0b1a07ac15518f603245e08033006e02040fd822f19623e643da87a90c0a1abc069c0490ea103260aa86c101020324042803d041d03260aa8c7b0ada05443d38185196210a418f40bd86c635f201bc155010202f45e08d5700b231ec0648c3d056e00dc0b380d3031215dc17d8d8d0af235d41fa8f63008639dc24d832501ea04620c4c155017a2f040408c7b187a00dc3d687a3209e11740aa820d1879034e0aa816718f6032461e8037010202f45e080591afa186c6c1871f0ada164c88587ad0f620aec3d188290b5e0f5c1ed8d75008616241e18e77064a123c08380c301a5059e0aa8c7b019230f401b82b7010202f45e08d7d0c3600f422e80c30ca2360c38f856d0b26442c3d687b105761e8c41485af07ae0f6c73a8d75020e16241e1848f01a503260aa8d57017a2f0410a8d830cea1e9c31e8155017a2f0401f808100b206241928cb1018603246a482c1032234740b387b50406381c7d3467582aa08546c180bd178220040c48cb102aa355c0408457054e35240f981911a3919460aa863d832207e222bc4270bda117210ac155010202f45e08d7d18f615b42c986511e4e080e0aa803f18f61d440a840bd82aa31ec10180bd02aa35f430d8d830e3e15b446840bd82aa080c05e8d1d18f6061c6588215063f077c6744215806610a43d38e60840705546be80bd1a3a1bec101808104522d7c18f86750a8e061c658805518f600cc4288d750af20f746ab810f0c79080e0aa8c7b030e32c40198ce90406043c6ab4203842a3e643dd87910baa0154037845708de080a37dc15518f600cc6be861b1b061c7c2b6859307c63caa05ec15501791abe7cd8d748c0b05547ca802f1b0638946ba408182aa02040598d1c8103055460386af178202040ef8ce91c2a1f0c3c18155030a1812360c1911b0502060aa861b0d5e2f046038c7b010206140c8871f1962360c02b821f0ada40a2040c1550d5e2f046038c7b0322360c0c2856d1962004c1a180811ae91abe0358155180e02b45e046059f1232c21d3c139074d122e870865485bb013c3d082dd1c3909262c182490916005488844bb82aa198c0e1448b8c2a09262c182af04920e8c022848b0e5e1922245c48b0ab61812245c583055e09241d186fb055e160c12483a30a621abc02286490c190e8e0aa848b0cc605242ef85308493085c39b872f008a0abc2c182490cf61a340e181550aaa153c25d848d0cc60e8c0438fab1f7109263608249055e16e40ca46c182aa0abc2c187310d82198c30686fb8bb6177432546c18bbe18162c1860c88f719ec869847a83ff055485840158c0a176c2ad851b0026025400a81fe8d7b05546468d81039633f2292c1550a4a0c6a018d0d70f3e00c2353c15502721d2a30bc1551c0906fe2e481550d4e07e404386170d461af43608dff037d1a9e30b82bb0bda0114353904d02aa0c6c37d842708ba1f5c72d812a8c2f185c0aa81f9010e0aec022820e850f055414346fb8176086a34bc1550a963812334c0990c4a086232cc03d0129194e09b833689ab09f40ce445d807a021426a43918df619a41c8436786ce36cc6d8864d1a7d0e7e7008f0f0eb21d7c4e8439d919a17c479c853086ef3c6c1cf43679236350c323865f1a890a562a1829505650d962a6855b0c1e0f4a195cd9706ee360216ec4b51d510a6602486c2848f305c61281cb187d081e34a869310a907f614c853083073ba406a41398272019c35a818305ba0ac20c1c0670272011c361413982aa018413f83d300ce07e40238779073a0d9c1b2814f03fa0cac317812b002602241038247030641cc5c587a11e4211ec09c86a3100e3fa2103c061040e066c34b85cd09050cae0aa806700c209fc3ab81f8840f0184033815502720974329413980c2019c0aa81390ee602ec32c41fd84fe01840aa81f900ce07f43ab8e9683fb01840aa827f03f206043eb806704fe01840aa81f9031e0e741b0814f06ca0d9c3ab8ff7025607f425b84c1040e07540e7832b17da325c10f8ccb08ba1a141fe876d89461e8222ec06100ce2cfc14d8cbd05821db422e420780c205541ce814f03fa09fc03387d9038e2fc41038c9c8fb301840aa827f073a053c0fc80671992328c109875717ed1dce66281cf1a31196632c8ba086570184033832b039e32fa1c2c1d5039e306a195c06702aa))) (q (q (ReplayFast.packedGroup 6 0x1a4430a44b18caa17f41f182d7003510fe32b827487ab16041f2417987aa05e42d4426999760f8465b423d847a09d212ac00104aa119c13443a182b20aea1b0c0910152024c31743018a9a0c02133c4b70986099a186c0450c5d06de00081b685870b0c3a984b085c304d411142c380022c5210ad1271009068e186908682af0b0c15f8214817b02f4030c157034601841d041a3834613a20abc0070346350a0aac6f10dee1b842a1411d823a00da000c2e1087e0d84000411d82ae191c1e14023823a008a00dc15500350cae0aa832a848f0554123436582aa0d922cfc1550b3d008e0aa8022823b055408e44a582aa12921a9c15506a516860aa85a08e67055439943d382aa0f4a39ac1550f9d0b5e0aa82d68e5f05543e546df82aa1b7a093c155024d169e0aa85a68e3f05543e3421b82aa086a38dc1550e35075e0aa81d68df705543e640b782aa02da373c1550f7d0c6e0aa831a8d8305543f4430d82aa0c32340c1550d0113e60aa84f88cc7055433146af82aa1d22330c1550cc1179e0aa85e6881b055420646ad82aa21121a8c15506a116560aa8594856b055415a44a182aa1282171c15505c519fe0aa8766834b05540d2467582aa35421dac155076918660aa86188cb705543f1465582aa311a328c155186519060aa90ac8c7b055484e460582aa3eda2ffc1551a990cee0aa833a8bfb055463045af82aa3d3a2cdc1550b3515b60aa8f3a8a77055429d453d82aa311229cc15516b914960aa8c0089e305546a944ef82aa2eea276c15519c513860aa8d16895b05546b8449b82aa2d62248c1551805122e0aa8d76891305546bf447782aa347a22bc155178510e60aa8d90883b05546c243c382aa364a1d3c15518110e860aa8c7e8723055463e438f82aa312a1c2c15518e90dfe0aa8c3886fb0554615436782aa2d421b1c1551a290d6e0aa8be0866b0554620432582aa2dd2191c15517550c7e0aa8b1c86170554684430982aa2ee2179c1551af50b7e0aa8bbe856f055468d42ab82aa361a153c1551aa90a760aa8d20851705545e2428182aa327a13fc15518b509be0aa8d1884bf0554656424b82aa2ef211fc155187508ce0aa8be8842b0554652421382aa329a108c155171108360aa8c18841305545d0420582aa3012101c15517c908060aa8ce483f305545f741e582aa33b20eac1551981074e0aa8b92838305545b641bb82aa342a0dac155176105b60aa8bf282d305546c0415782aa36220a7c155196904e60aa8bc680cf0554605406183a600da000c27f02720a040aa83a1027206d40c6816d00c209647e0815700ce12b45c5814f02d242b40c580010376043c11180ad0176070418a898d132a188420e41c193b2097c4c941bb82aa019c0008b9d039e2f720b4c15502d2062c37882af066906d60aa816d027201847e0815700ce128481f81b502aa40fc09c815702da019c03084a10a4a038c0f284e5090505b60b68138832305540c88037183e0724615419f833e1ab45d4419f839e07545c74191870a13820abc155074e055c0b6c1550cfe0e820abc067027201847e081f904021b140ab8a3f1fca31aa0abc15500ce04e40308fc1207e0cdc0fc82010942055c3e683a109de042c087821b030a1cd40a781c102da06440cf81bb0cb6308c15386408403055425081570f9a20cc5e484ef021e086c22b812a83f305540338fc1027201840c580011d0a13bc19a82af05460aac37841f387220d9a09cc1391bdd070653e831514b5068e0ea8308831305540d1417197ee073c5f6416782aa35ec67c81cb1911058e0aa836d0615051e0aa830a80bf0f4402f41199e3e144c09740f59fee08cc78f40c98d86031602289e2817b05541be85df0292021c58380bd02e605c42ff85830f8a0aea05ec0bd1db2177c0a481ef0bfa17fa05ec68d0f6d02d605a80bd07b634fc0e38d00817b34c40e38cf6816b34e40e38cfc816705541088c9e81030554100403782aa020468e80b302aa00dc6c580b5017a19543428f18817b05540408d1d0166055405a80811a3a0f4c01b8d8b08720b2c06380b9049644145e040b582aa02f4040c155006e362c040806700c2031432a90e11c1a3e4460380ad0d762f02045c4db044502060aa80371b16046c67480811962022c0648c07016a02b41098d7d17821a240c8803d0506360c6ab82350b2e35b4571837b05861ee43fa835b1a9a052c27640c982aa022c01b8d8b1f221bac343848a811705540408cb101162f040648d7d016a301c0c88d830b2e07a463d856d007a3fb43d8882901ea0f5c8938e7481eb05542d88d82819305540f480371b16046c67480c9180e05543548c7a8193016411b84391e59022e0aa80371b1602ec0568d7d1f22301a040c155006e362c0c28bc101022474045408182aa06141c78bc0806f055401b8bc1010202e468e40c582aa04e475e8654806f00dc0ac80370eae055404080c9006e03140c08cb0818b05546038d1d006e186c0b1859921ba1ed43de818f1c0e20a46c183231aae0a746c682af054a30f46a482c1018a0a2c29c873e819300dc0f18155006e020468e861b031e360c19185930302355c65880c9180e03d46c6829d107e200410281f31ada352417f853c81eb055401b8041031e360c6ab818119620324603805906320c92064c155006e12243da87bd1c0e) (ReplayFast.packedGroup 6 0x15ec34680d1a222005430a40c38016011c2c3820f01861a340258ed08187002c023820f0b0e02bc0668367003e3b44003c69108f2001a005c1bf0dce02e43978275018603441be86e704fe00cc06b87ad0f460434185910300da002a086c2cd034a0a2433b40d1810e048c0d2823b023d002e13f803306fa035c3d687a3006e09fc2b9803305c606ec086800b01a1035e01b90a704fd030e13a82990326007c06686e70502021c35a801f00da0df402a827f006609d401b90a90f4e1eb440087a301ae440c06886750616030c2be86b105b211dc2cc8f9902d607ec10e82bd107216ba0c9c6e70502015401b827f006609d404383d7041e01141be90a90f5e1e447a8414f863e126c1f08538815f053c05c831f015e185400a81c322220bf42c381c4829f44ac336801b017204e434880af806e1b9c0e480470d86074a003c66d000e04e405e80af0eae019a059c1fb050644ac0fd85bd0506004c34a86890cda10240a783c30942007c10f808708ea02ac0334003800602dc05981e9008e012c0b68037050621ac8a5887282db13a41cd872b211102ce001875703d1000e05b81f9032e078c0fa80370326081410482b70502075402a85970ba6385c0b682f901660d8c6f987b50f761aac3c88fa50a3e000c178830b05460df444883d71ea108160fc819703ea00dc32f80b905bd07e60cb81bf8eae06920c9c64d08ee197c20e40b7816e1a740cb80b70d3a011c24e81a4819b082443482b6816f064c00d80b7009202140df87df028a1634351804f0f423cf426b84051ee613041e780df21ea03342b186b1119906fe0cb8193803609f425187a11f7a412c0df407784ee1914379912b03f2006c10286870d2600dc13e81990f42013c81c84d707ae064c125842d098e01dc05883a68497092c12f848905e60cbc2b3883f21da20041008f8911721242102c66d096a04e20fcd12b0cda1bcc34e86950d12168409c814f006e0f0c02a8597033207e4197883f108e20043c88f9322460b0419a82a30b2907e61eb804f081101de0588233040a159c03b8049209a07e2263c21108ae092c26381c08de744ac34c866d02721a64336869b096b02ec0b443ff896a12fc1ff44878972121c3794865810a04aa05fc0bf10c921ee43d81350446225c2fa88a490f720f443cc8090bea210a439c64708ae21c605683a690d70b7c056820490d30f84270486584de02ec10440bf817e02e4125464d8c9a191c15b486388ae122c1f0841c8037100400d801e90bf12241c18d5e80b70cfc381805a90bb0f8400f40e19c323a5c33580e106e101d603a801e8377043c0dd40f9a24a036c07c844490b30db428248558796007a429c8dd003d0e4e2fb839290a3137400f437785ca166a000c00106ed0d26000834881e300040784459800211621b9c00106e5078600081e087bf00041ef41f7800207da0edc00103b501460008050884b0004212415b8002056a2e5c0010b95213e0008ff2909b00047f34849800228ca314c0010c510e7e000839e8e4b000439246eb80021baa422c00120f1210e0008910907b00044864835800223f2419c001117520c60008906850700041414825800229aa411c00111a920860008abc903f0004559481d8002298a40bc001157120360008ab69013000447c480580022afa3fec00115851fe60008ac68feb00044cd47eb80022a2a3f4c00114c91f960008ac08fc7000456747dd80022a323ecc00113391f5e0008ac88fa7000448047cf80022b123e6c00115ad1f2e0008ad28f8f000456647c380022aea3dfc00113311ef600089a28f7300044cf47b7800225ca3cfc00113491e3e0008a588f1300045444783800226123bdc001151d1de600088e48ee700043bd4767800224523aec00115b50dc600083708e97000451d4749800228c239fc00114691cd60008a368ce3000451c46558002287230dc00112bd18660008aca8bfb000451e45e780022b622f0c00115a9175e0008a948b030004549453f80022a4216bc00114cd071639a82d70b7e07140e944b18db23f32211c2af0cd5102633685e687270c5c01b41b3896206c6200801e80fb01f400f417b83ba13e2090c615062e1602082c091089d007e00f81210bc217f426d87dc805317d401b401f803e17840d385fc803f048409a853f0242102439b84db0caa18640d985151652137c297873f134e17d4287878908fa024444a844b0cd6011406e87c5003e04144ba86dd069e0bd407d885910fa2584338880f0052186c1c98422820b1b8c14881b10cd60374022809105221b8c22281050bae05ec29d473f8bee0c5c27480368cab04843ac82870eba44ac57546198a7e048409a84090366145459484db02421cdc4c388950626269c23e82730bea258401b861506c114fe20484db024204d44d644098bc217f2070c0d901c2096a0d9c12122561952082c10505220c0c204861903650416082853e8e6f44ac04541c38e0e146c0e1866a8bc304ec090c001024217f409b9127132d0486000912b155a069c0908ab1155e38bc47b8505155211f42f085f5145e0db41b08a870c2a1b8618a80368bc3000413980fb150e0a3453044d58b92056426a429786da18f41b6867f052e024c04885e0880f3a5c6da866b013e101a32ac13b0bfb449c0008aab026a26a2222c093088916062fd803689d3)) (q (ReplayFast.packedGroup 6 0x24d441887591271028e38a82870f9500d616180b30ea600d405185df02921872059c2170147028c01ac2c30ea609dc01a83d304ea057c2e48ebb0d8a1cf201ac2c30ea602cc75d82c304ee092401a40b3858609dc3a9800d0602085c30e40418b920b0a01ac2c30b920b0c3a986c5006a17ac05986d50c521ae413b86a50896172c3d08041092a007a020ce690d8a00d4152814504ee20540208181070e0942059c6d30146177c30640a3858609dc02b82c302be17240a282c30ea63aec73486c5073a177c39e409b8a8617c40fe400d8146156c04d809301220034122844e801b02cc051854f0ab6155c13a809b0b9e169c00685db1f52111424685dd0a02145416180930a8e23a4054838d08fe33f46d68d9f191a32e432e802e8167156c2d3800d04ea176c04d8fa9088a12342ee80150a9e155c2e785010a2a1dca006c2750bba176c006855b0136024c048864b091a0f92051c55b0136024c27a400d8136156c2a7855704ea173c2ee85a70cd614540068e67100e001435f80b917e90036335854f0ab6155c13a809b0b9e145404980910b4a02a4096838d08fe0914006409b84ea176c2a3854f07461774325809b1ff2155c00b829b0561026e13a85db02c5003613a85db0bba169c00280b916a634dc6628c5f1942192c019877d0852127c617800d2129020e13a81af00af09d406480770102431c02b40818c9e09d203bc01304ea021c1e987c50595015e161877300c1014e5cc81cf14de3672011c401003e2dc41f183db16dd006e0818370801f205400f400b84d22e32003cd2b07c234ca001c003000e003c005818d003605fc05f807708f206d4278885d054d000e0018e850446194400782af00a5000e0408057000e003c005818d003605fc001802280a7003c1518053010200dc02b8007001e002c0c6817f09de115c10882df05160c8c1d48571076a1744323813f0135014e00782a3000e002c0c6828303f6020401b817f00a6043c04183df0cc20b44071815706f61eda041c0070016003c0c680ad010200dc0bf80a310d638d42924081801e161c08680d080af002c003800f031a006c34480570b0e1c8a02bc0070016003c0c6801b0d120a0c11a81fb1f22046c0bf80370b3e020427781d304220b7c2e9808300ae3e0c3da86ab0ffe06a435682a505460a2c19283b90bf24052040c007001e002c0c6801b02fe3e44344828303f6046c01b80ad0b3d019e0448c7080a70a9c2788e350425003e0058007001e014c118818700361a24141405380a6001c007811b0d06020410d86eb00cd02062bd872280a7001c007800b00361a24141823500a61b2c2828dfb0035014e005801b000e02cc007811b006e086c2f280811c6a0e140e684ec801f02ec003800f044a014c396854f0d86004c022817d05220ac205dc007001602ec00d800f0166002c00d80cd1bf603340038283044e0524282402380460472066c0070016006c0438277021a02dc399851508f2047c0a7801e8177003c0058007030e02ec27785bf08ae06d4108803b0af201dc1418229032502ee003800f0de60a0c1148871050608a405d80ad040502ee0c3828303f608a406680d7006e028c7cc83210f69028e0568232801f028c086800f007315ec068400f8016003c24580a3021a059400d8863003e03440b58583048e00e421c400f814604340b2800b000e02ec27781d30af2175409c82df0c2a0a0c2c980170da203440fd8583051606ec392822d045e06d4184833303820a6c04183230d5a0afc00741bb8176028c0b281390331064e7ce81c08273002c277803b0af204340038187036a08447ce82fb03821e9c1ef88010f020c2205dc0a30016064c00d8165021a001c0dd85790506061c0fd80bb006604e412f41bb817612b20c9c0a3021a002c0688583032606ec1bf80450ea202b429241bb819e0aea0c9c1650146035c08680d10b0615940198193019e06ec01c82ab0b26442c3d888290b6106ee08683d70596120a0c9c0d70326007c1f0823f008a1d444354193800e035c005810d02d608fc0688565050607ec01980ad06b608bc14f820c82d7005c00986cb01ae011401687510112399c26e8e0d080612e40b64039807215da051c165000e00dc10d84a5039a05ac0f280a30b7a019c0fd8033006e15cc11781390101028e01b81cd000e002c10d816b03ca13b400d82010d3210640c38283010207ec051416b8cda1fbc03341658b7e0e440b5806702d6064c00385bf030e02040dd828303f61bec1ef868106f605920ddc699094244ac336419380160e140b580370ae20e3c2df80070036179422583e10b26191c00f90ed0a7a0cbc41f8e0b104e064c23c86de83271754141872503f608bc11688df0c4e0cec34083550f1505ae2df8007021a185436580ad04060f7c09341399f6a3e62086c00b000e1a54347801a817f05fc0c680b7017d033605d80ad0921002e3b6800a817f01dc1a9400b80921d44361800b015f086c033c0ad0675002e2c280070016034434a868f11cd002e7de83070b0a001c1e783cb07d2034413b8693040e3cb4336806702d202c409c4007801602bc2c280d1017e002c0578007060d030e201801e815f02fc00580c301ae02bc06684e1003e001c00580d7056e09fc1048615002a44442c1829d021a083c022828f06f9043604281a481af) (ReplayFast.packedGroup 6 0x3442c2857b00a500e6025800b04ea1cbc01c851b0e0e001c3a086a70dde008e6fd80228073012c00580390e0a1cac21f40398096001c00580570072012c003800b0a360bf433190890092014e6fd81b28097001c001800b216a1d5c018819f0172012a018c58701a1001e005851b000e1da450087050e0e195c01882ac809f002c02b404b815a05c2003c00b000e44ac025868b0d22002c6ea830700463ee40d9400780a61a44395804f0006002c02390b50c92017c07381c7000d014e02781450c0e000c005851b00a6170c0098017008e42d43ab805f005a0624044912b00b6007c1e68dd507fe3c840d08f391cf20dc4098405b80020f5c23d80b4809f051428d804e80a7154436384f8809f180434585b902f5012e00080bc800f100400f804b009e001c5d2404f87b60f8c5d1404b8802012c00f40238802007c001804f0046014c1ee8ba703a22e12029c7b31a59013e200801f0006013c02983e30f2e001a029c7ab0005013e1ed83e10009012e6998ba707ba34b2011cc8903a234ca005c0c90046136c005851b00960054092804f00a600f435d820f09ba121c6de872b0a65014e00a8125001601ec02983070ede02c2029c00302ce100400f8b990396060a027c7570021012e005807b0636036c086818b01ae007c02780530005008e02580c50ea2083c0448001001601ec069805b0636036c086814d0316035c06a804f015a008a069c6bd182605340c580ad01a9016e00a800b00f6146c349872b01a2161c1d781ff19bd012e000800b00f6146c025805b0d7a0c6c057c72b012b0254022866a80b7006400b80470eae3cd2025c019001601ec28d805b0096011c3ab820f2112022422183d102be152a02dc0010d7a0c6c33c914b0505002e00586950506278c022820f0112016c23f914b04f1016e4f1851b00161a5406885850e8a005402d847d0c7205ac706872b0cb1016e28d800b0d2a278c022805b041e1d44141914b1035016e25984b902da14ba005c00b00b6017e41d858d0f421b641e0405b8016004c1a180d3015d002e08d800b0506146c02f871f003204740e1811f067602b410d803d21121ca47fc805a823f0f7c282411d80be006400b871f0236002c28d88cb0d820f2c2e690fb1bf600f422e90891bb21ca42c7866480bf146c08e83990e0a002c08d818b031a0514141815f0a96047c70785f100be120208fc047031606340a282830a5219ac87f80dd22960f94867847c823b011c025811b0a361ca4844411b8a363f340d3800108461282005c69d0d121a6c0058031a2560002005c51b14021c147e684a1028a062c0bf8047054a0abc2c584b103ba19046b18861000643fc00f800b0062073c08d8db08063309c5ce803119a5046e5ee83e11b41043667c8da3039e0bca06dc18d063501ee03d80db04f609dc00d40db80f6007c231846f09b644ac170881681af06342008bad0f4102c688881251dcd01ee03d801b8a3619ac00c8045018e083c04a88650e0e006a03dc44b0a3609dc03d8e83071901ee225807b0896036c06b83cb0a3602a4058407b84ee1b2c1e5801701a215ec2c2840100f61174208820e81631c7c2258443067613fc0589089007a086a06dc2290456373206bc3cb01ae062c0c682dd096e0e0206bc18b031a1002066c0f701b6372c3a3803f0c7502fe0b7827102b2028c2b08175052902ee239801e816716e42e083690d2d028e0d7800c80ff172413b8e0903560ca40ac80bb0c06029c04d405193a20c4c4c740018002359c161404184fa05642cd403589ca007a000c2870ea60b0c01a80010dc618ac3a982c3006a000450484d90c52007c33680410f961c5438b80a2806b010401a8425050e01fc3f2809900a101fe020866d05860a1c3e5807f0ea6128c31487150e2e172c7ea801f08ea06e2028c2c30cda014413e8041050e1f2c01a80bf084a189410c85ca80ff1d4c161805104fa010414380b3006a10940c5818501ae033403f87e5220a026408d833a819b01440c280d700d60b0c336827d00820a1c3e587530b9239a425186290e2a1c4438b80bf04b202cc01a84250d3e033422585cb021a025c04c90f70fc9043624a80c1003e1e642078541075a1f9206bc75305861724336805104fa010414387cb1cd202fc0598035084a19f434a80cd1cc6172c33487e4819b17240aa8d630c3902fe2f08317162d014615e8035084a0b0c3a9805104ba17243a68159059217a43e440518082014414385e080a3014401a8425094618a415e80410cda0b0c3a9838b0f961c6438885c91d76033405f87e50c4a0eb4689887d0b6a449c1cf810b093103363e587f702b20a9415783150ef6200c0d140bf85861d4c33680410f961c5c25186290b6e007c051cfd50b9501fe31686310c39014602080a30cd9010609b9127073d00d63a982c3006a010402880cd017e01fc1cf40bf89ce1bc405f8154819b07843af8765127d02fe36980be80ff04dc028c041006a0b0c3a9827700a201fc0f386a080ff014401a81af01660b0c3a986330c3901460598041006a0b0c3a98277017602fc30e82c304ee00d405d82c3006a1d4c02086330b9609dc352844b0166154439e85eb017e17c40bc834d073e19b4251862901263ef4493801f00a201fc24a806d0e2a2e8c1c487ca817f155c301873c8177058429b82748167)))) (q (q (q (ReplayFast.packedGroup 6 0x52c0028e190bfe069c43d40279c32031c0a58145004e0f4c2ff856b10f61b3c1594027818e156c2a680e901da00040138019025a040425b8e191f7a017c30786930d163cfc789816680bf031c00080270e62109a013c05f018d0066013812d0202031c097801904e23cb2013c155025a040425e8045018e048c0978119004e05142ad855f0c7a02ac66f824f02fe0434386417f8aaa37820aac12d02021e4c0974095812a02e40aa405f8296052431e80050cb6017c17482e719a5017e0a581490c7a00142ce865a80b7016c02f408d84e2056405183a10d8a02342ae80a682fb15d4002409b8c0a026a0b7c63b088505ae3fc8bcd0fd1058e01f8f1280bf017c0164157a1061c72090c28d0009047e27b84ff0731035e06b8004823b001c34e87728097012c00f410b83e61a8404540bd896e130405e40a18a2a2144296408387561a8c04540778106055a002c00502fa1e22002c189023e001c002878f14ba04ec090912b02c500160b5817f021605bc08f816b142e047406a800500d601b400b813f0b5a0662002c11f142e047406a808b04d611a4085816b00ee19bc002864f1751001650b80d50a2a05bc3718007044e08a4807822b0306371c25e84c1060a37c422480a1007a394c00283b7002d01de50b808b08d2047c06a811d09be1454085816f0dc6001c0b5810700ee060c38f831b043600f410783751e2636f405d82d51bc204d442681d68307137c0c5818d0b5a21b203bc0ff04d611a426f85150032001c03b8b551a6a000c22e818f04a221b403385e320aa1402085c11f000e128c08587dd153604ec0908a1702c5042e251811f03421e840d1818301160474141826b1a2234bc1d9813f055e042c25381908217042c0b54183830605aa0d1c16b0346047a0d0c16b023e06840d1c18301a906860d0811f00ae0a0c50b800102c61284233869d0635068608f816b0db6015c1418183942e05fa08fc16b026a06243bc878f034616ac2e4808b030616040d081630bae047c3f580911cfa1f4416541838312060c3c741a383121e3c0d1858103072f5c0c141a38306143c0d181890f1e1b8c3bc8a1709be1d0c04588450dea1d4c2fa86b90e3a21dc3fd88c10f0e1f720d1c1890f1e1b8c01c86f70dea1d4c35c81a30b02143c0d08163142e022c42284690bea1c74437887703b6204c05d885520fe02f20d1c76b030506260c4817d01160af40b587790342058c39d8505034e0b2c3a9834506e2175c2c08e2f019e011474d844b10fa22042da885b094603743ee83e5099a143424b878901220ecc39380bb1099007606786b9092600720d0c13702d5067e05e800b003d064e895808a831344ac0c1c16b02ff04dc0b1417d826a05aa0bdc50d1b8105ae893816a82f3133c291800108be0ecc35c83e70b561dfa059c0b3011505d6045809502cd05ae3c1816b0e6e223c3c18645131205d40d389930ec617d409082cb01260374048844507ca18bc4ae80a5077902fe05f827102b20aec1598091067e1f1485786b306ea3b1a0bac16b0f0505c626a808a82db01f46e5416b8276058a0b3c0b910aa02f20b2c5ab052602520b1c77b224e098a0afc27d0115055e02580bc827f00e400b886c811704fc04582c482ab00e442a801e8117022c09a813e82a721641b6863c829f1564016414d8ea621441e2413f827e279c1118653034e04fe0a68817107a1f340a7850505960d1404980910c5e03741f2863b0ce21ff409f8753078a43841db8850827f04fc29f86ff08a6179a0a7c215066d053609f853f000e035407d86e10f9904fe14688df027e179c36e873b0bce000419b81370446386407289e7068a18643e6850d09921bf44338467102d04fe41e8753224e088c09b83370a0a21641a286710bce069c71787cd1d3621f42da88170dba0b2c067883d0a0a0d144ef87fd017638b425186188273143c73d4131800e140a028c0510f71049638581528007067c001411f8eaa0b3a08ec00708b5046e0038340821b001c1a840fb800e213a073c0070a69036e371900c81af001c19840d5800e1852069c0070121034600383688193001c30440c587ae0efa00fc405003d02f61fe801e817311d400f40b587de007a058c3f1003d02be1f5801e815b0fa400f40958b8e007a044c3bb003d020e2dd801e81030fdc00f407b87ea007a03cc3fb003d01ce1f6801e80c30fe400f405f80e6007a02dc079003d014e26b801e809f0f3c00f404b879a007a01cc4e3003d00c63ad835c80471d5407d401d857610840ac400d801a177c041401b87a2434200bc5cd003d004e003854b0a6a0e62005c05f0086002c7188e4d01da0aea005c51b00863d7c02f800b07e62eb443086d70a920cb4436833e80170e545d69000800f001c00580130102146c009800b07a6001c0c786cf065a005c3bf80e0802f002c00986cf0a360e64196800707a61aec2718e5d072d004e00381ef0032001c01e87510016146c00985870062060400d8095088e0942009c007007a146c335820f001612ec395830f0002136c706801c800f146c00380af0096013a003c04b0016146c0038a0104ea021c37240078046001c00980170d960b2c1e28045096e219401640238096001c005851b0002008c18786af00c21c1c6fe858301a1008e0258007001600e4068857b0b0a014c0118fb880a7) (ReplayFast.packedGroup 6 0x1f12034c007008203440af83d3012601a427580d1000e057c04983d309e901a602080cb02e60344003815f07a6024c02882b9070e078c128404181a2001c30b87050a3601040a8405f8e6a20342f084530fc9017609b801c80a301440a580d10c2e1c1428d8151000e057c059805d1d920dda02ec00702b1014606886170e06146c0a8811913c5009e09a801c8043024431a848d0889007600e803901ce449c251805100ea00f402e86d32096017c26084c301fa040c05e86f701e203bc01383d308ba00b4222808700ae060415282510b5200840da80b70819017e00e84a300ba412c0ba8051007a039c096812b010a4414107805f048a05640ca405d803a014401c818b00ba05d40c58427007a04ac4329105041e02fc03f405d884e128c3d085ed08ba04aa028c4a3003a00e4073819302e201440c886f5097e007c061811d00d1014600e805102e2039c2518039209606c40618e6901e2009c0cd805706320574289812a80a3128c01c80e70982062c82580c2803b06fc89384a300a20072021c15f0126056402e401d8086133c0e5846d0b8a147441685b5101e1efc3de87d91182007472140518276010e0c9912713a6064c893804312fa26d40df89d10a1e1ee444e81cb05ea1bf443e83791e0602c402884130d72024c073805f037602fc0ac805d007102c60e59127032606fc4e886fd0f7226d4021897d05ea21f41bc8f030b6a0d3c287889d12d2098404789bf0946271c073818d02b2057c0ca87f70b220f440bb8b410f8a0e8415885690d720b344608c5d1a4a23bc61640438512064c89381bf13a2274c37e81030dc626d444e81cb068a0dbc4b48453137e02c442a8039012a05d407684c50086123427d816e816302c41a2810308c6076407f812b012618ea015c0e30055031e35c80e30576031c0c7811480a3064c0df805100fd05060a08a6880bb06740ca805d1e25072e0c9800083931bf42f04175807205d20e3c01702cb013c06140ad8c8a02b2045c165011502fe17280be838b191421e409b8c8a0eda002c09b0009025604a808a8387191423f41c18c8a0a0a092c125000906fe6b3808a80830b94020808a80ff001403f808a81c30b94070415382a60012028c2e500a106ee14b80048373099c00241b585ca0d220d9c64506c906be39e808a835b0b943b8402b805600120d5c509011506a6172845881ab191406a40d181a2022a0d2d14f0009068e172837283430ce4002419985ca07da07dc64501f5065e322884883233aec045418d8e9a022a0c5cab501150626322878c83074524002417f8c8a44620b3c6451db5056e890800482ab18140024151865a00120a3c63d000904f6322904282671914724412f85ca41a2091cdff0009047e7ff800482330b947a94117827a0012086c9f30009042e322863e820b1c1c00240f18d22022a077c6850115039e2e4808a819718cc04540b98c8a1dca05bc2e506e102d61b6800481630dac00240ad811603c40ad8116811317dc370408386ea3c4a039c2710946006c74685850afe020a031c235048209d2026c2310479006e00d8091021a02ec05a80b10eda01340ce4029862600a2026c2cb009a1be4213862f058e066200dc4a30196006c08680b501621db40398e8d0a8e15342b285890112018c1598001016e19140a887ad0fe202b42d087131b622f6c18e884b05ca36cc344859a816f3244056c69d04ea02b4043844e80c71db408680b1016a006c06580731d1a162404480e70aca15342a385450172191404884150156018c07782750b360b9408280ad06060ae43258643021602dc2d988410f521fb40a8871b063903be13e807281cf153427a40ad84ea0bfc2cd407388fe3a34220810d0196006c05a80ad016201cc3b68e8d0a9a162404480e701de02442d288c90ee6047c2248739033103be2a6848d09f618ec464844881cf1b8c0818eb10c2e1dca065c58509463a32033c5d921ed006e3b68271021a02d400d8067016208ec0cb40678092006c3b68271021a02c405a8197047206b40a481328037043405a80b10eda006c033847f086618dc1388f3f04ea032c2c280e70231019e13b806681973ef413a40678cf609d200dc27100363364128876d04ea3ef42c280a3021a02d40588073012241d40b980ef0a621b24509401b8eda09d47de85850036043405a80b100e6019c122819680cf021413a80a30002093c3f3806301de284c35b8d291b32366c7c78c8280371db40868073068a006c0338271014609d4129824f0fce02442c28fbd00c603bc50986b70ee9019e00d876d021a02c413882750a4e069200dc3450eda032c13882750b0a19ec2938fbd0232019c23f824d0036039e2a585168197032c1a2800104e21db408680b500e6028c13a8253049e1f9c04885851f7a012403188e901de1f5435b8ccd18ae341c7c78d008197039c1a282e9000a18f42b6867f0eda04340398333028e13f4384827104ea094c127905f0092144c065844c81cf0ba4002834501cd04662c282a881cf18f433f876d021a02d40588271032e028c13a85a30b0a19ec7b380e70fc23eba086c4a3018b012406240ed8172022a063cdf509a1017e13b808a804f1a7404540218a76001200cc155003204b425e84b7050a0014013912b078a0084282812f086a15342ad864b00be1cac307405f8a0a)) (q (ReplayFast.packedGroup 6 0xf606a80fb01be00960ce8d408007019404e808502a6048401180490596006428a810700da021c0958ff7097a130c080803d088a03540ce80250005008e00788431066008c41140878a2a2ca404d83c5059600640948437010e109c3338154810f1f6c04d4049813a02140a98515165212dc29480490255021604e8065020e021404480f1015201b409584b7015204ac08084c3098212f47fb80f10596011428a803d01fe0f942228b41010e03548a5800281ff052c0a4833d03362ebc01b82eb17350226042809d059600641a2804500ca044406e808901220f9442180f91069022606a80fb01be02240bb87ce810b027416580450032145459480b7020639f409e8085009214a40d480db01fe1ddc0a7845d02f62d5c0878b248093003c04e851516520214024813d0596044408383c51e96214404d806d014a058c5ef8bcf01960ecc39f409d801e044c04e81211ff2063409b8734813b003c08986fd0a1e02cc0328111003a051c04e813710620b5c5e6887d09460de43eb871d205a063c0abc6b9007202fa0a3c113022204dc091c00f05ae1cd4013900b019606fa05ac00f00d206ac0bd80e71b5902760078069034a02d409181ab028e02746d580d504ad044e03281370f9504463a981c081f3055c00740f381362ca2078c0bb01410196007851b0cd6001c0498069034e034c06e80650c5e04c41f2845d035605ec0738bd5021e357a032c1371061003e00780650f86069c0e58065801e019409d813515ee279c4da4065801e136c09a81a71371003e0328135001d0196007801301f203cc4da8e2f0036112c4dd84df0122225c02e82cb012618bc04b80dd0f8a18ec12d845d00ca26c404d89630312030c42b85ab01e103e607984db123e003c00980f881e704ec007405f81aa0222007c1cb09b614543df882100be2ca4225800f02423fe473e8749012e021401380ef009222043cd885b018203c4035806d0b56214405d805182ca02aa007c1cb0a2a2ca422582cb008a033c4048505068a208402f84db0f7e20740798e9b10fe22043d2881910b6014408880bb103e03140c08091003618bc04b8431078e12a4089806b002e003a088c4d31dd90146410805f039620242828345103a3a6c440885b10fa16d443f86dd09b61efc07985151652112c16580cf0a42044425180dd136606f42428497095e0ec41e3805107b2026c078815d06c21d22028c1cb0a2a2ca441088090176005c40f800f030201420e5c80d224e04dc3df41c980ce071688e80b0810705641388ec7088900f601e80828387304c6468cfd0d5232e20e0c73b0001012600d8049041d057e02e80d10196057a0dfcbcb0215057e0858bcb02bd05b669c8c8d17b2061c45e8cb881ef03dc0b640ad90aa06aa005c0ad00150226044800a836b0e9400540298052002a0d9ced7001506be0e2800a8137026c00541ab8386002a0cec1c10015066e43c800a832f06cc00541958e9e002a06ac0d50015064e105800a83230884005418f8a22002a0c6c273001500c6018800a831707ac00540238046002a0c4c243001506061a5800a82ff291400540fb81f6002a0bdc1970015050e0a1800a82ef2cf400541759642002a0b9c43b001505c6150800a82df1e5400541678856002a0b0c1890015057e217800a82bb3f840054157864e002a0a0d0c3001504f60bf800a8267059c005412d86be002a08fc13d001504763c2800a823304cc005411791ea002a08ac8f3001504367f8800a821738e400541099df2002a07ecf85001503c6771800a81df3b2c00540ed88d6002a073c10b0015037e135800a81a309b400540cb8c42002a062c61f001502f62f9800a817317e400540b38bea002a058ce1f00150256228800a81171184005407f88ca002a034c46900150186238800a80bf1d54005405d8ec6002a021c62300150106339800a804f0994005401d8172002a009c00b01aa0e4a005c01d026e009c0c980410016123c825801300be017403580270326203435c801d020e022c021817480a301d4222402181be1dda009c027032606fc3e5805f0126017441885e10dfa008407f85ef08ba1cd40098357021900860c980270bc201a402e87e500fe01e403080af00be024c02885eb1062203400581cb05ae023c36986c50e6a06bc3748075004101fe00584a32096017c03480510bd6009c0c988310da61b1401c80770a62057c0ac85a7035501a600586d500be057c0c98f81004e1f9412a880d0fae03140a04051804e064c40687e50816095400586b9039601440df87cb0a1e1bfc0ab4051804e064c3f2805f101a072c0dd873500a21f2c08b85e1011e0b5a028c02703261f94406840b04aa002c35c81cb0a1e014202fc0270326001c3e584a30fae07240138193101a001c3e585fb00161ae47ea801d099a143c0e5871d02f621dc1d8881302ea11543f2405d804e064c406800b0d72072c0df87cb0a1e05c42fd84a30fae3f5404a82550fca102c028c1c902ad010625187d68017009c0c9805d09461f5c418880d00161f2c00e81cb03161784096812b0dfa0d1404b80410fca004c084811f007207b405f4041831604ac013819300ba20c4052809f0f8a0e8415d8047041d004e01381930396017a005c041000e03440af83d30166014430b87030a3601a400981610572163c048800b20ea) (ReplayFast.packedGroup 6 0x1b6188800280d30d1c0014067801a0c72032c41b001d017e05e800e80bb02e4007405b812a003a02bc069001d01260068b02807b00345854031801a272a016c00d138500a6006896c804f04d4001400b8016065c00880bb0042033474b400b802202ec005819d0047182c010400b8046004405d800b002202ec0104023802202ec03c80811d220082008d12700210086001800d02760bda00cc003001e01a406880d50172067469a4011802e14ac001800d002e0b2c008813501d20374052809f114a00b200bc003001a04ec09a889d02622742009c3830005002e01881af0015003600780030026001409a8017001a06ec89389d302be25a2006c00f0006005c387801d001a06bc01c81ab006201a40688313005205c41a981c90b560dec05486f703460ad200bc00f0006004c04980910596136c09a80b3002e057c00c80150046054c444802112cd008e0078003002e006438785151652004c049809101a20c4c014811f023206b40cb836720c218ba00cc00f0006057c068805d01660b2c00c834502ee136c09a850f12ca3fe40a989790626154a00bc00f0006004c049809109b604d402e850f0166005c4e2840b022e06cc4b7881102a621d4084401789b622ac165801500422732006c003001e0174034801301a234e405981f11b55001609d8003a24e008c26f8ebf001e000c011800d002e069c3ae80b30bfa1d9c26f819d000a045c3fc82cb0352005404880eb0fc5008e00185e1000606da00bc0030f3e005c00181370bc1005e0028003002e001c02f875c802f00340018767012203d416580e907c9003600681a700061784006851b0ece005c00281371ff203843cf400d801e000c3b38111002e00143ae80b30dfe017c00685e1003a01fc0118dab0036368425187e303260ecc0ab40238006003400e80050eba017c00b911d004602c2006c00500061d7402f873b0006137c3b38017000a02fc0ac86d30d8a1bb4053800d0a61008e08e80a2802f044400b80030046069c2f04023802e003c001800509461b3c3f1811b019e390c09f80b70031005e007800500061d7437f80230bc2007403f84a30fc613240c98f5d02de1ae4416831507421bc42da80cf1c5a005a011c0030092003c001875d016617f408b87f9002b008c1654005800a000c2f081530029008e00780cf032a03c200ac00f0046001400185e1002a1d7406f80d5016614543b3819d00ae2d5402382cb041e0abc43281250371008e00780050006178425187e3002a1d7405985150ece19ac0488111019e03743e2819501e21fe408b85fd00ea020a00ac005000605f42f04005801e00f4291800100fe000c02d806500da3f243f18f5d106e1e74002801500e2005c001801d00721d9c06a802300d602bc0d58067012e0304013808d0bf901c6291801d0389005602d89e2800b01b40328039007a01dc0388105019200540024071801e148c000807f0006016c0368fc90fc63d74416803d0bd600743ae8c431b3e124c09c406d80b600f47de85850c2214643f9816080cb00f406a80650126222a032c00f0a0e148c00080ed105a203c02d803d0bd6000c7e481750fc5016e00180e3036d00f601e8003026e03dc3cf404989461f8a01ec00f0a460004024807f035e00f4007800301661d72024c00f0a46000403f80030a36054435c86cd0fc63d7441685b512923bc201ac00f0792102c045850b09960ecc788841e806306bc056400b806a01f400f4003801e002c001811100d200c425187d900921ee47ae882b0a8203bc0cc8ff90c35012600780310006128c3ec811100160b2c06780490c363fe40cc887d0b6a38b40d380648093003c1658019068a033c018800309461f64088800b0e0203bc229887d0fea16d471680f08063039400780690222002c03680310a36034c0248f5d105e202c3b080e1001e3844390806b01b205e402d40498062012426d883101a601c4390404989b620c4018851b01c2002a018c00f00da142c26d811100161c0401887cb01663f9416b8bcd10fa0de4063871c8063003c0348111001601247ae882b0a8200c4088800b1d2e3fe4054816a8063003c26d80691fca00c2036c00f09b6002c3eb87d30092201474b84070152146c39f818d0f8d0126007850708160432005c00b0306002c06b804880cb000c3de80f101f21fd2024c00b034a054c043402b835e214c0d5400b8016279c007800300561ee403f85070c36032c00581a10002001c06989e30126048409387b7068a1b74047856f0fea132401087d88057069c005c0030056136c3de861b0016032c01380850dba04843db402b801e0194045806d006206bc024802a80cb003c034806501e201b40ad8030810f003c00187bd0f72059c3fa4065801e000c03284db0f7a186c00581170fe90196000801d016900c603680010062048c3e54031801e141c032874b104a1b741ac803101ca13243e34065801e141c05986fd00ca1954043887d11060de43e0871d1eba1ae4169873e810f1b745f58e3a810b003c0858bcb02590196032800e80db003c00187bd0c361ee4032c0cb004e062c0c888570956150409640498002001c06a80fb007b00746d5401f803e006c06140239cd2030a001c065013a145459482cb008a02140a981210092008c00180f102f6039c01e8091003618bc88281c70155))) (q (q (ReplayFast.packedGroup 4 0x24c1f2801d804e01da009c0090002214400c819701460244009801f026609d404983d480270024027800102a6003600580010a2a00640518197088a3c240498091025e02c41ea8274801305140008019008e02441f280dd0595000600e800d001200640008013001606ac0f48023004a00bc019807300c6020a019ccb91b56017c6468259214a1ebc3c880e71b5a06d403d816d17b2358403a803300aa01ba017c00900a6146400680190002004c00581ab03d2008c5b3802f030e06140da804b22a500be0268072804b06ac000802501263a3c43081b504622e42012c1ab0002077c0498e8f10c206d45c8823703850036004800b0356000401180190b0a03f4039800d1b59002600c801303e2002c0d580010046006400981e9191a367c01d816916d22d9412c8dab00fa01940ef8cfd005e1e9c3d688011c161fc403382ef05da13cc3cc8857001201ac0c280c1221a32e2004c259036216ac0c38041001232e2009c00b004601c40d5826f0026343a011c06100b6012200cc0d500ba00dc03680df001600640a980e7001a009200cc05701aa037c02e81ab1a6a008c00c400390be000a041c32b0005003e047800e8103003c0a18002801b00340b9407f822a003a03ec417001d01e6205800e80ef0034452407585b6000a038c0d10005) (ReplayFast.packedGroup 3 0x215c1e380410b56067a001cff90002001c0d386e30206000c008802b091a036c04980910eed000e00080e7034e06ac02b800502fe000a003c00700030004005851501e60024013807700160b2c02284a30062005402e80910c25002e01080098002039426d81af0022001402480350079000600480130002136c00c800b003a006a004c013000200641658153003e024401f81970c5e0164004800c80370b2c04891050619004e00084db0026006c01380288037009c0098023000201c442884db0032002c01680770132010c165807f0142024418685ab00360142011c14d0001004e009801f8032000426d80f50122)) (q (ReplayFast.packedGroup 1 0x25a44be89d3001e005c4df4007800e449c00b4007800a06ac89389bf0002035c001912712fa01a403c807100ae274c0408701018a050436e80391d16) (ReplayFast.packedGroup 0 0x9c0888001034e000c8938007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27790 : (runProg 6 (evenMask 217) (s27790,get4 s27790 0) p27790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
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
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h79 h84 h90 h102 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u124 (R u90 (R u84 Z1454 84) 90) 124)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s27790 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1151,Z5466,Z1151,Z1151⟩,⟨Z1886,Z7138,Z1886,Z1886⟩,Z2762⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨(R u84 Z1245 84),Z5703,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2100 u72 72),Z7464,(R Z2100 u72 72),(R Z2100 u72 72)⟩,Z2872⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4566,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1505,Z5843,Z1505,Z1505⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z7626,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u84 Z1018 84),Z5000,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1636,Z6786,Z1636,Z1636⟩,⟨(R u113 Z2552 113),Z7786,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1168,Z5527,Z1168,Z1168⟩,⟨(R Z1966 u6 6),Z7219,(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2796⟩,⟨⟨Z342,Z4106,Z342,Z342⟩,⟨(R u90 Z1340 90),(R Z5746 u127 127),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2203,Z7506,Z2203,Z2203⟩,Z2888⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z4632 u102 102),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u90 Z1546 90),Z6006,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7658,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3181⟩,⟨⟨Z1063,Z5017,Z1063,Z1063⟩,⟨(R (R Z1674 u80 80) u92 92),Z6820,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2612 113),Z7829,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1189,(R Z5559 u102 102),Z1189,Z1189⟩,⟨(R Z2043 u111 111),Z7264,(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R Z2838 u127 127)⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R Z4392 u102 102),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1362,Z5769,Z1362,Z1362⟩,⟨(R u107 Z2239 107),Z7569,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z2972 u26 26) u60 60)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4732 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u90 Z1563 90),Z6418,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2500 49),Z7682,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3208⟩,⟨⟨Z1094,Z5038,Z1094,Z1094⟩,⟨(R Z1780 u102 102),Z6852,(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u84 Z2667 84),Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3842,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u8 Z1209 8),Z5663,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2061,Z7429,Z2061,Z2061⟩,Z2854⟩,⟨⟨(R u78 Z496 78),Z4506,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R (R Z1437 u20 20) u26 26) u60 60),(R Z5792 u102 102),(R (R (R Z1437 u20 20) u26 26) u60 60),(R (R (R Z1437 u20 20) u26 26) u60 60)⟩,⟨(R u107 Z2275 107),Z7597,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R u90 Z927 90),Z4970,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u79 Z1601 79),Z6590,(R u79 Z1601 79),(R u79 Z1601 79)⟩,⟨(R u113 Z2520 113),(R Z7758 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3278⟩,⟨⟨Z1125,Z5426,Z1125,Z1125⟩,⟨Z1853,Z7044,Z1853,Z1853⟩,(R u113 Z2718 113),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3653,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,Z5471,Z1155,Z1155⟩,⟨Z1890,Z7142,Z1890,Z1890⟩,Z2773⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4066,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1276 u26 26),(R Z5709 u102 102),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7474,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2876⟩,⟨⟨(R u16 Z576 16),Z4571,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1515 u77 77),Z5853,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u45 Z2332 45),Z7634,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u84 Z1025 84),(R Z5004 u102 102),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1640,Z6797,Z1640,Z1640⟩,⟨(R u113 Z2556 113),Z7790,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1177,Z5537,Z1177,Z1177⟩,⟨Z2006,(R Z7228 u92 92),Z2006,Z2006⟩,Z2810⟩,⟨⟨(R u79 Z346 79),(R Z4117 u127 127),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1350 90),(R Z5753 u102 102),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u43 Z2212 43),Z7531,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2893⟩,⟨⟨(R u79 Z767 79),Z4668,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u90 Z1550 90),Z6182,(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨Z2478,Z7666,Z2478,Z2478⟩,Z3185⟩,⟨⟨Z1068,Z5024,Z1068,Z1068⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6825,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2626,Z7837,Z2626,Z2626⟩,Z3489⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3800,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1193,Z5572,Z1193,Z1193⟩,⟨(R Z2048 u111 111),(R Z7413 u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2842⟩,⟨⟨(R u65 Z440 65),Z4408,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1371,Z5774,Z1371,Z1371⟩,⟨(R u43 Z2243 43),Z7574,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4956,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1574,Z6434,Z1574,Z1574⟩,⟨(R u113 Z2508 113),Z7701,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3232⟩,⟨⟨Z1099,Z5043,Z1099,Z1099⟩,⟨(R u43 Z1789 43),Z6857,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u124 (R u84 Z2672 84) 124),Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1216,Z5668,Z1216,Z1216⟩,⟨(R u8 Z2065 8),(R Z7444 u92 92),(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2858⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4520,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1468,(R Z5810 u127 127),Z1468,Z1468⟩,⟨(R u45 Z2299 45),Z7601,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3079 124)⟩,⟨⟨(R Z959 u20 20),Z4974,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1609,Z6671,Z1609,Z1609⟩,⟨(R u49 Z2524 49),Z7769,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u124 Z3301 124)⟩,⟨⟨(R u70 Z1133 70),Z5445,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1864,Z7086,Z1864,Z1864⟩,(R u113 Z2726 113),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1159,Z5494,Z1159,Z1159⟩,⟨(R u109 Z1931 109),Z7160,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2782⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4080,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u90 Z1281 90),Z5713,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2170,Z7482,Z2170,Z2170⟩,Z2880⟩,⟨⟨(R u16 Z584 16),Z4582,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1521,(R Z5862 u127 127),Z1521,Z1521⟩,⟨(R u109 Z2356 109),(R Z7648 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3162⟩,⟨⟨(R u84 Z1034 84),Z5008,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u16 Z1645 16),(R Z6808 u92 92),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨Z2575,Z7794,Z2575,Z2575⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1181,(R Z5543 u102 102),Z1181,Z1181⟩,⟨Z2021,Z7234,Z2021,Z2021⟩,Z2819⟩,⟨⟨(R u8 Z360 8),Z4326,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R u90 Z1354 90) u92 92),(R Z5760 u127 127),(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u107 Z2226 107),Z7535,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R (R u79 Z775 79) u80 80) u111 111),Z4694,(R (R (R u79 Z775 79) u80 80) u111 111),(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨Z1554,Z6326,Z1554,Z1554⟩,⟨(R (R Z2485 u80 80) u111 111),Z7672,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3195⟩,⟨⟨Z1076,(R Z5029 u102 102),Z1076,Z1076⟩,⟨Z1731,(R Z6839 u92 92),Z1731,Z1731⟩,⟨(R (R Z2652 u20 20) u60 60),Z7845,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,⟨Z1197,(R Z5580 u127 127),Z1197,Z1197⟩,⟨Z2052,Z7418,Z2052,Z2052⟩,Z2846⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4420 u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1407 u92 92),Z5779,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2249 43),Z7584,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z4960,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1581,Z6458,Z1581,Z1581⟩,⟨(R u113 Z2512 113),(R Z7733 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3237⟩,⟨⟨Z1106,Z5049,Z1106,Z1106⟩,⟨(R u107 Z1827 107),Z6869,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2682 49),Z3540⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3874,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1228 84),(R Z5682 u102 102),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u8 Z2069 8),(R Z7452 u92 92),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2864⟩,⟨⟨Z512,Z4540,Z512,Z512⟩,⟨Z1477,(R Z5819 u102 102),Z1477,Z1477⟩,⟨(R u45 Z2311 45),Z7608,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R u84 Z968 84),Z4991,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1620 u127 127),Z6742,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u49 Z2528 49),Z7776,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3305⟩,⟨⟨(R u70 Z1137 70),Z5450,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1876,Z7103,Z1876,Z1876⟩,Z2745,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1164,(R Z5502 u127 127),Z1164,Z1164⟩,⟨Z1955,Z7206,Z1955,Z1955⟩,(R Z2786 u102 102)⟩,⟨⟨(R u8 Z310 8),(R Z4092 u102 102),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u90 Z1287 90),(R Z5730 u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2178,Z7492,Z2178,Z2178⟩,Z2884⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4592 u102 102),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5871 u127 127),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7654,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3174⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z5013 u102 102),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1660,Z6812,Z1660,Z1660⟩,⟨(R u49 Z2588 49),Z7811,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1185,Z5547,Z1185,Z1185⟩,⟨Z2032,Z7258,Z2032,Z2032⟩,(R Z2834 u127 127)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4380,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u90 Z1358 90),(R Z5764 u102 102),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2232 107),Z7556,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2946⟩,⟨⟨(R u16 Z796 16),(R Z4706 u127 127),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u90 Z1558 90),Z6402,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u49 Z2492 49),Z7677,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3202⟩,⟨⟨Z1089,(R Z5034 u102 102),Z1089,Z1089⟩,⟨Z1756,Z6848,Z1756,Z1756⟩,(R u84 Z2661 84),Z3503⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3827,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,Z5653,Z1201,Z1201⟩,⟨Z2057,(R Z7424 u92 92),Z2057,Z2057⟩,Z2850⟩,⟨⟨(R u78 Z486 78),Z4488,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1411 u92 92),(R Z5785 u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z7592 u92 92),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R Z4965 u127 127),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1590,Z6574,Z1590,Z1590⟩,⟨(R u113 Z2516 113),(R Z7739 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3268⟩,⟨⟨(R Z1119 u6 6),(R Z5056 u127 127),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1840,Z6873,Z1840,Z1840⟩,(R u113 Z2708 113),Z3553⟩⟩,⟨⟨⟨Z182,Z3880,Z182,Z182⟩,⟨Z1236,Z5694,Z1236,Z1236⟩,⟨Z2092,Z7456,Z2092,Z2092⟩,Z2868⟩,⟨⟨(R u107 Z547 107),(R Z4558 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1493,(R (R Z5831 u102 102) u127 127),Z1493,Z1493⟩,⟨(R u109 Z2316 109),Z7618,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u124 (R Z3104 u92 92) 124)⟩,⟨⟨Z981,Z4995,Z981,Z981⟩,⟨Z1630,Z6760,Z1630,Z1630⟩,⟨(R u49 Z2532 49),Z7781,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u124 Z3309 124)⟩,⟨⟨Z1143,Z5459,Z1143,Z1143⟩,⟨Z1881,Z7125,Z1881,Z1881⟩,Z2750,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1152,Z5467,Z1152,Z1152⟩,⟨Z1887,Z7139,Z1887,Z1887⟩,Z2764⟩,⟨⟨(R u1 Z206 1),Z3885,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1251 u72 72),(R Z5704 u127 127),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2101 u72 72) u102 102),Z7467,(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,Z2873⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4568,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1507,Z5845,Z1507,Z1507⟩,⟨Z2329,Z7627,Z2329,Z2329⟩,(R u109 Z3137 109)⟩,⟨⟨(R u84 Z1019 84),(R Z5001 u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u16 Z1637 16),Z6787,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2553 113),Z7787,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1172,Z5530,Z1172,Z1172⟩,⟨(R Z1967 u6 6),Z7223,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2797⟩,⟨⟨(R u79 Z343 79),Z4108,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1341 90),Z5748,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2204,Z7508,Z2204,Z2204⟩,Z2889⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4652,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1547,Z6007,Z1547,Z1547⟩,⟨Z2435,Z7659,Z2435,Z2435⟩,Z3182⟩,⟨⟨Z1064,Z5019,Z1064,Z1064⟩,⟨(R Z1675 u80 80),Z6822,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2614 113),Z7833,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1190,(R Z5561 u102 102),Z1190,Z1190⟩,⟨(R Z2044 u111 111),Z7282,(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R Z2839 u127 127)⟩,⟨⟨Z406,Z4400,Z406,Z406⟩,⟨Z1365,Z5770,Z1365,Z1365⟩,⟨(R u107 Z2240 107),Z7570,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4952,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z6422,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u49 Z2505 49),Z7684,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3209⟩,⟨⟨Z1095,Z5040,Z1095,Z1095⟩,⟨Z1781,Z6853,Z1781,Z1781⟩,(R u124 Z2668 124),Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3843,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1210,(R Z5664 u102 102),Z1210,Z1210⟩,⟨(R u8 Z2062 8),Z7430,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2855⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4508,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R (R (R Z1439 u20 20) u26 26) u60 60),Z5798,(R (R (R Z1439 u20 20) u26 26) u60 60),(R (R (R Z1439 u20 20) u26 26) u60 60)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7598,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z936,(R Z4971 u102 102),Z936,Z936⟩,⟨Z1603,Z6598,Z1603,Z1603⟩,⟨(R u113 Z2521 113),(R Z7759 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3279⟩,⟨⟨(R u70 Z1127 70),Z5427,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1856,Z7069,Z1856,Z1856⟩,(R u113 Z2719 113),Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3654,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1156,(R Z5472 u127 127),Z1156,Z1156⟩,⟨(R u45 Z1892 45),Z7144,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2775⟩,⟨⟨(R u65 Z232 65),Z4068,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1278 u26 26),Z5710,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7475,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2877⟩,⟨⟨(R u16 Z577 16),Z4572,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1516 u77 77),Z5855,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u45 Z2334 45),(R Z7643 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u84 Z1027 84),Z5005,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u16 Z1641 16),Z6800,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2557 113),Z7791,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1178,Z5540,Z1178,Z1178⟩,⟨Z2017,Z7229,Z2017,Z2017⟩,Z2813⟩,⟨⟨(R Z349 u72 72),(R Z4118 u127 127),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u90 Z1351 90),Z5756,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u43 Z2213 43),Z7532,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u49 Z2898 49)⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R Z4672 u127 127),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u90 (R u78 Z1551 78) 90),Z6298,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R Z2482 u111 111),Z7667,(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3186⟩,⟨⟨Z1070,Z5025,Z1070,Z1070⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6830,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2628,Z7839,Z2628,Z2628⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1194,Z5575,Z1194,Z1194⟩,⟨Z2049,Z7414,Z2049,Z2049⟩,Z2843⟩,⟨⟨(R u65 Z446 65),Z4414,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1385,Z5775,Z1385,Z1385⟩,⟨(R u43 Z2244 43),Z7575,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4957,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1576,Z6438,Z1576,Z1576⟩,⟨(R u113 Z2509 113),Z7704,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3234⟩,⟨⟨Z1100,Z5045,Z1100,Z1100⟩,⟨(R u107 Z1815 107),Z6863,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u84 Z2673 84),Z3527⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u8 Z1217 8),Z5670,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2066,(R Z7448 u92 92),Z2066,Z2066⟩,Z2859⟩,⟨⟨(R u78 Z503 78),(R Z4524 u102 102),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1471,Z5812,Z1471,Z1471⟩,⟨(R u45 Z2300 45),Z7602,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z960 u20 20),Z4975,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u79 Z1610 79),Z6735,(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u49 Z2525 49),Z7771,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u124 Z3302 124)⟩,⟨⟨Z1134,(R Z5446 u102 102),Z1134,Z1134⟩,⟨Z1870,Z7092,Z1870,Z1870⟩,Z2734,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1160,Z5497,Z1160,Z1160⟩,⟨(R u109 Z1936 109),Z7162,(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R Z2783 u102 102)⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4084,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u90 Z1283 90),Z5715,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2175,Z7483,Z2175,Z2175⟩,Z2881⟩,⟨⟨Z589,Z4584,Z589,Z589⟩,⟨Z1523,Z5864,Z1523,Z1523⟩,⟨(R u109 Z2358 109),(R Z7649 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3169⟩,⟨⟨(R (R u84 Z1036 84) u92 92),Z5010,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1647,Z6809,Z1647,Z1647⟩,⟨(R u49 Z2576 49),Z7795,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1182,Z5544,Z1182,Z1182⟩,⟨Z2025,(R Z7248 u92 92),Z2025,Z2025⟩,Z2820⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z4328,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R (R u90 Z1355 90) u92 92),(R Z5761 u102 102),(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u107 Z2228 107),Z7536,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4696,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u78 Z1555 78),Z6334,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R (R Z2486 u80 80) u111 111),Z7673,(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3198⟩,⟨⟨Z1077,(R Z5030 u102 102),Z1077,Z1077⟩,⟨Z1742,(R Z6840 u92 92),Z1742,Z1742⟩,⟨(R (R Z2653 u20 20) u60 60),Z7847,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1198,Z5582,Z1198,Z1198⟩,⟨(R u8 Z2053 8),Z7419,(R u8 Z2053 8),(R u8 Z2053 8)⟩,Z2847⟩,⟨⟨(R Z483 u26 26),Z4472,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1408 u92 92),Z5781,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2251 43),Z7587,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u124 (R u90 Z2987 90) 124)⟩,⟨⟨(R Z906 u20 20),Z4961,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1583,Z6470,Z1583,Z1583⟩,⟨(R u113 Z2513 113),(R Z7734 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3264⟩,⟨⟨Z1108,(R Z5050 u127 127),Z1108,Z1108⟩,⟨(R u107 Z1828 107),Z6870,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2688 49),Z3545⟩⟩,⟨⟨⟨Z176,Z3875,Z176,Z176⟩,⟨Z1229,(R Z5683 u102 102),Z1229,Z1229⟩,⟨Z2080,Z7453,Z2080,Z2080⟩,Z2865⟩,⟨⟨(R u43 Z522 43),Z4548,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1487,(R Z5823 u102 102),Z1487,Z1487⟩,⟨(R u45 Z2312 45),Z7611,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 (R Z3101 u92 92) 124)⟩,⟨⟨(R u84 Z969 84),Z4992,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1625,Z6751,Z1625,Z1625⟩,⟨(R u49 Z2529 49),Z7777,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3306⟩,⟨⟨(R u70 Z1138 70),Z5454,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1878,Z7109,Z1878,Z1878⟩,Z2746,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1165,(R Z5508 u127 127),Z1165,Z1165⟩,⟨Z1960,Z7215,Z1960,Z1960⟩,Z2787⟩,⟨⟨(R Z326 u15 15),Z4096,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1306,Z5741,Z1306,Z1306⟩,⟨Z2195,Z7493,Z2195,Z2195⟩,Z2885⟩,⟨⟨(R Z615 u92 92),Z4596,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1541 u26 26),Z5978,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z7655,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3176⟩,⟨⟨(R (R u84 Z1040 84) u92 92),Z5014,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1666,Z6814,Z1666,Z1666⟩,⟨(R u113 Z2602 113),Z7816,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1186,Z5549,Z1186,Z1186⟩,⟨Z2035,Z7260,Z2035,Z2035⟩,(R Z2835 u127 127)⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4382,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R (R u90 Z1359 90) u92 92),(R Z5766 u102 102),(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u107 Z2233 107),Z7560,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2952⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4708 u127 127),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u78 Z1559 78),Z6406,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u49 Z2495 49),Z7678,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3205⟩,⟨⟨Z1090,(R (R Z5035 u102 102) u127 127),Z1090,Z1090⟩,⟨Z1773,Z6849,Z1773,Z1773⟩,(R u124 Z2662 124),Z3505⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1203,Z5658,Z1203,Z1203⟩,⟨(R u8 Z2058 8),Z7425,(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2851⟩,⟨⟨(R u90 Z488 90),Z4496,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1419,(R Z5788 u127 127),Z1419,Z1419⟩,⟨(R u107 Z2272 107),(R Z7593 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2999⟩,⟨⟨(R u84 Z922 84),Z4967,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1593 u15 15),Z6578,(R Z1593 u15 15),(R Z1593 u15 15)⟩,⟨(R u113 Z2517 113),(R Z7740 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3272⟩,⟨⟨(R Z1121 u6 6),Z5419,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1849,Z6877,Z1849,Z1849⟩,(R u113 Z2712 113),Z3555⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3881,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1238 84),Z5698,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2097 u72 72) u102 102),Z7457,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,Z2869⟩,⟨⟨(R u107 Z548 107),(R Z4560 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1494,(R Z5833 u102 102),Z1494,Z1494⟩,⟨(R u109 Z2322 109),Z7619,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3105⟩,⟨⟨Z982,Z4996,Z982,Z982⟩,⟨(R u16 Z1631 16),Z6780,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2549 113),Z7782,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3314 u127 127)⟩,⟨⟨Z1148,Z5460,Z1148,Z1148⟩,⟨Z1882,(R Z7128 u92 92),Z1882,Z1882⟩,Z2754,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1153,Z5468,Z1153,Z1153⟩,⟨Z1888,Z7140,Z1888,Z1888⟩,Z2769⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4062,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1267,(R Z5707 u127 127),Z1267,Z1267⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7468,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2874⟩,⟨⟨(R u107 Z558 107),Z4569,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1510,(R Z5846 u127 127),Z1510,Z1510⟩,⟨(R u45 Z2330 45),Z7629,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u84 Z1021 84),Z5002,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1638,Z6788,Z1638,Z1638⟩,⟨(R u113 Z2554 113),Z7788,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1175,(R Z5531 u127 127),Z1175,Z1175⟩,⟨(R Z1969 u6 6),Z7224,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2807⟩,⟨⟨(R u79 Z344 79),Z4114,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1342 90),(R Z5749 u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2205,Z7513,Z2205,Z2205⟩,Z2891⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z4656,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u78 Z1548 78),Z6018,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u16 Z2455 16),Z7662,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3183⟩,⟨⟨Z1065,(R Z5020 u127 127),Z1065,Z1065⟩,⟨(R (R Z1676 u80 80) u92 92),Z6823,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2616 113),Z7834,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3797,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1191,Z5567,Z1191,Z1191⟩,⟨(R Z2046 u111 111),Z7402,(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2840⟩,⟨⟨(R u1 Z414 1),Z4402,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1368,Z5772,Z1368,Z1368⟩,⟨(R (R u107 Z2241 107) u111 111),Z7572,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u124 (R u90 Z2976 90) 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4954,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1572,Z6426,Z1572,Z1572⟩,⟨(R u113 Z2506 113),Z7686,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3210⟩,⟨⟨Z1096,(R Z5041 u127 127),Z1096,Z1096⟩,⟨(R Z1782 u102 102),Z6854,(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u124 (R u84 Z2669 84) 124),Z3522⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u8 Z1211 8),Z5665,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2063,Z7431,Z2063,Z2063⟩,Z2856⟩,⟨⟨(R u78 Z498 78),Z4514,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1466,Z5807,Z1466,Z1466⟩,⟨(R u107 Z2277 107),Z7599,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z957 u20 20),Z4972,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u79 Z1604 79),Z6669,(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨Z2522,(R Z7764 u92 92),Z2522,Z2522⟩,Z3280⟩,⟨⟨(R u70 Z1129 70),Z5443,(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1859,Z7073,Z1859,Z1859⟩,(R u113 Z2720 113),Z3582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1157,(R Z5473 u102 102),Z1157,Z1157⟩,⟨(R u45 Z1899 45),Z7152,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2778⟩,⟨⟨(R u65 Z233 65),Z4076,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1279 u26 26),Z5711,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7478,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2878⟩,⟨⟨Z579,Z4574,Z579,Z579⟩,⟨(R Z1517 u77 77),(R Z5856 u127 127),(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u45 Z2335 45),(R Z7644 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3153 u127 127)⟩,⟨⟨(R u84 Z1028 84),Z5006,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u16 Z1642 16),Z6805,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2558 113),Z7792,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1179,(R Z5541 u127 127),Z1179,Z1179⟩,⟨Z2018,Z7230,Z2018,Z2018⟩,Z2816⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4119 u127 127),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u90 Z1352 90),Z5757,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u43 Z2222 43),Z7533,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4686,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨(R u90 Z1552 90),Z6302,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7668,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3188⟩,⟨⟨Z1071,Z5027,Z1071,Z1071⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6833,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7841,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1195,Z5577,Z1195,Z1195⟩,⟨Z2050,Z7415,Z2050,Z2050⟩,Z2844⟩,⟨⟨(R Z455 u77 77),Z4416,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1397,Z5777,Z1397,Z1397⟩,⟨(R u43 Z2246 43),Z7577,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u124 Z2984 124)⟩,⟨⟨Z883,(R Z4958 u102 102),Z883,Z883⟩,⟨Z1577,Z6442,Z1577,Z1577⟩,⟨(R u113 Z2510 113),Z7708,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3235⟩,⟨⟨Z1102,(R Z5046 u127 127),Z1102,Z1102⟩,⟨(R u107 Z1818 107),Z6866,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u124 (R u84 Z2674 84) 124),Z3531⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3868,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u8 Z1221 8),(R Z5671 u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2067 8),(R Z7449 u92 92),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2860⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4528,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1474,(R Z5816 u127 127),Z1474,Z1474⟩,⟨(R u45 Z2309 45),Z7604,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 Z3089 124)⟩,⟨⟨Z962,Z4977,Z962,Z962⟩,⟨(R u79 Z1612 79),Z6739,(R u79 Z1612 79),(R u79 Z1612 79)⟩,⟨(R u49 Z2526 49),Z7772,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u70 Z1135 70),Z5447,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1874,Z7095,Z1874,Z1874⟩,Z2743,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1161,Z5499,Z1161,Z1161⟩,⟨(R Z1939 u102 102),Z7193,(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R Z2784 u102 102)⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),Z4086,(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R u90 Z1284 90),(R Z5716 u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2176,Z7485,Z2176,Z2176⟩,Z2882⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4586 u127 127),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1528,(R Z5865 u127 127),Z1528,Z1528⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7652,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3171⟩,⟨⟨(R (R u84 Z1037 84) u92 92),(R Z5011 u127 127),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1653,Z6810,Z1653,Z1653⟩,⟨(R u49 Z2578 49),Z7796,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1183,Z5545,Z1183,Z1183⟩,⟨Z2026,(R Z7249 u92 92),Z2026,Z2026⟩,Z2823⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4350,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R (R u90 Z1356 90) u92 92),(R Z5762 u102 102),(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u107 Z2229 107),Z7538,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4702,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u90 Z1556 90),Z6342,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2490 49),Z7674,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3199⟩,⟨⟨Z1082,(R Z5031 u102 102),Z1082,Z1082⟩,⟨Z1754,(R Z6842 u92 92),Z1754,Z1754⟩,⟨(R (R Z2654 u20 20) u60 60),Z7848,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1199,(R Z5583 u127 127),Z1199,Z1199⟩,⟨Z2054,Z7420,Z2054,Z2054⟩,Z2848⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4474,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1409 u92 92),(R Z5782 u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2269 107),(R Z7588 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u124 (R u90 Z2988 90) 124)⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4962,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1585,Z6478,Z1585,Z1585⟩,⟨(R u113 Z2514 113),(R Z7736 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3266⟩,⟨⟨Z1110,Z5052,Z1110,Z1110⟩,⟨(R u107 Z1830 107),Z6871,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2694 49),Z3546⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3877,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1232 84),(R Z5685 u102 102),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2081,Z7454,Z2081,Z2081⟩,Z2866⟩,⟨⟨(R u107 Z542 107),(R Z4552 u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1488,(R Z5828 u102 102),Z1488,Z1488⟩,⟨(R u109 Z2314 109),Z7612,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨(R u84 Z971 84),Z4993,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1626,Z6755,Z1626,Z1626⟩,⟨(R u49 Z2530 49),Z7778,(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u124 Z3307 124)⟩,⟨⟨(R u70 Z1140 70),Z5455,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1879,Z7112,Z1879,Z1879⟩,Z2748,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1166,Z5522,Z1166,Z1166⟩,⟨Z1964,(R Z7217 u92 92),Z1964,Z1964⟩,Z2791⟩,⟨⟨(R u79 Z340 79),Z4102,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1338 90),Z5743,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2201,Z7497,Z2201,Z2201⟩,Z2886⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4624 u102 102),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5994,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7656,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3179⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z5015,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R Z1672 u80 80) u92 92),Z6817,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,⟨(R u113 Z2603 113),Z7819,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3769,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1187,(R Z5550 u127 127),Z1187,Z1187⟩,⟨Z2038,Z7261,Z2038,Z2038⟩,Z2836⟩,⟨⟨(R u8 Z372 8),Z4384,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1360,(R (R Z5767 u102 102) u127 127),Z1360,Z1360⟩,⟨(R u107 Z2234 107),Z7567,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2963⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4720 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u78 Z1561 78),(R Z6410 u92 92),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u49 Z2496 49),Z7679,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3206⟩,⟨⟨Z1091,Z5036,Z1091,Z1091⟩,⟨(R Z1778 u102 102),Z6850,(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u124 (R u84 Z2663 84) 124),Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u8 Z1204 8),Z5661,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2059 8),Z7426,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2852⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4498,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R Z1434 u20 20) u26 26),(R Z5789 u102 102),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u107 Z2273 107),(R Z7595 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4968,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1599,Z6582,Z1599,Z1599⟩,⟨(R u113 Z2518 113),(R Z7744 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3273⟩,⟨⟨Z1123,Z5420,Z1123,Z1123⟩,⟨Z1850,Z6880,Z1850,Z1850⟩,(R u113 Z2713 113),Z3557⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3882,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1240 84),Z5700,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R Z2098 u72 72) u102 102),Z7458,(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,Z2870⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4562,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1497,(R (R Z5837 u102 102) u127 127),Z1497,Z1497⟩,⟨(R u109 Z2323 109),Z7622,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z988,Z4997,Z988,Z988⟩,⟨Z1632,Z6781,Z1632,Z1632⟩,⟨(R u113 Z2550 113),Z7783,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3318⟩,⟨⟨Z1149,Z5464,Z1149,Z1149⟩,⟨Z1884,(R Z7133 u92 92),Z1884,Z1884⟩,Z2756,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3652,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1154,Z5469,Z1154,Z1154⟩,⟨Z1889,Z7141,Z1889,Z1889⟩,Z2771⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4064,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1275 u26 26),Z5708,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7469,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2875⟩,⟨⟨Z565,Z4570,Z565,Z565⟩,⟨(R Z1513 u77 77),(R Z5852 u127 127),(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u45 Z2331 45),Z7631,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u84 Z1022 84),Z5003,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u16 Z1639 16),Z6789,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2555 113),Z7789,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1176,Z5536,Z1176,Z1176⟩,⟨Z1996,Z7226,Z1996,Z1996⟩,Z2809⟩,⟨⟨Z345,Z4116,Z345,Z345⟩,⟨(R u90 Z1343 90),(R Z5752 u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2206,(R Z7522 u92 92),Z2206,Z2206⟩,Z2892⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4660,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1549,Z6118,Z1549,Z1549⟩,⟨Z2456,Z7663,Z2456,Z2456⟩,Z3184⟩,⟨⟨Z1067,(R Z5021 u102 102),Z1067,Z1067⟩,⟨(R (R Z1677 u80 80) u92 92),Z6824,(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u113 Z2617 113),Z7836,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3799,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1192,Z5570,Z1192,Z1192⟩,⟨(R Z2047 u111 111),Z7411,(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2841⟩,⟨⟨(R u65 Z434 65),Z4404,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R Z5773 u127 127),Z1369,Z1369⟩,⟨Z2242,Z7573,Z2242,Z2242⟩,(R u90 Z2979 90)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4955,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1573,Z6430,Z1573,Z1573⟩,⟨(R u113 Z2507 113),(R Z7693 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3220⟩,⟨⟨Z1097,Z5042,Z1097,Z1097⟩,⟨Z1784,Z6855,Z1784,Z1784⟩,(R u124 Z2671 124),Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1215 8),Z5667,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u8 Z2064 8),Z7433,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2857⟩,⟨⟨(R u90 Z499 90),Z4516,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1467,Z5809,Z1467,Z1467⟩,⟨(R u124 (R u107 Z2278 107) 124),Z7600,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z958 u20 20),Z4973,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u79 Z1606 79),Z6670,(R u79 Z1606 79),(R u79 Z1606 79)⟩,⟨(R u49 Z2523 49),(R Z7765 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3284⟩,⟨⟨(R u70 Z1131 70),Z5444,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1863,Z7078,Z1863,Z1863⟩,(R u113 Z2725 113),Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1158,(R Z5483 u102 102),Z1158,Z1158⟩,⟨(R u109 Z1930 109),Z7158,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2781 u102 102)⟩,⟨⟨(R u65 Z239 65),Z4078,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1280,Z5712,Z1280,Z1280⟩,⟨Z2155,Z7479,Z2155,Z2155⟩,Z2879⟩,⟨⟨(R u16 Z582 16),Z4576,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1519,Z5858,Z1519,Z1519⟩,⟨(R u45 Z2337 45),(R Z7646 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3158⟩,⟨⟨(R u84 Z1031 84),Z5007,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u16 Z1644 16),Z6806,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨Z2574,Z7793,Z2574,Z2574⟩,Z3351⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨Z1180,Z5542,Z1180,Z1180⟩,⟨Z2020,Z7232,Z2020,Z2020⟩,Z2817⟩,⟨⟨(R u8 Z359 8),(R Z4120 u127 127),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1353 90),Z5759,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2225 43),Z7534,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4688,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u78 Z1553 78),Z6314,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R (R Z2484 u80 80) u111 111),Z7669,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3189⟩,⟨⟨Z1072,(R Z5028 u127 127),Z1072,Z1072⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6835,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2651 u20 20),Z7843,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1196,Z5579,Z1196,Z1196⟩,⟨Z2051,Z7417,Z2051,Z2051⟩,Z2845⟩,⟨⟨Z459,(R Z4418 u127 127),Z459,Z459⟩,⟨Z1400,(R Z5778 u127 127),Z1400,Z1400⟩,⟨(R u43 Z2247 43),Z7580,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 (R u90 Z2985 90) 124)⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z4959,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1579,Z6446,Z1579,Z1579⟩,⟨(R u113 Z2511 113),Z7711,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3236⟩,⟨⟨Z1104,Z5047,Z1104,Z1104⟩,⟨(R u107 Z1819 107),Z6868,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2681,Z3533⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3873,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1223 u20 20),Z5676,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u8 Z2068 8),(R Z7451 u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2861⟩,⟨⟨(R u90 Z505 90),Z4536,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1475,(R Z5818 u102 102),Z1475,Z1475⟩,⟨(R u45 Z2310 45),Z7607,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u84 Z967 84),(R Z4978 u127 127),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u79 Z1615 79),Z6741,(R u79 Z1615 79),(R u79 Z1615 79)⟩,⟨(R u49 Z2527 49),Z7775,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3304⟩,⟨⟨Z1136,Z5449,Z1136,Z1136⟩,⟨Z1875,Z7098,Z1875,Z1875⟩,Z2744,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1163,Z5501,Z1163,Z1163⟩,⟨Z1949,Z7199,Z1949,Z1949⟩,(R Z2785 u102 102)⟩,⟨⟨Z300,(R Z4090 u102 102),Z300,Z300⟩,⟨(R u90 Z1286 90),(R Z5728 u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2177,Z7489,Z2177,Z2177⟩,Z2883⟩,⟨⟨(R Z613 u80 80),(R Z4588 u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1534,(R Z5868 u127 127),Z1534,Z1534⟩,⟨(R u109 Z2361 109),Z7653,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3173⟩,⟨⟨(R u84 Z1038 84),Z5012,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1655,Z6811,Z1655,Z1655⟩,⟨(R u49 Z2579 49),Z7807,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1184,Z5546,Z1184,Z1184⟩,⟨Z2029,(R Z7253 u92 92),Z2029,Z2029⟩,Z2832⟩,⟨⟨(R u8 Z363 8),Z4352,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5763 u102 102),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2230 107),Z7551,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2942⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4704,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z6350,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u49 Z2491 49),Z7675,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3201⟩,⟨⟨Z1083,(R Z5032 u102 102),Z1083,Z1083⟩,⟨Z1755,(R Z6844 u92 92),Z1755,Z1755⟩,⟨(R u124 Z2659 124),Z7850,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1200,(R Z5586 u127 127),Z1200,Z1200⟩,⟨(R u8 Z2056 8),Z7422,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2849⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4476,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1410 u92 92),Z5784,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2270 107),(R Z7589 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R Z908 u26 26),Z4964,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1587,(R Z6558 u92 92),Z1587,Z1587⟩,⟨(R u113 Z2515 113),(R Z7737 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3267⟩,⟨⟨Z1113,(R Z5053 u127 127),Z1113,Z1113⟩,⟨Z1837,Z6872,Z1837,Z1837⟩,(R u49 Z2700 49),Z3547⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3878,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1234 84),Z5691,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2083,Z7455,Z2083,Z2083⟩,Z2867⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4554,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1490,(R Z5830 u102 102),Z1490,Z1490⟩,⟨(R u109 Z2315 109),Z7617,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 (R Z3103 u92 92) 124)⟩,⟨⟨(R u84 Z972 84),(R Z4994 u102 102),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u16 Z1628 16),Z6758,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2531 49),Z7779,(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u124 Z3308 124)⟩,⟨⟨(R u70 Z1141 70),Z5457,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1880,Z7114,Z1880,Z1880⟩,Z2749,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,Z5526,Z1167,Z1167⟩,⟨(R Z1965 u6 6),Z7218,(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2795⟩,⟨⟨(R u79 Z341 79),Z4104,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1339 90),Z5745,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2202,Z7503,Z2202,Z2202⟩,Z2887⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4630 u102 102),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1545 u14 14) u26 26),Z6005,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7657,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3180⟩,⟨⟨Z1044,Z5016,Z1044,Z1044⟩,⟨(R Z1673 u92 92),(R Z6819 u92 92),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u113 Z2605 113),Z7822,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1188,Z5554,Z1188,Z1188⟩,⟨Z2041,Z7262,Z2041,Z2041⟩,(R Z2837 u127 127)⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4388,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1361,Z5768,Z1361,Z1361⟩,⟨(R u107 Z2238 107),(R Z7568 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z2968 u26 26) u60 60)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4730 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z6414,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u49 Z2499 49),Z7681,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3207⟩,⟨⟨Z1093,Z5037,Z1093,Z1093⟩,⟨(R Z1779 u102 102),Z6851,(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u124 Z2665 124),Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1205,(R Z5662 u127 127),Z1205,Z1205⟩,⟨Z2060,Z7428,Z2060,Z2060⟩,Z2853⟩,⟨⟨(R u78 Z492 78),Z4500,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R (R Z1435 u20 20) u26 26) u60 60),(R Z5791 u102 102),(R (R (R Z1435 u20 20) u26 26) u60 60),(R (R (R Z1435 u20 20) u26 26) u60 60)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z7596 u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4969,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1600,Z6586,Z1600,Z1600⟩,⟨(R u113 Z2519 113),(R Z7756 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3274⟩,⟨⟨(R u70 Z1124 70),Z5421,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1851,Z6882,Z1851,Z1851⟩,(R u113 Z2714 113),Z3559⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3883,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1242,(R Z5701 u127 127),Z1242,Z1242⟩,⟨(R (R Z2099 u72 72) u102 102),Z7460,(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,Z2871⟩,⟨⟨(R u107 Z554 107),Z4564,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1503,Z5841,Z1503,Z1503⟩,⟨(R u109 Z2325 109),Z7623,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u84 Z1016 84),Z4998,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u16 Z1633 16),Z6784,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2551 113),Z7784,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3319⟩,⟨⟨Z1150,(R Z5465 u102 102),Z1150,Z1150⟩,⟨Z1885,(R Z7134 u92 92),Z1885,Z1885⟩,Z2757,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27790 ok27790)
