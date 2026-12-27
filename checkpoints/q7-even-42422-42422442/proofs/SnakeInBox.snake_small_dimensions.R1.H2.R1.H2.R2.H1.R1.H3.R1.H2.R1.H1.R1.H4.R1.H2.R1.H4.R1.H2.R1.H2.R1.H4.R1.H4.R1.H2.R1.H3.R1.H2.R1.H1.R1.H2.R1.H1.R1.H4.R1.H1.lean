import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s31687 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 1008894837821472912) (lf 100066161770526) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953551008) (lf 846764700003172360) (lf 12953551008) (lf 12953551008)) (node (lf 7852564517) (lf 9002857882564526833714) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454789) (lf 878307490117713936) (lf 92918464454789) (lf 92918464454789)) (node (lf 1400875) (lf 139650057355316) (lf 1400875) (lf 1400875)) (node (lf 15906463885) (lf 936825693676109836) (lf 15906463885) (lf 15906463885)) (lf 200118431940652)) (node (node (lf 44531361898505) (lf 1144037463741677664) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369129474381414416) (lf 1004379691844468744) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 102762974726248130400632852) (lf 846758097967349780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523817079)) (node (node (lf 12282159251) (lf 98966247473176) (lf 12282159251) (lf 12282159251)) (node (lf 135252212498582) (lf 122606955397162) (lf 135252212498582) (lf 135252212498582)) (node (lf 1827037) (lf 7231970443788607258660) (lf 1827037) (lf 1827037)) (lf 3522833))) (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 136350046027806) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15369543813) (lf 9127313416) (lf 15369543813) (lf 15369543813)) (node (lf 7449927719) (lf 8707800054874742849596) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033271307) (lf 878300893987373086) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416811) (lf 136351656640566) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523139655) (lf 9003074034455920082956) (lf 44535523139655) (lf 44535523139655)) (lf 1958123)) (node (node (lf 114909770817677) (lf 1116971880478375952) (lf 114909770817677) (lf 114909770817677)) (node (lf 133603213631667) (lf 122604942131212) (lf 133603213631667) (lf 133603213631667)) (node (lf 974871) (lf 846768000148668454) (lf 974871) (lf 974871)) (lf 8121131097)) (node (node (lf 119307817394313) (lf 136349643374616) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126003273486450842) (lf 14966734898) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 6510321749) (lf 127554489745446) (lf 6510321749) (lf 6510321749)) (lf 3490079))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 7822320299542938452008) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 666609713886167052) (lf 40136939708425) (lf 40136939708425)) (lf 15638257833)) (node (node (lf 24740957921293) (lf 12080930868) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723149) (lf 8265042170506912530496) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125265038) (lf 10738630676) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 130857723298000)) (node (node (lf 46731190509587) (lf 8264979093723850162192) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325524299813) (lf 950350790772703252) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798002143725928598) (lf 936852087324147772) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114816699)) (node (node (lf 12550627467) (lf 12080021532) (lf 12550627467) (lf 12550627467)) (node (lf 11658617006051033448476) (lf 116011093704764) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123709622460577) (lf 134151828045866) (lf 123709622460577) (lf 123709622460577)) (lf 3309867))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663433) (lf 116559775957036) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560226109437932765320) (lf 8560027917512914272268) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7315742763)) (node (node (lf 87420906365067) (lf 12886237248) (lf 87420906365067) (lf 87420906365067)) (node (lf 11476983951) (lf 136352864600136) (lf 11476983951) (lf 11476983951)) (node (lf 14027399313) (lf 6936741465019331723284) (lf 14027399313) (lf 14027399313)) (lf 13724918087124272316468)) (node (node (lf 954862087250813074) (lf 139647641436176) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1098981675319574692) (lf 122608701145156) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101272265) (lf 882795691481890852) (lf 15101272265) (lf 15101272265)) (lf 8120967233)) (node (node (lf 8191075032088930599054) (lf 13422362652) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705591) (lf 1099008066416705644) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925351) (lf 882808885621522480) (lf 1925351) (lf 1925351)) (lf 3424567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453030032) (lf 102265185058846) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1663171) (lf 90169080578056) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 127555966140476) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001391241) (lf 13087408144) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550774955) (lf 102266795671606) (lf 12550774955) (lf 12550774955)) (node (lf 14832771213) (lf 97865930522636) (lf 14832771213) (lf 14832771213)) (lf 1941733)) (node (node (lf 44533509398541) (lf 16644595832) (lf 44533509398541) (lf 44533509398541)) (node (lf 32439284441139) (lf 14966390792) (lf 32439284441139) (lf 32439284441139)) (node (lf 134704470204565) (lf 8707709960891962720276) (lf 134704470204565) (lf 134704470204565)) (lf 16712130803)) (node (node (lf 6715326495144419672198) (lf 8264979098121896673304) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576115755) (lf 1004410480452206634) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810587) (lf 8781496945983028166692) (lf 1810587) (lf 1810587)) (lf 3473689))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 8264961092519480180776) (lf 95119098552453) (lf 95119098552453)) (node (lf 4899528711) (lf 846751500897583112) (lf 4899528711) (lf 4899528711)) (lf 15638257863)) (node (node (lf 9597722763) (lf 900827138461597726) (lf 9597722763) (lf 9597722763)) (node (lf 33538124898317) (lf 105565599039546) (lf 33538124898317) (lf 33538124898317)) (node (lf 61028197556295) (lf 6936741461720796839950) (lf 61028197556295) (lf 61028197556295)) (lf 17114718415)) (node (node (lf 936836693155233932) (lf 8264852992934283558928) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8929061901273753084066) (lf 1004406080392364044) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1777863) (lf 103364830920752) (lf 1777863) (lf 1777863)) (lf 1121531563521933528)) (node (node (lf 972861642219094152) (lf 837761893560287260) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1548349) (lf 679998) (lf 1548349) (lf 1548349)) (node (lf 1843421) (lf 8707709970787567370278) (lf 1843421) (lf 1843421)) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 11342766215) (lf 123156577386536) (lf 11342766215) (lf 11342766215)) (node (lf 57729259970569) (lf 9002677717688710758412) (lf 57729259970569) (lf 57729259970569)) (lf 16712016101)) (node (node (lf 95117487743115) (lf 1008906383028650038) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915460059277) (lf 116561118134336) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523123217) (lf 6567779561946705330196) (lf 44535523123217) (lf 44535523123217)) (lf 7852679219)) (node (node (lf 46732801155093) (lf 8265006115321614434320) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716799950764670996) (lf 1062965520469164052) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8120901717) (lf 91270471270436) (lf 8120901717) (lf 8120901717)) (lf 2089087)) (node (node (lf 10478164980977407000588) (lf 12214255644) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557138605) (lf 1044951124644003900) (lf 106115557138605) (lf 106115557138605)) (node (lf 1013431976446263456) (lf 8707709972986590625834) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244337))) (node (node (node (lf 22541666164743) (lf 3219847) (lf 22541666164743) (lf 22541666164743)) (node (lf 57727649128485) (lf 139649520484396) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 6936723446222775697420) (lf 1663051) (lf 1663051)) (lf 16040960235)) (node (node (lf 10671497359) (lf 954873085252239432) (lf 10671497359) (lf 10671497359)) (node (lf 11409866894) (lf 9371954909019137376334) (lf 11409866894) (lf 11409866894)) (node (lf 15101206729) (lf 846758097833033748) (lf 15101206729) (lf 15101206729)) (lf 134706483601589)) (node (node (lf 1237015) (lf 10200776728) (lf 1237015) (lf 1237015)) (node (lf 1098981675319459988) (lf 116009482977316) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 14564270233) (lf 1071946878650023972) (lf 14564270233) (lf 14564270233)) (lf 3252619)) (node (node (lf 999886538786652302) (lf 16643981340) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11732696719620923932702) (lf 76974940848136) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1925283) (lf 1071960072789655600) (lf 1925283) (lf 1925283)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 9371810767442782191646) (lf 417827) (lf 417827)) (node (lf 11953940565910645915652) (lf 91268592222216) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906676901) (lf 13153894462) (lf 15906676901) (lf 15906676901))) (node (node (lf 6198790635083801870468) (lf 107214597963804) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12550758539) (lf 105565330604086) (lf 12550758539) (lf 12550758539)) (node (lf 15906414733) (lf 134149814779916) (lf 15906414733) (lf 15906414733)) (lf 1957999)) (node (node (lf 10035389090457605750792) (lf 17047249022) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92487031319405306755432466) (lf 1098994316682887176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9002984002601856041108) (lf 90170691289124) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783987)) (node (node (lf 1261056275853262868) (lf 105563317338136) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 103916399648939) (lf 122608163455024) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728715) (lf 8707800041680603316260) (lf 1728715) (lf 1728715)) (lf 3440925))) (node (node (node (lf 4630618117) (lf 3440987) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 102265856147496) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893181639) (lf 8707709954294892953608) (lf 13893181639) (lf 13893181639)) (lf 16577781927)) (node (node (lf 10403045515) (lf 13087522846) (lf 10403045515) (lf 10403045515)) (node (lf 26941055082509) (lf 9150512904345811009594) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 9529966606) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203773452495)) (node (node (lf 3422773267) (lf 7822176171160722800656) (lf 3422773267) (lf 3422773267)) (node (lf 1482805) (lf 1099000914021089292) (lf 1482805) (lf 1482805)) (node (lf 2023635) (lf 134151156957232) (lf 2023635) (lf 2023635)) (lf 136905708339416)) (node (node (lf 2080612379) (lf 11274616860) (lf 2080612379) (lf 2080612379)) (node (lf 33539064504349) (lf 14161674320) (lf 33539064504349) (lf 33539064504349)) (node (lf 1040479) (lf 93462649503786) (lf 1040479) (lf 1040479)) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 12282290311) (lf 98967589650476) (lf 12282290311) (lf 12282290311)) (node (lf 128106595147913) (lf 10738565132) (lf 128106595147913) (lf 128106595147913)) (lf 136904835899561)) (node (node (lf 9731940485) (lf 1144014371850010678) (lf 9731940485) (lf 9731940485)) (node (lf 130304812884133) (lf 136352327729216) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206735) (lf 7674584206371291693076) (lf 15101206735) (lf 15101206735)) (lf 16846348531)) (node (node (lf 117108257235091) (lf 109960827043856) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 122606956314666) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510288921) (lf 6936741473815424745508) (lf 6510288921) (lf 6510288921)) (lf 140204578889967)) (node (node (lf 1302559) (lf 12482723868) (lf 1302559) (lf 1302559)) (node (lf 105565801316524) (lf 1062952873400983612) (lf 105565801316524) (lf 105565801316524)) (node (lf 876647) (lf 97860696031280) (lf 876647) (lf 876647)) (lf 3195187))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 105565196386356) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925323) (lf 765688906628022284) (lf 1925323) (lf 1925323)) (lf 16040943787)) (node (node (lf 10671480967) (lf 954876381639639118) (lf 10671480967) (lf 10671480967)) (node (lf 15973269646) (lf 9371954912317672259668) (lf 15973269646) (lf 15973269646)) (node (lf 1745107) (lf 6936777493816350752788) (lf 1745107) (lf 1745107)) (lf 134705544077493)) (node (node (lf 2080563207) (lf 7822176175558769311768) (lf 2080563207) (lf 2080563207)) (node (lf 65425170161703) (lf 950362886474530852) (lf 65425170161703) (lf 65425170161703)) (node (lf 1007709) (lf 9002812838871671652388) (lf 1007709) (lf 1007709)) (lf 3350935)) (node (node (lf 106113677910161) (lf 92369580261406) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592305) (lf 78074452492296) (lf 4362592305) (lf 4362592305)) (node (lf 8929278100447367282850) (lf 1062963868517138480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162431)))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 113260301500446) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 846751500763267080) (lf 125908377215173) (lf 125908377215173)) (node (lf 9003074085041038983332) (lf 134156257230956) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793767399558) (lf 116561319460892) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417261) (lf 113261912113206) (lf 1417261) (lf 1417261)) (node (lf 1062963874826322060) (lf 8707709956493916209164) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1648386740300103758)) (node (node (lf 114908697059469) (lf 756683904920027152) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816485367955) (lf 950349690724188172) (lf 102816485367955) (lf 102816485367955)) (node (lf 729111) (lf 90170691403812) (lf 729111) (lf 729111)) (lf 16577781943)) (node (node (lf 84122774184073) (lf 109961363914776) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001394393259) (lf 122609505796144) (lf 138001394393259) (lf 138001394393259)) (node (lf 1663131) (lf 97867675353126) (lf 1663131) (lf 1663131)) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 8265006128515753967656) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503777927) (lf 78074720927756) (lf 15503777927) (lf 15503777927)) (lf 66527500509225)) (node (node (lf 7453250302387237781643) (lf 1144021519011135528) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 123157785346106) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532684431) (lf 8707709957593427836942) (lf 131405532684431) (lf 131405532684431)) (lf 16040927441)) (node (node (lf 12013756563) (lf 8264952072126085890064) (lf 12013756563) (lf 12013756563)) (node (lf 29140480991253) (lf 14966439950) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826967) (lf 1310782) (lf 1826967) (lf 1826967)) (lf 8523833403)) (node (node (lf 10671579283) (lf 11543085084) (lf 10671579283) (lf 10671579283)) (node (lf 35738221912093) (lf 15839518828) (lf 35738221912093) (lf 35738221912093)) (node (lf 2089183) (lf 1098971775351783466) (lf 2089183) (lf 2089183)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3285391) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 105564659515436) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 738667307924226060) (lf 128107132035209) (lf 128107132035209)) (lf 136904835670185)) (node (node (lf 1171471) (lf 13087752250) (lf 1171471) (lf 1171471)) (node (lf 1062952877763674276) (lf 116561655005256) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15101206735) (lf 91269397528596) (lf 15101206735) (lf 15101206735)) (lf 2007157)) (node (node (lf 117110136316053) (lf 123154966773776) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460773) (lf 103364831109180) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101272277) (lf 9002776810074652622884) (lf 15101272277) (lf 15101272277)) (lf 140204243271902)) (node (node (lf 10551960982613777367054) (lf 1008911876090232860) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211743) (lf 1062965523690389572) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925349) (lf 15570108464) (lf 1925349) (lf 1925349)) (lf 3506485))) (node (node (node (lf 92919001325703) (lf 3178881) (lf 92919001325703) (lf 92919001325703)) (node (lf 127554691580068) (lf 9371873829932193398836) (lf 127554691580068) (lf 127554691580068)) (node (lf 15906513099) (lf 9395634188) (lf 15906513099) (lf 15906513099)) (lf 1941613)) (node (node (lf 9346855575561) (lf 14228676692) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416572945) (lf 136354475212896) (lf 35737416572945) (lf 35737416572945)) (node (lf 1744981) (lf 114359142055956) (lf 1744981) (lf 1744981)) (lf 9150688575524852891828)) (node (node (lf 10671562903) (lf 8264916047727113371672) (lf 10671562903) (lf 10671562903)) (node (lf 100617260679318) (lf 1062965521542905892) (lf 100617260679318) (lf 100617260679318)) (node (lf 1007691) (lf 127554355527716) (lf 1007691) (lf 1007691)) (lf 3244301)) (node (node (lf 123705863905425) (lf 98966650126366) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581244) (lf 81372987424776) (lf 1581244) (lf 1581244)) (node (lf 7047258149) (lf 11945885746) (lf 7047258149) (lf 7047258149)) (lf 3408193))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 90117) (lf 90117)) (node (lf 1008911880453079192) (lf 9371765731446508404766) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 565315) (lf 1044923083607834632) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 12616974396) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 900827137522073616) (lf 110510650499205) (lf 110510650499205)) (node (lf 10994520700901422022666) (lf 7084387493895012302902) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 15906513093) (lf 1044912086343614476) (lf 15906513093) (lf 15906513093)) (lf 1941739)) (node (node (lf 44533509398543) (lf 16643981347) (lf 44533509398543) (lf 44533509398543)) (node (lf 1369129474381381648) (lf 122606285029384) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 134704738771141) (lf 7231970434992514236436) (lf 134704738771141) (lf 134704738771141)) (lf 8121147447)) (node (node (lf 10671546503) (lf 9371756720948718764056) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 14161362986) (lf 1531963) (lf 1531963)) (node (lf 1810643) (lf 7674692301558441803812) (lf 1810643) (lf 1810643)) (lf 3375385))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 139648580960286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 114358336749576) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6912794663) (lf 8707908141265799938108) (lf 6912794663) (lf 6912794663))) (node (node (lf 2885804043) (lf 819744752982736926) (lf 2885804043) (lf 2885804043)) (node (lf 33538124898341) (lf 139650191573046) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523139599) (lf 87970460073998) (lf 44535523139599) (lf 44535523139599)) (lf 17114718439)) (node (node (lf 114909770817673) (lf 9663905808) (lf 114909770817673) (lf 114909770817673)) (node (lf 133602945163411) (lf 14161117196) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038938879508502) (lf 93469226172458) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13872496543863466164312)) (node (node (lf 720660063086346376) (lf 139648178307096) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126003273486385306) (lf 12617146428) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6510321693) (lf 846767993571999782) (lf 6510321693) (lf 6510321693)) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192706764834) (lf 109962437656616) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 44535120453641) (lf 81373255860236) (lf 44535120453641) (lf 44535120453641)) (lf 136904835915977)) (node (node (lf 80999653353768227677749252) (lf 13087703092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 109964048269376) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092016033906830) (lf 846764700808478740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 15973843152)) (node (node (lf 15944596496389) (lf 9150422809263519252496) (lf 15944596496389) (lf 15944596496389)) (node (lf 64325524299797) (lf 14161182740) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777753) (lf 1062952876890751036) (lf 1777753) (lf 1777753)) (lf 16846315707)) (node (node (lf 837756402512576650) (lf 1144013269854748700) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115557187765) (lf 122608163471420) (lf 106115557187765) (lf 106115557187765)) (node (lf 1013431976714764496) (lf 7231970447087142141994) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128487) (lf 123156845821996) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 8707601870102859120652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449960523)) (node (node (lf 9731956875) (lf 12885450816) (lf 9731956875) (lf 9731956875)) (node (lf 16040419495) (lf 139651399532616) (lf 16040419495) (lf 16040419495)) (node (lf 1843409) (lf 8707628896098669903892) (lf 1843409) (lf 1843409)) (lf 13724918087124272185396)) (node (node (lf 7822230218758660702340) (lf 756688302966538264) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098981675319574676) (lf 129757338665068) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711950553) (lf 936838887815643172) (lf 16711950553) (lf 16711950553)) (lf 211114689232960)) (node (node (lf 999887088878043286) (lf 13825064988) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 69823216705567) (lf 5239505895649074839560) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990887) (lf 936852081955274800) (lf 1990887) (lf 1990887)) (lf 3506487)))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 9371783745845017919518) (lf 303139) (lf 303139)) (node (lf 1613893) (lf 6936714436824497684488) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 129754989428796) (lf 15638241445) (lf 15638241445))) (node (node (lf 110511187435657) (lf 10939990040) (lf 110511187435657) (lf 110511187435657)) (node (lf 11611234443) (lf 9371783759039157452854) (lf 11611234443) (lf 11611234443)) (node (lf 15906513037) (lf 103363488743436) (lf 15906513037) (lf 15906513037)) (lf 15906676909)) (node (node (lf 44533509398537) (lf 17046683683) (lf 44533509398537) (lf 44533509398537)) (node (lf 32439150206995) (lf 1004406080123928584) (lf 32439150206995) (lf 32439150206995)) (node (lf 9003002018649834406084) (lf 9002857866071852417044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114800375)) (node (node (lf 1253401) (lf 102264782405656) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 1728560) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827019) (lf 9002857874867945439268) (lf 1827019) (lf 1827019)) (lf 3522841))) (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 100066832859176) (lf 125905692598437) (lf 125905692598437)) (node (lf 6912860231) (lf 7231970428395444469768) (lf 6912860231) (lf 6912860231)) (lf 15638257831)) (node (node (lf 10403029131) (lf 954870333990141982) (lf 10403029131) (lf 10403029131)) (node (lf 59927477723179) (lf 9371810782835944980538) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028197556239) (lf 846754799298150414) (lf 61028197556239) (lf 61028197556239)) (lf 2089199)) (node (node (lf 936836693155233928) (lf 9150296708473952649232) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 8929043885775664726162) (lf 1004410478438940684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023641) (lf 10737926192) (lf 2023641) (lf 2023641)) (lf 136905708437736)) (node (node (lf 972865490711134344) (lf 864783491727163420) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738222026805) (lf 1728574) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810645) (lf 8781496947082539794470) (lf 1810645) (lf 1810645)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 15503532199) (lf 9371954888128416448552) (lf 15503532199) (lf 15503532199)) (node (lf 99135164195684672269221896) (lf 738678309214519308) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638241481)) (node (node (lf 9731940491) (lf 1008913531129298998) (lf 9731940491) (lf 9731940491)) (node (lf 130304812884139) (lf 9371900858127027437632) (lf 130304812884139) (lf 130304812884139)) (node (lf 53331750412305) (lf 90169885884436) (lf 53331750412305) (lf 53331750412305)) (lf 16577896691)) (node (node (lf 46731190509573) (lf 105562780467216) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915996995749) (lf 1062972117538930708) (lf 103915996995749) (lf 103915996995749)) (node (lf 5973385241) (lf 6936723459416915230756) (lf 5973385241) (lf 5973385241)) (lf 8523800639)) (node (node (lf 10478164998020038606868) (lf 1144014369366392860) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105565801365684) (lf 1044957721713770556) (lf 105565801365684) (lf 105565801365684)) (node (lf 843877) (lf 9002857878166480322602) (lf 843877) (lf 843877)) (lf 3309873))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112224777) (lf 100067638165556) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181295691) (lf 765688905688498188) (lf 7181295691) (lf 7181295691)) (lf 15906726059)) (node (node (lf 113810124972175) (lf 13423108168) (lf 113810124972175) (lf 113810124972175)) (node (lf 15973302438) (lf 136353267253326) (lf 15973302438) (lf 15973302438)) (node (lf 14027399313) (lf 1062930883168043028) (lf 14027399313) (lf 14027399313)) (lf 136905641205973)) (node (node (lf 1677910035) (lf 7084261376612771282968) (lf 1677910035) (lf 1677910035)) (node (lf 1499191) (lf 122606552743972) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 1098968476816900132) (lf 16711884953) (lf 16711884953)) (lf 3285391)) (node (node (lf 88521357598865) (lf 17046683676) (lf 88521357598865) (lf 88521357598865)) (node (lf 1581121) (lf 6936606350433440595976) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1098981670956531760) (lf 1990851) (lf 1990851)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3539273) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 9150485867354883948574) (lf 1351843) (lf 1351843)) (node (lf 14295834821) (lf 6936723444023752441864) (lf 14295834821) (lf 14295834821)) (node (lf 16443547845) (lf 15570108478) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379382255801213173892) (lf 107214866432028) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772115115) (lf 9371810780636921724982) (lf 15772115115) (lf 15772115115)) (node (lf 15906611341) (lf 7231970430594467725324) (lf 15906611341) (lf 15906611341)) (lf 69826438324303)) (node (node (lf 10035389090457605734408) (lf 7084234350616960499728) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 102816619602099) (lf 1004380791624548364) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002017000365523092) (lf 801730904363253796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577880247)) (node (node (lf 1261056275853262856) (lf 9371810764144247308312) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 103916399648923) (lf 5570543664) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056403) (lf 8707908128071660404772) (lf 2056403) (lf 2056403)) (lf 3473693))) (node (node (node (lf 2483200005) (lf 3539291) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 9371783751342576058408) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794375) (lf 8781496930589865377800) (lf 15503794375) (lf 15503794375)) (lf 15503777959)) (node (node (lf 11476787339) (lf 878307491728326696) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416805) (lf 113262180548666) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929432590) (lf 7231970431693979353102) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 17114718415)) (node (node (lf 10134659219) (lf 92368640737296) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834789) (lf 122606285078542) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728663) (lf 11946688562) (lf 1728663) (lf 1728663)) (lf 136905574121688)) (node (node (lf 1946378259) (lf 1144006672784883740) (lf 1946378259) (lf 1946378259)) (node (lf 33539064438813) (lf 15570985064) (lf 33539064438813) (lf 33539064438813)) (node (lf 778271) (lf 882798990016774186) (lf 778271) (lf 778271)) (lf 3227943))) (node (node (node (lf 9597689991) (lf 3309933) (lf 9597689991) (lf 9597689991)) (node (lf 15503646887) (lf 100067101294636) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035269) (lf 846764700271607820) (lf 128107132035269) (lf 128107132035269)) (lf 16712016073)) (node (node (lf 11611021453) (lf 1144021519950659638) (lf 11611021453) (lf 11611021453)) (node (lf 130303739076749) (lf 139650862661696) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712335) (lf 8707601874500905631764) (lf 1712335) (lf 1712335)) (lf 16577880243)) (node (node (lf 117110136283283) (lf 9150512881256066826256) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573477) (lf 10738098224) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901705) (lf 765702100767555620) (lf 8120901705) (lf 8120901705)) (lf 1148555360443678942)) (node (node (lf 10551960965571011592206) (lf 1144016568389681180) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244535) (lf 1062972120223285308) (lf 35738356244535) (lf 35738356244535)) (node (lf 942187) (lf 12616958000) (lf 942187) (lf 942187)) (lf 3227955))) (node (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663115) (lf 7231889365801174908940) (lf 1663115) (lf 1663115)) (lf 16846250155)) (node (node (lf 13892837519) (lf 13825761358) (lf 13892837519) (lf 13892837519)) (node (lf 35737416605737) (lf 136353669906516) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 9002812830075578630164) (lf 1728707) (lf 1728707)) (lf 1117027414004498644)) (node (node (lf 3691241495) (lf 92369177608216) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503578646) (lf 1004406082002976804) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761883) (lf 103365099356196) (lf 761883) (lf 761883)) (lf 3547567)) (node (node (lf 123705863954577) (lf 9150359766565317345310) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362575921) (lf 6936615357632695353352) (lf 4362575921) (lf 4362575921)) (node (lf 7315726437) (lf 1062977062656868400) (lf 7315726437) (lf 7315726437)) (lf 3277119)))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 116558836432926) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 1062924286098276360) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1062952873400713276) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793767399556) (lf 1335324) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055131685) (lf 116560447045686) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472298791052) (lf 8781496932788888633356) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 1648386740300070990)) (node (node (lf 88520417992841) (lf 774698303697944592) (lf 88520417992841) (lf 88520417992841)) (node (lf 133603213615283) (lf 1004392886252634124) (lf 133603213615283) (lf 133603213615283)) (node (lf 680007) (lf 1044925284241702948) (lf 680007) (lf 680007)) (lf 9372063017957968363702)) (node (node (lf 88520954929289) (lf 113259898847256) (lf 88520954929289) (lf 88520954929289)) (node (lf 102816351084699) (lf 129756532932656) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056347) (lf 103365233573926) (lf 2056347) (lf 2056347)) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 9150449844055423057960) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 6936615359831718608908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 13282196222757368004648)) (node (node (lf 1155085) (lf 11544059948) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 136351925076026) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092566125297862) (lf 8781496933888400261134) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 15906709713)) (node (node (lf 7748434236364146507923) (lf 98965710602256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 1071972719321268238) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023623) (lf 15570567272) (lf 2023623) (lf 2023623)) (lf 8255266875)) (node (node (lf 10671579275) (lf 1144008871808172060) (lf 10671579275) (lf 10671579275)) (node (lf 33538661785629) (lf 15973638254) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826975) (lf 97867943788586) (lf 1826975) (lf 1826975)) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3342703) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663461) (lf 109962706092076) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 90169349013516) (lf 128107668906121) (lf 128107668906121)) (lf 9150634525732254580904)) (node (node (lf 43432789811215) (lf 1008913531800387648) (lf 43432789811215) (lf 43432789811215)) (node (lf 1062944631225090188) (lf 9150593976835685220424) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448465) (lf 6936723450620822208532) (lf 14027448465) (lf 14027448465)) (lf 66528306159701)) (node (node (lf 117110136283269) (lf 9371954874934276915216) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460757) (lf 122608164274236) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368585) (lf 11006246948) (lf 14564368585) (lf 14564368585)) (lf 8523817057)) (node (node (lf 86441664369572064459407374) (lf 1116998268757737500) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956087) (lf 1062972120760156228) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990885) (lf 15838576688) (lf 1990885) (lf 1990885)) (lf 3522869))) (node (node (node (lf 110511187370119) (lf 107212047613968) (lf 110511187370119) (lf 110511187370119)) (node (lf 1044928033423917192) (lf 116560312827956) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027415693) (lf 846753699786522636) (lf 14027415693) (lf 14027415693)) (lf 1639370194860933164)) (node (node (lf 26939175854093) (lf 15033720928) (lf 26939175854093) (lf 26939175854093)) (node (lf 11215908654132547092496) (lf 9372063005305799114848) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 64327135043605) (lf 129752305074196) (lf 64327135043605) (lf 64327135043605)) (lf 1103514964915290292)) (node (node (lf 10268893319) (lf 94568200896536) (lf 10268893319) (lf 10268893319)) (node (lf 135252212596902) (lf 1062972118612672548) (lf 135252212596902) (lf 135252212596902)) (node (lf 614427) (lf 129753378816036) (lf 614427) (lf 614427)) (lf 3293453)) (node (node (lf 123708011454617) (lf 6863008537417445982238) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953551008) (lf 6936642379230459625480) (lf 12953551008) (lf 12953551008)) (node (lf 7315693637) (lf 114361155321906) (lf 7315693637) (lf 7315693637)) (lf 3440961))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 1008911880453079184) (lf 7084387480700872769566) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1614019) (lf 6125057697579801018376) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 107764756545596) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001325701) (lf 1008913528579162128) (lf 92919001325701) (lf 92919001325701)) (node (lf 10994736873683535806474) (lf 8264979114614571089974) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14027366541) (lf 1062926485121531916) (lf 14027366541) (lf 14027366541)) (lf 15906726061)) (node (node (lf 26939175837705) (lf 16644333688) (lf 26939175837705) (lf 26939175837705)) (node (lf 11215908654132547092496) (lf 122604673695752) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134704738771093) (lf 7674692292762348781588) (lf 134704738771093) (lf 134704738771093)) (lf 8523800679)) (node (node (lf 12282224791) (lf 100065759117336) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399019) (lf 1004406082405629994) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810635) (lf 8560136017098110894116) (lf 1810635) (lf 1810635)) (lf 3408153))) (node (node (node (lf 1597587) (lf 3539285) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 94569274638376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 127552476479496) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 8781713131959281877052) (lf 16040927463) (lf 16040927463))) (node (node (lf 5033287691) (lf 878301993499017246) (lf 5033287691) (lf 5033287691)) (node (lf 24741897609229) (lf 7822284280641524072506) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806791) (lf 846764700405825550) (lf 61028331806791) (lf 61028331806791)) (lf 16040911055)) (node (node (lf 720655664502898824) (lf 1143993478645252112) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 133603213598867) (lf 14966423564) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777875) (lf 846770199171924010) (lf 1777875) (lf 1777875)) (lf 136905775554793)) (node (node (lf 7969714099905612644488) (lf 864777994168942620) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9224218816401005428890) (lf 14161510460) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6241820701) (lf 7231970444888118886438) (lf 6241820701) (lf 6241820701)) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3162467) (lf 13221601413) (lf 13221601413)) (node (lf 10847144904496058220550) (lf 9371846801737359360040) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120437257) (lf 6936642381429482881036) (lf 44535120437257) (lf 44535120437257)) (lf 136904835915945)) (node (node (lf 9887652990688889487364) (lf 878307492667850806) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 8265069192104676802624) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 6272631656766815633428) (lf 1712209) (lf 1712209)) (lf 15973810384)) (node (node (lf 29139004497941) (lf 102264245534736) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 950373880517230612) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 1071960076145508412) (lf 6510288981) (lf 6510288981)) (lf 16846250171)) (node (node (lf 33537050976269) (lf 837769590141796380) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187757) (lf 950367286131720252) (lf 106115557187757) (lf 106115557187757)) (node (lf 1013431976714764448) (lf 7674692304856976687146) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241161) (lf 9371954890327439704108) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 9002749775282748817420) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449960491)) (node (node (lf 87420906365063) (lf 13087801408) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040419471) (lf 116562057658446) (lf 16040419471) (lf 16040419471)) (node (lf 15101206673) (lf 9002776801278559600660) (lf 15101206673) (lf 15101206673)) (lf 136905641320661)) (node (node (lf 954862087049461892) (lf 864774695634042904) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 134155385176180) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272217) (lf 1044925280483147812) (lf 15101272217) (lf 15101272217)) (lf 3187075)) (node (node (lf 999887088878043278) (lf 14227767324) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 69823216672799) (lf 720652915320127496) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892547) (lf 1044938474622779440) (lf 1892547) (lf 1892547)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 7822284265248361283614) (lf 319523) (lf 319523)) (node (lf 46734143692805) (lf 8707601867903835865096) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443613413) (lf 130854501072956) (lf 16443613413) (lf 16443613413))) (node (node (lf 110512261177481) (lf 13087473688) (lf 110512261177481) (lf 110512261177481)) (node (lf 15772000427) (lf 7822284278442500816950) (lf 15772000427) (lf 15772000427)) (node (lf 15906611397) (lf 9395748876) (lf 15906611397) (lf 15906611397)) (lf 1941677)) (node (node (lf 10035244958226898321416) (lf 17046986878) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 92484965266054652776169490) (lf 950367282642059272) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8117540287063797563540) (lf 9002947938064399990804) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16712130791)) (node (node (lf 1261021641035644936) (lf 7379562404179991855128) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 94905178124558541550600218) (lf 1826864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056415) (lf 1062939679261179940) (lf 2056415) (lf 2056415)) (lf 3375389))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 9371765736944066543656) (lf 99517145063557) (lf 99517145063557)) (node (lf 5302181895) (lf 7674692286165279014920) (lf 5302181895) (lf 5302181895)) (lf 16040911047)) (node (node (lf 11476770955) (lf 1008913529518686238) (lf 11476770955) (lf 11476770955)) (node (lf 59926403964941) (lf 9150485882748046737466) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 936826793187737614) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1958095)) (node (node (lf 936836693155217544) (lf 86871082516496) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 8929061900174174208146) (lf 1044957718492545036) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1777815) (lf 127554087092272) (lf 1777815) (lf 1777815)) (lf 136905708437720)) (node (node (lf 972865490711117960) (lf 900812289282998300) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738222026797) (lf 1826878) (lf 35738222026797) (lf 35738222026797)) (node (lf 794719) (lf 11408900138) (lf 794719) (lf 794719)) (lf 3326245))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100616656707719) (lf 136350717116456) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877768) (lf 765699906978791436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15638241449)) (node (node (lf 11610988683) (lf 12215148598) (lf 11610988683) (lf 11610988683)) (node (lf 130303739125901) (lf 123158187999296) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750363153) (lf 6936714443421567451156) (lf 53331750363153) (lf 53331750363153)) (lf 16846332147)) (node (node (lf 46732801187861) (lf 9371810759746200797200) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995733) (lf 1099000914557960212) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288969) (lf 765702099828031524) (lf 6510288969) (lf 6510288969)) (lf 8523735103)) (node (node (lf 10478164998020038606860) (lf 864793387331960860) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105565801365676) (lf 1062952873400885308) (lf 105565801365676) (lf 105565801365676)) (node (lf 876645) (lf 1062942977796063274) (lf 876645) (lf 876645)) (lf 3326257))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128457) (lf 7084387492795500675124) (lf 57727649128457) (lf 57727649128457)) (node (lf 12175328513094792527882) (lf 93467883945996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16846282987)) (node (node (lf 13892722831) (lf 13423370312) (lf 13892722831) (lf 13892722831)) (node (lf 130853293572238) (lf 139651802185806) (lf 130853293572238) (lf 130853293572238)) (node (lf 15101206673) (lf 1098959680723877908) (lf 15101206673) (lf 15101206673)) (lf 136905641205941)) (node (node (lf 2080579607) (lf 86871619387416) (lf 2080579607) (lf 2080579607)) (node (lf 34638307680295) (lf 14161313828) (lf 34638307680295) (lf 34638307680295)) (node (lf 761939) (lf 97867541135396) (lf 761939) (lf 761939)) (lf 3293443)) (node (node (lf 106113677910169) (lf 8264898036627138740254) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356260913) (lf 720654014831771656) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990819) (lf 129749620342832) (lf 1990819) (lf 1990819)) (lf 3178813)))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 109961766567966) (lf 1368227) (lf 1368227)) (node (lf 15369576645) (lf 6936741458422261956616) (lf 15369576645) (lf 15369576645)) (node (lf 16443547813) (lf 16375513150) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454313395251101828) (lf 109964249595932) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167022219) (lf 109963377180726) (lf 129205167022219) (lf 129205167022219)) (node (lf 1062970472298791108) (lf 7674692288364302270476) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 1648386740300103782)) (node (node (lf 79724190736521) (lf 7822104113566684741648) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617462112403) (lf 1004384090159480844) (lf 100617462112403) (lf 100617462112403)) (node (lf 729159) (lf 11007164452) (lf 729159) (lf 729159)) (lf 17114783975)) (node (node (lf 1261056275853246472) (lf 7822320290746845429784) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 138001394393267) (lf 14160478256) (lf 138001394393267) (lf 138001394393267)) (node (lf 1728667) (lf 11140464678) (lf 1728667) (lf 1728667)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3318163) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 7379562412976084877352) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512007) (lf 720654015100207116) (lf 13490512007) (lf 13490512007)) (lf 9076870068535266164902)) (node (node (lf 11476885643) (lf 900827139132686376) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350157) (lf 116560715481146) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858300559) (lf 7674692289463813898254) (lf 114912858300559) (lf 114912858300559)) (lf 16040960233)) (node (node (lf 10403094675) (lf 9371702673355143708688) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 122605076348942) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827015) (lf 846774597218435122) (lf 1827015) (lf 1827015)) (lf 2056315)) (node (node (lf 3959660571) (lf 837764092583575580) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977645) (lf 15571083368) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843423) (lf 936842186350526506) (lf 1843423) (lf 1843423)) (lf 3260711))) (node (node (node (lf 10134560903) (lf 3342701) (lf 10134560903) (lf 10134560903)) (node (lf 15503515783) (lf 9371765739143089799212) (lf 15503515783) (lf 15503515783)) (node (lf 114912455598217) (lf 1062937482385784844) (lf 114912455598217) (lf 114912455598217)) (lf 16712016041)) (node (node (lf 11610988677) (lf 927843788759089210) (lf 11610988677) (lf 11610988677)) (node (lf 130304812884109) (lf 9150512912042392404040) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027448465) (lf 8781388850795878055956) (lf 14027448465) (lf 14027448465)) (lf 16846315699)) (node (node (lf 99516071190661) (lf 113259361976336) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573461) (lf 14966587440) (lf 134702322573461) (lf 134702322573461)) (node (lf 5973286937) (lf 7674611236765148987428) (lf 5973286937) (lf 5973286937)) (lf 140204511772894)) (node (node (lf 10551960982613777399830) (lf 900825483422728220) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244511) (lf 129757338239038) (lf 35738356244511) (lf 35738356244511)) (node (lf 106994141370981130044981282) (lf 507952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277107))) (node (node (node (lf 92918464454791) (lf 3506559) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447385737) (lf 9371846808334429126708) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772278987) (lf 8707628891700623392780) (lf 15772278987) (lf 15772278987)) (lf 15772246187)) (node (node (lf 7600770206283894702214) (lf 13826023502) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 26941055115281) (lf 9372062998708729348180) (lf 26941055115281) (lf 26941055115281)) (node (lf 1990867) (lf 103364025614356) (lf 1990867) (lf 1990867)) (lf 1117027414004498612)) (node (node (lf 3691175943) (lf 9371702677753190219800) (lf 3691175943) (lf 3691175943)) (node (lf 11437512780695877238806) (lf 122606552858660) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 680011) (lf 11006361636) (lf 680011) (lf 680011)) (lf 3178765)) (node (node (lf 123708011454623) (lf 94568603549726) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187619047702576) (lf 720657313366704136) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 1099008059235991600) (lf 7852597349) (lf 7852597349)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 123155906297886) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369674949) (lf 6936777487219280986120) (lf 15369674949) (lf 15369674949)) (node (lf 7047274535) (lf 8707746011679214305340) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 1597468) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350187) (lf 123157516910646) (lf 33538393350187) (lf 33538393350187)) (node (lf 1062970471896088716) (lf 9002857861673805905932) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 17114718443)) (node (node (lf 88520417976457) (lf 864770297587531792) (lf 88520417976457) (lf 88520417976457)) (node (lf 133602810945683) (lf 1004396184787566604) (lf 133602810945683) (lf 133602810945683)) (node (lf 778311) (lf 1062939682751217700) (lf 778311) (lf 778311)) (lf 2039929)) (node (node (lf 88520954912905) (lf 116558433779736) (lf 88520954912905) (lf 88520954912905)) (node (lf 846779546229620890) (lf 129757338239024) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9224371956932425629850) (lf 11140579366) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3473761) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 105564391079976) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1646665) (lf 7674485122781442850828) (lf 1646665) (lf 1646665)) (lf 16712016103)) (node (node (lf 15944059559947) (lf 13087637548) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723173) (lf 139650460008506) (lf 59927477723173) (lf 59927477723173)) (node (lf 8191291231262545068174) (lf 738678309751390228) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 130857723298000)) (node (node (lf 1220629) (lf 8264961079325340647440) (lf 1220629) (lf 1220629)) (node (lf 64324987412501) (lf 122606285127700) (lf 64324987412501) (lf 64324987412501)) (node (lf 1630359) (lf 16375873652) (lf 1630359) (lf 1630359)) (lf 17114816755)) (node (node (lf 12550660251) (lf 837768490630152220) (lf 12550660251) (lf 12550660251)) (node (lf 95507501207548606221221916) (lf 16376291444) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1843297) (lf 103365502009386) (lf 1843297) (lf 1843297)) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 113261241024556) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 6936714439023520940044) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1925227)) (node (node (lf 43432789794827) (lf 1116999922857476160) (lf 43432789794827) (lf 43432789794827)) (node (lf 1062952877763674252) (lf 123158724870216) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206729) (lf 765693303735009300) (lf 15101206729) (lf 15101206729)) (lf 66528306045013)) (node (node (lf 810731505810817156) (lf 136349106503696) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 10738098238) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711885013) (lf 846766893926055972) (lf 16711885013) (lf 16711885013)) (lf 8523817025)) (node (node (lf 88521357615247) (lf 12885426204) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956063) (lf 1062977070374420584) (lf 69823350956063) (lf 69823350956063)) (node (lf 1876163) (lf 16375513136) (lf 1876163) (lf 1876163)) (lf 3359031))) (node (node (node (lf 110512261111943) (lf 878288798419763216) (lf 110512261111943) (lf 110512261111943)) (node (lf 127554691580040) (lf 123157382692916) (lf 127554691580040) (lf 127554691580040)) (node (lf 15906463941) (lf 76969975087116) (lf 15906463941) (lf 15906463941)) (lf 1639370194860933164)) (node (node (lf 44531361898509) (lf 15033983072) (lf 44531361898509) (lf 44531361898509)) (node (lf 1369129474381414440) (lf 139653010145376) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 102762974726248130400632900) (lf 130851816718356) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1117027413064843444)) (node (node (lf 12282175639) (lf 9371720692151699734552) (lf 12282175639) (lf 12282175639)) (node (lf 135252212596886) (lf 14161330214) (lf 135252212596886) (lf 135252212596886)) (node (lf 1007643) (lf 134151425392676) (lf 1007643) (lf 1007643)) (lf 3440913)) (node (node (lf 123708011454609) (lf 7084369466302363254814) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953551008) (lf 738678308946083848) (lf 12953551008) (lf 12953551008)) (node (lf 7315693605) (lf 129754318340146) (lf 7315693605) (lf 7315693605)) (lf 3473729))))) (node (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 8265006124671624741008) (lf 9150422816960100646942) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1630403) (lf 738665108900970504) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 114361826410556) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370117) (lf 10939924496) (lf 110511187370117) (lf 110511187370117)) (node (lf 90068884532266470469812234) (lf 9150422830154240180278) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15906611409) (lf 1098955282677366796) (lf 15906611409) (lf 15906611409)) (lf 15906726061)) (node (node (lf 44531361882121) (lf 16643981379) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 14161084424) (lf 1466419) (lf 1466419)) (node (lf 134705007206549) (lf 8560136008302017871892) (lf 134705007206549) (lf 134705007206549)) (lf 8523800631)) (node (node (lf 12282159239) (lf 7084387477402337886232) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 122606955511850) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056413) (lf 8707709969688055742500) (lf 2056413) (lf 2056413)) (lf 3424537))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (node (lf 5302198343) (lf 134149546344456) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 9003074060844199149628) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033517067) (lf 878307491057238046) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964965) (lf 8265006138411358617658) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535523106831) (lf 6936714440123032567822) (lf 44535523106831) (lf 44535523106831)) (lf 1958119)) (node (node (lf 936828446616682632) (lf 6641539514444890226704) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6863008549520194945170) (lf 950362884863918092) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1827033) (lf 1310768) (lf 1827033) (lf 1827033)) (lf 136905641238745)) (node (node (lf 972865490711134356) (lf 10603446300) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1126002723126591642) (lf 14966816828) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101305045) (lf 8560136018197622521894) (lf 15101305045) (lf 15101305045)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3228003) (lf 11074183301) (lf 11074183301)) (node (lf 12282306727) (lf 113260972589096) (lf 12282306727) (lf 12282306727)) (node (lf 48933166948361) (lf 8707529812508821061644) (lf 48933166948361) (lf 48933166948361)) (lf 128108608430249)) (node (node (lf 9887652997285959254020) (lf 900827140072210486) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739125925) (lf 113262583201856) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 738671705970737172) (lf 53331750412361) (lf 53331750412361)) (lf 15839592656)) (node (node (lf 46731190542357) (lf 7379562399781945344016) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716799950764785684) (lf 1044951121959649300) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 5973385289) (lf 747687701318516772) (lf 5973385289) (lf 5973385289)) (lf 1144052310303654074)) (node (node (lf 10478020865789331144716) (lf 864791188308672540) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103916399665325) (lf 1004417078730031164) (lf 103916399665325) (lf 103916399665325)) (node (lf 1013431976714698912) (lf 8560136020396645777450) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 136350985551916) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 91268860657676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7181262891)) (node (node (lf 9731956871) (lf 1144021520621748288) (lf 9731956871) (lf 9731956871)) (node (lf 16040386703) (lf 123159127523406) (lf 16040386703) (lf 16040386703)) (node (lf 1712273) (lf 9932505108) (lf 1712273) (lf 1712273)) (lf 136905641320629)) (node (node (lf 954862087250813060) (lf 900803493189877784) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9002857884217955877012) (lf 1004396186398179364) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885001) (lf 1062939679261065252) (lf 16711885001) (lf 16711885001)) (lf 3227907)) (node (node (lf 999887088878010510) (lf 15033171996) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 11732696719620923932726) (lf 630578717843881992) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1990891) (lf 1062952873400696880) (lf 1990891) (lf 1990891)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 105563719991326) (lf 352291) (lf 352291)) (node (lf 11953940559313576148996) (lf 747672308155727880) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 134153036005436) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261243017) (lf 107212987154460) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167038635) (lf 8265006136212335362102) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832672909) (lf 129751768203276) (lf 14832672909) (lf 14832672909)) (lf 15906676909)) (node (node (lf 10035389073414974177288) (lf 17046683715) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031301390908245950482) (lf 1062972116733624328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406036) (lf 765702107344224292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130743)) (node (node (lf 10330573011789929414664) (lf 7822284261949826400280) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178115550791936065562) (lf 116011093688368) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826971) (lf 8707745998485074772004) (lf 1826971) (lf 1826971)) (lf 3391773))) (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 8264979106917989695528) (lf 125906229469349) (lf 125906229469349)) (node (lf 6912794631) (lf 8560136001704948105224) (lf 6912794631) (lf 6912794631)) (lf 16040911015)) (node (node (lf 13624254603) (lf 10940039198) (lf 13624254603) (lf 13624254603)) (node (lf 33538393350181) (lf 109963645616186) (lf 33538393350181) (lf 33538393350181)) (node (lf 100948774286038799349235726) (lf 103363622961166) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114718443)) (node (node (lf 3422724115) (lf 7084306408210998558736) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 1062965519932293132) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728711) (lf 129753110380592) (lf 1728711) (lf 1728711)) (lf 1121531563521933528)) (node (node (lf 1269787) (lf 1008898681950502940) (lf 1269787) (lf 1269787)) (node (lf 35738222026781) (lf 14161576004) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 846770192460939306) (lf 778319) (lf 778319)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (node (lf 127005875314855) (lf 139649252048936) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485861384) (lf 87970325856268) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136904835899593)) (node (node (lf 95117487743109) (lf 13087719478) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460010125) (lf 9371954901322555981888) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448521) (lf 738671706910261268) (lf 14027448521) (lf 14027448521)) (lf 16443662515)) (node (node (lf 99516071190675) (lf 7822320286348798918672) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460787) (lf 122606553661476) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120967257) (lf 93469494558756) (lf 8120967257) (lf 8120967257)) (lf 115457101795695841518534718)) (node (node (lf 10478164998020038557708) (lf 1008908577555300380) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 103916332548268) (lf 1062965523153518652) (lf 103916332548268) (lf 103916332548268)) (node (lf 942181) (lf 11945787440) (lf 942181) (lf 942181)) (lf 3162419))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 92919941079177) (lf 102266661453876) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695947) (lf 6936741460621285212172) (lf 1695947) (lf 1695947)) (lf 16040943819)) (node (node (lf 10671480971) (lf 1144024269602144328) (lf 10671480971) (lf 10671480971)) (node (lf 15973302414) (lf 123159530176596) (lf 15973302414) (lf 15973302414)) (node (lf 696403) (lf 97866467393556) (lf 696403) (lf 696403)) (lf 136905641074869)) (node (node (lf 3691192343) (lf 7084306412609045069848) (lf 3691192343) (lf 3691192343)) (node (lf 34638307680279) (lf 14966620196) (lf 34638307680279) (lf 34638307680279)) (node (lf 761931) (lf 6936777502612443775012) (lf 761931) (lf 761931)) (lf 3326211)) (node (node (lf 123705863954585) (lf 9150341752166807830558) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592317) (lf 639585917098639368) (lf 4362592317) (lf 4362592317)) (node (lf 1597603) (lf 1062957271447273520) (lf 1597603) (lf 1597603)) (lf 3326269)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 9150512888952648220702) (lf 1400995) (lf 1400995)) (node (lf 13490495621) (lf 9127198728) (lf 13490495621) (lf 13490495621)) (node (lf 15369543845) (lf 130855843250256) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793297612932) (lf 116559171977244) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8633913990596238000266) (lf 9371846809433940754486) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 990906280788394124) (lf 8560136003903971360780) (lf 990906280788394124) (lf 990906280788394124)) (lf 1648378493627318350)) (node (node (lf 88520417992845) (lf 83572547584016) (lf 88520417992845) (lf 88520417992845)) (node (lf 133602945179827) (lf 122606285062156) (lf 133602945179827) (lf 133602945179827)) (node (lf 974937) (lf 846766900637040676) (lf 974937) (lf 974937)) (lf 17114783927)) (node (node (lf 88520954929301) (lf 8265042148516679974936) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916399583387) (lf 14965784624) (lf 103916399583387) (lf 103916399583387)) (node (lf 2056395) (lf 846767993437683750) (lf 2056395) (lf 2056395)) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 7600923341861002149928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503843527) (lf 639588116121894924) (lf 15503843527) (lf 15503843527)) (lf 1908841)) (node (node (lf 13624500363) (lf 11275624488) (lf 13624500363) (lf 13624500363)) (node (lf 59927477755949) (lf 9150593969139103825978) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405666967695) (lf 8560136005003482988558) (lf 131405666967695) (lf 131405666967695)) (lf 16040960209)) (node (node (lf 12013707411) (lf 94567664025616) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299827) (lf 14161133582) (lf 64325524299827) (lf 64325524299827)) (node (lf 2023647) (lf 12617777212) (lf 2023647) (lf 2023647)) (lf 8523833451)) (node (node (lf 3959676955) (lf 954857684640038940) (lf 3959676955) (lf 3959676955)) (node (lf 35738221977629) (lf 15839420524) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 1062942977795948586) (lf 1827023) (lf 1827023)) (lf 3326247))) (node (node (node (lf 11208302727) (lf 3244399) (lf 11208302727) (lf 11208302727)) (node (lf 8486322021408760414342) (lf 102266124582956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595131529) (lf 6272631652368769122316) (lf 128106595131529) (lf 128106595131529)) (lf 15638012073)) (node (node (lf 774698310208405636) (lf 12483584058) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846771849111306380) (lf 113263120072776) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448521) (lf 9002749779680795328532) (lf 14027448521) (lf 14027448521)) (lf 9224480056519836713138)) (node (node (lf 117108257235077) (lf 116557896908816) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 1826976) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120901657) (lf 8707628904894762926116) (lf 8120901657) (lf 8120901657)) (lf 140204511707358)) (node (node (lf 10551960982613777399822) (lf 954868679756480540) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956091) (lf 130856044576830) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892581) (lf 13959299120) (lf 1892581) (lf 1892581)) (lf 3391797))) (node (node (node (lf 110510650499207) (lf 3539327) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919873962120) (lf 113261777895476) (lf 92919873962120) (lf 92919873962120)) (node (lf 15772246155) (lf 9002776796880513089548) (lf 15772246155) (lf 15772246155)) (lf 9224444023324234301610)) (node (node (lf 1187857) (lf 14228414548) (lf 1187857) (lf 1187857)) (node (lf 35737416605713) (lf 139652204838996) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728659) (lf 9932619796) (lf 1728659) (lf 1728659)) (lf 1117027414004367540)) (node (node (lf 10268893331) (lf 7822194189957278826520) (lf 10268893331) (lf 10268893331)) (node (lf 11437512784544503480342) (lf 1004417077119418404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1007699) (lf 114360215797796) (lf 1007699) (lf 1007699)) (lf 3195149)) (node (node (lf 106113677861009) (lf 6862999530218191224862) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953551008) (lf 6051198663690790535176) (lf 12953551008) (lf 12953551008)) (node (lf 7047258181) (lf 103366038880306) (lf 7047258181) (lf 7047258181)) (lf 3375425)))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 9371954882630858309662) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295801989) (lf 103363220307976) (lf 14295801989) (lf 14295801989)) (node (lf 7449927751) (lf 8781532987974186729532) (lf 7449927751) (lf 7449927751))) (node (node (lf 2885787659) (lf 139651063988252) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131661) (lf 9371954895824997842998) (lf 26941055131661) (lf 26941055131661)) (node (lf 1062970472298741900) (lf 8707745985290935238668) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16040943823)) (node (node (lf 114908697043081) (lf 1008885487810871312) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816619585683) (lf 116007872364556) (lf 102816619585683) (lf 102816619585683)) (node (lf 581655) (lf 11141382182) (lf 581655) (lf 581655)) (lf 8121131113)) (node (node (lf 119307817394325) (lf 123155503644696) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126003273486450858) (lf 14161428530) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1810525) (lf 114360350015526) (lf 1810525) (lf 1810525)) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3490145) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 9371810772940340330536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 6272559594774731063308) (lf 44535120453701) (lf 44535120453701)) (lf 15638257865)) (node (node (lf 15944059559941) (lf 12080021539) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403915789) (lf 7600959383852160712768) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297806) (lf 801728704534691860) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 15973843176)) (node (node (lf 15944596496403) (lf 100065222246416) (lf 15944596496403) (lf 15944596496403)) (node (lf 33538661720085) (lf 950349691261059092) (lf 33538661720085) (lf 33538661720085)) (node (lf 2023575) (lf 103364830937148) (lf 2023575) (lf 2023575)) (lf 17114816747)) (node (node (lf 12550627475) (lf 864790088797028380) (lf 12550627475) (lf 12550627475)) (node (lf 11658630518499585720364) (lf 16376389748) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 12986944728738600517712) (lf 129753781469226) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260715))) (node (node (node (lf 13355835527) (lf 3178869) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 8265096202707324796972) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 738667308863750156) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449976939)) (node (node (lf 43432789794823) (lf 12885426211) (lf 43432789794823) (lf 43432789794823)) (node (lf 1062952877763625100) (lf 9371954905720602493000) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712329) (lf 93468420816916) (lf 1712329) (lf 1712329)) (lf 66528305913909)) (node (node (lf 954846693886673028) (lf 9372062961325334003728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 846776247694688404) (lf 14966587454) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564368537) (lf 90164114620452) (lf 14564368537) (lf 14564368537)) (lf 8523620417)) (node (node (lf 88521357582479) (lf 1144019866924613660) (lf 88521357582479) (lf 88521357582479)) (node (lf 34638576148511) (lf 1099008065611399276) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876131) (lf 103358254252080) (lf 1876131) (lf 1876131)) (lf 3408183))) (node (node (node (lf 84122371432581) (lf 878301992559493136) (lf 84122371432581) (lf 84122371432581)) (node (lf 127554691563656) (lf 136351522422836) (lf 127554691563656) (lf 127554691563656)) (node (lf 13624713357) (lf 882782497342357516) (lf 13624713357) (lf 13624713357)) (lf 200118431989804)) (node (node (lf 26939175854089) (lf 1144037461594194016) (lf 26939175854089) (lf 26939175854089)) (node (lf 1369121227708629008) (lf 139654620758136) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 102762089264516544363790356) (lf 134150351650836) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2023543)) (node (node (lf 10671546515) (lf 7084360455804573614104) (lf 10671546515) (lf 10671546515)) (node (lf 1107986125593821334) (lf 1004406082137194534) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608356753915930) (lf 846766894060372004) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3457297)) (node (node (lf 864779649745617040) (lf 9150404802561591132190) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1581216) (lf 87970057420808) (lf 1581216) (lf 1581216)) (node (lf 7852564549) (lf 134152364916786) (lf 7852564549) (lf 7852564549)) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p31687 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe406b418d832a14640c64f658b6a07bc7b24f958b723e527cec57d0ae2072a3fdc7870ff53e6e2778549029a1b7c2d285008a1713c42854ec789e23b1a7ccc6390aa601bc21384c908993e5e20a84989f2b1aac3ab4f938a5a14fc3964f918e1a18f43944f8f8a821ca4329843a9f1b0c4c76b4f8b81d208227adc54b1eb53e260bc85bb03d607840d581a701c2053c7b74f87828e072a287c4f10a1d3e1679081909f07056c0a980269f0316ec0c281bd03d13dfe0da83b1028a072a7bec53d0a760df27bdc46f0b393de63c681cc86f705342d286df1dcd0de61bc853f06f53dde0be855f034d3dd62c3858907413bde2dd8ef69ee716d47b24f0b8b1216047854e59811639627b8c5b51ead3dbe03f8073004d3db60db8f6b86e63da61c587df8fbe3d9e43587e68fbb21bc3ee4f658aca1712357c6af1ec13d8e213882790de209c2914f618e221c542f84f5f8b6a13a42b085c29003200c400481b90ba206a7aec06d03253d6e0a381909eb31c0c71a4f5789da171a7aac3091c79143e0ac850e9ea713d42ce4f51815e009a7a7c4db09813d36387872c9e9716a427185c29e93147c0c74f4780da063a7a2c60b047138e62dd8e389e87153426685be9e8314dc29f8e389e7f1a4417747a390061e8a79ec79d06e61f8643287e09e7720ec3c3c8650f0d3ce63948f378e1a1c242f84f358a461e0c43788269e671aa425d47558b72078c2cd87549e6305bc1ef8f309e1b3c343cc4f318aa216b40db8f1d03a93cbe39f873d0be13cb627a873d0dad1ee627887b89e5713c42d5850e9e5313c4287450b8826142a793c4f10a1520fe420883e9e4b06d41d781ca9e47072c790c78f0f093c7e0d8816d1da6075278ece410321026e2dc86ab0eb1026604c800b01353b8e3248ee29e371b9c37685f09e33051c773c4ef1dcd3c5e189839c9e2b0c4c1d04f138d3a3c4635185f09e1f15ac0d34f0d90de20da785c18503c53c262b58ee09e0f06ec07081e09de3152c2778ef09e0b20fc3ffc8410ffd3c0e3878f018ace194c398486d90de21b277fc6530d8d3bf638781851df70c4c1be4ef9852617c277bc1851c713bd632986c4903f16cc1ea81b703a9203640f886b1019208643288209de70d3c1be487190d621c2778c50103223bbe40f886b0f093bb63a0870b1dd716e43aa4ee9903e21ac3cd4ee78a022084432879103953b9631287529dc71c2c2dc863d0be21cfc34e87529dc305f40d34edf89e21bac33785f09dbb21043d04edb9c9e072a3c7c86b0f1d3b663cc886f0fed3b5e0be871706f93b560d88e2f1da7072c768c79910de1e32767c70b1d9b1bbc765c55d0e593b262a885be844706ec0f14037806e088a763c5ab08261432762c557032518ce31986310a813b0e3a08ec18e2e1d52031c2150c66018a75fc5fd0cf93af614685f09d7702b406b4eb987e20bf23ddc78b0f490c063dd88690f8e0c0275bc6130a121bf242bc7a710d21f1c17f47b38f661d3443088570d293ad62b3872c9d6719ac05682cd052d3ac605a859c9d5f15ac0d44eab84323aaa756c6130de91706294852b0b813aae09b83551ce93aa605182849d4f1d943d24809906a2022752c7af0f493a2e2408e8a9d4710cc2324ea1826e3a7e020815c9d3b189c2f84e9b886a009a736c7a71cda0bf274cc65f0cf53a5e04e80fb01853a562ad85409d27012428481648e671a142f8406380c6095a395c72b0a561cca748c1c1037e009a1c2c20f070a0fb41de4e8f85c61b12746c1bf07413a2e249859c8f9f21844284411880617fc27d8410891b084c0238357047d11f6246847d0b391e2e43387ce8ee71dcc3c54e898b2e126a02fc05f0a813a1e03185409d0b19ec17e8e6d109d3a0e1098043059e08da3bbc7771cdb21a43e34855842639b23b8c77110a91ebe43387ae9d03084c025861704791da63b487b29cff101c02f84b90c5a10ea73ec2fd0f5e219c3e24e7b84261854367823f001e0caa425c6cf0de91fb61f982fc8fab1ec443487ba8ed71dac3ea43bd838a027c15483bd05061d943f647758eca1dd23e8c4050096185c21147b98aba14423b2c8670f7118ee3d888690fa1127e3d78765109618ea24cc49f0b0a126273cc47309351dee41a877a9cef21844034e758d9e0cb2739c2130096185c11d4e7190a21ea643087a88ceb17f40198224816f19d405b82969cdf04dc36783910659211e3b488470ba939b61938329001e176c11f4e6b841e01441224e6990de1e62733c5230f3a21944144e65809e18741224e638d9e181c37945c18b6a17043a985970975204642e88109cc316d42b185c49cbf16d4268846f097939763a287430be1396e71d81e908cf06ec013446188ce14a4230466f8cde19b42ce4e598ad206aa72bc86b103d39562d284ff0392394e41088650f2139462d181c90b7e393e3c7886b107139362db843108de133c25e4e4b85120bba724c4310981391e3a0875689bb16d426e85a90b85391623784949c87064c720c79910de1e0a71fc56b035521d63d0884110e938f60da83b1071506b633a859c834706b429681a2873f0e5c05a8296873b0e7c2cd839c9c7705fc0dc81e89c5f16cc0d88e2e9c7306f40f14e3787a638d618483729c6714ec2958e31811e118a717c3d91c5b05cc0ea40af815602bc2ce4e2b826e0caa714c20b0445) (ReplayFast.packedGroup 6 0x4214846c53f034d422e2cc849aa11301143098422a10f036c0eb50858ad6420e32a8730a103108c307849aa0ff07a483ec0ef01e2009a722c4d31c8941ee78685bea0f302240d150778e161d4a83ac089035541ce29d8752a0e30c8436b446d8a5214f40d4400988da0022731c35f1cc60da2837c53f035541b60bc81aaa0d341a4280506b9f7e41a672b9067907216fa832c3df036e4032831c57b03a53c662ac8f18a0c3015c13c45618ac213a42e44e618b52398279dcf3b2005417e29d84c2a0bb05bc7ad505b87c63f5a82cc16d01b6063c81cc7872071415e29f81e2a0ab19543955017a02e1402829c80f08953d26227844d09f63d22828c5970939413e06c81e8a09b014c049504b8126412600b815ca08f1d0477550459c76009a821c03f00721262820c04101ad40fe23a869f097540f60de81e8a077178c37950398f3a206443550379ec21d4a81ac40b093140ce2398496a06305bc0c9502f884e12ba816c60d0e5d3946238859c830f061c728502b82da06c40e9502986b209fa813c17f004d40962cc84c29f67395c40787870a02063c36c851f1f651bf623784ba8def1bf42ed86f6a047158c2e450218af612ba80fc17f02752036406844aa03b1db4416501b8e2e3baa80cc65708c1405e777818ea02b091c1785013848e0e02808c5a70ab2170a807c04b0c2e08fa801c5a320153ffe18983789fdf14ec3984fe3848e0de27d9d00308993ea629d872e9e8711e42ce4f338b52170a78fc43108b93c662d385c49dbf00ec01f850c9d53061c737c0590a81399620e8f269cb7183430787290a76117272ac0470a2139460c0802690df1b9476f486b8b5e3ffa434c55f1fc503962b580e490cf13247d948658b4a3ea2431c5b31e3d21862d28f18877b083c1de485d8b76396a42dc4ef1ca921662d68e50909f0d0c7f7484989ae3cca422c5ad1e8500de3018036908308347544833869a39ba401c2651cc919d6105867483af16cc0eb430f84220c3a188c21106210c36108830c848b08341224243841a090a142c20f05090a0e1078282850f083c143440f8806103a110c20b044108961058224895f16bc257450189de140227ec4ef09f9076e2d981da83a716cc0e941d98b6607623a7c5b10e9d12ce2d784b2895b16bc25644b18b5e12c210fc20b043d1f6e40187da8f2b21043ca476790c21d9a402c86910091e9e43487a6906321a4427477f90ba1dfa3b7c8650edd20a64328862902b21ac40a47d790d61f5a3fac86f10511f9643787e488db1fd4236482f8fea216a3f9c8590fe5175643385d48fe3219c3f845d5908a1752416c8490ba915fe419857e905720c42bf4829905a15fa40ac82f0afd148e41585228edf20a4291446d902a11b2004c76f00111d9e3b38008a01b05cc0eac5b303a9402e2a885bf8b5a16fa804c01d0659142e2ad85ab0a153b962dc8ee49f8f15ac7e34e4989ae3922111c5bb0445401e0fe8f70882300d42084e75843239d273dc3531cf5391e2dc8e46847f084c11f423d842608f2211c40508451b5e27a86d6873f085c1cf413b89ee04ea11cc213047108ee109823a846f084c11b4257842a095a2e3c5b50b8d17162da85c48b8716d42e1451389e2144a286c4f10a1914462788510897b16dc25e45c98b6a172221dc40708750a5e10b8296897f16dc25f44bb8b6e12ea260c5b70981130e2db84c28ea716e43a947578b721d5a196c21906590cbe10c832e86570864195432784320c9a194c219065138ae10c8e2aa00b05f471f41e78b76079a0f0c5bb03c1078e2dd81e283cb16ec0f247598b721d62796c7111e593ace10b8eb2816f085c05b44dd8ac2137271dc5bb1c75400e31b872a83d316ec0f45001886615027ffc1d30af612ba7fec16f1d9315442d681931e763b227fdc46f09353fe632987289fef00e40484ff589c2117a772c7151dc93fce313865a9fe316dc21885409fdf0d146b94fed8e163fae39687311fd31b947714fe79ece1e6a7f2c70b01353f8e0d381ab02a23dba783c5bb1e0d3f862288540900f06141be47cf8cfa1f3c4034fdf8db21caa7a5c5b51e953f760be81a881cb1c2c39687310dce3b8a070c0e101ca009a7edc1791c713f66791818c9eef05647bb4fd78b6605b40ea4fd58b4a051c7924fd3898e3ec27a2c2131e893f463c38192901f219440744ff89de051c7928e5309fd1ffe0388fcc8ff70fd43fd81928f431e843ff83f49f9f090434882ea8f2f200c3cb4fcd8b4a051c0c68f211e491e663cc886f05f21fdc1fa4e498d5a39227e5c6370d891f4e43087d29f931e44438c78703191f9e43887e69f8f1c3c3984fc58e720f847aa4fc383d605e42dd80e902560784039807f0372119a7abc5b503e63d5a7d9c06f1f653d3e2dc86a90ea614ec0768f4e9d8316ec7604e498b7639227e0c0d1004d39260798e489f7f13bc27f4fbd828a169436f8ef09f7713b40ff4fb98b4a3ede0a38ef0822701bc0894fb58f1e1fe27d9cf990222203c432877c9f63109c2264ee78b4a3b9a7d7c56b0e593eb610983609f571cc431485409f5305347734fa78e161cb27d0c14d039520d61b08fa106c51db600488350ed93e9630285f09f4705b40c84e2d8b660f947164ec38b723b0a7d0c04704753cce2188f3290472104411478190061e0240bc86f102d3e7e0388c20832b)) (q (ReplayFast.packedGroup 6 0x1b7c3ed4c4d989a0a8c62551a9808608da87cd0f90f35469e83d81d2815f02bc82051a59c9e0732833c78f20cd1f6e7cd814d104a1f6c1a44d4784ca351a8d1c16f1f0b15447c251a1803a05928cfc5a3028a3f628cec0af08ce035a8cdcdff19de0d146b651998a920dea8cbc6110471073e0208164838f071c2b981cea32b12c42b7c56f0b7d464e3ab87590e2a3cba889c6572225464636384b70d7d463e0238512a31b011c025850ca3171aa426d86c4997f104c65f50c789a6431a8c4c4c720050846106821106e9461e32086a70d8946163cf881b0f3a16cc06d84270ede460e2ba84aea303109c3b7517f8c1a1bd28bec5590b4e45de79391771e5145ee0de8200a2f33ca4793813722ef01240ae517589d6195c23251738c8245c61258634a2df1aac3ac87570a561c542c3850d1e52184c797516d898212fc29e859903d13b1e2ad8ec688cf0104022850c81c34584070916103ce07940c18466a2d73d843ac40e781c6039c0135169810201d401351218086448279dcf3b1eb5431e354846f0d8a12ec320864d0a76431a357ceeb0d5e1d5a892c4cd2249459e26b86a90d89459632b86c4a27b06f40f24d138566354a65fc08d227932f665f8cbd06720cd468b4cbf997e34d419f8d12a2c73f9c1c55161837205fc0f1515f866e0dca80fc1b9203d3bc60a28ef0a2bb1a3436347d99f3605341d883090fb13e160a285a319873e147bf47e399861f8c832515b85120e728acc5970ead455e0df832a9de31694778511982de4462813c183204d455607481e49ee316a47b85153828e152c0d88f1c9ed30c241ef8f69198545462a485531329453e07481e6a29b45242e2914b8a5614b43aa51498b12161c82b8eea9ec716bc7b151478d561afa88ac5a922293ede2d2816f1f6d45160d88fd6a287155c0369030a28303cc0f24cc382e645023f1cedd0fc532f66618333197945061ef8f589e3b05cc78e900ca0b3109c82c513f8a021f663ec83469b73321c1528db8a27b195c2758460a2771c0c3808aa2a2732af43ad8ab8a26744cc89d91391b5e0aec635513b85360ac41578c6ea2730a8c1528c7aa26744cc6ae8c5905523532899d13318ae0ad46a8513785360acc1578dc8a26b0a8c1538de6a2670a7c14e8c5ca2630a6c1588c76a25f04cc0c4512d9bd6321c1548db8a257011c894c615047d449e0b68f1d1fad44960368ec8a0b301b482c46278c52189c2a051238b4214024cbc5450a96151c4cb51218c220b4c11f40eb81d607820c8c16f0321447e57f83e51441447636f893aa23725843ad8958a23305b44ff511789b2171a411c28907450a3e14785f08fb3208c3ec511589c6171a651c6df133930d60b787df86120f843838fc50fbe0dca5f6cc3517da041465151138862135c232497992f22982888c145032125e64bc897aa21f0f0c1898f74a1f31e3c0e6497994b225e40fa81fd21f226e2886c74f0d221afa882c16d14be1e743c38f5aa2073c8c0c750f9a20a442c4fa8a590a96440c0b681b114b2152c0a3893714ce1b7c528910d1fae1e743c3818f00da43e2886c3e321da295a885c5631e9544168828a6922131c5c04d510593ea4414529905d0f0639a48328a56a20b436453450db9e1a43420b3c06b031905860b3800f02c13ece03881b51fb13cc673490aa92f326e452c8f3112f625e4531910514a6436c53181470b4a1c3c7808a5b1f6624dc0f891089f6701b442284cd1f6544260a385a513ea06c40b6910307f21b641d4872b039619543c88a250f0e01c40c7510594c616c438390db02de051c2d28f5b09de1e0c3c28787104e395c41d84251f7e16fc20584c5087e296c86bc5670ca61172798c97b12f226e42d281471e62298c45d88bd14d21c5c7618eeb0eb2295c2c385970e7a1aa478981b514ba44142df84c5098e296c20a90d6a20b169441c878f1cae07247df80bb08161a2424e50d78d121252798c9b9028e25e42d284ef14b244145318a6714d2294c2d6870320ba16e40b787830f0a1e1c4138e5710763efc2df843f14b63cc44fa81f121ae24da798cf31220f436452b51059fca29a2881c1b121de2182880c4e7024d43fe19083130df543f62b18f4ca1f71fd43c64ee983aa3ba428050f989ba296a87bc04301ad43d60598026a1e703cc26150f187863e04189837905c20e72877c3a907f143b61e183f8a1d7134c3614fb390723ecc41d50e98fba1e0a873c6ad21cb134c25f50e39e261d4a870c4090b39437e0338460a1bb298c53490db8eb6299a86cc6ab1c8d435e2658a5d08de212286ac06f0221434e05d840b092d43462d085bea19f1aa425d46518ca21caa866c6b30eb1432e77587591f4e1cc439f873d2193189430385f0a18f3cbc3a950c58a5a14ac77d50c3808608fa860c24704f142fe1248276a17b183485dc6690be142e6123827ca16f01ac764482d905a202420746b18e2e1ac482d506381b6418c25846598cb21cc285ac293074542ce06d81d2a0b73cbc7754a5f836e416a4bcc97912ee154452f49798a9615144bc50b180d63ff2857c7030e4542b62b28f4aa15706c471650a983620752853c43b0a8142962f186f4a14711cc24e50a18d9a1bd284fc17b0129427605480d6a1371d043a9509982fa06aa84bc431097542560d881caa12701e40bd8eaea1231aa43a9508f8ad6) (ReplayFast.packedGroup 6 0x276e488875b11f927662c6858b23cd26964ec89db0eb6277a164c2c9175917962f28255004d264e3158256930f015c02982ec8593000c2c7858d1046000c16485bb141e261c1f18aa8930f16e45694003800614dc2dc85390b02149c1e483c7175a2aac5998bb506fa0d3c1a68f29034e25ac4c389df15962f744c9496b8b7626945068bdd12d5261e1f189cd154a261c5eec14716792ed6555858b0a6e16d429c85bb0b02149c5da4b339556162c29b85b50a7216ec2c0852716662ed6101837d06960d3c1a68bb51e5206a48e38d4704092cce1f88b54960b036c5994aab8b7216ec5828bdd12ea28465558a1097bb2c142dc85bb13fa2a4c541c3e315052c3e3968b0e971318ac5bfc05704ad2ce63308284966b203c7d84b3193d227ac3ad89e6964b446c4ae430d861a1f4c4284b0f8b7216d45878bdd15fe1d7c57c4b0f8b7216d45698acd0eb62b42581caa1153a1d6c5514a338b1e163478a4a0596e62e4412d8b7e917300ec04a4875805a071458147ed949a1d6c52442d581660b5217dc8750e9d00ce0e289b08007000c01983f885ab16dc2dd82e104ee046c8f240038066000c1648a3300050b265988b8c800728f43f688b90066000c05d8299066216d42dd82d705120a2c16489af0406086429c8527011206a413b813702aa091c124832f0bd6009a164c5b70b762d3c5aa91e30f4e1f1c17d80f7020a0b248f282d48fdb1fb451e87ed0b6a2b343f685b915a61fb43ad8ad10a6e149c84147ed8066163c2c68a0507421fb4582c5bb160a27ee1ee83db07ae27ea582c5b90b762c1454583d514052c162dc85bb07a60f645054a3380661fb63f68b96940b14dc29c837c935f16d42dd8204917328144d78227042600cc00180bb0b1e163458283a506a20c645ab858f0b1616d429c85bb0a4e080c102818b035203dc08d80b9146622e2582c289135d2c0e3bd80c2940b26bc019858f0b1a28141a982890749281611385b51472149c2dc8a3f0a6e28124d7c227135e28f2502c75b0e5a28ea4d7c033044e28144d783af174d28ce2da89b38ebe29224d7c5b90b6a26bc3af89b2940b089c2dc85b5145e1d7c519497587ca0f84502403380660f24113835923de28f429385370ec21cb452648b98b7214e4293893512ea22e47b781a880672dbc0198b8c9603013c7424aab87be2aaa16ac5b50b7603dc1028b02859316d42dd80f701f60814599422181760a0416d403386620a6400191e30f4e1f1c1e48eb90532478c3d387c71d7d000e14c8331164a000c1e48b8916020b54164833100661e9c3e385b50b762c1411082ff01ee08145a84221866200cc3d2876504420b345844221966a2ce2019c20b006e087c11080330bf218045874b35a3d219845dc4b05960a2e745c082cd0bfa198459a82211d4e47a2580c29916422c043d387c717c147a6051828497132e245908b89164a0a6400182d505922e745c086610bfa0cc401491d7043d2e261988b25053200a410f87a70f8e000c1e48b891d7f16d42dd82ff01ee08145af4b89866200a410f87a70f8e3afc2da85bb01ee2e2275fc3f105f52f8614c82ff0b6a16ec07b8205162d2f762dc85b50eba2c563b08afc8fdb0fcc5e142cd8b6e16ec0548b1480070a645928b8d0fda0cc400182cd17b92c3e2fe8b0e97bb0a645928b8d0fda0cc400182fd0b6a16ec1f58b89840a2d5a598c3ed174d2cb632f8ebe965719941424b15822a4792166c0f705fd000e10582990f921f143d48765006e087c1108003005200cc2e685f90c0217f458782cd050a12445c44b0f961e2f723f6cb8d164a0a643f64b01843e2c0411047ed96520cc45f08b010fda087a580c601166217e45968603165600a40198b0123d22c525f0cb29066208843f6c7a70f8e1fb25edc0511d092d2e02b80268cf7197433d4b0f961e2d2c5f08bdb23d314248e34e7d8ed20912121ce7d04853a163108244964b2c945b745cb8b9617447424b25a3d22c928f8c1a9040547ae41b90d0a3d30b3c11391e923d647ba8f6d1ed0e6147be2da8a48a3db1cb431e8f1aa3d71d7c1fc8a3ca38b1bbc8e251e98b72293a868c54521a1479e3508676a3cb014c07a51e3805e087a5dacbb5171a09a45b751e18ad61cc28efc26904d6305a8eec5670ad6025a8edc199225d47660148e28a3af39c433e477785fe1ddc06251d58b96174433e51d3a3a633bc19f8d6ca3a70cd41998ccaa3a3109c26384aea2ab07c48aa51cf81e63e028e6c53f1dd5472e367832a9bf733e46bb83391bf51a966bd83391bf910de3528437097547262d5846f09a61a2420e8494a38f115c304803f084547162b581591e5540b6302902c816304d40588026a387136c3604f0d8a2a147c2df8f0d03a9470638186390e4506962af807f02ae06928dfcc7b1aba0afc6f34d47823a048c24b4c97858e465a641cd79184a09746d04c0f8022007c06b4c05981e09a4131826d1809303e641826b04be303a641cd47180d31866308d85192e0ac46f24c61a37e320c1578c60a37f0aec15a8d64a37b00ec04b51bb86d204dc19751b98016005c0af4e1b84be098c6ae4ddf9bbe386c6c682b71afd386e15782b31c35377e6af8ded057a377a8dbc03d236b184411d50698a8a41a28d9c781108546c60f681e2a1b7151486d51af876221928d6c4d10b8546ae30a82388fb7))) (q (q (ReplayFast.packedGroup 6 0x1aac1764a9f87ba0f6454f523f86d21834727523d849209ea78ec16d1e3a403419a8f3ca477023423252398bbe17b437a523780e2064a91ac043241142962eb90a4a467383c19f8d7ca3a7474c6b98df7067233d2918c63304ad25c61c083790e260cb248ac97100de2452917c047047948b6023920aa37746ec1b0522b8c0a09fa914c13706591c6e36586f50bae1c6a913c66b052d4896109821705ad488e293850ca443089c16f521f8c2208f290ec52b0a5a0df290dc6cd0e8d48662ec85e70de9485e029809083030de41c08181065948560b690b28d4b1a9467d52138e2e1d62908c5270b39483e12382e8a41b18343078512886b10d423251138ab6444a905c611047d482630a823ca06f1aa481b4a2f80d628ba903c6ad01da12fa8b3c28905d540de10591670b2e11d43259036a0c3418413f520595c6297c55752039946260285cc6572171480611882dea0c3418404951ff844e43028f7c4d723dd2a2e02b80949417084c1af4a0387b20f5454549fb93f6280c5054ec587aa05b47538e411d8947f6320864d1e5d47ee6b391351b6d47e653886df159147de1138276990f0a5c2ec823e819f101c279854081930324067802682770c6409d4c41990e13ec62051f58bb2178432d413b82ee04ea6b0cde11ac20af46f7508d8a5642328f9c17b00c937ae10c821506fd33a66f08deb09f633a28f8c43500c9280e1ea8a029133014c01c8094912f225c44c8026a3df1ab484b48a586d20d7c367832e9147228c4528026a3d322bc458802693970f5c1e989caa3cf06140f344c181da1acc2604a0387a60f5c5014f69836e3da2888c16f2221396e3028e5a8bcb08542f2497587b625d28f2c3c907f141a62d09068a26b0a6c89a51db8aae40c284ac5a3212933be2dc8ceea35b16a48d651b182f246c28a8c05523b545362ab9150a25707c48a74849830a078a105c5b9109100de105803690670864419481d829215442d08501103a39a47eb506b8a8a16848354ee982f23ba2473c55911cd436e0fa914ca1af0d748955087860e0e3c14082dd06960b6a4d7c313045e08b44d74f1f83f63c62774c1ed1c713a5638a87111e5e3c4c3ab4e8589e23a52256c4c7084e12b2727c36906be1b3c3794e3183d605e40d58f071edd351e4728761121133be27984070ad61c2c2a04c839a720fb46934c0589ce125a5e9c5590b4e3c9a5e1c3c908012e7638591e0973310142f585dd0abe143479381590de92e5e6028c82970f195413e4b8596f636fc1598dac96f70a6c1538dda96ef15a420284070cae38c2555c5a515552c5e38b8b1696eb0f8c8434b6589b62d825b1cc79191e0a846364b618812101c8674b5f880a101c86b4b5b8b4246948684b55836a21825a8c55d0a192cf62b584f3080e1c3c58bc17d0a812c3e1d881b503952c2e8018e4f1efd2b2e86d81d4955705340d88ee8951b20e44224a37876e28da51fc14919dd28ee0c28380946f05342d28ed4946715ac7d349af86f209341278e911cba0e824b5c4d71e3d239e2d3850c90c3152c430466d8c4a19b42f848db8c1a0da2401cb0b172114d61fc8080840f2f4c10382af057a2e72103cb6b056e2dea040cbb5000629644b58b2901022c3c401811d161102060018bb514b225ac2da85bb01020814401408180062ed452c896b1652081c04085b5147216dc51b85b9147e14d429388db11ce131c51a8b51011611943ad86531475236e0018bb514b225ac59481211005081e0018bb514b225ac59488db17222dac15182bd1702081c5ce48db80062ed452c896b1652236c5b9829d056e2d9c1038b7a91b7000c5da8a5912d62ca4157829b17a62e14103ca331d6502060018bb514b225ac4018003176a29644b588db0102081c74285390a4e26bc0d542078b6a16ec103880291b72aac5464081976a000c52c896b01022cf456582190632032c0138b1704fe195446d4b518b6a16ec5a840818b6a14e42dd8527008202040d48b518406200a59ec96b00ea42fa58bc11d10052c3e4b58003176a29644d78802951b2dd45e182af172d239e5cc8b7691b716e42da88da91bb1a9c35085f091b7239c46d875b11b925ae8f2896b151a3a146a34acb80062ed45c38a58951b0d7429b8527161d25ae0018bb514b22c5c4b58351170d25ae5aa8003176a29645ad82b716c62c5c2488b610b02149c286896b06a62e1a4b5cbb50a4e14e40d3896b167a000c52c8b5516b60a745a88b17056e2d8c75985b906c62d9418984fb16be2b2c1f28a8c970f163c2c683a10a6e14e41be8aab172e2e1c5e151e580062ed452c91e50476010c023803d1a8e2c5e5aa8b5b056a2c5a8f2c5370a4e185458747ed8fda293a5a7c6770be1200e5aa8b5b055e2d3a106c20d10051eee3dd8310978f015c0484b9997320abc5e34bd397a62e441598b72a36b010c8da4b87856e0a745c351e38c162f56021823a970f2f547598b86a2372e3415c8bb89e2b1b241884b299e2a2c8459482af16353c5678a8b6b056a2dca78ac2b105762e4275fca630ebe29a2753c1b71fad3a162da85bb040a02241014be18c162f826a3c5b50a7216ec29391f097c309d45eec03d04752e261398b88976b2eb41f88b8c96172c2c1338b72966718bc12b4b09971a2dbc1338b08954b116404a4a0da2722aea164c75b1441000e00183f90591) (ReplayFast.packedGroup 6 0x3a6c013807b08bd4d3609e9122a69706e40f0503383f63dca20dc08b0ad216ac2098ec709c2106c22f81511d36032c819509f834e427c0d1534986aa38aa9a3c6070e4a1bd29a2c1f707fd49660fb808b24b1224e109821504ed2246449889107be223a9a1c1b110b1469e0d8854f0b46469a833c54f0b46419c84a5341878a100298ed31d1a294cfe0de90471c8e14fc17281e8a52f10ac94b40b18eaa14ac0d581a700a600ec058533d807a08f6305823ca67707b41ff5339a0f202242468276a66f13dc2788164a66b1d6c54053338d9e0ca2998c6ad05dd48be1ae922ea5c717dc106840f100a1ec28dfc105180126be7cd814d104a1e5c0e3450fa37e4b8a14ac55f0a1d09364d78313073a0de41af8361049e09347c186f10dd20a542f8532f8ce60a5a6ffcdff1c1e0ccc6be532d898a2b2a995c55f0b563ab2994c75b14f94c9e37d8b510de94c961a582c307224c3c196801d190d4c8e01681c5018501460288244a643356c6bc82631a914c7e665833d1af946fe98f91bf055e0ac464c51bfa63e321415d91bea63f0af415f82b318f54b8e98f92e318b20b048df52e3856e4b8a98fcd6718c60ad46c3531d9a4e09a469d531b8c66429a98cc70706ed4c5e46e86bea62b05144315313826a057228dc4f109ea1bea254c51b09522052988c6ad08dd076641b81d8a61f003c006839105860a5c2f3832ca61b1124207530b858e482a984ccf519fe0d0466551af836a46ba8e0c4ed20453e267c481b91c6146563859084a1ab051c8935097828e218a327c17d0e1e37aa321c64f0c863cba2b9cac90ebe2bda0ecc1d903ae14642b95063902e39a484b481b869e1bea3cfc2f921a914563cf9195103614542594e6581b639a440b87590d22418a501c6eb0aba39924fdca0313f546762a991c09cb7159c72d51238a8a448a838c71320e1226608a88989f1f3e447c74f498aaa3d224d7c213135d4616278919ca0bf13248c250178a96405a786cf950d56026c39f86c30d123d825bad05f0eb115be1f181b701b6132c5ba8f0d0add4c1e36284830d7d4bf62a684cd01b64bf2982c6a11e354c0e238867686a70d4c980c6cf0df53fbe2948feea3d7132c97b91eaa5ff1d0483b52fd884e15ba97dc6490e5d4be68e3803f0846184c39752f78996147a97ac68d25e7137c24d44338c8610cc22e52f1898e2b92977c14920d14bb6561875f15c54bae56892e98ebe2bfa973c6890d8d21ae26580db0a9a211421388370ade205c43552e58c2a1bea971c2b918b929063868730926324c40368a40a5c3182c96fc047047d4b76125827ca5b7183437d52d985120b72656c65504fd30f661e810519594b5e27b84f506554b56359846e9f2f13847cb45d58baa1b82969c63d0be102e614880b8a5a31e0c0c952cf80d6064a966c55d1e554b2e3298460a043039c0934ffd80e23ff228fc8171cd2036c0ec81d70a3e4082964c6090d814b1632592c4a58f153c7d152c58c7e17c2870c4f321c14b0e346849aa583067413e4abf89962afa37cc4f50df118e631c806f1f3211345638a0b884a433a26ac219141512fe13a86c688df03b426a846f097d4afe23784d309354af617b82f914494aee225806703511bf635686fca1cb11bc872524989e216dc23784d3086e49227bdc5b71ef54ae620f850ca3df11bc8f74e458b6e11bc26984371c8a1a243418f52a1cf11bc87352b7a3fa1a2435f52b58eb6268a959c24b04f14ac624584810975425e06d9063a0c6147c25944cf88de133c84b52af80ce3f722b7c79f1cd2206c41b856f095d49268e492488863134c23784370b6e10c481f8f530d1210547224f538be239747a945738ae616fa956d213151146563cf8e69103620dc8ca44a189422052867c46f09a6433a955c94509962aca954c46f04154a9e26d90cea54b048436352a3907a3ec28f9c25123e53d46299817b1ea14a8634882eca53f3cb4789506f8a5641ba94ec3b314b14a6e0a385009f7b05b47de52998022008c0ae515387ca454a94bc42d20394a5613e82770c9a08fa949c82f0f6d4a4602382368277053c09d528f860e3cf220dc56902ae106a501c3dd14054a3627386c2a5170c4c2e0528983620514893528784c22c0240fce69103d4a1610c8217073949662709258907b204441e52838d1a0b7a940c2ef24ff017412b527d8c1e1834793527b8082057a93ccf211f4549de05d8067025949d6044812c887f10fc413439f8cd60e7a939c67916c60ab415c8dac9c8705b472181d2a4e3138420984969fcf3f9c1c6526f80a6009a936c4e7025949ae7da81cca4d305b40b98984827706fc09d5081a102125a2eac5d510bd499e2738498a4cb1bc420e8512a4c7139c0945261860e0d9292fc5f90449173e18885cf0449456e3c79073818207322e0c3c722b5106e20d8edf08ce463402644d98b821aa426c85850b0e41cc25d525d8826156c74d807708bd496e2098460a4b3034c0965257883a2f4a829d053107549562f8868308e20a4c33b50a18dee165c2c390a1083a183424a5253876e2742433c2f910cd3ab62868ead1e51494627586c6a49f0a2416d4a8387ca2a0a926ca7d0dbe2bba925c4d92021492672e859ca48f14c43a9511784660b6274dc4071d353ffe1238ffe8b831aa426c91170b82170a922c7170ea5490e32b86c0a483)) (q (ReplayFast.packedGroup 6 0x24da505d10702e6151427785ad07be06dc8328acb0f3a132c3b78a0b14b938ae1f583ff268a25e2709c4f91c2643b452986d9117622f452b8e2b0c1a181c7a089f5016225ec7db89b89e8305cc1ef81b70d564cb435e4e2b89f23f9437986cd1f29384e7f286f6975325e41ff4443a212384c52c8a631372168c53088bb117a294c22189f501622ea44bd8ecf02de299c04d852b1d2a1bc47158d3b03e224dc8928a5b08323c9c2c38f949c5718243268f27144a45249e781f1126d384e53088bb117a4f0c385855d1fd52ea65288a531372168c45d88bd016225ec9ed8787234620ec52b8741208e3d0499f81bd0e2207c41d389371c56384a221ca5314c222ec45e8443175205648b74e13908a3b1c52d4ba994c2294c221855f117622f45288fed14ce1f8c8834443a20e298c4bd8551137205cc2d18a61117622f42d683df20ca1e6c3ce8e690f1e20a43c387e1106e3dfc8018a51098a3b3c533870323b60ddc7e58ba91baa38543b782610e3e110c5128e130cae296a7e5c6d90de21ba43918f131f954fde0b793f59faa4fce7908f5aa7e31c44194507583ee41d29f7c69d0ced4b9e32592e6a7db14349f5c6ef02b94fa600d80250312033a9f3c55d0e614f9638585670c861cc29f1c4e70d894f866d082691b294f7e0e988370a3216fa9eec70b201a4782865c70b21953b661fa8ed91c5d169e2b08f5f0b4e25e286ac1b10a96435278ec3e50e0e05bc39c83091e394f6e2a89110a7b315440b792cea49316ac92450579f2a026c2cd9056a7af3b7483241e583ce079429f859b1dd543860108025038643829eac3b106f54f4e7e281b507621fac3ca8fa0a7a3178c32d53cf8b4605bc2a892cf0f0e20ec80188450996296c9548a5ca79b01ac7ec53cb8b4605140da83b11fb1390e0db8e42a793138c80853c794d21d7453350978b4a425a893c70702e60f641d587391edb0c247b64f1d836e3c727ddc1b1224d3c6678c8fbb20214f162d793549e0b0fd478290d0a787298c3b08a668a2f145c7b553c18dca3c4a9acc14526b13c7678e8f6aa77f400c26286c2a77b010c9d9835701ae122400e816502ba4eee2af8f26a773137c22e518f8b56463a2fbc02b0bed4ede04993b5802a035a78ac12f1e29127e30e849e9a1f4ed468782bb1a494ed615482a51a2d34f62f386fa9a7734f438f8d3a8a0712341ac93b30df64c9c281918ca7670d648944e3f811238fa9d8d07d10b94ebe7398510a75b07cc77b46598ace1c3c32c53ab9e0222e28c7c04b231d2126424859b1d814ea607491e6a74f082410293a582f240f29d1c5a5028e0f541d78862a74301b4264810e8f430f543d09064a73f109c26484b2a73b46cc3cf539b8ca63f7a9ccc1471f7d4e5e07480e108ce3b7c0925395837a16729c9c13d271d4e462d2929aa2b305147e481c696eb45645ba538f8dde4b329c6c5a5028e072287dc5b10b4a13bc0da8fd50e7243ea7c1cf831e514e2e73490a88b9315ac7c441f983f21722089c2f50225021604281a8a7131bbc14a538780ce3aba9c2c3c307f5432e2b590caa4e302240d4525d81d244f220dc1771e1d04d69c285990b1213847639271083604d498980cb24ba3e0a9c2c5990b12138420b80d1092d4e0e2b384649b3b35d46ce825b1ba948be30a922ea61b086410a83788bef17dc9864e6b837a1d041d148418f5e1d9473585d11081127e24f8244a70316ac2098494a6ff403435e537d81e61d4c2cb859b098614f40f4537b8e1e15ac7e3872d0c0e4c02758c0b70cd63ac414b537981f2063a543c3d907aa2a1a9bbd37113f14dd610c8217074d4dce0bc81e083b71c0c0b983df0aa6036c0db905f03b54dc651086df14354dbe62780f917fd2c5e2dc8b169cdf05ec737536d855a353288ec95d223a255a8fcd1f915a14dae10a821705d93d460bb8f50a6d31aa483b53678e1e42129b2c70f1d9944d62778fd50f2e148a6a8cd51226e44d46d74d519aba361c1508d50a6c7152c0d8814d224d43e685580c121f14c268558ed11f4148ce007832e909f4c24427923286830d046b65361866e37fa9afcd73067637da9aed1e10c0e28ca9adc17d03520e04039808b2635207e28c881f0f193e862d28fa0a6b30edc2d18ed4a6af1ae48065355884e155c29187731d354d4e387837ca53b3c24802803b02c943a6387817d06fa15ac7a68fc70c0e43fa058c1ed02f246c405881e69c6f1f8471b4f599eb243a488850539ca217c277dc70f1df54036771873d20ed330e0a28cc28edb1db43e04f8b8f424032700c6890be1362e2a68427098e414c2df4d718c0a1caa6b7c2330d1e0b6c6a3c0cd01aa009a690c18519e7078c7c581e8905b100c4164b4f990634da4cac3af25391eee38587588ba717342e987bb0449253e2488512926313cc27a85910b262d3a48ac915126201c4035894e922b24544ca47d38c12108a2e4c5650b91173e3de87a90fa6173a678c68d09313326031825700c21502562cd4711f9115e22b8f5c95832b042648ac4867f00540068094866b34a412d8d2086670cd419f8cf106820ccc679433599920cd46c5833d1add0cd619a83431ae133266648ccd066e335a678c33f19e20cec685433f868a0cfc19c8e00a56b4ad44d0430f8d920c3a9a8c00d051608ea9a7c59b03d13d76304865a9d3715547ae407b8ad2) (q (ReplayFast.packedGroup 6 0x442c47e50758ad6421429f9074a53723f42d1889ca51f06dc0da888e998707d41ff40cfa216033c47e493783de24da067ccc31162033c1ea81b70ebe470494d928f12214a6e565816919de2442947ccef02d21c2c1ea84051dd623e42c38b51113a04f41d788ba819f033c4464cc38ebe2444067888d17a705e467740cfa21623f45e98cc3113a05a43af80cf1faa1e3c41c90d1238323d426384c516be23b2067c5bb12221c2c067855d11f1330e44e91c1221623f42a8875f0b46244466188f90e163b344615261880a004c012855d0b564fb47934bd3831622c49308bd3113a4e8c47c526187aa05b447e889d075e4e8c2d188bb11f24c5409e938f1185492e2758b5ea3834fd444e4bd3880a004c01288e727d62f4a8c6c1b11e463e8a883c2f31ba543762ae870f019d169e37785a6a17b157c28645a78abe169a6bed19b19fe0ce46be507384ea4cf27e9c70f0b7606140674c7d8a9a3f4a638cc7105620a946d84c7198fa0a6c638469b876641ca34cc1cd021e06bc82745d18d32174434d504b8b462c2a58acb1525d62bea81cd279038d2c5658a8ad2a063463411e47338d161cca7d6c04706ae08da1a9c61506a5321e161834b0722321a7b9c1591d8d2f9607d8be49d0f31e462d829b18d920d67d688349c6b1a343614a63981609846a54a618caa1b1a52ec0f321cd17569c893990bfe175252dc599092929460c28cf30b36406a4ddc71727ca3baa409c16f1c691c7e389832106f9169e0ac851087f705e40f58e3883f7294438e8e87278e296438f83fb14b6169c0fd85608e3f294438e8e8707f61c7c4dd881303164f1c52e924b12f126ee88a83fa92fb13b40fc481394a23a1c1fd8a6112fa16a43ae84e314c51c7e1fd93c914a23a1c1fd8a610e3e204c4dd4a61a15a0fea49bc5a91ee51c7e5288e8707f61c7c4be88138eba25e488a471f94c21c7c036893712f2204a49bca510e3a3a1c9e3471f94a21c74743871f0992204c9e389788e3f1c7c528481387f63dc449b471f828e16942a988131f621c7c0c68eef2535204e4098773031920362d28555101a4e62814c1f32381299e0c2870f202529465288a66a02f05247d14f478e1e420a7a0c5551e8d3cc629587589de7036c264842702da3afe81c8e9a9d0f1aac3ac852b1e960fea6ccc5a9206529a68c6912894c70fec80889790b8d295e10a821304f1294e2d28f8694a3442c1fd49f59d0e4c6a4dcc1b110c122ee0d890951da207523f3c7070e723f143f3874e91731c247d741ad835a0e9a1fdc3fb14c512d66a483391b31110e367934887f7110c75f8a5907f643742b58a6914a2295c52d8e131de612d48f08fc70a7e294c12b8057137112d645c8ef30ad6384c52d88bb117a12d45298257171205ec4dcc1ab03ee26e449b85a313e912d635c86bb0c9215ac709817d0e1e3d34128837d07f21b3c1a785f10a360f3c72e839105de276433b84b526353bce45c8a5b09ce24dc1ff89b90b4627d4529817d0e1e0e020ecc0db25fa4bdc0ec48b991723d02709c70d0c7a1cc25d4c359235522e652d8a250ad6133403788b90e563d345d48a251b3e2e2461148b9917622f445c91e112f71c34384897a9173289452d806f099a03dc32487251752308c6cf8b8904a205f445c809506fa0fe401f86cf069e1bec2d593269b3f375c6cf825b1aed2ea65f08c2294af22ec45e844321ba3c04329870d0e121cac26f897a94a322ec45e844321ba0fec84290550caa1c34384897b09be0fec22190dd0ad63afc52c90850a7e41d449b870f14a629a452d83ff13ea168c4dc49f583da21144dc89f51e6220da4bdc6c7217a1b121fdc44314c625ec75f8a5921ba2ea45348a5107f6294c52b89f507fe05bc52c897903e21bbc4dc89370e56168c329912514b5295e1fd8a530e0e05bc45d8a5907ca295c20089790dde1cac82a89b90c9242ac947883494af0f941d483c31372295c2d181b12156425c43187390f36298409e8f670aba1bbc288838b20aa39cc93043fb8aa229643878f031d9a296c53089790b420fec77989f51c26405a779c06700e2289482a8655205210021fdc70f1d9a25e452c818507f63bcc883501782da405c0c786d90f063d3473490c514be295a7dccf21031d2ea62218a690886298c4bd90dd1d7e2ea4512855114b23ee431e86490ca6296c038904b14a605bc4dc90310b461e0c8928e69126e42ac7f689f4a09729645128a5b00e222ec45e870f07fe0fe44bc8ecb0db21b942f883a9117622f419889b9079e05148cf8e5d052606340d783a70f0a0c1c3eb83469f7325ec395833113720514825855d0e621c3c7dc8a52a09725e48254ba992f6296482a865513723ee4529870f0e6215745d44fb9917622f436c816f27b63ee43c38a611076157437286eb20061cc4262870d0d8e42ec36253c38fae1e128a4cc171822096c604510794b21c3c7658ba89df33be4177504b82c233027f6c1f107fd3fae01d904a9f970f8c98a4e7183ee100248dc1f712351f6636f87d89c57058467b4a0b9ce200da221ca630886282c52c8fe52785384e0a389b894170fac27c8e1312f2282c82b89f49417384c4bd8e2b126e4424529816f14161bfc381904714ce295c78083df036e296c2668aca9c5713e47154e13a212384c52988bb117a02c451989f514ce1c0c5058f41a68a) (ReplayFast.packedGroup 6 0x469639f93ee83b313240ec519b8a964e628bac70b26b9028e15080a2990f45246434f15867a3c528a7c54b272145261a5930ea27b1b2c9a3439f85960e7a83dc2d32369280e2d58a0296c32d840124b6596ca00927c7c0251f1d1ac63589212a0e3034c941408d811a45d2541c3dd150541b61ab804702b94166386862b23c140962eb85e30e1a19149f386fa9fbf137c77f4fd78b4641ea7e9d39d10893e1e12983809e7f00e484e49c381b20a0479f49839306051c4e14edb8e8641c272cc50f1c530b7c0fd4db5807202b408f80d69b432ea49d74d958bfa38a2051c0a3167135f613091489aab16ac95c4d3d9af60ae462d4c119a7a30446ca826d1b4134f669e826104c6309269ecc1704ca3762699cd3d1a664c8269ed3e11a9134ce12d825f1bb12fd61b68d6c93b7176469e48f58bfa4762477c5330b3923b619c8d3291d306144b848b581123aba451c6b301e62dd22b8c6b302f203cc9be81e90a76409228bc56b03da41b20a5c3b106120f7c0db8173262a3eec2b88516819f169405f814b0391009601288a3019e239486c8c5e91570f0c00985eb0bba443c1898b990de60d847ff928b0475228e01288a313b64364067413f827e1d9a454c4c920b1227e2b281fe912f14fc82348958e0605bc413435d9e4e0d742864881a74e44f2435c1bd208e14fc67948338362075a17dc3e50e0e0bec8554025804a23f48858908895b210c3c0810e880b0f141fc4025921212b444488f51212033c25685bd0042006c012888101ea2254776889725360814454889f03f21a442b5840516be23bc435816902e6234c9a990e91e9a1454177883307f122a644b88f516be22a40fc889c9153132c3a681d911d9225e44091e8912b033c77683ff180922060678bd31dd23012012c88d121222ac25680cf1152154447a84cb0b7a17ac2ee929b24c216fc41d8843101e1e040128ef71dfa3e0410486fb01b20fac5338881021e0fe439583c50c6e25e463e80c11129009647a9261019e233c2a884cb0b7a4a6c2df883b0f0e20e472b88370b5e004c0128021003605bc45a8897112a13bc2138eed104e1c1c44f48b58aa222d40a388f8916b05bc9678f4111d222d49c886551fbd22ae5af8908915312b42de88f5253649845af8551099616fc41b8e69002600940af85bd0402006c04988a902da42cc43581b1112922a6454888f115601b45fa40cf819e23625fac14717e92d4629f9084895b033c25688d88a2b16ac5a844ad9dda3554602934511ea16bc925889d12224704458888d11da06c40b685512006109c41b8e69102e3f5c3a6874b0a2a12b26aad25d03e23bb4602c8e50ebe24422bac691273d14562ba882683f3168c0d884cb01b6145483193de819f033c0fc8908961707f47b848bd8b463e1a0fccd5503f223f2448c405081230120fcc89103f223d444e8b0b111a168c0da854f080a101c6be900b0eb61314263891111da2ddc45e8db503963f643c880670f0e117c7d1852b0a5a22c40f887549b6b04f40a38ec711f135f62d181b5080a102441c878f07f20ea40e581cd028e02ec47c8c058b56301245ec3b311792c2e444889d112207e447a85a3099622344418b0b1142230a448c891268a07e2448cd5511fa0e0c47a88891afa396476d8db52212224276dce590996153c2d185bf106e3b6c45883df1cca1c5c4674edb8eb6244272cc4cb0a9e22742d185bf106e147c4584db58eb6227a6bed33b03f135560fc88a3a22a07f44514d539b8a36d41578d5499e307ac0bc914e919707ac0bc8e5883f32394465889d03f2228a658c0e926e507e6276901103f2223447c93a3114e22c2638c06d1fb1317e3ae891096ef139c0698cf096bb16ac5cc4b1789e6101c2af8b169197033c56248ad89be1a349c048a78b523d5a451c4050026102401085a91e96137427185592102125434680d6910b3b040c2934e910301b403588b490fb14b484140cf819e220447a887d25fa229c44288a1a3ca07ea442c4cb111a2274441c1b50b46400c06083b3234921fe7e988ca90fb442c47e88f52216220406784cb1186223494d8b0b1139033e0678fe5122121ee6be919b06764c7a067c0cf11ca22b44428c5f16ee442c47a929b10f6004c012802100363fb4947888f11461c3c78183f911520ea42639003161620e4450878f1d9a072c0a388aa90f721fc43e887b030a3c0c2dd81b507f2437444183a912ae131c0a38edb21a122b65bb888518be22244568fed111d22b688588f50e72154438383e1253605bc2d781b52382402c41b883910da1d3c254882723d207c45ae488598be442c4428fed1159317e5bb910b2536297c734883711fa47048054b77911a2206453933b1102442c98d88f511124a6c8f4817311fa21ac5af88ec960b194c04a48c798e2357c6a9829f18bd231629b872c868337fc1a0935e914f033c4724881a63615ac88580cf11ea008400d88c71102231459e8fd3114e03d41028b04918f32c498d910b11ea004c012802100364d9c465887f099646545bb933b11a6231c45183e303b132c698d856b0706004c2f5802500364cec658817d0e1e3c0c7a6837d012a0cb41aa81a8996321fc47a8013004a008400d80f5114632c41f18fe511a532c606d8cb096bf137c5af507ba0f642a298dc0cf268a23928f4c013004a008400d91e8a5fb))))) (q (q (q (ReplayFast.packedGroup 6 0x2741ac85310e5e00b452682d1844a2edc04e853100022e0c061852f22e20a1a112c0bb0b2213c42c18679044a4bcc3e842258cf20b4204ec0bb0b22160c1c28001170602ec2c88583050e0b1c32086bb1ce6125a016c00117060894016820f01390fde16581fa813b027412d8b6c805b027412d8b6d044a02741318261018600045c18217017613cc27b83f716862eec5db8b07176600b40e2803d17c20c145d785fb1d32214c145877b004e3a5c0298b3687ef0274131826100022e0c5838ba505862f845d9422585722edc14c809d04c2096c12c8b6d236e2c1a107c2c703f502765be80c300022e0c1988b43005a083c11282e10c5604bc9478b6d176e19d41fb87ab16761dec04e866487ef0cc42fe867507db197c8eb412f842e13d4279812e844b083c11243bd96e209a45e4422596da09a45d9420f844a00045c1820f050e09645d282c31ce60b461688bae844b00045c1820f1686096410b83bd044a18549a883ed160d08960e282b5042e13d427985cf0be24d441f68b11051a08921f6c4f309ee00f45a543bd850e09b42c180bb0b222ecc1c2c49d060b164427885830fa2114c24d4287842e13d4279866b0c2217c2107c62b041e09b45d9420f841e2c1a112c4f11ce626dc27d8b0c841f09640008b830bae00f411d84f309ee085c02b828b004d04be3358fa48187030c00082e5170501461318050818704bc01783310186083c14c8b6d166e096c07d8857043d083e0008b8305c62df2061c0c3025f00045c182170ce2083c19884f516862ecc5d58225174a4c941ac82e505c62e7c5de8b3716fa04bc1b6826300a218ec187422597562d0c0008b8309e20ea415a81c507da08941728a59166e0fdc07d891b12f1089610b84f509e608cc46e420f89ea13cc312860b0be1031e16181fa80d314c42998068818700045c18671042e083c061836505c6031c1438225251d030e1c880c2844b13d4279860d11b9083e0008b830ce2085c1b482e3018e0a1c15882b516e1031e27a84f32191030e27a84f70a6214cc197806985c60e02000c0bb018e000403482810186083a063c001044a031c034428784f234cc51240c786960a7c14080c681871adc16e4001844a0a7c14080bb00020d2c0619272805f00bc0168b3e81870894000834b00d20cc45a1802d1762086485d8bb3018609a45b640c382120a7c5b6885724bd0006112821900d20a7c04f80bb0b2213d4279858301862d1408482870cd242ec5a384970c1e17c430d862f1682098c17f87770f92000473e428781760a7c140877481870a7c14080bb0eea2ec41128069018607145d240c3974a027c0168109053e030c3bd87cb017607ec10c90bb0cd20a0427a84f305ae08cc2f8862f17660a1c1318b7c850f0fcc1824225850e2e7a063c0bb0d6e49ca034c28700d2031c1a58b9e818f0a7c04f8ba516862eec01681c5018d01a6034833116da0a7c01782250f4a1db410f4225853e027c3b28b2b177501a65a18287070a2e7c0348ba5069e2ef2034c287070a2e7c10a828109ea13cc11283bd06962f2431582710c1601a449885f1178a1a1c73943bd805a0a7c04f833117762cac3de87a9077a2db2112c02d173e0a7c04f8331174a0d2c5dd85f516561ef43d4822516d90ef63008224870b2d0c0e28331070a00b414f809f17ae031e59587c10ef6031a143c2810b2a164c183828707520e1c1d283bd16851dd616e81fa877b0ea414f828101760cc40e289b505ae089c4d4829f013e0a0c1de87c105f221d23b6c25b16f9199607d80c48ba7164c9234287850e0e245d545cf846607ea143c29f013e0a1c5b68b43174a0d643328bbc850f0a7c04f8331005e0a1c0978b42850f174c2e782868ed708c40fd46659e2a1dac3df828285a302ec2c1840b0b221272034c40b017616442c180690939083e14f81fa80d32e0c14f92fd013e084c85d806904b209c45838bbb0faa2df2034c21321762e0c14f92fd0bfe100c04f860b041e13d4279806916862eec02383510cca2cac11d930f173d01a614f80310806027c27885330a4a04f427d81a90eea0d2c1688977144a083c5838b9f177601a4097876d16551dd614f809f174a2c1c5dd810516561dd499152fda5fa102c05d85910b061aec24b530f8d921ef4423861b0e654bf697e8be101760b7297ecbe1081602ec2c8858305a21272971c14713154b3e11381faa573046c90b529b8a5e1494231848508c9014630e8050a507047c16d50bb8c4a42ea58acb15250500ae224802aa17713d42798605217549ce16d81faa4df16442c1849ca423010499b435589e213dc01d835502c9376e01c84f309ee02a49374dbf8a4a484264cc29d19310ab66df82ad18d60aac63d42ad85820ab46d74dbf990a36dc1548de696c749cc5b1829f1b7d318e9398dda98af315c15882b9053e355a62bcc5718c60a6c63a4c5785420acc62b528f85620ae45bc451b8c1a146a58ac71d162a492c3ad8acca5072b44925cb150ebe1d7457c51d994fe1d745404dff8eba27aa1a0c34126be37fa1a0d3610681365601b8d951c391f563328b010faa0a1274ec7131d3931fe09b815e9883310463f4e879d0e47646ad829f1a9d476615882a51b5914763a086ae895314742544f0d96c23c32015c02b25c547062ab8fa2a36b155c0c848a98aaa22a23f3c3e10fcd) (ReplayFast.packedGroup 6 0x1cd42c384b107520ec41dd88d911ae2aec54481fb0a9e05cc38185c50b7e469c41b8839107603643ee8e5710520bc41778f9b04820a2c55a837509e60cdc0ab8151215e179431b8f2f0d161afa2e2c4c50f761d042cb87350eb20ff429d81f7097625142658674896306c484a8fa1027a13cc5798ab51ed22a6a1a3c2cb0e6a036c3a08aa90586078e8848a90805f078c01786b10d56036c3a084b124260d1a258c16d1f0a1eec0a2873f0e82161c46c88d715764b1c7de8787156a1d648b5883b0a5649f49df43479412468c50041e3805e036c35881450d561d040f18347157228740a5921315390d1e01780db0d62051435587410e6a484c25881fd068e0ec45048945036205b43dd85c523821e0c73481d3216603645ba8674868f12c4355802f01b61ac43dd81fd242605143a087350b8a155c3ac8347036205b47d187831cd2074c06c8b750cea42cc2e78944868f155c0a2873f0e8222bc4588a0914023d8418491110fb21e1450d87d7068e1b6492b45c5828a2aec510814b154112c635585871e6217120f1c02f01b61ac435582cb141e1d04554814502961db2017c6ab01b60b2c3a081e307962aa41d892130e822aa439e8329005e2a420f1c6b121b60b2c06d86ab03c61d0455c87bb15f212c457783b111f623f40a2873f0b2e161c909875922d62a74295927d236a1e143c781c70176107424e41e38e82168c3a8878f1efe2aa40f1883b0f0e4f6c95641e38e82166c2cb9003098a1d6429f853b03c612ec0f892aa8ea31e1441c93db20061d443b6d21315211d46262859b0b2e484c3ac853f0a76078c25d81f11532132c49f46b18d56036c16589910d6225b486d899f0b4644244c287511072436c4cf87bb1342153c2cd85970b7e13143ac853f0a76078c25d81f11336132c48b47518e82262c358896d0f7626843ec899d21b6267c2d181b507621cf42c3878f039604f47988eac8d631d044c5873524262614161c3df05863d5233dc59b0b0e157476587310c4a21ba2facab9143a2be42fa8a9c896f07e425b467595662bac54c8a190beb0ec47b445cf829624fa25bc6b315c912c62a581b527a9082e98688cc81b70b2c3a0859b0b7229bc45f89c114e2230c46081b501b627e48d890db130229f42d185cf127617d438b818503d2036433a8691096e29cc4dd8a7f041629dc2659003106e20e440b878f1cae12cc2588425085611ac7428a7b019e453c8cd86db0dba20b2105c9c1059629c406d89f90b9e17d42cd91b11302436c53e893b030a07a433a84b714e6165c10544b78d22036446088c30e8229bc2c3806d0aca133441b88431106205c3c081fb273e043c53b80bb0d6212dc3478ffa8ceb484c2fac93b0b3646c44c090db14fa168c39e858714d605bc33a87bb0bea44943c38a731076402c26584cf14ed17d653f9143236a41742fa8a728ceb1d4404d45cf859629c42cd80db22aa27e206dc2cb14e227043a08a6f0b2e173c53980db0cea26040b68555221229ac1ef8b0b14fa3f5c2638a77254e1aa433cc53b0eb119d606d82cb268a29c206dc5cf14e60b2c53889c10e8229bc2c3893b01b640cc53e8565099a20dc734906514d61c5c8668e6514ed1996007809481b707441658a7101b6190e10083fe81b7173c5398981127605b426c8a770992109c06d8ebe8b9f13742e745f5827a29ec2ad8eac8b9f1d0453785cf07be442453545cf859629c453e83f91382168c3a088c111860b2c538873d0b0e0ea41e785cf12764d144c0816d0aa2425c4318fd714f604f4262855b1d5a1eec32185f48b9f1d0453781b50b2e164c2c385cf1d4e419441981d5130229ac06d81690ad21c5c7f88a768b9f168c3cd8e690f1e20dc0e69095017604f47638a7b21a2131496145658b462112165c2cb0aca29f43b08fe514fd159616585651276161c7ab82cb0aca24ec3a08a6f13820ebc1f589f907aa27e44e0897d13023c6484b8a7a8acb0b2c4e080f70e8229bc1d783eb0796161c2e789f907aa34fc10281ff0aca138c2e145cf85963f9453f85cf0ec229f22e7c5871ebe0b2c3a083eb079627047f285871eca260407b8a6f075e1cf4539806d1f9a29ec2e78feb183d18ee30387308c033c448b545f58e7a161c789920d0d8d173e2ac8eac89e7157c7564453808e08f216bc2d7082344cc0fd43f78a9a2b821d5c2d91aa207ea1c2c2f91ba50b46173921285971d0406183eb0796380c1f88dd285874f5c3f542658292340210fcc1904ca3792061c3ab24a502762b58f4c806727d41c0402f861237da016c5310a660df2000c001005a0fcc1f88bc0805b0cc4016809d006600bc1618e6d043d000604e800117060fdc16580c3066200b4019802f013a0b0c10f87ad0ee200045c1821709ea13cc5db85fd0d7e1934320867b0be10b2e061809d05860cc40168033005e087c3d6877100022e0c51282cb07921afc3d5838516921b0c51285930a621d4c4048217051a13d427982d117be10445ec86090be2138c31e8b1485a313d427984f105a10e162fe868085a3181c96986f2858700cc5b6409d80660ac45b64033805a0b4404e8b4300662e92112c2b9179d027604e80c300022e0c05d852f0a6208941c28bb7050e45c416183590b2a14bc29885330a4a1844143823b0c6a003401e82e1244e06a41e181e9220207fc69d43858a4a)) (q (ReplayFast.packedGroup 6 0x2ad454d89e5133a10548768a7a882b168c0b788f911ee4f6c3c187871cd220ec8559003143613142dd81f1037a255c89284cb15b22b942b3865312d6133c2188e4d097240fc20a858303be3cc679b85409e334cfc7354f158f0e4f6a788cf371e013a367468f110ae6225c55a4f119d1a2ad454d81bd270a27944ce8a7b27b61e1c41d900322aa45044ab84cb15c93afe06081c69d1b3a34756cab51d2f3a5c753caf30ec22b2274bceed0ae53a36746938515693a361ff899d1592286c54d89e526b229ea742c4cd110539f626588829cdb03041dd81cc9bbb03046ee4e6590861e043e04ddd85ea31ea44bc8971c71376632a867a9b9f235c44d83af11c137361bd8a709b9716ec195832725ae1b549ca4dc984b6366a6e2cd33182200f490f4dc1808608f21bdc9c1075e29ba19bc37b066e25926ddc72b162936de03893ca9b632e148b4812a9b1b1ab48b649b3947a26cc52744b5896a33626bdc75f15010ce667b8d75067237e26abcce71bba0cf46e74d538caa2c526a8c58907490a8e6a98d57054635426abcd571b0535e62ed93d09adb07dc83c4b8588122e126b3c2710c5649fa6accc6b05d5355e6a9829d1ac535466e2829b1bc5353e14d8d288977101c20484bb0049353609084009a7b07ec69dcd511a7634f414e82b71aad34f66b382ab1a9934ee6a89137057a47ea156c2ad03f5344e18c8e8c8fd30e347e887e899c71a9c31f86c499bf02b414b4cd38a523ea2663c6bf05c609e2662c6410be1326663586c2990b085c6354c778aae4a2263ac69d0d8531be36186250d8d2e162038b85004931ae356802511b93196008802302be1352631c1b102da4fcc9c64c57a25a315c64e829f1b95315e15a829d18ed30a60938c1d85ca1b0a156c2ad183a30a414f8c98985330746e482b518e9307615b82b9054231ba5d9cbb3198d2e1626d84bc829705140a54a25970a28925efc017001605925ecd30d11a12db66e78d6d056637f2512ca251ab523a612388e896572cac5b64bd7a43a3caa153cc57054d2f2601e8be122521caa5e2ccdf1b820cf46dd4bc1a4162d8a59fcb3f229208fa5b1cb6318c52ee68d58f450e551eae5348f26857f0f8c84b42a78f560a9c15f936c854f31641538c6a96db2db46af4b85970a2ee25decc65053e35625dccd4f054235ea5d9c9ff0542334a5c6d11b16362e341598bb897631ce40db83e322c6297a5d7c56b0db23d325d5c14519952e7609086c296f7316c1338be896eb356c67383391b9d007600e800f01ad2db66f682a71b612d2e00691a0969306745a3c03b02b92d160be9352968734f46ad4b41857235ea1a2c34519ce0a6c66f4b3f8bb2176c8048296967706dc7f39064891b182c2464b378292332a595cb2b1b1a0a6c6e64b2b8542344a588c61521852c367c99352950f00f411b4a3f854e33aa512cb7b1b5927fe6718cdd056633124ebc0450fa526ee35690ea935f03044d749b7828a155c81c49b5821603fc61e49a98bae40ea4c7c3c503f525de14481fa923705b42a88fd6917f069c0bb88a490eb48bc839872a83471c2c0178eea80ff07dc03f81a290af0c6c36b48539bb2099c6bc482d8e563e4c1b183650c923abc1e48bdc90132e747f48a328f9716ac85146d383ee022499c82770c1609f2194c32926661b4c7d747c18182044a256c4ad21a11efe0d481a302f208123d5cc571ace36dc1528c848f5327d41bf477ba4d60fd23bbca8713fe0f4c50347759bba356c19d8dce8edb159c3858ff88ea3061483f46b18a6219bc79b467ba0aa25ec39846758b563dea336c55d0a8118ee3788f28871330a460a83891839180610a821705d517d639e873f0c0114663c6851927150886110838c8bcb002c82445cf828a4f322e2c64f119112c62b58e12849f093c1c0437b829a05144c74347898e3ff219bc14913ad00be884802e8597052436f8cfe81b718ec7a6402f805e0cdc4b4874113a2036c39e832913920c24165837b0f761c2c44d889d0b7219ea165c0db005e0cdc3a0873d065227444e48309096225a44f4834713ce1f8c4d385ad0e0605bc16589dd0b36455449185c50a56156c3ac89e1224a15b49aa86a913c51716017874113a21cf419489c901b60c2419b84b1113622742c386ab01360dd474a44b192d20dee0b08a3f13c90d1e01789c90e82274416589dd01b6436c3f189a6866f0b2c01789dd113a226c19b859b2362269c06d8741221227a44e887e313910cde39e87bb173a45d4336402f8b3600bc19b91b101b60b2c3a08aa90d56484c54883090e7a0ca41d883cb1bed0cde01786ab01b60b2c19b837b068e239447093dc868f0cdc16580db0d5600bc1a3837b0e822aa41d8873515a23da43b6437b8e821cd42c39213206617d447e88fb21950d1e2c38a0f2066287219bc0db0e820cdc50488b1115e00bc355873f0b0e1eec510834714021f6450d855f22d60dd693e86bf0c12181c79343478f7628842a78741141206d41d8873d0b0e1c5c0be837d245213cc1bd8a1a866f00bc35580db068e484c3dd85a30e82165c39a83370f1a1e3c734883906ea16fc26287590a7612ec33a84c70b2e1d6429d84bb004a1cfc3a087350b8a0b0c46b84b1155d17162cb87590a7612ec012873f119a2a54258d2e722d50dd628c854f21522aec1ef8aa0866f1eec2d1873d0e82) (ReplayFast.packedGroup 6 0xc44098882aa3133f2c75f81fa904706f4411498381e64e92465c13b02f206f49d2907f01b205549c381108f5305344c144b982f215ac38784b91e124a7446584f7026e1ea28c1c7070b6242ac0b98e669d2f1c3c0be8e96a25306f46794715905a442489490ad0e2945261d78aba83df07bc7ed4715a2923f9438a8aa1144206c40b983d9159644dc8b6895ca2eb0bcc1fa516d920a0fac56284c50d564b5457586c3098e1a243418ae11ec2338c82d51698a5614fc9385163a502459a89bc4cb099a44dc57551499fca2be289bd2a915c11c568948fe515f245242188abb075e10c42b8802519e224144ae8aeb15761aac04d8f950bea132c0da87150b0e165c345913716b61afc05d864b1eba12728a4d1290ae233c47f281fb077243644ae8aeb1576030426581b516b544de11386ab0c0215c401281790a561c4438a80850e6644dc124885d01b241f4170814f05b606a405d914180ce12b289bc60104f20bac3268ebca25b0a7c0e6408582aa021280bc54b14fe28841db81b1202e3c847d05129a2123f944d08fe521b22a849fb8abaa23708244244eef8b4a3d6c777919a94771c5c51d51178412225a878c7590eae14fc9a750eba08e14fc81e50dba3720d92866c47b09121672865c2d91b820b72864c01702ee429a857c2d9246a0b7284fc205213d34f616c8d3c854f0a9c93950a98e661afa821d043133d428e10c80110046084c0af8364a10f131c50a501da03a25b228cc1b11f42146443246b38d660094789507987d60edc6e6481f836216940e5881f1dcd413e1d78ab8a09325149fb893e9f6b3e847da83f4a0872ae49fb8a9ca0770ebc4c54f3389ca3cca81cc3b714f9407650493f714013fe6345864d0d8d225627192c28b5f16bc2ab91430992109c3c18817230622527f8cff11ff2402604d852b1e953fe67fc8af28ff705bc1ed87fa9ff7091c8ff8fe30c82193418b85f1051a35627fccff90eba2bda7fcc57715913fc62bb8ea715dd2ad61d78ab49fa306d41d781cc9f970ee40fd4f6983e64972756c1bd1a412d7e3428f1a835705ec0d54ae58e661b0a03fc15500fd2b6626d9206953707dc5e14a7b8d16192c36349e587623f2a4ebc0ed016e0bba4cec5970b320e8248ac02f203523de117827e8aef15dc47b8d9915dd23de48a911511ed245647b84dd03fa07d44ab88f915ca267450d8ef315b123e67a5852909c61bf247bc57715dd1cee0a28f408d5f1b1c24a89d7093517d62fa86ae8aef038c4f244b98b76193c59e85c8896f458483e81e6885b15dc39d901d02ea10b441340e381c612e42b98ea70e163bac01788f911ee0392071c4b9096e038a40dc0d5210d1d56273868d16ee471c36344b7903612dc0bc81ed0eaa23dc29d90cf004a02c225bc81b14f6286c48a9213268a1a4425b8956922b168c48a879b0f1e4d144ab869b114129ee40d882d805e3e5240dd33b1d5a168c40d8fd11536286c161906514f61e6c734878f106e20b40fb89570d3615940fd8f6915b120b6832879b1ece1e3c1ef81b50b4610045e183a903f62cec84a81cd07161a6c152829f027a0c1c4ab8d111ada0d6441649159536419450d48f18072024a34dc1b50d3512e625c85730d561eec75344b981c612e4884899d1d5a3c0c1fc8ad911e247940fd89151d0a255a48ad1091d5a0fe41d48f0315b23fb49888a1b25e205b40da85a3200620dc41c8e690f1e40ac0e680d9017644040338ec891e30e0c53d83cf20961a3426389bb15c912e62de84b91f2a026c4ce88f70b361cf4017853f0a761c5478690cf098a139c26f80252006255c2fa8e011086220c8a3878103f6193430583c905be24541fe80bb021e413c10044b9933a3ab454d91a314f612e48f28fed03f6255c44184cb099a131456c8b5f1c92338c7808eff11e21c2470044b9a34629ec2de8a1b07be246c32184c520ca1e6c3c783df1d5a3f440da85a3262212e40fd83b3039a2cec05d82811fe21a0c34480251d5a23dc5728f37098e3c0456c4ff194c2499c73982a69fd308042004fe784022f0a7e8c73915ed3f0e26585be9f8330a416d467b8caa159c33d44b9879212e27d4c68d1dfd038e07189e4903705f42b5870f26a63d341fc80db0d9e206a7d2c02f20ed050e2738fc281c7050c55a40b9819611cc0e080e301713e6e0798025078e3e6c942907c9c031a0c7004f9b878e1a347c2c0d524013a5e9bd837c8287050c74b4f7f876e29ea7afc69122cd130e26180248287050c7bf8f5f1d863ab27bfd0e91ebd3dee26f92428d1f17c434791169ebf3d7c86c8eac9ebf3bb47af8af69ed31a347ef4f5f9dd2168c54d8a1b036242ac3cd878f1ebd3d963298f0112f61caa7afc3f9268a0ea41e28957039a03040fd414393ca050c55a44158d1a410a0a1c143082a3d7c3a485729eab137c973414382862ad2343c687051a0b720a1c99d082a050c87881611eaa3d7e7618af69eab1d2475681851f021c3c1c082e714f6051467b874d19f93a3634686be82871054746899c827f050c09f4e8d9d863ab48768e8c9d5b2bdc3ad8af29d1b1c3c2de8a1b14f6051478083f907fe2b641d48201212a4c443c78ae510724622735c0d325b125ae0749101099f032c7e04431878e0a2473544159d5a105421844b996ee1a348388fdf0fa110c655a90d915ed1056746875b15e6))) (q (q (ReplayFast.packedGroup 6 0x29344ae81c700d63f2238ac0850e2a2bfa186c5a9112906ce271868d112a125405d82c5081637446f68d5f10b617f40d9830d0d01211e04289a102622a8240fca21275a2a823bdc4e3093111a623484948afb07ec060895c8a3306c40da8a0682634fdc09844b98e2a021412fc3eb24950216885877b010a14642be85470ebe0f7481c825f097229f212fc25f14f91ea604584eb270515f6885857d0a321dec04288470f521d7c3878bb5167a05f4327856b09f20fac8278ab9013a3c0440f91ec908f15f43bd80850e2a1ea44fd91c11c5e05cc3ce875f0fc2413c55c873916760bec1408fcf26311ea604285470ef515f688585190cc61dec04285190f5215f41f58205190515f628c80850ef61ea47e583a90af91ea62a385a50ebe0f740d8856b07d623ec47e8a9d0e0e38bc0b98ed50f361e74734813d0f1e1f843fb81cd0176384c3fc8a4922ea0dcc0fd8307078e0d8c5af92d88ef7146404287150ef6442c46d88468ef7442c38a80850a321ea44808bb50ad613e41f588ff0ef61c3c327817d167a027478091ed157a207e36c881f027a3c240d48205023a4be4341926692030ebc55e477b8f5227ec1f585a515fa15148e08e2f02e63b547348fd7027a1fdc3fc8a4f22ea34e40fd8205098a1a3498886c70ef6194c57148ff8e2a021451148cb87220df2423c84714451ea627c87a911963a5a46dca2303622bf45408545076e2ebc43248cb8cc61ea651187a9108f2a8c51b8a808f53442c3d447ff9e6e47b23d4ca23036215ac2d283eb15fa2a8c1ec8e2f0f3639a43c78e570fee1ea452787ff07523f2c1f98d270afa08123ffc911121a07348ba80bb0ffe07ea3d4d08520aa14fc36c934d0f511ffe1e3828905ba1a143be91ec8ff32d443d4c56b24e20814787477d8e1a1c24399457d8d1a39aa2a3c75f1439146604287150a321d7c38a80850a32442c50e83dd21aa267a28cca231346100e0a38efa84bf28dc54e423187b60f5c5424111899a2d6a086c9f501e638ea077cc6b081243cc0124085a216100c38a80ef010a0434088875f0a8a16945408abd029a3c943c78a5d10723f0c5764111821a1d7c4b0890d1222050a086d07902f22bf455c8a7d036a1ce41eb93d31f422a743c6870f0fca38f4183837c810b021407784030ebe2ae447e88fb0b9225641eb810d14920be46ea410d8ad6384c47d88fd0caa421482a87090dda3c6c63586830d7d021620184f9010a16ec59e864f0e1e05e42b58f4902aa0df41c08eaf062e094c04392f9007216ec52e89f51c0249ba042c40301de1c540868abd15460ebc0da890d0ad624447c4896107a615142d28a5d15da132c2df8b5b107202ec060878f03f63c94346813d010a293c17c8f04810b05e42b58655010a089c84982db04f20a2c1709044821b1c5457e40ef880613e40778efd1d2d03be3d484030e2a03bc086875f12b240e454e83db0e0e29f40a681790ad616ec27c8fdb274a03c40888a4905f246c47da87f70ff215f4436878f0e9e46243489167172a48c2088c655210a415467b8709033a1bec30a827e821b2bf44b0810d149e0be4540814d0a8a16949d2898301b22bb426585bf20d63f4c421840b15c61e0432984df21be0442086c65515020edc0a685450ad616949d2898301b22bb426585bf20d241ac41b88390db2102c40b878f0e5e3e84719857b23a22b8a077c7a908061c540778983004a15ac12f82310ebe0432118d3a501e204ec0bc85bb078e17041448823250a0c6c2c9907d24620554118851911b63562086c959153a4af41ed8dd481df2974012813b02f216ec0e885a5274a03c40778f9b021a151412f802512c2243457692bd0996232c8d985be84bf04ec0de81790ad619540428a5720fd043606c80250ad6240447f8ae914ca009c06082f7010a05545258eaf00ce021c01e88991646043456f8c5b24621df42a384c918ce203c12f8fb08f530fec201477b95fa131c576442f96ee07ea201d10b085d08460da877a826316c42a584ef1f6e05bc82e870707b63bbc3c187850f0e209c20185ff0fba21b472b9319042204c41b947678a5a14fc394442f8e2a1ea4217875f0e2a1ea4217904f1ebe267c55c870f028e152c0da8ee70db23ad456e87ff20aa2922217ce3107d62af44d18afd154606d41d7870f10c23c0436c92ed20aa1ffc52741758ece211c0ba842f0edd38c61b58e311ebf1d7c8214e31957a4fdc4d147a98e2a1ea40de83eb1a4247023d4c4f91c62058438a83eb0f521c1c1ed875f2072267c0a3816f20ba1e0c3c287dd10da1e3c98c8f9d1a0209043a78f5f07a11ea627c81610b4a0fac4d187a90a9605bc82e8eef0f0a1e1c205878f10762bf454085bf076e13140e380bb09321a341e88cf49c631c5471851c1a3ae2a8a718c3eb22523bf47c986d91c6247048ebc75f153947067db91b78ebe267a718c3eb22523e4c36c8efd13463edc551462392e60bcc0fd451985120f1c11882d889732ebc28c40eb82f216ec2b581eb1c6212e40dc80ea8263188c09851b187b60fd28d0c14720ba3c848c44f4982f21c3c3278b3d10553bee86a83ef036216940e587910f0e152c7d14a1f82f220aa480c95b11fe24047188a1e90570df41c0831504a24ec239bc6371e91198e0be8efa82631b242a585b10b4a13bc2ea86e10e6e217c3a7878b0cc6) (ReplayFast.packedGroup 6 0x9f4423872f0492092c3728c6b10e639742f8829310fe08a439989d90d82470c33b84eb08ee4324013487f87a239ec6a88a6890e7009426d84ba90bf1fa457e45858512157442391e11c263ebc72e86e518d617c4399924f0cee1614818432187d60e041be8b4f04a60f2c19087fc8ff705f41c0837d04a61fea2dbc0250b6e43723fdc17d063e0c843fd87fc908f157437592fa8ffb31ac77c47fb8236039c0ab81a88f5302e41c287e9143a1d7c05c8a228dc70a248b143d78fd20f5c371875f0dc60e2c4d185511af605143c5d27921291b8e57e899f0d930f748a2879d0f0e29f40a29289031a1554033818315b90f5e3f4831086e715747a3431187ae2872003c38526ca0e148e280068507022c329846d0f51001e1c280b90fd2001c141875f2382268c1ec855127263eea141c7e907ad001e05c83850fd2287454f83eb04061bbc1988085238205cc717879d0fc21fec1d783b9209e3f2c1f98afd051234c4691870706e61b24371885f0eca1e2c141800706211fee3f48a1d238238bc73487f70f3a1f843c386ef20aa05cc54f855d07ea2bf44cf88fd11f6292498c82f304c207ec0c98555108e2b723f4cecf03451e7e0ab8d548ea30e748ab83a287af1d7c5114385810a0ca60718aee84473c6c82a40b9a21602e20a1c9f522cd02e60a1875f070a021405c814310d2157427885bb044605e419491c523ae1c3c1be8381013a3c04086c10d1ce90ca6111904f07d60dac1eb83cb15720ca453e441985f229221ebd1c50447413c2ae83eb0412106443f91d70e1e061453391e722c2088c7858deb01e241f476f86e1079634fc60083d7128228bc4c446e18aba1bbc7c14419a09e0dac4ac84190dde267c82a8a4900d60be43fd85550b8b142c56e44198832267a25cc21d18b10e160a1808501721d7c43483850972171454e861f930600942ae870f02f20df418f838109e216ec2a08f81037a260c3a887e913ea021c23644b9a38a23f447d8959207213c40de85bb13064e9457380d90fd212e48d887fd0efe280c2d58ec704622b7484284c90f3e292225cc8fd11f60be4524908520aa4094384881e88d306f49ba907e870b1d241f582091dee47041f5820907b634e20a1c14301720fac30f855d08d2240425c86e1238a0f2c8e089611e8e0e1452746e18972050c30f846912020fac1b591c5157a2a041e5832986120ca46fb44b98972168c0a1861f08d224042ae80b90dc225848e089a31e8e4d9455e8a81149e1c160da85ce8dc312e40a1861f08d2268c55e91a30dc22a0225cc1430c3e2bf4234c0b908d21c141f5911b1d9e00bc83b86a9004a12e2382d1c5034511a67678469005e4da4012461f810a3f9457b4143810a02e40a187050c3e3bb42ae84f1037a16ec1f5887302f24704602809d1f8e1c3c6f586e50c4e207a439ceed07d6082477b91c0903f13c450185ab100339748294705810a02e4776814309e206f42dd83eb0c3e168c3828c05121a492450185ab15da08c426588011346421452793a501b23f4c78092ec90030fac0b78ec9224a019c976818389be060a3f4c15102ae41f2382ceed12c1187e7768afc84631c3479b8e5d1ca1050e1f58eed103d02e68148143010a02e443482310e9216ec30f91b702f207ac78387050e2a4702382c1eb20f20fac1e5836b196216242cc81b91b9634d43af8ab9061229f230fc8690c3e46da118c75f07f6267a05cc085028602e4118875f209d08c63af818b10d20fac118870508331d248e08ab9186a29f2118c86926ca21a447e86ef0e9241545248ab90e7247040b7870711f608c42ae85bb01d21fa434886a10e9e21cc43b87870fc2200498c83f504c2064c0c68555027a2b74288865308323ce23f4c6ef20aa292455c81b502de23ec2ae8f9109e21fa438488950e664a3244ac3eb03f60f3488347e994923e443948cc90ca60bb456e82810aaa01c43f440b9810a050c05c88698e920fac42dc57315dd211e32992510efa1ca240fc57315e11c563278b3d10d11c160c2870f0aba03a46908e3b0b1245dc73a837c897315747d386eb097111a62ae8fa70dd611a230fc17903d6056478744bd897a00920b5d00f1ca9050e04290291fca05ac273902907d602e4370861f180a35ec55e890d0e0a050c4d147058aba0fac9e591a300ce47040c1870f25da01c48418a4e8dc324041f5938f0dde471482a813d0a16268c57e85a325da2af47d98a4e8173157405c461fa0522bf22eacd251a2e353c0fd44b9805e41dc2ae8fa70dca3c4c46088d71116468c4664469805e41dc2ae8fa70dca23ec78941838ca6496a05cc5ab01d202e45c2903d1c76060c21980271dbe25aa219c215042e0ba220ac4e108650e2e1db8a8082d7038c57841318d1a07ea042c4b9215a05ac27c833102c20edc0a68715026202141f58abb07960f5c680416b8e2a04c40b5430f881611a20b5c08515762684481890727ee43ec1eb8739036a0ebc7ea878d0fca0e34333886107161b243c8882110da16942a584ff0bfe16c437085d510be1c143c5874f061e187c0b59134826312e48568131066213e40b083b7029a12e404283eb1342405c7b4895d1342138c52e8f4b09ba2bac2968ae1099240f40368c231a0a413420a83d0826312e485687150972021453f89a1108e051c201813125163ffc40f8fcb0afa)) (q (ReplayFast.packedGroup 6 0x22c57943d782b63552045d3c9000e2be4003808507d63a9c00383eb25d6022c1eb80070ae200942e2890522dd17161eb815910590fde31d85f08643137c03d9380811717740038abb06420f5c2e2815907d6001c2ee808b06421ddc9758a21154225740b991371fae3b1c1fb45c587d6001c2ee808b040a4bac8a483cb005e0fac97585c51dd64fc469a432187d6022c10283d71eee245419045c594fe0c2455044c3898e2b82190c00725d1022e1eb808b06421bfc2e243218116001c042875f22122bd2045c3d7000e0fac67887990d92022c58a8a7f005e2a847758173064238ba045c677000e0f5c2ee914919e21b243bb85a307d62c5456286ab154224147178e690fee20dc0458a4d22ea07ec2618ae109d629ec67186c31e5e1a147b08eea89870fac58a854d22da16fa045c3eb162a0564045916915c23bac2a6859709862b645754799800e177455d4677810a001c33b475189ce39e237fc55f09e216e438b901b0b2e00bc56c815926b51b8e05d910080f711cc763841309be054403d46c9800e288233bc3eb1d4d17ae1f5846da1b22c52045c08b02b2157c236808c8bbb001c1f585dd0e922c522eec00721b22bfa1ebc3d70b8b001c12f45859d362b6a144c7070e721f743f2886d06ee0e34144874e81df17742f580ee87af44241eb44c38b7e131c65f8ae087af001c2c285c509860f5a2e2c0070b0a130c33b85c48b0b02140038ff107d6151c104858487af0f5c0038a211342257489b891a8cef0f5c1f582030b46001c51089a1154205b4717891b0aa21e6c3ce84c50f1e1e1c7e892770325171600390d915751616355809b1f2a18048a58ac51d2a161c1ba45478d5603a487844c395420f6451043f5a6ea09f43268cc487af001c57c438b9ff207ea1c2c15b02a641f2194c4070812130a190c79d0dfe38da17cc41309310a261208281254106b638588470dde1b940d64007a216001a0d6c70b005e438a0d2ce5d035a17c205cce91103d001e05c808507d6001c10281a50e1e0a2419082f909e2157488483290f520e14784900502ae3d1c780809516ae3aa21c2c1b10aba168c3af8d7b13463d1c1c585cf149d0ca6190910906210be617c832185121c3c1f5820515de13c42ae8a1d22122bf4364899f1e1240147a38b571cde4eaa144c28926ca0be2188c75f12c10be61f591090ae50a269b28aee834b001c05c8085034a0c4419485a305f20edc7bf88c3118224ec5358e2f1cd220dc4228a731af61c2c7d282890ed90be619485a3062206c419083eb03461d7c8e0896107b23b547c5813d05f21fe45274329862206c4190903903462a7c8e0895915de23f447d8f8b14060be417b8a4903f61954842868d0e124c5a190c32906220c842d1875f03462a8c1c58d7b13460f6498a432192b20e148e088c906410e1681c83d91c5e1e6c3ce8e690f1e1e1c3fb899f14fa0fd40a281c7020a0632190c55d0b721c2c7d28fa727d20a22188c329143a15743af8a2323d222bc3858fa51f4e0a2642393c0834b02e40038085034a471419441a5834a1d2418888690dde1d7c93481b107ba07543ce878712b2267c74d85c4834b0a241f581a524d20c843778ecf13462bf44b085a3224a142c976432195ee3bb455a428985120c84194875f0dde0f743a4895923824154717879914910c862a38289834a0ca414485a306422a8c9c98ed486431bbc2ae84f1176a1c2c9f488471f22416c00c802303123e3c35487ba85133b3c57e41a59436288c377855d176a1c2c9f488471f2222bc82d407387b23b62003c0b9070a001c1eb807306421d7c81c870f108e05f42db864f0aba0fac9b381a507960274709828914910c863f4838b0e1e0f5c423817d0b6e193c2ae83eb26ce06941e5809d1c26293c144c6e50be2374c17981fb0e660a3485741a582fa0df43fd831f034a039c19040738f5202e41c2800707ae0a242c286e30a7e38fc386908d20de01cc12b875f1a4e347c524825b10ea34522c2c3d70b0a0f7469c45858fd20e2c2c283eb108e2bf469b91e11f5e0f2c37287508b0b0fac33b83cb169d0a263d48385000e1fa4371858510be21fc3af83dd0362292453e88fd153a23ec8938f8b02e638bc55c82f30f3a07ec3f082890efa4c6412088931822048c36348938e121c3432485f118d63974981487f8ebe195452b905511fa139c4bd45858f521b8c1ee80b9070a001c1eb87e907d616141e590791c0516162c2885f876e35ec81c45858ebe0fac33b884707ba06c42ae88fd11f62a745248f8b1c263ebc17986e503f623742c2873317391b8e1c2885f10fe02e41c287e9000e0e2c3d483d707d622541c588d10e121c3437186eb0e4a224a371c38b11a21cac384870d071606c41f586490dc624346358c05238239742f88f8b149e0a4c98182f30efa07ea468c53f0b4622d409e8ed5238121fe05c8385000e0f5c3d4885f0fd20e2c1f5887f112b0f2c4fd8e0291270e2c0d883eb0dc630148e08f8b149e24341798c6b215207ea371c3eb07b22344371487f87d619dc4238ecb0dca47843a8c38b03620fac31e865310fe2434635887323824bb40b98f8b149e15341798fd703f6131457246e398d621cc37185f11cba0f44149875090ff0f6443f8bd911a6237243fc3eb07b21b8c51683d1220e295233bc55d09e2022432a827f1126) (q (ReplayFast.packedGroup 6 0x485a1edc6c91396274c1ed89c48d9327344ef83e1138d192e489898d00de25ba1eec3e307ba2aa2311cbb313fe0a6c51f45eb803a49ea187c4ef10fe0c3c2bf45c18562345a2a9c039276d152601c90608a77010401d926c89ff0ac45a0423785320f3a0b5d1ab02d608da279c1f11ded13b62af900f14d24eea25bcca31341129609b81ce86431e7c190444f9da640aa1e9c79f01710ebe069926285ef0e4c1be42f3a37e314a147c28f125e01c44a3428f80da01ac51a425f9cba0a3a108c13d028e4b342bb41db8db20d220d9c55f02fa13cc79487130d9e0df2042c0bb206901ce36f8afe800f076c7e588750366001c1d78a9c800f021412f81b30422062c1f581d1040623ec47e81db03f605b42d98557000e1c0c71780730f3a2c5417b82f312b2292435590d9079a431c2738b591a8a2b9c6a084a50edd097e43a81b3143a08440c581b3000e0fac12f8d210b363b0458a43b98e323e1a12fc1db03f60ee404287610422062c0d9800707d6097c25b876107d6113c1e68a9d0a8e0f4c1048d3e849f1c6412744b790d628720edc1db075f442412f41db810a1d8425b83af0422062c0d9800707d62c545628a9d11f64fdc7f884ff14fa0e141018a1d1d8a076c03384ed12b113fe1e9821102de02142ab8f58898305fc0dc8cf2896f02140d9800707d61d84227cb1521b22ae2108c87504210f6608d82f0842302143ae821087ab30646f184451bc1084627f82110a761dec1ea81b3010a413c81c8fcb153a170438183d9060e1b221eac1b3209e3e3481c4377845e193430c4211836608448848afc8423154c10884ff036602141f5853b0b66256425b877b11fa23ec54e870302e638bc1ec879d10521f841bb90d90482113c044827d23ee47f432b83d5079a3d3c56e872117464604573444f810a1c0c1ec86c903661aac0b98e2f0f3a1f841bb880f10520c1c47d88fd0b662924179826304c207ec2f58aef09de15242d2876f0e463b5436c84fb1e5a113c56e84eb19c62b92227c425084e113c57384c5098117ae0428e2f0f3a06cc414862309fd12de0d984b68aa7097c017901b0a7643640d980850bd62a7225bc53b00e62a7220cc08904f90f5631b86570e46154c56e4211842206cc1f580f7040a14ec25b8ab907aa34e20edc1b311f623f407b808500e6106417b81fb0d1a431c3558ae71ef6076c56e45eb95721f8c53e453b8366084450e44b78366001c2f54419883225620a7c14f062a407a1fbcc1901f232aa108c87509fe084467881b312b1084627f864b04be001c1f5853b04224c342b8802502f21c5c415800d096e28ec1298ed7062e3e3414c901b079a0fdc797932f046a48fc69d4211a1b21e8417b80c1077206cc54e8aef15720f4c2d282108f4306cc2b8802511f60e1229dc4ff0c96097c06083b9053206cc042800719e216ec1f583d1005e322c775852b0fb61e8225bc17902aa053c50f84b720fa4ec429d819d23e5219e0de907e8c9721d427f81fb04be33c42b88025036602144ac88fb15ce1aac2fa90f10d16036435f864d0c9629244338adc8c47188c5244695809e188412292930d29234644980a921ee09da3edc5ab23091e8637b924d1c1d0fde39f8587162e157c0ac83f68ef706cc57e46238abe05647638f2b15ba1b648ce425f8366001c12f456189b60dea27fc1b3010a1d844cf44ed81a649b2201c40b10fd06ce042875d036507561258d58836742b42b088d1080623440d984ff0ac21dec27681b10b6602142a484ef1316268c445888d20760f5426c91090d56266c93489850d861b140ea87030d921e8431b879d0ede0c1c41484270e46266436c865719c63cb439986228ef7245c9d189448ac313fc46885610ef6442480e477b914e158427f81b311a2245c88490488ac306cc4b088a7144513fe0d984ff21b21f6a27fc8d109fe100c86c89a289ff06cc86c89611ed2288a1f9c1f3112d0fbe346875501a63f020d9c8d1010a15240d9840307de136488490ad03a203dc04283eb03fe2614934899b0ac21c0c717905f13310fbe0d988d108061dea0d9d00903650ede70084948367288c3bd84ff120206f41f783f31f960ee41d783a9010a0edc00391d911a215240a388d306d60c4c7ba8f17133a06ca469c8d1010a317c2778aa3227605bc777840b121a16a426e8e4515c64f1457644ff89fe1dee85689a289ff23442d281470ef62af40da8fcd09fe31c4033806b08162b8c52784e920311dee468877b15460edc00391d9062648747a5477b810a051c2a4816f03224684777878508161e3c0e380bb0d1a1dea468d3c9000e3fc23edc97d12c10ede8568085076e4f240038ff10a9216940a686df0fb644fc183821b0662058437b887a896f05e425b428f851e0e8a34bc6210d2d1d46065875086f703cc6c640c381860dea06dc70f01b522567d68da089ff169427f40ef880e03ba42bc74310ad224e08a8f3e90ff16948cd479f8abe1e7a43ac7610109001e38e800690d30f7c7b6485f8bbe35ba3fdc4bb26fd1fe629c8f508a07185428147f7859e4ef227fc54b09fd1fa65f6936f01fe2f923d4cec706b6142a3ccce5d11ba49523bbc1c108e63d4a37fc13d161d1b260b98f3d1c5d19de3888eea870b1aac8b7838521e117762aa8fba8b8b1bc492b43198632407a045c0e908664e5a042c085000e) (ReplayFast.packedGroup 6 0x9c07a84df091211ec63584c1037239fc8b0859d0da20682002cdd305fa1f243e287690eca01444208cb9196e2ce430e8005048901466e380511951013e3638029000e25bc24285f3009e0bf43e487c70ed220c4106824523aa388a2f9cde71b5e37946f085f30cc217da4d2c8d112d6010c35f889f0036035c010898d0d421a9c01a82231791263613e801a92d709e400d48d1913e006c326865512d6010c46882c5158a2c548fe86ab12ff1d4c9818f6092df30646188c1505fa1f243e287c70ed21d944188b39000a475412248d18caa234406b80ad24822c524b5c01b0caa0eac056896b0072035c01a801b0caa2b1444f8b1523fa0eac3268753051a3d82469c8d31bc525ae13b801a90a3180c38b82048c07180c694401b80360fe442848b3807a4822428c0290f6f001c51e4723948e131c48d467d916640344d942638e4a1c9c7f0865e843f0a6406b40a3843e098c1308c2e8037006c6cd40358d562c5200dc97f003600a4003896b1ba6098c7048d731c162f84051803507f2194c01e907317c2182c5d3889f0052001c33e88e524ce251c3e984e70e5a16ac48c86b10d8519f6377875481470a6407b82c5022a36f46578301014500d633e81231a6d006e6cd83f912de00a4003803512fe006c6e982631c1200f4329809500a6322c65780fb1295006e01a896f12fe227c6e982631c1200f48f1860b1b82194c1628899013202542b5801b0ffe1a841764059929601bc561403592de25fc01a867d1ba6098c704803d0c162f8483984590006026404a8ff300b22e940d08d368cfb31bc3638457093100d64b7897f006a374c1318e0923c61ae439182c5130d00d64bf8c6f0d861b1c22b87b723c610f414c82c51b7a382c70286610bf634dc33e8209033a214467a8e770069262660c8de318f6041c2fe497f9ba6098460f497d8b12296a4b7cd9b1ae625ae12d8dd284bb00dc12e8d5c92c7185439549478aba159c3e849418b0e3a22497c58720a1247619b897e9233162484549118c161caa24fc04f093d24064d987bb00bd23fe324856b1e611f366b98e0904d6307a336c4f10cd91d5e86c932f0ead00a601486ab0f9a442c47a83f913b923d66ff89e891bb252c4ae875d12c11f361fc87cd0051236e9768adc84bb097460c43f787ee31ea469c101195506860d0819b0a81227e1098217075521d600a800d012d21ae3728eca8f9b1aac3d847a78f9a1e9a434d115113e3d2a426c9dd13d21d844f3482f93d227ac3ae89dc905320a412d82631b0920a66a582691b4d116e109845a90334094395431192960c444ac480584263c6c91a47f3980a23f23e7d02703d117f62fe894a8f9b042c0828c948f6f1894305865a8f5b1edc616810317e5180e3018ca48a93152413f4447807a2f1a1bfc18706fd00a60148dd280bf111c51e40298d86138c35f80290426134c012805f201a0fe43d8405f87f21b0c27184d3004a00a435f860b04261eb202dc0f500b6017a3daca210eb6288a3d9c17310d11ec64ee87af93ce1d7c4f547ad8f4217d44d247a797d6042461147a58f4a2fac07d8bf2855b0b7415647a581fe041461d47a187e2380a349c7310a5218d232fc095013215ac737462184da09846d3405b80b603d2223c4471499180e07f8c008bfb25743b0895889d3196c2748b148ba338241368c1e888f1d8452443ed982a30c40518bf2805300a46e943e98566388a014c0291cb20fa41f68dc91ae50fb635f877b0d850fa66b9802904ce307a01bca6304ce096c6094029805200dc60c83e90d860a6472c8db507550fa63618e59006e379c6f4865f1aba17f4242867d1416378201bc6c31c1a396401483ab006e0a641f48db518150fa614c8e5907560acc6da8c30806f396424280371b0e360432f85fb0cfa1dc43e68eb91afd00de0148e59090a17441d586bf09c6134c26f877b0c060fa422385fd165a0fb442680370f5e2f6c6594603804a085c44c86550c9a17d417f45d1986230ac5058b2c888f32e470e8bdb1d4a00da1f4cda5105200da1b8c77b183d00a636180291ba50bfe1fc8b148053396424282ff00520fa465380ff09ce0dc21f4c1fb10ea39640fd82b311a603fc1b8c1fb1bbe0fe41f8891c805307ec3d984c5075600a46c382e10cbe18846a5402983f61ecc1d5802905662f445e68e1d0c060b846d492870ba21ec4402840f0882111c94387b50fe603640fd8e59015a18846ef865d08d61a4c1f88297205e0e0c40c83e907ce05cc1b8876e85ff3964242829905fe38946c48e1f11ea1e943d687af0ee247543d38dab0f421f3c65d47a7809e091217fc29907561e9c6c38d810cbe17ec33e884d0ee21ebc3e6928705fe352c1708ca68f4f0a641d580291b2a1e943d687a70f5e1dc43e3928705fe21ac59682e11b511ede08580ff19691ece71282b31b1118863108b010f66377a34bc2171cba4cba2e8c1fb0d2e389494387b7105e17443a68dde8d2f0acc6c4865f0d2d234e0908d4290eb32ac1598cb890d732cc65d8cb90c063a62414c7a70f8e3ae46d147cf806e1e9c3e382fe8f430b841d54035806a103a22dc61518d5024602b877b17120254048845108b605f42a0871319311dee02b82730e4517de3e785f68e4700e408f8aa48d2f4a1c949869685ff03fc17f47219232258c03689ac8e2f1aac87846c98072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb8c16b85f705fd00ae00387ae803700ac9f1802b170a008410a800507f21954302868300362c5212dcc150536302a0e1c9c1130226e443081b513ed00ae00286b70d6a00843178669170a085417183f9006a088c015827f05ae04741fb402b84de4484093402180421aac015412f803a070a096ceb122f61672051c25b0602127a015c3f9000a1a3401086ad004a1a9c01582e5000a19a4051812d0426184401e920b0476088c01a412d91260b5a051c0210d5a0094353802b000a1adc35a8669014604bc109861118d6101c79b82f31366216c11190852242403c96f84c108c2236c1ea826501d2080c0964265929624ec48b83f104c9101e01a8020825f001401086b5014609ec4d9402b800a1a3458a8005025e184410980210d6e0b1c33486a7005600f49058223047500ae01080050d6a2c5409782130cd21adc16386111e6e31ac179885b0d4e028c4d98223210a448480792df0372440448b893b0292336c6838bfb0056340a097c00500421ad413c812e85e71574372872882ff05fc9a542c7880e102425e425b858e30ea097c021000a1ad417989b280430fe417580050042184412d812e804304bc1758005004202cc12d868b0bf10086010800505d604bc10b866b065209e4302801a80430014346802084b7096c3dd8ac484b7085c8c94021800a0bac097866b042e17e401080ad0166096c2e9805f201a4f8a2e9c0210ba616e417980370c0a1aec7b081290ea61cf479792c50c52068443a45f9a1b2489a12dc12f21b20ca40fd800505d604bc3358217052e3acc12d900d05e61b1426f833f037224ca12dc05f0bfa0bcc17a825b0d76127e65580fd1bc50b1e63d8103192904be1fc85fb025e0bac002849f058e18443358217162a1fcc79b827d007a17e411f45fb87f204bc24f82eb000a0b1c308823b007a028c4d945f98d26088a24fc12f04f2001434681fb025e1b142458c6109a6009426f84e705e61a24175866b042e1fb4499871d1e6e478404c89b1018231742fc8c69093e2faa097c2eb025e001435d84bb05fe0f6616386050cd6085c32a863d1e6e325c11d85f11e36003442b92268603042407d8cb4825f0fe458a85fb000a0bac33582170c7a04bc30e8a050c620f6418046318ca6181435d84bb1e6e195432f80390d1a1aec25d81fb0f623774122425b98f631a412d8c5c8c432dc45c782b1164d17ee2fd803707f2187632a89b28bf709dc01b87ec8bef00f43088213047647743be87308bab195458240a38146365c05185d48be70a7c60a45d58c42304a2e8c48b0d8917366228c9309f63272274cb2501822cc2260c7a7183231ec0838de288b32b142fa43f785ae034c2ea401b9ec2006a1f6c4cd14850eae3068d70866b343c6294301866a345a179c8291b2e386c6f2425d8d1a001201bc25d006e365a08cc2f31a510246318927e805317446e9400587f2046435580910d8e139c002830102320b8c1d5826f0d5a009435082e7012200a40038215162a252c82a86030c2a082479b91e086030464355800502320c04002811905c60eac08c86ad004a1a8400280910c5e2c54402872a8123001408c809104e20b8c1d5409182320014048830185c60ab2048c1190d56046400282e30756478c180800502320b9c35c821518d6034c27a8dc10102010c0148007000a08544a58091047b1eb44698c1882331afc361811909ce08f21b8c60b04e208ec00580471fba264a11ec005055a39641708029000e08f40dc894a847b09c422c803d1515046636184e7047a046400286bf0d861dec10a82e106524d5c42885fc847b1afc6a9823c8603192458a423d800a00a400386bf0d8617cc1b84119800a1afc361877b0c5600a40038215075609c402191e30c1608f414c893101020fdc07b887309d6048408c865b201a19f446d83ed132201c418043eda00a15ac8378cc88603306418083ec87ef1afc00283ab04e2010c11e860b0d861dec10a85cd09d230c41fb85f71ace03bc83e814f098117de6f38029000e32e407f894a8b9b173420390cf0049173631582151e5e25fa274c6bf000a0eac1388043047a0854315860b0d8617346b3805d015226ec27487f301ea1c3c0c3882a8b9b1afc00283ab04e2478c14c86c30ef6121401480070b9a17ce4a584df136601bc46d45cd98320fb46198c2b0f8617ec3b88e9887ef08146a142fd84c6027213ac00b276909162fe900d062108ae2fa8b14800b00146cd420d8cfe173434041b98f4a0fda029c65504f100161fc800480a302b416290f6803747f43a9400580a2001472c801b00a609d427386c680a7014400282ad2202139c60e4051800a3964156889f0052006c02886c70d7e131433882e500a6415436c861509a6009479b8731210a15741048d29191606e407d8ca48373001c4a4891312ae051c83440538d7e0ab41728dd30bfa322c07d8cae80a3001472c889f0036193432a827500a6014435c84d3004a2c548fe87530d0e3d82029c01b000a396413a86550c9a227c014825903f6014c35c84d3004a2c542fe874923fa1d4c0608f6117d6326c32e869480a7396413a865500a326243d385fc800b001402886c7023e2632028c00500361954273804f806a1b0a002c029000e227c00d825911a21b1c35f896b0086269414c82c50456013c00291910152014c1668ddb004a) (ReplayFast.packedGroup 6 0x7fc88a8577075207d44b083dd07861bdc0b0911d059626e44fc43dd925a0afc4a241ff83fe00b21eac1f507a907fe1f584dd075244547a584e303ea15642bb814707aa07fc036840b07ba1e440e380bb01821264346897887bb051c43843d58aee0f5437b8161059629ca1eac14707d60ea41e183c912f203040e3878d1cd2481450a43ab92d200b426e911503ea0eac4f043bd9dd61d642cb873d005e1a8c35782ff1c010eae49189e31de6269a0ffc42700da1324406402da01200b42d491ad09a2171c0ff852901e6397a016c39d15a60e7488a81ff13ba237427190111fe213bc01284dd13222b445638ac3028e1c0426493c502de2a4401691f90dee0584686439d800e23d21bbc34b04f10dd602b809686e31ce41c6432997823a1a188c7a915150c3e2a581471f72071a186c54b14a6051c7dc43019576268415f8a2085ff177c2f686f321450bf6490895f12560afc4a142cd97fe34b41358d10825b04b45088a9284bb09745694265941e0f94548425d87ba283a096ca83025909164c583e312d908ae4c881a1141d070e3d48ac28373062c0608c510bd633020d0c16d036216940a38f231eb504b64ba89fc82330d341be4107869a3f8a066c473019a0c32048c325074d00b60c289dd0b4a051c2ab88e10b52138c2da83a9012206f41e393ad062629644a580c1038e1e443c3882102ce140443f8a3d0db2102c127802d1db620047008376812327742d281470b620ea41e68aa90d1a1ce40da81cb0f221e5c410830e80c301b44f0405d820604245f14029820e30da010c1b51551006e0608c62802b001c4b440058036008400a806100ba085417083f9000a0b5c16681151bb61b2444c856900522c54884809b0a7e48c2014c1150d9208546ed8039059a00a40be82fd1f8d00a608a86c920b249fa002c021002a018400d83f9000a00a48848091013500a63088bdd0d0a00f490f805d042a2c543f991dd0ffd006e1fc8021002a01841738215000a0b84014907b025a484c58a89010fe61f3432988db023209740fd801b00de091208cc11707ed00a609683f90042005403082e724260b8416b8b150e1e240400281a11e063b3401488db0d761f441ea87a104ba07ec08c8071132215ac1b841a1802a008403082e105ae00143469196825b005401083f900c20b9c02e89930052240208cc3011831018600a8021000a0b84173806104e609bc0d04061802a008417383f900c20854002811904fe181435d84bb045504660108215000a1844076c45916290186656801500420b9c00282710d8a122c1fc806101da04645a7894a81db008400282710e561a3486b8209210a14fc757406180420054170812d01da009410a800500c217d4308922a80c3018417f412d822a09bc16b406180420054173865527c5005603080150042001409681c307f206e483d805f0f9a0994188805700723fdc5458569162a436438b9109246247348a88177114a00ba0dcc021042a005409683f90bfa070c0dc8057158a2c5488482570bae17d2188c3bd171d070e0968061000a0fe401a86c50916008409683f9006a2c5438b81c304de2b1410a800505ae19ac344916a838700542fe82050c05061e2958374825b018400a8021025a061c02b82c71fee070a163c0571f8e15ac709825683870014010818700ae04b400a806103860ca42fb82d70cd6085412d809884cb2f2c5c8826916e5096e1d58f108387015c1718b331f8e3fdc22382d6825b018400a8021000a061c0e186c5091600140108215002a01840c381c30652092c362872b075609bc16b866b0be23cdc27a86cd210a1cc4293868d08f2121c0968d3683871cac1378249042a1adc17182c712f60b5c8428f0111e10686362848b05ad061e03081870342174400241a1802a061c1fc81b90f760c420c3c3f9002a001435b86ab047a0c42030c0150042001435a86bb07f201842fe823d1712484c58a4061800a1ad419480610c0a00843158015042a194c0c3805701322e242ea809d007a00e416b866b0be21b3c5a24187800a1aec11e8021042a1ad4194900d07f200541884061802a0084002827307f21aec32a823d0bf9006e12d8c18802b0684002801b002a41ec03081870d8a047c09087cd07fa017a0c3c1a1170a008410a80050c5618140c38f2f0ea61c44700418785fe01867f2806080c71edc4d840618342001400d801520f60184362811f0f9a26cc00a81a11a9a1b12030c0050036005401083f900c2094431582150d061c3c3028b850be2032c06884cf030e0c8c1be4061970a41ec4d98b89100618ac12b806100c6181410a87b1000e1a0c7008f3709ea19b42a088ff23721c9c1b4884f14e1068600286b50036005483d86ab038600d40d087ec8387008417186ab000a1ad43178669170a006c00a907b042a0fe44d987cd00ae00e408e8b3323ba4ea43878fc7205a1ca42f886d91e361b3c372839d10b6058465e81c283430ff408e87cc802b0994194801b0042085400281a12212101c2fa85d70c22095c16b80150bf1101e1328021000a1a2c19482150bea0682180c5f317d5068613293e304ba07ec1fc82650652006c0108215000a18ac30286bb024e04a402b8be117120b5c3108b290cd63a7458a865321ca10ec0d08875244e3ab41014265803600840028b850d6a1adc09380570d56)) (q (ReplayFast.packedGroup 6 0x3f5c26280351c6902f601680bd000e279c3b080bd8e3a02c405e802d159902f638e80b10ba2296421883a90b5a153c4ee88e511c22aa42d181b50bf205e42b88cf1080e252c26585bf106e20e441d878f1cae203c0e581cd027a02ec2fd8ac9017e2a4405e84fd08163e54346892e817b27740a084ef09f61b6c36e80bc817f05e480d8a3b029e166c39e873f04a609440f485f105c2217a05ec9dd017e02f405d880f102e06d446f88e111c6239452c83a90e0605d42bc8735085a3bac30d842b0e221ccc25780d901f207a422585df123105d63f287f508d605d43de8285071e0e341b792970edd17ee2af85ab1d8e1434561840b084e4aea2fcc71d0162174452c8431155227740da88e111ca00b41d4899114a22a440b785f7070a3fc22fbcf5b1e4222f22f9c4e71c6917ae00389e68bbf137c56145d181620a6486c83cc8b673e542fa86ab256d1286016884c85ff05bc38193c4845705642e840b1879207ec0dc822b120a242417f80b114410bfe1159109154227a41e18abb005a2be42d181b920ca1e6c3c7869b268a2572115c1b907860bfc4e8822b268a248a115c89b113a02c44d3910913920f7c01689e720ca39a441b889d113608ac2bb85a123d621144f1903713c10bfe0dc83c3094244249a285a307524cec17f894511b2235c5448a09018205cc0d881cd0f1a1e3c7348839216621145599037155d0bfe99d854f0b460bfc496869b0f1e20e442285bf142a132c9548a1885ff0ea40da822b0aee16cc0b983df05fe2b2a2d9c93f01820bfc5ad44a183720f0c01688fb11fa02c450e84a1268a2562250c02d11fa23ec55c9109153a41943cd878f0d36169404d857684573e540c38587173106e60dc822b134e25a47f68923005a279c44e89a7113617d488484a1114627242bb89e302de168426590b71d9226c4033864d11ed128635581870c0203bc447422b837225a40dc83c3005a05b425089e713d227442a881b7113a16cc8848f95030e4b544e487350aee278c1ef906509de16841158aca894307440168642837306e41e185df134212847f6896c8943262c016899f036a153c2d185ad111a44247ca818725aa261493487350aee266c1ef906509de3f5c115c79b094208aa17fc4c505fd177e0dc83c307522d942a39109030e15dc0d0834d1402294c790905c8ba70d641ab834b17ad0d360d781b522aa28220f2c5ab03c9061e355860101371aac7ca809b0bea161c0c342ff9e1a1aac30041e5883a1bc47938513069a48720dcc3c903f606e448b81b913420f0c0f285a30a9e262c34d878f107216fc2b284cb13324aa44cd41e5805a267a0dcc1b907860ea42ef802505fe07944a285510b46177c01281b5110e25544a885f5098e16fc41c878f039622f409e85770ba316ac93241e5805a25620dcc5d30ba2168c06083c3075206e42f584cd0aca01b4441883910861e3c3c081cd021e06c406c81e5141117ae2f588eb09a63c320dcc3c90f52038c0a381b88ba303041e1802d075208042ef802505fe17cc2fb84cd0aca220c4218ab10f0217449d045f795aa39f455645f38bbe168c06085eb099a15940368883107220ec421878f0f0e1e0434c9143030a2a222f5caaf1cfa2b5a2efc6a90cf2433a17fc7a91eaa0bfc2fa45d38ba60f0c0168ab911f623f40da85df15ba01b42f585f50b564724378841d15ce3c9c779914b143917ae01683a90aee0bf41868a1d02de212454e45df805a23ec26f8f0c8ba700b457c802d04020f0c55c88fb11fa17d47aa8add0ba616941c285768ba701b434d87910f261e1c3bf91430ba613143558b610d86484c3ac86890d0623247b045d38182043c2e8c0d90e2d152e0d88fa11da220ca165c18b09f20b2a28fceed03e514668088576889f06c4227450188f21c84037896689cb1a6c76890aa89a3001c1fb8265212d12f61f29096893f1f744094479831601ac39044738e72274222cc1452319111e27c8007028e2472165c1610dee0b2a1f7ca7b193108ae2d981730e06399c832402da15a00b20fec007132107ce4f4800715a100b60168f7103fa07cc7998563075213948088ff1045614ac26e904707dd101e4f18007158d0fde5078007134d0fbe1e68b770fa20fba115c82f000e08aa1eec9a30eba2682096c9fb025900b6885802c87ab418c3a6851e877b26e42bb43ab8182263a0ffc16f1de1044e27c81491c5500b647c8113134200b40898916805b4f240ff802d0aee044c1d583bd09ba45341ea898b1302480c8d743d587520f140fd89af13010ef61d5802d0aee169408984dd07520f0c1e48cc31346262c4cc899b03f625b412281b50992030428f8f7882274f2408981ff804a16a426e8f4b09c614ac1de4113a7920eac0ff811312a6137456a806d005a0ea42bb82fd1986285a17ec1b102da0c32089d3c903fe0eac0168113198615dc1d4892b05fa26e41e1911c82270eac016857703fe051c26e83a9222a3d2c0fa852b0a5a044c1ea88250f2e294c0e381b10a3203041e289f287ab051c8a7937711522b82089c14707d60ea41e183c90a3225e452980c10f1a1e443c98e690f0e1dfc90a8a1309923d040899119202627ba0ffc3ab03fe25541d581ff005a4f2426e91150aee0fac1d481f507aa01b41ee80c112f20f2437b8161059629da1eec30f02da28620ffd3c9005a) (ReplayFast.packedGroup 6 0x2c548816f13ba0ea40718265141e13440ba88ba81c700d44ee85a300162a444c8802d01c62aa489481bb147a06bc4a58881216203cc2658406835f00b489489dd0ac206bc20341bb8a7e21f20d7c53f13222a442d18a3d068e3c0456140e3806a26440058a9102de27742d1855107520e0c0da83cd037641542fb8ac901c6252c89281c281c7264447088e5075203a407181ae83771b64377828481c72a441f0816f147a01c414492d0806b004c0168035166200d41e181cb00160f240dd803501c6168c2a881fb07860ea439c821102de0f843ad8a2106023f5c17d84e50aee1a444ae846f0f52130c57542118eb62a82071c3c903f60f0c009802d1fda038c0e5c75b1575038e3ad8b2501c6220a01ac1bb0aa20f0c00581cb139211cc4e8870702de0f8401a89a7036e38b43ce87a30f0e1f8443b874f0d2208444d890550caa1bbc362932d0aed08460b781932632019c038824113c2194c6084035913a226c1e481fb1fda248c27e89b120aa195401a86e706b209e4635824b0d8a1afc78d848b0cd6231a0e5c1bb0786002c1d481cb042228245449269097a0f9445d93930aed08460e585a3037600b41e481fb00160ea439c80b120aa084438383e1061e08041a689f109ca24ca187c3a9079202c43959055036a0f0c187434d82de06d41d480b10b4615441e48d270bee3dac2bb83070aba22541b28d15027a099c881430f8ca610c418789f10e46290a187c16f075217dc2bb855d112a36745c484a08423168c50083e30422218a0e5c5a303760f240fd83c300160ea47f681cb151225140b780c1048a28c482a86550dde0d642bb827f00ce0c3a122d0b10996297455941cb879207ec1d480b120aa1cac329809903960f84122888309fa0fb2122c9511f3e24ca0e5c93f1d0a2a520ddc3c903f60f0c00583a9131626144b4873907c2168c0da875b134206ec4b692691c5a22ec27282fb0f3604f448b869108de4e3c4cd8577095213bc2a2918283770f0c4c5800b130a0f841e489690b461d6c4d081b50e0e1ce4446888b03f60ea47f689170d361e343c787e510da20e41b8874f108a0a04348899905de0bac780865301e210a426f897a835f12bc561404d805a2cc2005c013005a002c58a8013005a0f0c5068013005a2cc40d7802d0c860f0c0d7804d0aa20f241d484310eb628841808aeb02da0f8c2bb8fd70f52130a0d7c3c3002600b45068013005a0134598801307923fb401681af0aee07ec3d4875b164a3a1457041af805a0ea40f1878f1072400c3ad8b2501c7132c52e8aea809b1d6c4d0400b87521c3c02688e511c226444ee800b141e038c55483131efa48740e5878f1072400c2628f0323da40fc088cac3098e101a071c2bf0b4d002e02689dd13222384472870f005a0ea40c28efd1a4220ac1c0837d079a2aa42c481af0376002c12983170e721b843998ac903c61e343f2881a809b00b41d483c307923c0c1ff93650aee16840718201086201344e88a0913162abc2898ab303620bf422784c716b6019c06c86e2809b0f0c1e4802d07fe038c1008431004a4d942bb930d1e061ce4088804d13c2278c4d384c7036e0f8c0b68aca82230f0c1e4802d07fe038c1008431004a4d942bb8545261a3c0c122896d12d226644cd84c71fae139c0b4846b069e4d4a071d3650aee16842a2930d079207ec1e183a903a23fb40c280ef26a60d3c23584c50b7e20e43c780e313a20d344c540e3a6ca15dc78181110e5618dc98680ef14ce4d942bb85a10a8a3c0c52e846b098a16fc41c883b0f1e203c07189e11246278c23c8fb0822325a44cc8917036a04422d3d3651591144e97189d0883f155c91b43d78d1a034c273891882b7056c1eb841f243a0d3c289438fa3c21df41c7457981b20a049984571805a1ec227ec2f51ba912be3298f010efa4942250cc211baa099c6ba4429a0aa264c39544039042100c5bb436f8ad6384c7d7872b0e1219243cc403f82f21bbc0ac85a71d5e0dbc01f907e871f15ac709872b260a1afa1abc42900110d2e0168b24862b0d641ab872b1f262f84757411b8c5e1b1208cc4e70d861b1431e8e0081cf131c63e883d201501369b285770e1e0ffc1d481b5016222f47c9872b161a1e343c881190c920c1c18a834b062e1f94410838f18d621fc14082ef0816045c073811b009911ae3958b0d0c7a192418b8c6b1c021b0a225c69b110602c43c884cd20aa1cac3c38653152e4f64522411181820442218c6ad13ae2b621a6c147117a071c1a680c1128910b604e834f168902c636c86ef16aa15da01ac6ed0ca1004e7f280130043001c1f584a08027004c7f280b0802700d40109195005a15ac3858f011f5e0d6c2168013213e2d9447080e48027004400980e4885b1c2c78091950ad605e45e981a7035203940f5801900220252215cceb1bde13ec6fa422193ba0fdc56481b1159506e686888370fca06d41108b5a804306e4884802d00422b32045c5890a5a022a010c991006a1c2c1d48a9113ba05bc7678ac90bee411c010436f8432084c1b240e383c6038a0dccfe503710a160da8861159100d601a8ad083c706d445e41cb8362425445e8175827a4e3c564414f85ca0b6a05fcf23236900d638e80b1005a00d405ec5eb159900d63b0854f0e3a02f405885d103f60fdc1e3802d13ba2aa40f1817307be))) (q (q (ReplayFast.packedGroup 6 0xd1e00584f90d1a034c273875518520b720ddc00b244100d600580351e320d9201ac0e30b7a2c542de800b06ca06f400380e30b463bf41b380ef2252041c942852d0a7e2a440dd89b3006a252c2b08ac7068e4bb432984eb0e52338c78d4367800e038c4c84365800e038c52c800b0b7a00141b1c00707662aa202cc05915c5022e0f8912b01164552042ce570f1e4e34042887e85a328ec1688884825f02ac09743618c8a20621afc4f9096d01ee204807a86b7193c30f4359801646ea1a7c00b106908de0058236869b159c20a431580163192179c70905e50c46384886a861f002c1b3430780160d8a181c00b06d10bfe005836085f7002c1af42ef80160f3a164c00b07a10a5600583ca81df17bc07742898016146a142c00b24210a0e00584d48503002c7414265801614d2040c00b0101093621987fc846314c4118424b803e1dda120cee1117d01ee3cf807a844303bc1c241e582fa1c52075c64f01d5075e29b86b083971c347d541c3801609320dcc00b247d06be0058e62834f002c727417584b237120add131177904fe1208d7c81e703cc012907c820f1d1485a40e380160fe205fc3b30009004e2aa8a530f1a1e443c3882109de051c43f88270882063a005c02d0016004c05e403f805a2c52009c02d0026002c57e83a907860f2455c81fb13ce1ce401f895907fe02fc0f68a1d07c6038c54e84e516760bec2cf85a505021a442bb82ef052a1e7c84e8359118d038e016800b07fe02fc0f68a1d079200fc4f381fb12b203041e18ab9036a004c57e83a9085a2be438080df0f1a1a6c0e3859f0b4a04f42bb855f052a1e7c7ee834f1fc60c441bc40df87c61ce473487e510da075c1b889c30e9d02fe016800b017e15dc3d48add005a002c4cf803f12b201b42aa80bf0aee037c54e816f00262bf438383ff0402297457380e30ada3d8c3c182ff031e4e4c57c40e3805a002c4cf803f12b201b42aa80bf0aee037c54e816f0792279c1e18ab9036a07ec1d4869b22061e4409e8787271e476c57c40bf805a002c4cf83c903f600fc4ac801315fa0f0c55c80df153a0f8427e8a4913ce06d41d485a5028e2d5405f86d920aa2be206fc0df0aee1ea406f8577007e00b41ff820126ca0614016800b11fa23ec2d581e502b620ac29587190e2617c47008c6b0d7e47d47f18107069e3caa06fc03f005a002c4cf895913ce0f0c55c81b50752294c0a387910f0e037c56e816714923f8c123865706ed037e1d485a5028e31c201fc02d0016279c1e18ab9036a0f240fd801315fa0ea47f68a1d07c600fc0fb8431133e2b9c0b682bf14be2ec42bb879b0f3a0c1c3c78f670f0e0dc43d48add0aaa109c06f8a9d230615b48968b9281bf4d947f18af9083e292201fc00b005a00fc058d345133d00fe005802d07862ae40098afd07923fb450e83e313ce06d40fd83a9057e297c2bb879b0f1e3d9c1b893110f522b9c56e84270aaa00fc54e91830ada44b45a9403f8ba634ac14d8d188017004c00580e30026002c01f8a2315a60f0c1e48abd03f627ac2d180b112c21a6c3c6878f1cd220e4832884515462b8c7818aff0a9e16fc26591ef15d902c6009800b15a602c406ed345134502c6009800b15a602c457f80f7007e288c4f585a307860f24487890b075205b40d0857702ea10c457687a915c6131c8059067234e20ec06e80df0f0e04fc20f87c9060505d61d48013001627ac01f8a23034215dc1e183c908622bb427387a915c6131c6eb40b18026002c4f585a307920f0c55e83a9268a268c05890550e56293c31b865315c601c4073843115d900fe009800b007e044656980e3800e27aa02cce4915d900fe005801307860f2455e81fb13d6168c7f689610d361e3c41c803f15fe153c2df84cb14ba2bb201fc013001627ac7f689610b460f0c55e83c903f61a6c3c78839108a2b8c1d48f030ca6159c780844b0e5614fc4d1835b03da069a005c75f0016004c01683a9007e016407183c703f62c544ee8a0f0362168c3318a9104ca05cc71688bb0f3604f43c781cd0182252c8e293110506044411040e380b2277401f8a0f11c223940058013005a0ea41e68aa904ba1ce458a91c5071e15ac56486490ffe1a1435086c3098a08840dc817306b202745484059807e004c01683c3079207ec02c80e316620b240e581b10b4600b41d483e30eb62c9434d878d1cd21f9497b883306e215e457540e3807e01641e481fb00160f0c2d683a90ad610b48e283150aee13bc2a285a101c611cc4e88923134e27241f1856f036e1c1c0b98e2d1676278c3ce82810d5a1dbc4638b2b084a4ac2071c5a101c606c40ba894521f22a220bac5a10a8a384c39c83e302ea05cc27282fb16763f5c44488870d220a0426282eb05de376493f4175836216842a2893f018215bc5ad8a99099a47bc54a40e3941224b40da80c116b6132c2668a1923de285202cd345001500fe0058013005a01641e383c3037a0fec09d8983274a07ec4ee894b080e036406084cb162a23940bc88e120fe055401f8eaf22822b2202cc013005a038c58a80e313ba168c0ba894b079a2384472800b238a0e3c56486370caa194c2a28a3d15860164266884514ba20ec59a840682eb2384472800b002600b42e48b1481c74cec005c75f001500d685884cb14ba2b1a005c013005a00d458a80351322) (ReplayFast.packedGroup 6 0x144ca81bb0bfa001c2a784cd0aca20ec407871d162a2b1431c85b300bd02560c180bf0b7a002c00289950066001c0f988e5012a194c1c74095800e02fc56480bf0b7a002c00283670aca20dc2d181b50b5a13bc003803302f2039456987390fea20e43c780cf1076203c72b886d099a265434680a515221c1c1f0874f0282025409e912320d6072436c840b017641543958499147a18dc269806f18fa2b1a04ac0f70b7a002c0028383006605e42dd8eaf012a019c36c84ad038a41a20a0c69101b212ac8728ac6812b415404a40a58aca20ec40784cd0a8a00cc2b580bf000e238c46f88e50e1e02747e38f4723da1b6431b8a3d0cba41a40378141038a12b42268c7d014a0d5a0c1c0bf0b7a002c0028033000e060c4a5407b8ad2137c2d584130a1601ec24b90a1115a1f6a108c1590505079626f85ab0826142c03d86e5076d078e0058f8481cb33bc07241db8432084c17f40958ad63abc1818307007a025400b832f09ea1c2473740eb82f207ac78385bb03ca2cf407541838706001c0f98dcf076215ac53888e51f11043e2d184cd1cca211205fd33b006502e60058bc3000a07ec1d9894480ef16f450640358e1a4002019c34d0b7a00cc58a80bf006601dc01a810f030605142de80070b46252c05c87850f0e1e3c41d83cd201615940fd84c51f52236a0c1c00700662642087c5bd00ee00cc10480351dee0da205fc035000e29c4019c035105a00ca02cc237017d00ce0c1855100ee16f40f1810f028a00cc02c8b250226076c888411384222a8a02cc0330306043c0a281e3037a15442dd805901de0dec8888113119a415420286d903f60f343c8882104890dee0a285a30f0a1e1c3c7883b079a402c2b281fb098a132c1e2882306f64a143a18ad70d1a0fba0edc3ab0f09044e0a2911102ce28aa02cc0330306043c0a2855100ee168c4438889127e44443c287870fae20ec80584c506f6255426389511eaa159c3298eff1bb21a34341893303f63cdc1dd821d03b61ca2019c183021e05140f18077006a00cc08991cf00b220e41d5c78f079501662d1900b0aca132c02c83718eb62baa089c183028a3c0c533840503f60f343c8878f0f0e20e40b38565148500ce7c081850b7a2c9401985bd164a1c3c1c0857702c225841e3874d0225043e0f181bd030601dc01a85bb0b4624ec04288c31182043c5358409200642c441c8a271cae415436c8245a29e0f0c2bb410f8b463e0478180d914e601b4266884510861e041fc83ab021d00ce278855d0065078e0c1855100ee00d42d181e301de10541e8837107da235c544816f222209143c39125146220ec557900b0ace0f3a20ac5bd164a25148d1893f14ce3c0c4998db712a1078e0c18077006a168c49d808514de2a0439c81e314d60f8438384092006220c858883703f6289c43686550e9e1a447464409899a132c5398e4914ed078e53785a303c63c0c3c78a8d14e50fb62d181b52096468c1d884c5099a233c46685cf152a19ec51543d1828a168c2de83d10eb644e40da904b07623f648cc84cd0996173c033857715c62bb488987ec87a3168c2de8abb036a412c1d884c5099a00142e78ae105de1fb432b915c86e305142d1810d1e0615dc1e88371155d0f462a885a3036a412c1d891af099a173c36c905514850f3e2628dd883c704341fc85770752078a1e3c2e719f9060e01a882d03064ad41e3888b01de06f42dd83c2806716ec0c2870f1e06473c01943c780ee245c01a8981030615dc0a683c707970f2c1e6c3bb1d7d0f1e3c78839078e43421e5c40503f50f262788674878f1314265837b13350f0e2ae83111c26207a0c1c183069b00d441641839316060c1e1834d134601dc2d18917130a3f143f5883f0f2a15945878999027a3b1a1e1c34d006a4ad4086c18509e216ec2ae870f26a63c0c1c0810d1d950d364c592b5030615dc03b85bd076200140a685a3122e0bbc587878f0d1a20e47ef85651331060e01a898080ef01dc1e180e921d5020e091845c80ef0f1c7f680350b76168c2de800713222c5460288e106d2158456380830ae602e43c3883b2016131c03b88da817315440038a7122222a42041c00715a613bc2de8007132229c458a80831522109c7db939b11b5020e2a885ad000e2a440b791110e0e3cd203bc1830a16104c03b80830dca0d3405c43c79fda16f40c2912907873fb401a85bd06d10dde1dd800486d3001c14a80051b9a0d1e1d88aa88443194c9284085a66a29fa01ac0e3006a0d1c2de820906ee212444b8369000e002c00283651b9e07f455481b5010a08847f8408582de417479d8785098a1a34042436986ee0f0c76783688787002c2de800503fa373c1bb81470d1a0f0c36c86ed0dce41a435984c50ff50f0e0fe8147000e168c3b683670786252a1bbc5bd162a16f4003899112960ddc2d183c70ae61bbc82a850b1366236c26690b115210f1e34685bd0b46051c1e18fdf11b50f0e036884510e220ea1bbc5a30b7a4d94781885b11b6051c1b8c4cd00da2114834883b0db2203c3c387370e550d1e2a383468377002c34680d316ee139c3638c6f05ba06ec22b8c28868f0d1c07185bd16290d1e7f2834686d3001c5644367800e2b0a1a3c03501c616ec0038c0511c20d1c0eb857286cb001c54841d78aba13c41eb85f3140616ac0eb866f23d9)) (q (ReplayFast.packedGroup 6 0x20b42bb8009009e050c2a280330b4616f403b87b5235e0ec403980050ade0bbc0a0868d1375050e0278331034615dc2a2804f0012050c0d8833109de05a474b8171157a2a241f2918302e647ac56584251566060e26286fc82e305342a285a3235e2c3c36c878d0f1e1cac73488390ca641944228a9482d3002406ec0f701b9050e2bb804f029a002401985a30b7a282458783b10f1e001441c82ef0d1a21147ef8a14809f002401985a3009e050c0b489f9036205c453590d9150242ac1fc84050f360ea48ad81fa82e33b0c874808482d343b40a1414780161a3a0a1c04f001215dc01985a301c629bc4fc81b5105a230c4608545010a2a041f1856f14ee051c53984cd159605a40b9814314d5051e26b8f6482874dec9a9414186e22bb2083cae10eb62b8a027c00901ee15dc2a280330b4616f41008107009e26040a090030286051c17e8101089d05560fd805914dd050641d878710721e3c41b8e690362051c0b6902b26f24e32083c03313f2013e004800b0b7a00cc07b8fe8802700cc2de81fb00b22822004c04f002600242de80a7a1b22c92027c04f00123bb400980a70aee151449d814d12c203748748141127d03762de80330c8502868748642809f004c019892c802700242bb8013009e028406e810703ee43640d8854500e621940a1c3a907f9041e2bb80090026013c05080dd0362050c761810715423ef44c2414395fe3ef495a40dd8e9203749a292b4828342ac1f2870702e61e74555815511750376877814d0a8a1e2a050d3450aee004c0a68033009e4dc405386f702c233fa027c5770026002477681410142013c55180dd02e605342a285a3231a3bbc1dd840b085d013e00381410aee004c38e80a10ec621e43f880091dda029c1c1836b009e268c1f39362814305040d8857700260024053854502864d140a690ef014105563f0915e814349a484a88bb0f221e3c1f28787104220e446680a121a1050e2bb814d009e1c3c0b083f907520f1443281fb0db241547c9872b11963d141a28623199e1ad43a68cd48283002477680331446004c2bb8033028228043839345012b151427780330b5a25b40b793db1e763bbc04a8783098a102c50a88270ca6159c212845c828315dc009814d014e0024019804f1e0605844b68a1507f20f140fd84e7027627c4038821d17f22a1c665413b9e8e4154530921d0c1a43fa04ac54509de16b404a8f5a820f15dc87785451f4221943c88f1506bd004e00490d90026029c5404013814e15dc00993451301004e3a48085006627e42d6801314d643bc25e401382da06c47818a7307f20ea484b874b002503be0058d12819f00f401d8302814f43b400440a1898a151446789851eca051c43f8a95088a063a004c0090063038c4164009801201dc0718009006225142bb85ad14de2af40509345131502860d8816d26c60f943a58a8907f23c0c1d48013155d00c60198a088013028407180310aee20b40da854509de00cc2d185bd0b5a0214592814d076246bc7d09199000a01cc3c687910f1e1e5c483890305de1ce41f183010fca208441c857f24b238f41c688bb0a963efc8688ae10616199c05381710946103400440a181c600c42bb8033014200bc80d80cf13f21f6450040cf80662882050c0330f6900c601880e3014206d42bb85450b4616f40678107029a0ec47d080050f1a1e441778e69104241947df80ef127d041e9a2893a819f15dc2a2809d009e1b648d7893a8063038c0d180e3014215dc018893b122e0ec415f8960806315dc05080e30b7a033c00283b1076626040188a80819f06d42a285a307520bbc067814d1f421e444108fbf01df102c5bb40cf93020afc54040c58b7a016445040b9898a131c361869f12a9029610080b8814315dc0718fe5014200cc2a280a5144624b44fc8a011ce21f9c17786910be502961ff809d03ee1b648d78926814306d401985bd13f224b44b683b11f4200143c8840305dd025679d8eef087e1e0a03fc3bb03f501ee005807f03ee2a6c6b6823b048100c61f18739036a151427785a30b5a051c52f816d12361e6c3ce878f1cae20543c3938d10fe02840c78031088a03143bc8e77229e17fc207404f83ee05f494e8f09026e4d4a019c04f21b200ca027c04f017e001c5544033817e001c470803280bf05341e640359ee601ea019c5bd017e2c5405f8c0500be00cc2b581790b76001c052894b019e13c404a803503c9039635f86eb18d5025602f80bf000e02944a580cf0b7a0da40198983158e4e9406c8a7111b6159441b8839102e1e3c2ba8094819f001c05f85bd06d200cc4c18ac709964e9407880d914e215ac2b98e97029a4344834906b106e20e436c840b102e1e3c82a8f91079a095c0fd91670d224e7c25988db084a194c9dc40a580be02fc2de836907f600ca04ac0bf0066260c0038ac709e24e9406c81bd01de15ac0bc85bb0b462b0c8e8857b1cda16ac5018a590462050a02fc0330ad6384c05f8c050016013c0bc8007155204ec0de8867020e05543ff8f1b046a0c0a027c04f070602fc2de83690016373c002404f8b7a02fc1c1836900be013c2de80bf00664714562838480bf00cc02785bd017e0e0c1b491c51629013e2de80bf07060da404a871d017e017c1b385bd017e002c00289950d1a137c027405f812a1c742de80bf0016) (q (ReplayFast.packedGroup 6 0x3b74855933b143905560aa8405030e00644e489eb13a211cc99d83e10e0e227444d89a720ca1e8c842865510ee1df48864155880a061c598801314fa4cec0aa418780324654202818f0312415c0aac18702aa28720c3c013030d063e4e0803114f906260f68187006228740aa8a7c830f27244f489c1134e1f8c4e8418393ce4d8c4cf41818c8a290203ec07d0869043672e8e91004e0e84192825e80f301e40d540b9830a0df432c8655021a02e482a41539f8e2d141c08eab04e63f7205cce7506a6003c830406b860604dc17f401982e200644d88a4900631014009401982e200c41ff8019040202fc03580b9080a0fe48f283a9021a15dc2d2899f12b22ae43828a7c80d700c41ff8019040202fc05c899f12b22be40358405157206d41688afd23ca4ca405281450b9e45648cc81670b3e02ec2bb87890d1a204495f8ae71f322b7406fc4df05f102e601883ff0032080405f899f12b201ac20291e5157206d454e816f11fa029453e830d186a15dc0c38afc8033054c20280b901c6006205cc031080a03741ff80e300262bf457c870103da287405c83e311f606d459280a514fa46645d6857701be202c346803513762b747cc8ae682a7037420283ff03da00c40098ab9153a2bf450e90650f363d9c7e291e514f903768f2882c80630374885803082930c4439940dd830200c41ff892307f20ea400583c51382037400c8f03040225a404c810d00d615dc0b0814917f103764e0892302a607b44b489d113d6279c06e89c882a727044f589a713a2054c4e4418180620fe400581a2806300c45988171805a0fe20b4c00b105900662b5817d168a0274781801882ab2be40aa8ab881bb03749ec41558fc62a720a9c7390e0e1eca0a7c551139227ac78e89a682870f947dd41418426085c34682d882272ae457e8a9d14fa30d44cf40dd8f060f84383849e818b004c59840b9a2722ada052cab9076229f202cc2cd00b22ff41368d1a81373e8c720902a812b3d8482340778d8e121430c4059859a09a41338c02809f0cac1a0402fa38a0564141855f0626443c4558fdd05f618ec0e18bdc80333aac73a80730351004e02c882d0026025403b4013812a026c02c8013001200cc027802f20ee1a440fc85ab0b7200bc870870b0032424446a8808809f025404d80590026168c2de8abd009e1a347ef8aaf108a13344dd883707aa2aca050c16d0e75025602c882d0142026c02c8013001216ac2de804f010a1a341e892b50172041c0528095022502e65ae83212472142a04ac0850012168c42288390f1e0252050c09b00b2004c00485ab006602842dc802f00323e943858a3321c2424434881ad03f223ca050c5bd00b2013c3468fdf0012157404d801301ee03743cf8311014205040528aa3152a0f8c0ec89bb153102962d19065058639a439c8837108a2b8a050ca8114e60f8c0ec89bb14ed026e0198a09001200cc458809b030e1ed204dc5bd00b2013c01989f9076222c445781b5002600242d585a30aba1a347ef8a15108a133441b883920961f943c7896d161e0734404813d0176288c28a92bf1f8a102c50c8a01255e362a02cc01301ee002401985bd00b2031446c80a080b316ac04d93891fcd004e004803300260164052892d128a221c444893b017200bc80d8809127e1f8c4ae40b9814a004c00488890b7a0164027868d110e0c844a8854d128a24ec1d88033125a06c42af85a3164a25845018e1307c60c442f880b91fae16fc29080df106d05060be870f1e9a3d1c5a281811d562a2c0d440a58b7a0164027801300f707dc069868d09ce2ddc2f983af24ea3a040a740598012004c2af85bd238a08ac0ac8b5d00f6061c59240138b46004c02c80a5128a245c49d89e50296258448a893e80334984017870b2036424400c40a58b7a013c34680090b56139c0698b7707ae17cc4488941257e126c20e84130b1611c40528143028201da0a1c0d31122061a0a0c107010a4ad40a084c720950296637855d14c23a0416d8217190a21bc79b91790dad013e177804f02a9016601985bd014a00242de800303f6016446c809b0143061c03b409b94064d94377938f20aa0d3c1888153065d000e273800b01a6000c91290710d1a2ddc44881d7044e1b1c63784131eb9004e00485ab006616f44b68a09115e24b4458801313f20ec4825800505de034c3468b77257e104c8438a188027002401980130006075c04d87b4812b1bfc0d940199f4a1a8c3858a030b7216ac04a801900464a640c48ec7087619b204acfa50aba06b48bc929e80ff0b7c16e82331d7901ce00b8664809f01fc0024009801215dc2a28033009e0cc40a68143012a028486c8169022605cc03990691556133426583e5028247bc571407382e615140d884ef00661b7c039911f230647ac5658425030605020b4c169028615dc2a2804f029a00240198331012a02840d886f701ee3b6c0be83b9261a43bc20291990afa242442c87991c0213342658f5513762b5a050d37720d21ed42658e470d52286204ac143009e002407b85770a8a00cc2de8eed012a06c405083f9080a0ea40fd8865273606c40a685450182017c42c878d099a39a454a90ab15c502560a18eed0aee013c0a6800901ee00cc2de88b1115e288c0508a010e0e025420281fb00be1e4441091230db20dba0a1c04f0662) (ReplayFast.packedGroup 6 0x463457780d90ee61d3405d856d21ce148c0948ae7084a109c2538add1c2e156c20980df0d6a020a0fbc75b010b2c2c57e854f268a268c38e801903f627ac2d180331446038c04283bb08b1079e29d8d5483cb07946c283e91bc907960f282af057a37ca0f2cd93056e35920ecc53d0a5a3fd20ebc3b513b9072666088ed1a2906ee0dd8b1a8137002c016809a838b324419d8c88838714c429b8e8a83770a7c5b541b79b7e1cb20dac527118906ce35d827e835b021453e41ab963a2d9c1588b808327339c15c8c42812b009400f81a3243202520c7ccfb1bfa0cf470c415d80162cfa0adc01905dd05563ba8b6d09fe324419d8c5a81af056c6dc8d6a818b0314470401f818a007c47040c5800e226a011c21704264894208401f9182063c0aa80190426008c008801f042a086413c819301ae1b4c0ae86550189064e00c81fb042e0044194418f841622dc00c81fb0426085410c821d1aea2fd46a441559182055400c81fb000a0eec44d4155803207ec10b82130022007c0aa9132831b142424b418b804a085c87a418994e2061e00389c0830b09f4970827683070d641a792330475055658580d6804b009426986ad097502a608b80a9208243dc187415389d64b2a087c20903cd041e38c838081cf0a7461f84fb18e500c615a82a919ba13ec6d9402f8062004c76185bd01ce043c0179345164900be018801300120064073802f1d86043c04280330f6a06c42d181fb1cda1e3c41c884502a6041c04790b882a702142af801903f616f40b587ed0277087417a8d5a821f00c400980e702fa1c7c004855f261a1c3c42385b71c261e6400940e78062004c9868ec30b4600cc004801903f60fe41d4800b027602943878f030aba211c1888ecb0e62384c36c863701ce22344b9896d133217c42a6810f122e054c3c788390b7e131c4cd869f0231054e0d885a3039a02ec2d584e71c0211c424d40e79e06168c019801903f61544073814508b228544f88071043a06340a5d3c30691039e78185a3003207ec51388c314e617c408780711276039c53b847515b102962d18033014904ee018803300260fe400583a91d86168c0048373014b1ed404292b50aa21162018c0190b7a00c405283f907fe002c177891516621c3c842814b02760802052c5bd014a25a41fc817d1362226c00c81fb00160bbc48a89c10e3e27ac598821d0ad63a5c06d816b07fe07dc49182f518d635a43a68d5e814b26c42de801903f60fe4005891513822cc410e8f0313c201c40528bb918110296018818b0b7a0fe44d8800b138224545988f0313c20ffc100801903f608741778123023a2a1c6bb8e87098e029423789e2806316f41ff81f103da248c4b480311e0627840368155136202640a98c1682ab16f41ff81f1124600c478189e1099a07b44b483f91e8e4154005855d0db22704977857682a700640fd82f51fda248a0a7c14f055e0af4697414f9a220adc68e414b9e8e41542ae8353243904ee1ff8f470caa157413f8123027505266278c53055e312a07dd00f09ce499c363864d218503762878ebb1a75020e04184628163403c3d540a587220b8c1bc407b9a1e313419a401981c60062018d10916610066018815314fa00c40a9801901f6287200cc03102a6279c03d8149003241540a78f47080a1b644cf855d014a0ef200cc03102a6006406e8afd13ce2be42028ab907c631dc05841498062054c06e8afd11fa23ec4f3807b153a0f940a58361029e044c0c1815502922bba0a7d0750031052e0b9803102a6006457e83e515f231dc4cf87df03ee4d0455c40dd8062054c4f384052212061c55c8a9d0296267a018c0dd0062270206ec18700f6101400989d101ba27ac0a780fb12d2269c0db83e30eb627a482a8f470db2157440e8576829f101400c801301ba061c4b489d11fda053a0aac3c50032100432a8a61254a1afc09182dd05c62e1a03dc153030a29f403d815501f610140d1818502a6062478189e7133e2bf456e8ab9143a05141f185dc831301ec0aa8405034606140a9811280f701ec00c418582aa068c2028013030e03ec4d889c113d6269c4b489d102da154478e8a5f13921e747818787246e27820aac15302aa03740c2818701f62be453e8afd133e287463b83e3080a2ae20c3d34500310616018815582a60374598415396160062082c6df149903ee7f68018818b084c91c887a817316ac9dd40a1924a00244ad409ba49a2be200cc0e302e20062030c1450aae026a00cc019018a10140a9815500c2279c53e895915722bf44cf80b90cb22b740508a671439028652f8e41014102e6202806113ce029453e8153133e051455c88fd11f603141b5801904b20a641f58af901f6061412782471fc623a409b832319ce336439982430b9633ea030c15502a6101406280190026248c4f589d112d2041438780610172269a030c55114be05b43ce87871e0601840c94105880a004c0aa8b3081f7267c2ab89e712b2080450e8d27136e041407d8e4282a71014062801902fa05540c381890e1e02742b581528313279c0528ab9036a29f40be8af9233215dc1238fe312e204dc191932a830f004c9b38b3082ab2454062c01902aa03742028113002603144e489eb1382274418483e120aa4ccc6fc41138226279a0aac187080a05540098a7d153a2ae457e8fc50fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x104a048c59d0c6611dc0414089a396110c20d40798112185400c813100f2195435f86c7098a1b64005801f034631ac372810d005a00ac42d833720d22b32044c0790caa02240b2865502621b1c26f809082cb09fc005810d168e072486091ca8123195403c800f20c209e413f813114c21afc17183bc80f3022436c802d0032465403c81771e1e054414c885a80f302242b580790016007c17e80890262002c00c829507aa08a4847801f0ad601e40138e930f960592044c019005a080c5a8800b003200b410182050112195413f82291d5e1854098801f01220594372823088272764041409180320a5400580890caa09fc7578615037e054437d86cd01210f0636a8746820309ec1e040fd820603f45f340f9820203e2014cc3d021600a2010c7b7004104fe09f84b484db043401682050391008601089aa84d7214c136826b1ab50fae0e4810c864f121c7a1413980160e4c09c832687a31b3c99343c1972e26ca1d6c0e1074d0d8e98e89b284db09b44294343837a0a52194c1132135008601081d3800e0fac2b841cd8caa10620d6c151004d008601083eb1dda0a52086c02d021a002c53e410d80160eb453883bf21b200bc0058a6b00162a041e0834306c6168c004800b005a07349a28981003e0ea41f281ad10c604f408641cd80162704194800b12760f041a181b10b4605cc00c800b075203040e6878d0f1e39a441c90ab03a642cc2b280d914f2393453a4329805e0ca21e0c00b006627021dfc15b0529090e3558242875b001c1b1c00b13810d0e00589f884d307f44b241e1937a001c536417f8782001c1df40f9936a30f407c8c80825719c414b40e9954e001c4e740cb8686373202ac3630759000e27380e900aa04c40698127097e01542178e810196000c3e8412984be19b2065c05501a610bc07484e7024e104c1e8405581d2139c10981e103e205fc094812b00aa032a0f0c8a7084a1072065c4e701d210a410980cb03c20d5c20f897c80ab015413440cb89ce04a406584268853010c01e8126884f05fc6d8442589ce109435586c2884b084c3088246883f184411d8130883b00ac20ac7b1082300cc566409180320a540638090875b0eb44ee440f8b2e161c021804b092d0eb61d689d0881b451c58a4299805a00ac00583a90f622b345388033029a283c8918e53212902c614c80b088170a6466f415d853205720c1c299030502a614c80a888130a648d44185853206120b5c29902d503ee14c80fa81bb0a6406e41fba5ea07ea012c02503f505060a081fa85fb0bf40fd41e383c607ea0a3c14703f5000e00181fa803300640fd43d787ae07ea202c2990aa5100e2f981fa832b0a640ca42ef85de07ea066c0cd03f50ff614c8c0e84eb0a6413a43fb85322f721fac29917a904be14c812e87df0a643ab43ed85324a421f4c29909d90f9e14c904085bb0a6416e43e385321f6a1ecce8d03f50f5692781fa87a7432c0fd43d18eaa07ea057c299015d0f3e14c848c87970a6458843c7853243da1e2c2991125007614c801c87870a6475843bda50607ea1dbc299244d091612281fa876b0a647d643b385323d121d8c29927650ebe14c850287570a645d443a18532403a1c7c29923550e3614c90c2870b0a64997437fa0e207ea1bdce4b03f50dce14c929486e30a64905436f853248b2064c0c903f50dae14c8be086d30a648f14361853242721afc299232d0d7614c90d686af0a6473940b7853202da1a7c29910a90b4e16981fa845308a40fd423f853208fa167c2cf03f50b1616281fa81ab03540fd428d851a07ea145c28b03f508e614c823884770a6411d429785320a5a164c2990591034e06981fa80ff01fc0fd434d84be1cba058c35d01610d2662782b718a90d161a282b5055236b21a2cc79053a31b2073c34501ce0ad415b8c9f194213ec623403198ae00c467485cd053e338427d8dc281cf10ac1608c40806300c40738c40868b33a42e682b91a12387427d8e26866b38846c182b31bc5053e0a78d431a2e0acc6944329801629aa191c6e50dd60932190cb31028a0c3695a899e861717948de43098ce2020a180c0a5166107de7f68b0b1439043650192cd0dca31ac08c406183ee0182012c025021901fe012807e85fb00946a34147804a051a17dc0251ec9022e012808a85f300941e14119804a0462177c0251ff50b7e01283d884b7009412d42dd804a1a5a16dc02506fd0b6601287ce85a300943ff4223804a088a166c02507a50b2e0128800849b0094126424b804a092a0d2c02503490b0e01283f4857f00943cc4283804a4ec213ec02508d109ce012881e84d300942674267804a380212fc0251e6d0966012907e849f00944334247804a17d2122c0250e65090e01293dc826b009409a4241804a409a11ac0250ff108ce012851c8463009498b422b804a4082113c0251ea508660129036841700948fe40c9804a03220fcc0251d21079e0128f1a834300947b74143804a3b8a089c0251ec1038e0128f2e81c3009472e4085804a2172041c0250be1009e012802680c3038c030836b003e021438e8b0b268a279c4cf8a7d022605142ab82cb15de020c0a18a1c810700940f88e3901c214b40f34061810a1c042d88b0b268a00640fd89e7133e29f454e81450776155c00282ef09ce13cc50e816d034201847d18fbb136e) (ReplayFast.packedGroup 6 0x4606580b7019605c449b84dd00ba03dc0498017013202140168025028204c400885a909c60bbc4bb80cd0b32125405185db0b8a184c19790da814700440b884dd00ba00940168141019a04c427185a90b32028c24a40cd819a0b62065c171010a00b40128141019a04c402e801109c60b1448c82d8816f05c466180b7010a009406589771b99032e8858171126e137407b8feb00ba0264016906123a60af4326884a816f0044271802d195e381c0818dd2810b009401681710282033402e84dd0022330c49b84e304820214174824901ee069c04c80f881474044211405d82e224dc012802d0262078c02e8186804b13740088171198624dc271802d004a015481e852d1e95009607b80a3080a08f200dcb8300360a741558b9a80372e3c1508bce802313748858171198624dc07b802d002204c400d805d209a050406684e301e23d2c2ac86c3071631bc17280251a7a4b3c37b8161016e033c60f80cb184d033e0678dd30216381a067c0c3015102de67c8bf90216339a02ec0d500b902a6134806d06ce275200dd10b02e224dc00d8011026207742d484e3005a16d40a085c309ba1b0c63786c70a4a19bc1728d79028d00460b881dd03be330c49b80f70b52138c01693c900220d8405492b9003602dc26e80f706c242042cb81a7019e015494280ef04b1069e07b828f000e1402067cbeb18160ac460c40b786ae107c24c40a981ee05c4008836103be4f2401680230152037489980b305ca0edc0788283005a008c2d484e309ba1b148408641133a0c9413340a9805a03dc0b8801106c2008c0ef93c9126e16a427180a909ba42043e8899d093231fc1b880f106320a0a054c0f702e200441b08cc3126e138c016805509821374826401182e2077466184e3005a02dc008840f035e0e8c02a401182e2077c0ee80b7019e004401680f7001a069c13384f50d061a248048cc30b52138c2da913305460f141f384811d16089c1e086cd00aa0ccc05481e10712042c6e941af808600f426041a7855a0f1c69e40cf81ee00449e4910b02e224dc2d484e3005a06bc00d81a70772033a0d3c5d7001a0f1c1f381a6835f178c2eb81d4819f26a42f185d7019e060c1d185971282103c24b80490371033e1169132816f0c7c9e4910b016e105c3e880490842069a05bc1af063e05c40ee82e12792442c2d484e3005a125c24c859708e202dc4ce868906361bcc06782c302e2330c190817122164024661882e8643001c0608a3d05ea31e20d7c31f01ee003417293c922160f1c1f381b9035e1afa18fc17101ee0034170893700360c7c1e283c704ed0c7e0b88cc309c600b41848dd31916042470343098612075c4e04309800e0eec53842fda15a402488583dd132105c60b880f710d10bde1b389e0820b40240824253a21616a480381f2820b442c1ce401b8036270417b910b09c60af480886f68037061c17b910b09c600b41298b0b222a40440fa81610dee3fc400d83bb029a3334685821d0209006e4fc8981003624ea129c2f72216138c016901104a5061e17b910b09c600b400c837f030d0af6016884f0682058409b917c84a71bdc0b080071fe247e41294187805a404426e81610dee0af4427818685ef138c74082f7026212646e086c685ef3a04204835f09310af637b809923f20a3c613411b8c56046a147c28f0c950a6614c8b6916f20adc5b8429985320abc15e8b9a85332f3c1598b8e84e3011410f425399fe213c22389be8453079c395421b800e248a07ec1e710ad01761148e28805300a461180fd00ba2fba0c9c1931be103e66118bf10206305a014c0f90051052e10d82530296301a129c2b3056e302a10dcc1b181a0abc6184193857a358a0a5c2bd183105260a58149056a17020a5c1491a520aec68840ff876e083a058c0331355025632092dc81171e7c37b403f8016185411b809500160f2c01f835d01620ec45b1808b075603fc13882e30d7d03fe05f803d170d02fe086802d0641022e005808b0ad6157c37b40b1832633ea045c00b079600fc1d8800d16c6321c01e835d075600b430a8fdd035214fc1649345046e02548428b3116062c940608c7917d2322464680ff06da30e41708c66807f0a6401f82fd04a500fe1ae800b07420a641e583ab04361b6417b82fd075e1b2c18486f7016214b42a18237021a00b41d490d9007e404c0a5808b164a2cc405f80c1133e0514621414b840201845988b03134244440a2814a807f436401f430987560ec401e835d00160e8414c82fd075e1b34144861507a21b2c184405d936a0172184c655170e1cc429383270d8a0b8c1d3823685fb08dc0058587076200f41d585ab090e0d4c37b83a70caa3a3c5c3429980160e841e585890b32125c273825305320bde1ff82c8853300b48bd823684a70ebc36583ab00160fa484286f684a3189418441cb951e00cc4e341c9839609ca064c3990709015e5df833b16dd008600c829502fa1c3c010805706f90086098817d0e1e232c00580790ad6059400c802d040a02440648b09004103260be8131119602440d49273050a03242a081371ef9059691788b3035103260be8381119604c4005801f24e609440644091823a49ca02bc395063e1b3c387817d05ee0e04465856b0016007c84c8f09253a015c01d850706aa1bac013809104a61b3c098800b003e)) (q (ReplayFast.packedGroup 6 0x72c2b58e13003e00b406d826d203e260c1278b450672021c01c8b7f07e205140588d9f1a660bd435d83d48077002c01780791166072c0168199033a00ec1ff933716ae098c1b141cb8016007c12141818182087462d402f80161cac7d78709003e192401783be81d317540d4408f87b6001c01981cb159e0f840744079a0aa002c84286550e1201e400c803f077e023c96d8cc7144901e603c90850a7e22d438485370caa423c0c0800b003e00b410282c902621afc1df8343046e097c30a827905ce4e9211bc00b003e09cc4ed4079877e08dc0ce905507fe0b247ed8078846f415484283bf0e1214fc0c0800b003e1c9413f804725ca0d7430a815100f2038413e422d859201e2113c03313b908960b0850b061508461088d431a5e0ad462a421184220b041a442119a520ae4629420d936200cc52441fb8b36163c2ca858907360f0a0efd11f1541063e0ef818e812700fc086816d01262d8a0fac391076d078e0fc83ac83c330948ef8c0883bf355c1508bc481270e4404941dd801612949dd8ea083b713c437c41d7803200b40b48b14835b055c0d641d58086182c11f416d831e05b415c8d56838b07545ba416d838a310a0a3d34502c1015e02b8ba082232b3408883f702da27740d8814704ba0f9454881d7200620dc4218e690f0242cc815840701b239343568ac306f640543e08a3c83af133426582f723de101a0a3c9dd00222b340a3891a83ab2d0c15882b3191d074643d810c813704342bb809b0dbe00244f441c599220cf464441818ad606020ddc1b1261104a6377801f0dca1bac0948439010506e610982171a79064e19a8193056e0abc6c841af9c26020a089ce471dd619a40894065a3e201943148f5c8357182c4b1404f80d6013c06541a78b2e10dc0714189802200120c3c741162905fe05683e701dd05ae2b582d082bf003411d40b1840a02c451c4147899a132c46d91ef158d051656084cd157d009e013894c826f009c49a40db804e25340038924813f04dc31082b505762da2036c6710cd234f2034c027124900be25882be804f004401380070ebe247a013c94b0e9200bc0138011164900be0098916804f0044013810d0026248c4ac80331fd1009e013802f004e00b449681f5080100be491892d00662562013c01902da009c730892307760514017893f07ca22ec4ac402f805e2562013c01303a2004410040138032009c2af8069238a01b401780cb1246004c49f8033011e24b4499816b07ca027a036c069004e0c4400c91c500da157c78f891f12720ddc11b84b1028e036c15f4147804e3c7c00c8069238a24e448f8377046e3ba4494855f127a0f94047893302d6027e10e8d74811f12c4188806d20aa01f637582be80d3009c78f87491649009e0138d9912b1009e00489228037004458a4001830e000400583a1059e01f2000c4f1030e185c27a80010036194c379401b800213c40c3861709ea14c429287310de500062c88583004e000400d8069253607ea034c0270002061c22a86c68037061c1ab808f003616442c1805125e500060138001030e14bc298852509061194098835702be09bc14380690c69009e2788187042613d48e38027092242ec0a3817f048a2e0c315809e828f061c1ab815f0c8e0a1a013c001030e14c42998305004e0b148098356804f14c475a801b09ee009c27a800103120cb431f80190426164427a81470022469458a4189830e0c4c32b8e8082ff0b14107830482bf2e0c00d8491031100060c3800117162e9415b81b909222eda047c52f0a4a138491d4001830e13dc27a8027065e4b5c1a8838306622e940bf87ef0ee22e2c0008b23092208345db40278b26009c00c8595174a2e7c03e82c5035e2e0c1d28007035501f62c8858303f5009e5c581870096084c27b852506ae023c00d81a700fa0adc0138b26811f061c1d0830706ae012c27884f70a5e1494248848303122e0c143864708ca023c0af41b9974a0ad4591407d830e0d5c025821309ee149400d81a7165e009e24280ad004e195c03e41af8b2a164c1628b83074a0e1c4e841ab870e2aa204fcb2317162df45838bbb013e09843ea41a7834e08945c741a7856a0b045cd418983122c9c14e8b1e83130aa414f8b8e830f137c2c8852f0b06149424a849708be11741b582d2826f04dc3104183835606ec152829b164105c61af803f20a905765bd84b882b3071462d40b3a67e0edc0598716826f2c7c1578b1880d703bc03581370682032a082c02d149103f61878333019503e6676829b19c903c60ac90bc81df0c0c42780ca81ab0a5c2ec85e70305033e30880470475032e0658188819b183424883d0819704341fc40c789d63bd205bc5ed01f902a602e834c81470eec0eb4099842e0942049c15d018d021618a801e80db084400f405d83b6007a012c6ab07dd00563138ea280230044885806d12ba01b402e8105004a004488584e31246252c7a58519198624b400a91051f7a24fc4a290c5127501b602e8105004a16a488584e3005a401c129806d13ba00549e48ff1220a3ef45548a7115220c4c0b68c631dde26748694015a2a60052036c5a9200e04147ab8a0e80bb004480485a912c2401c088402585fa00442d48b0b2066245a00ad0111fe1004688a84dd02e2330c49b84e30022297420382f70992308c054806d0029) (q (ReplayFast.packedGroup 6 0x6c40fb40579362002408240358016007c01a4029804a19ac005801f00521a240078161006b0c442ae81ae80530094005836f012201441cf83ff014213c401a85bb03e20c9c1a58029021a00b459881810fd900a61ff81f103da0094005836f00522d247f58e3b05ca4592014c27705c200a201ac025014216ac1df839100160dbc086803509ce016c2c5818d00ad016e012800b006a4d142f2839f00a202841e485ab09e21a241df8391012219ac00f847d014a3f8c0538f27214a1c6c02d40a78a5214ac28286d7010631ac8b940a5804a014405084f1073e11f400583bf072200d49a284e7014e1794048806107920dbc0528505243a089403840a58b5613c4344800b1e4e1bd485286cb0149029e2f28133225e2d1c1bc82e1024d029603083bf001600b438f854104ae10ec038845102ea1fb202dc4f11fc632fc89790a6806b009405085ab077e0ffc344839100160dbc0488051073e04340168201033a067c0cb80a50dea429428486cb006a162c584849703661fb201ac3ff005a0804012839f00a20f242d584f10d120244335800b003e00d419389f50496016c178827700521ad45cb8136814b16ac27893bb00ae11f2050c3bf07220094005836f0122043401681610dee4d14274815881230144005801f077e1a240894089804a002c01f918f261501461cc83be804b022401f8051004a003c005801f021a0efc1c88397171a07140b084f10622141c2ae86eb1c260692044c02501220efa028c02502b60244012815b072e003c005801f005a0ffc02886070c7a194c04485810b76162c10081210d5e0c4415f4089804a056c1ff800f072e014432a803f0db20e44005801f021a0ea4044811d02420be4361857702c20b8c5ba813f136225cc00489b903ed0226005802502b6003c1cb83ff00a2195489e803f072202b4086802d07ce09d40ca820116ea201c4c9813f0419014605680c9005a4a9435f86c704020b9423d84890b7623bc0f44025877e009401f8051005a002c1ff86f7072204340e2882d16620a4475b813d003e499c06f808901820f343c88787014208040ce81ad02ba42fc3f640a1805a07b4019830d02ce1fb47f18b0302de46d42c24051815a009401f800b0dee0e641cb8391003e0ffc86c805101a2047409092a50d8644f403082e305b60dcc038d345001600b41d48b030fda0c0425081f707ca2bea028c4f1021a00b410f83e7032a35543cf86a516ea149c1598b25017e43345fb810b19a100960288391021a05540288391021a21ec056800b07ce4d140b0850b008202ec086802d07520ffc08e8121004a1b0c171806116620c341b980a522b21fb40388ada811300b405340518016022400c8391021a0ffc028816d079e0fb435f86c705ca028405882e3258102c6016906d1c760802050c01902460b8c0c24051802e0142048c0890122028400c8391021a1cac1e7816c8143006400581d50e55024600783970722002c00f810d036a21ec17c81608007080c001820881130b24039408798d6097c8b8808280fb002c03cc1a3002501ce4bb83be804f47045484013805a074c00984110ae1004e01687b1000e00b4007810d07520b24098807300f200ec00989b30362009c11088db00e2467c5664079801e07f2039c02d005601cc016841480e708b482a405f868e2772017c1e7062e0bfa010c8570105005e005912103aa4a92009c02b02222642007c0130016003c9bd856b00f200bc0be81651f8e181c387805f0d9e007c1df802107020e541c882c90c564d140418267054e27641f1400f805e01e400580132396003c90493330722005c9a282c90262472c0bb84430ad6022404881a8802f00bc0058013239605dc0078017088615ac074802f00f2002c00991cb001e482499983910d9e007c039801923c200743868267054d01ce017800b0026017c01682050111017e017800b002601f49998ee902f215ac03c85bb25ae472c221800f00be00b43df826300e63fbc04393010c264ee2043c17900be01e401785bb0016004c03e92d72396003c016856b08864ccc77487bf04c60b2409886cf003e039203ec01300164dec1ad83be80bf004c017800b01d607ac044403b8056283a009c013268a0a5400993450592004c01d800b00f23a04217403b802604c406983d480270efc01d856b1c2600bc03c800b168a004c12b927f02f606a41918bde802701f41df8b45001600bc03c8019071e00ec28b81cb0ad6384c00f805f02f606a400986e50dd63564034c2930105017e03e83bf168a002c017807900320e3c01d85170396043401683a900be2dd409f89b100d215dc00489ed149606ec5144069877e002c00f856b1c2600ec0d48539005e1b94166405f801600bc03c8019071e145c2b58e13003e004c37286eb02a2055c126818b1ab1004e00c810d00162d2c1f3801300d204ec4d840138aee0064086802d0012004c02f80c10f1a057473489ed149642ac514407d877e2d140178079005a15ac01d87bf245e072c709800b003e0b24098897724e6010403e825703c61924080407d803e2f7c372807c80770efc005801f0076021c05084df05f5028603c8019001600bc459810d16ea072c2b58e13003e00b419f8195038a099c372801305ea26c40048a488027004c0504087801600bc03c88b300760fac0cd810d16ea) (ReplayFast.packedGroup 6 0x13c061894b15520fcc06440c38172030406181ef0193013c1138acc8187013c07b9117009e030c76184d921d603644c88a910b5e101a061c04f0a3d03060278aa8817f3f9400389e8817716240de83c2813b013c04e40af809e02bc00786890ce6085c00880bf083a05ac04ec203013902ce027841d00a102be027800f0d12085c008873d0d660464059805080fb013c0c34063801e102c030404d8872095431a401f809e007c00880bf00c202bc026403b809e018a00fc04f017e02bc008807d0182003405d86c7098a007c0d180cb00561ec442d814d159a00cc2a2934300750306027804c80fb013c00880bf015e195403e804d92ee013200fc0bf015e007c2ae80c10caa192431e807d1d02114c14685110dca020a060c0bf0d7e0bcc22d872a817f02bc09840b9809e0bda057c011015d02c602789b2815f005c0278308809b013400b401d8dde0072053c72b0e621c340f3400980120842052c0090371027e004809e8147002414c40a1801203f2036c00900d902760048148813700240a54031801200c204cc0090325025600480e6812700241bf409180120502045c00903c9008e00480228113002406e407f801201fa03ec00907a501ee0048d6080f3002459440738012081a038c0091bbd01ae00482d680d31cf433b4037801200da030c0091a79017e1b482c480bb0ca414b405b8012081402d82670421016e0048213042e01ea02bc009031100160048011000a028c0658055004608cc20e8b1500a2079c37386a70231014600482050291013e00483f8809b3734061805e8083244411d403f801208140a7403d801203ba016c0091cb2002469e800902fd0096566894b099a2b0a00ec00b0e550066004814e802f0024002400b8012002c32a836900ba18f432481b5002e157476583110e1e097c027835901c20f8c004806d0231005e004800b0caa0da4077806b002e002432a800b06d234f431e8649015a0b7414c81b501de010400c80d505fe0e6c18d8099219a1b0a00cc00900d603bc02788b902c5005e04e927a802701243e9400b8c921954007823b0766002c0238306801f002472c400b8c92017431e865504760ecc023800d00160c6c034400d80120ab2005c0090c16195411d800d055a04ac1c283b301aa49141ab80e7271e0fe487e885a801305a4004800f026200fc005835f06e20dbc8908025021a004c82a918f009a026c2bb814d19ca312414f8cec802705a401680131629003e007800b002e006403c400f803a005c007401d802e00640168b150012182c0284017801200fc012810d007a015c049818f001600241c685db00860a04012801706c20074907832a802f005c0044057801600241d083cf076a1b1c02b80fb0fed015e0128b62807b00f4004803f005a015c1e78dba80af00f4004803f005a024c1409055162900f6164802516c6002401e83cf0d8e002c1d087f7002f005c1ff403d801200fc012810d0016024c0c781d50d8e245400580090b720d3c96b81390e82433201ac26b03c1003e00c802d0819002600481d70012006403e4009877e00240078025001600d401e917f144900f60128a250012003c012802d0d1201445988e8705924d140078025021a002c248801d09264eec2bb809b039e053407c8cd6806b0b243a184f500124d1401a85890b1e0e4c0e0805b001e043400580af043e022c43d40358bb6002400780510e8613d401280350d9e015c153818301ae11f401e4057801e00b4598810d00ae16040398491277607742bb809b029a2d3202bc0251d16289201ac743004a0e9a004c0250016007c02d800900823a842f280350bb6178c0f140358592002402d800b1d42058474f801d050a0104989813300ae139c04485d7023601440838061006a061403840898016009400f82671449015e01280570b1a0e9a02bc3110aba002c00f81c880130b2402d800b003e01cc344848b09221a0c044851505f6097c02b8577005a265c0048655195a00d42a44057892612040058395019a0e4c0db4009821a2dd443d86d90012015a044c68900a200b405f830d005a2cc424984910176002c1d481c70f221e1c4108089129e14340668543243a064458140898aee026c8a74073804a289202dc0251d0d0146005801f048d00f605c809a806b04741ff402580e600941644029932246dc4d14025804a19ac1cf8029015a3acc240849303ea03240e18dbf1dd6014430682890b3a16ec29c803d08ce087c0308bad006a232c0ef403d804a00a41cf80ad019207d4028800b0dee00f402d40518902124c6df84910016448479381d1007b051c1f340298052009404880510016007c1df83910d12016c050803f04724c2c044803d1fc615dc04d809504ce1b5c295853f035204340168b31160607fc18640a18052016c1df8391004a0244086802d16ea2cc405087ed043a0bd45d58b25268a0c32050c025001600a402d83bf0722043443d86f70b561a240ed8b7507fe0244028839f005a028435d8dfb014a4d1485e8b2508fa042408182d51625029605f8ccb0562310a050c5ab04f20b8c362930724460c9a02dc3bf004a1a241c88051073e19ac005801f021a00b4007817104b6097c43d8b750db20a2401a8577132e002402b865504f21cc429383271d1d00262bb800f021a0ea410e8b3705ea25a448b800910ca)))) (q (q (ReplayFast.packedGroup 6 0xd4436b8ecb0b0e165c009849c807b033401d802d0caa084c00f823b051a05ac31e82df00be01fc01e803b005a033432992cd0fa6018c32a8213003e08ec31e82df00be01fc183831700e233dc70884fb1c2900f614580cd003e0904183831d01e607a41eb8076807706ac06640398c2a010201bc7b9012a018a016c213019a007c01a802d006e1afc3538228806f03fc0af820e805b179c0164035803e41547f786e7010e00b63358230801f084c305800e80430a444bb82930426007c00c85d70d4e0fd40b586c509a6139c07a804e8033084c11440158c0a003e31e800a8013018403580090d12003c00a801f005a006400f806b001e00540b5825f0016012431e86a7009a4acc010402d80c2014c098402180763fdc02c40198ac60b42007c3fd0121002e0f3825f0041002600c801500d60184004800b0c0a1ad400790d900d2008c041862b1dca0bb42c381170b8e005c03e8130801f002406f400b8d8a1aac06f4009803200540358061003e002c05c8e5b0ca6338c06385670d5600240f3834c8013002408e90230069002e00c801500d6018421e800b0c0a195435a803b001e00b410a936b006e045c02d902321b200d60158054805b018435a863d0caa181400f8265002a079c12f816b010613d401782eb04ae00f4664400f803e00e408a898726d605ac04b400b80d610f400f8019002a1b14353800f0072002c10a8223058e0dd200cc06b00c2047c35d800e802b179c2f085e904ce0182007c27f006a00ea005c27901a1000600780610002026c056801903290006007800b008a0004044400b802a00b4054801500ce015c03d800b02a6023200ac03f00a21ba4378806700ae01ec03e80a3014a09942d580f100ba141403c80b9026a07642708015059501e622284e7013101761c188e71d8e0174061807880a3018400780ad07ce16ac028403f80ce015c03d803f0116137c230408b80ae01f430386530de61b2c008808e807f015c03e80a300c2003c056826501721124222808b0132027486681bd0022139c01f409d8c0e015c03e874305ba18f4379408d817211240454019823a006203dc07b056e0232047d0470199023603d82af1b1d0006000809280a3239c85e80490031013e02881250fd2007610d801c804f013c0134025809e009201fc04f007d000e02780028103013c0a24079809e107203bc04f021d01d6027836480e7013c2034071809e04b2036c04f1099019602787b080c7013c42d405b809e373a014c04f0051015602788e080a3013c1014049809e082200ec04f1295006e0278ac6801308541098b9704f600ea002c04f07ed00060278011000216242ca858f0b36008c00484910906183c341801b00d602d405d81fb078606fc028809d034208ac02480050141006e004868300460e841ab801b0caa015200dc04f003a006a004c04f003a0004008805b1232003c26f83a10c2e012c2118b15009e003c8e280030011016e0008011090a016c03180650d850176027805c80cb013c03080ab025606f402e40638002018c038803b00b60184011807505ca16242cd8045046a0184055858f00da04ac17181bf03f206845cb806523e2002c09487d280e30004031805b00c202ac242801d002201cc08b80710d86004417181cd019901d624286c280e3013c0308203037a01c40959015011d01ce02d801880c70004055827080b7013c1ab8485003a00445308b14807b15748dc803c80ab251c0534023809e031200ec001004601541ab805b001e01842428c75003a1aac964405b804601541ab80010922183c341801d00d5008e05284910045015602a869d0d06000403185e70bc20044946804f017e04bc02d406380aa179c2f085d9057d0176101801880ab000412386890c2e184c304842100c600b40fc80752479014e027801100a9007605a86ab00b9000600e807300a6013c1d08001010211f2029c07300a601e2039c05300e6007430780770fa2013c10986830022096c076407787420074307848300ee084c04686e9230e099a02ac055002d0236027801120aa084c076401d809e02341d080af09be1f44008801d013e005a057c07714c202a60088017009e004404fc055009e11b2046c053001d01de1ab805300ee01e603c800f013e11f203ec04f00a901de029835700e7013c035801100ae02bc03e805480a700442478485092201cc06b875100a60d5c03b8061070a0b7403e86a701a901de1ab84910c26182403b405380e612442428011011a176430b860900c60184360807d05c6014a046c0d7091e12443a88073090a02340308c6f05b9023624880d7091e01cc2428011074202344a380a8811b16342c9808d01531b1c05280d8811b029432a86c10cde02a437781e7211218b404640d780e61244242848f0022035c109861706ae036c06e80e101c6013c2c685930d8619bc90d8b150caa02a206ec0d701b6037435185e10c2e0e8410982d101bf013c00d40dd81ae0d5c320848509221af206dc0d7128e0d5c10980730922121400886c701b3013c1058b1481af1244022808881ab18f43604073892201cc051800189e200043e84073809e124423f848f0b3a02041d0807281a334cc01d40cd809e2c52065c04f03e503260278a0e817f004402780c9000e02fc38e884c817b013c05e40c3a1b2030c00389d08187) (ReplayFast.packedGroup 4 0x2f400480cd003e1bb43738c6b07b1002602a875f1219000e06686550162194c05c8637000204c44dd8003001a034c00e8065005601bc04080bd0aca006c2a692a28007000409889bb014a033432a80b10ca602e431e8649003e25dc146801302d6020c0498029005e00740138065005602f42d180811ff90006066801f002e002410b80010cd6000c00a807c80070024000866b042e033400f8229000600240008217019a178c35381190d8a122c0594003801200043358217019a007c00982df0c22000c01a800b04be05ac3b38cd307f6178c353804d0c6a046401082e100ed000600480cd003e000401680130ce21a9c00780188013033400f8009014a0184018822f0caa41543738230806301840068043019a00e41fa4009819a0024001905506ae41ec06787b90062018a004c0090199000e066801f0dce084c001863d04cd000e066801f0dce116c3628003002e122c1a24003819a007c37386ed042e31ac016866b03ce05ac08c863d003a00d436280b109160bd405980031a4d00b6066801f00021afc0098293001d004e10980cd003e005c01d802d0caa18f416f805f00261b9c03e807e802700ec01680cd0caa017c16f801f00261dac023804b006d004e01d802d019a195402f865305be18f4109801f04760a3403f825f007a)) (q (ReplayFast.packedGroup 2 0x1403980c102e60f7c7eb84c70172100c06981311f2e1aca005d10900010026354918b1e9e136c3618605034d000e00080030012068c767801700fa0214005872b0dce1bb435983d8801701a40a1400983463b3c04292ff0d461c2c0d1869d016e050c11440038002008c1214001819a000c39580010006) (q (ReplayFast.packedGroup 1 0x16c05e854f000e01d406080c907be05cc7eb802509960864039400580024364000800b0a8e000c03680070196005c02d80bd00fa01d403480090a9e) (ReplayFast.packedGroup 0 0x8800121b202f4001806d000a00cc0009109003a000c00b80cb00da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31687 : (runProg 6 (evenMask 217) (s31687,get4 s31687 0) p31687).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h28 h62 h64 h78 h87 h88 h92 h95 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31687 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z825 u78 78),(R (R Z5256 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R Z6770 u16 16),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2531 49),Z7703,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z179,Z4012,Z179,Z179⟩,⟨Z1042,(R (R Z5652 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u102 Z1979 102),(R Z6976 u88 88),(R u102 Z1979 102),(R u102 Z1979 102)⟩,(R (R (R Z2760 u38 38) u56 56) u62 62)⟩,⟨⟨Z360,Z4708,Z360,Z360⟩,⟨(R (R Z1225 u23 23) u56 56),Z5956,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2178,(R Z7257 u95 95),Z2178,Z2178⟩,(R u43 Z3005 43)⟩,⟨⟨(R u107 Z554 107),(R (R Z4989 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z6404 u88 88),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u109 Z2313 109),Z7454,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z905,(R (R Z5310 u62 62) u126 126),Z905,Z905⟩,⟨(R u102 Z1776 102),(R (R (R Z6840 u28 28) u92 92) u95 95),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u49 Z2588 49),Z7783,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4204,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1099,(R (R Z5705 u62 62) u126 126),Z1099,Z1099⟩,⟨Z1997,Z7032,Z1997,Z1997⟩,(R u120 (R u87 Z2817 87) 120)⟩,⟨⟨Z394,(R Z4765 u78 78),Z394,Z394⟩,⟨Z1293,(R Z6056 u88 88),Z1293,Z1293⟩,⟨(R u43 Z2224 43),(R Z7311 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 Z3064 64)⟩,⟨⟨Z609,(R (R Z5054 u62 62) u126 126),Z609,Z609⟩,⟨(R Z1515 u95 95),(R (R Z6496 u28 28) u92 92),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u45 Z2330 45),(R (R Z7526 u28 28) u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,Z5384,Z936,Z936⟩,⟨Z1841,(R Z6905 u88 88),Z1841,Z1841⟩,(R u120 Z2661 120)⟩,⟨⟨Z261,(R (R Z4462 u62 62) u126 126),Z261,Z261⟩,⟨Z1115,Z5756,Z1115,Z1115⟩,⟨Z2047,(R (R (R Z7178 u16 16) u28 28) u92 92),Z2047,Z2047⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z466,Z4854,Z466,Z466⟩,⟨Z1325,Z6178,Z1325,Z1325⟩,⟨(R u107 Z2241 107),(R Z7364 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1544 u62 62),(R Z6570 u95 95),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨Z2479,(R (R Z7595 u28 28) u92 92),Z2479,Z2479⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z995,(R (R Z5497 u62 62) u126 126),Z995,Z995⟩,⟨Z1886,Z6941,Z1886,Z1886⟩,(R u49 Z2688 49)⟩,⟨⟨Z328,(R (R Z4582 u62 62) u126 126),Z328,Z328⟩,⟨(R u87 Z1186 87),(R (R Z5814 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u102 Z2088 102),Z7218,(R u102 Z2088 102),(R u102 Z2088 102)⟩,(R Z2968 u62 62)⟩,⟨⟨(R Z508 u78 78),(R (R Z4903 u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1355 u92 92),(R Z6268 u16 16),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2273 107),(R Z7427 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 Z3283 64)⟩,⟨⟨Z772,(R (R (R Z5163 u62 62) u78 78) u126 126),Z772,Z772⟩,⟨Z1585,Z6696,Z1585,Z1585⟩,⟨(R u113 Z2511 113),(R Z7653 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z829 u78 78),(R (R Z5266 u62 62) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6783 u28 28) u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7736 u28 28) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z184,(R (R Z4044 u62 62) u126 126),Z184,Z184⟩,⟨(R u87 Z1070 87),(R (R Z5661 u62 62) u126 126),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u102 Z1984 102),(R (R Z6982 u28 28) u92 92),(R u102 Z1984 102),(R u102 Z1984 102)⟩,(R u120 (R u102 Z2772 102) 120)⟩,⟨⟨Z369,(R (R Z4724 u62 62) u126 126),Z369,Z369⟩,⟨Z1255,(R (R Z5992 u28 28) u92 92),Z1255,Z1255⟩,⟨Z2201,Z7261,Z2201,Z2201⟩,(R u107 Z3028 107)⟩,⟨⟨Z559,Z5007,Z559,Z559⟩,⟨Z1477,Z6424,Z1477,Z1477⟩,⟨(R u109 Z2317 109),Z7458,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,Z5358,Z921,Z921⟩,⟨(R u43 Z1793 43),(R Z6848 u95 95),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2604 113)⟩,⟨⟨(R u65 Z221 65),Z4220,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1103,(R (R Z5715 u62 62) u126 126),Z1103,Z1103⟩,⟨Z2008,Z7098,Z2008,Z2008⟩,(R u120 Z2821 120)⟩,⟨⟨(R Z403 u88 88),Z4779,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1302,Z6068,Z1302,Z1302⟩,⟨(R u107 Z2228 107),(R (R Z7334 u16 16) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z615 u92 92),(R Z5077 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1519,(R (R (R Z6537 u28 28) u92 92) u95 95),Z1519,Z1519⟩,⟨(R u109 (R u102 Z2357 102) 109),Z7535,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z968 87),(R (R Z5410 u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1853,Z6915,Z1853,Z1853⟩,(R u120 Z2665 120)⟩,⟨⟨Z276,Z4494,Z276,Z276⟩,⟨Z1129,(R (R Z5777 u62 62) u126 126),Z1129,Z1129⟩,⟨Z2056,Z7191,Z2056,Z2056⟩,(R u49 Z2902 49)⟩,⟨⟨Z475,Z4863,Z475,Z475⟩,⟨(R Z1333 u28 28),Z6218,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2245 43),(R (R Z7401 u28 28) u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3211⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5136 u62 62) u78 78) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1556,Z6582,Z1556,Z1556⟩,⟨(R Z2486 u128 128),Z7601,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3547⟩⟩,⟨⟨⟨Z149,Z3868,Z149,Z149⟩,⟨Z1002,(R (R Z5508 u62 62) u126 126),Z1002,Z1002⟩,⟨Z1890,Z6950,Z1890,Z1890⟩,(R u113 Z2708 113)⟩,⟨⟨(R u87 Z334 87),Z4600,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R (R u87 Z1195 87) u88 88) u95 95),Z5846,(R (R (R u87 Z1195 87) u88 88) u95 95),(R (R (R u87 Z1195 87) u88 88) u95 95)⟩,⟨(R u120 Z2092 120),(R Z7229 u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z2982⟩,⟨⟨Z512,(R (R (R Z4919 u62 62) u78 78) u126 126),Z512,Z512⟩,⟨(R Z1359 u92 92),(R Z6302 u88 88),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2277 107),(R Z7431 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3322⟩,⟨⟨(R Z776 u95 95),(R (R (R Z5190 u62 62) u78 78) u126 126),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R Z1596 u23 23),(R (R Z6721 u28 28) u92 92),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u113 Z2517 113),(R Z7657 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5276,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1756 u38 38),(R (R Z6796 u28 28) u92 92),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2555 113),(R (R (R Z7741 u28 28) u92 92) u95 95),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z188,(R Z4144 u78 78),Z188,Z188⟩,⟨(R u87 Z1082 87),(R (R Z5670 u62 62) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u102 Z1988 102),(R (R Z6999 u28 28) u92 92),(R u102 Z1988 102),(R u102 Z1988 102)⟩,Z2787⟩,⟨⟨(R Z378 u16 16),(R (R Z4732 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1279,Z6022,Z1279,Z1279⟩,⟨Z2205,(R (R Z7295 u16 16) u88 88),Z2205,Z2205⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5019 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1497,(R Z6460 u88 88),Z1497,Z1497⟩,⟨(R u109 Z2322 109),Z7475,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,(R (R Z5371 u62 62) u126 126),Z926,Z926⟩,⟨(R u107 Z1815 107),Z6852,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z4248 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1107,Z5735,Z1107,Z1107⟩,⟨Z2020,(R (R (R Z7129 u28 28) u92 92) u95 95),Z2020,Z2020⟩,Z2830⟩,⟨⟨(R u1 Z423 1),Z4793,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1307,Z6096,Z1307,Z1307⟩,⟨(R u107 Z2233 107),(R (R Z7341 u16 16) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5086 u62 62) u78 78) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1525,(R (R Z6546 u28 28) u92 92),Z1525,Z1525⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7570 u88 88) u95 95),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z979 87),(R (R Z5441 u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1873,(R (R (R Z6922 u16 16) u28 28) u92 92),Z1873,Z1873⟩,Z2669⟩,⟨⟨(R u102 Z286 102),Z4510,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1139,(R (R Z5786 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u102 Z2077 102),Z7196,(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R u113 Z2930 113)⟩,⟨⟨Z489,(R (R Z4874 u62 62) u126 126),Z489,Z489⟩,⟨Z1341,(R Z6244 u16 16),Z1341,Z1341⟩,⟨(R u43 Z2249 43),Z7414,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3248⟩,⟨⟨Z724,(R (R (R Z5146 u62 62) u78 78) u126 126),Z724,Z724⟩,⟨(R (R Z1571 u78 78) u126 126),Z6587,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u49 Z2495 49),(R (R Z7635 u88 88) u95 95),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3555⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,⟨Z1019,(R (R Z5615 u62 62) u126 126),Z1019,Z1019⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z6963 u95 95),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u87 Z343 87),Z4650,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R (R u87 Z1199 87) u88 88) u95 95),Z5856,(R (R (R u87 Z1199 87) u88 88) u95 95),(R (R (R u87 Z1199 87) u88 88) u95 95)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7239,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2992⟩,⟨⟨(R u43 Z530 43),Z4946,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1378,Z6314,Z1378,Z1378⟩,⟨(R u45 Z2300 45),Z7442,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3328⟩,⟨⟨Z811,(R (R Z5206 u62 62) u126 126),Z811,Z811⟩,⟨(R u64 Z1634 64),(R (R Z6738 u28 28) u92 92),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2521 113),(R Z7674 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5296 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R Z6820 u88 88),Z1771,Z1771⟩,⟨Z2574,(R (R Z7764 u28 28) u92 92),Z2574,Z2574⟩⟩,⟨⟨Z192,(R Z4168 u78 78),Z192,Z192⟩,⟨Z1095,(R (R Z5691 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u102 Z1992 102),Z7005,(R u102 Z1992 102),(R u102 Z1992 102)⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨Z383,(R Z4752 u78 78),Z383,Z383⟩,⟨Z1286,Z6042,Z1286,Z1286⟩,⟨(R u43 Z2214 43),(R (R Z7299 u16 16) u95 95),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u107 Z3045 107)⟩,⟨⟨Z593,(R (R Z5027 u62 62) u126 126),Z593,Z593⟩,⟨Z1501,(R Z6472 u88 88),Z1501,Z1501⟩,⟨(R u109 Z2326 109),(R (R Z7512 u28 28) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,Z5377,Z931,Z931⟩,⟨(R u107 Z1830 107),(R (R Z6891 u28 28) u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2648⟩,⟨⟨Z244,Z4312,Z244,Z244⟩,⟨Z1111,(R (R Z5745 u62 62) u126 126),Z1111,Z1111⟩,⟨Z2041,Z7141,Z2041,Z2041⟩,(R u120 Z2872 120)⟩,⟨⟨(R u65 Z449 65),Z4833,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1315,(R (R Z6132 u28 28) u92 92),Z1315,Z1315⟩,⟨(R u107 Z2237 107),(R (R (R (R Z7354 u16 16) u28 28) u92 92) u95 95),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5100 u62 62) u78 78) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1533,(R (R Z6556 u28 28) u92 92),Z1533,Z1533⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7576 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,(R (R Z5471 u62 62) u126 126),Z989,Z989⟩,⟨Z1882,(R Z6934 u88 88),Z1882,Z1882⟩,Z2674⟩,⟨⟨Z300,(R (R Z4548 u62 62) u126 126),Z300,Z300⟩,⟨(R Z1143 u88 88),(R (R Z5805 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 Z2083 120),(R (R Z7205 u28 28) u92 92),(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z2946⟩,⟨⟨Z501,(R (R Z4896 u62 62) u126 126),Z501,Z501⟩,⟨Z1351,(R Z6257 u16 16),Z1351,Z1351⟩,⟨(R u107 Z2269 107),Z7421,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3262 u95 95) u128 128)⟩,⟨⟨(R Z749 u16 16),(R Z5152 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,Z6638,Z1578,Z1578⟩,⟨(R u113 Z2507 113),(R (R (R Z7647 u28 28) u88 88) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3569⟩⟩,⟨⟨⟨Z175,Z3887,Z175,Z175⟩,⟨(R (R Z1037 u88 88) u92 92),Z5637,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u102 Z1972 102),(R (R (R Z6972 u28 28) u88 88) u92 92),(R u102 Z1972 102),(R u102 Z1972 102)⟩,Z2734⟩,⟨⟨Z354,(R (R Z4688 u62 62) u126 126),Z354,Z354⟩,⟨Z1218,(R (R Z5866 u62 62) u126 126),Z1218,Z1218⟩,⟨Z2155,(R (R Z7251 u28 28) u92 92),Z2155,Z2155⟩,Z2996⟩,⟨⟨(R u107 Z545 107),Z4961,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1407 u92 92) u95 95),Z6334,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u45 Z2309 45),(R (R Z7448 u28 28) u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3375⟩,⟨⟨Z821,(R (R Z5245 u62 62) u126 126),Z821,Z821⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u95 95) u128 128),(R (R Z6754 u28 28) u92 92),(R (R (R (R Z1673 u88 88) u92 92) u95 95) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u95 95) u128 128)⟩,⟨(R u49 Z2526 49),(R (R (R Z7689 u28 28) u92 92) u95 95),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z826 u78 78),Z5257,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6774 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2532 49),(R (R (R Z7733 u28 28) u92 92) u95 95),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,Z4016,Z180,Z180⟩,⟨(R Z1063 u23 23),Z5653,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u102 Z1981 102),(R Z6977 u88 88),(R u102 Z1981 102),(R u102 Z1981 102)⟩,(R u120 (R u102 Z2763 102) 120)⟩,⟨⟨Z363,(R (R Z4721 u62 62) u126 126),Z363,Z363⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5968 u16 16),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2195,Z7258,Z2195,Z2195⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z556 107),Z4990,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,(R (R Z6410 u28 28) u92 92),Z1466,Z1466⟩,⟨(R u109 Z2314 109),Z7455,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,(R (R Z5312 u62 62) u126 126),Z906,Z906⟩,⟨Z1781,(R (R Z6842 u28 28) u92 92),Z1781,Z1781⟩,⟨(R u49 Z2591 49),Z7787,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4206,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1100,(R (R Z5707 u62 62) u126 126),Z1100,Z1100⟩,⟨Z2000,(R (R Z7056 u16 16) u88 88),Z2000,Z2000⟩,(R u120 Z2818 120)⟩,⟨⟨Z397,(R (R (R Z4766 u62 62) u78 78) u126 126),Z397,Z397⟩,⟨Z1296,(R (R Z6062 u28 28) u92 92),Z1296,Z1296⟩,⟨(R u43 Z2225 43),(R (R Z7320 u16 16) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3076 u28 28)⟩,⟨⟨(R Z612 u92 92),(R (R Z5056 u62 62) u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1516 u95 95),(R (R Z6533 u28 28) u92 92),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u45 Z2333 45),(R Z7531 u95 95),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z958 u23 23),(R (R Z5388 u62 62) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1844,(R (R Z6907 u28 28) u92 92),Z1844,Z1844⟩,Z2662⟩,⟨⟨Z268,(R (R Z4464 u62 62) u126 126),Z268,Z268⟩,⟨Z1126,(R (R Z5759 u62 62) u126 126),Z1126,Z1126⟩,⟨Z2048,(R Z7179 u16 16),Z2048,Z2048⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨Z470,Z4856,Z470,Z470⟩,⟨Z1326,(R (R Z6194 u28 28) u92 92),Z1326,Z1326⟩,⟨Z2242,(R Z7366 u16 16),Z2242,Z2242⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z665 u78 78),(R Z5126 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1546,(R Z6572 u95 95),Z1546,Z1546⟩,⟨(R Z2482 u128 128),Z7598,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z996,(R (R Z5501 u62 62) u126 126),Z996,Z996⟩,⟨Z1887,Z6942,Z1887,Z1887⟩,(R u49 Z2693 49)⟩,⟨⟨(R u87 Z329 87),(R (R Z4583 u62 62) u126 126),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1187 87),(R (R Z5816 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u120 (R u102 Z2089 102) 120),Z7223,(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,(R Z2969 u62 62)⟩,⟨⟨Z509,(R Z4905 u78 78),Z509,Z509⟩,⟨(R Z1356 u92 92),(R Z6280 u16 16),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2274 107),(R Z7428 u88 88),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩,⟨⟨(R Z773 u95 95),(R (R (R Z5176 u62 62) u78 78) u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1588,Z6713,Z1588,Z1588⟩,⟨(R u113 Z2512 113),(R Z7654 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5267,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,Z6784,Z1731,Z1731⟩,⟨(R u113 Z2552 113),(R (R Z7737 u28 28) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z185,(R (R Z4114 u62 62) u126 126),Z185,Z185⟩,⟨(R u87 Z1071 87),Z5662,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u102 Z1985 102),(R (R Z6992 u28 28) u92 92),(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R u120 Z2773 120)⟩,⟨⟨Z372,(R (R Z4729 u62 62) u126 126),Z372,Z372⟩,⟨Z1260,Z5996,Z1260,Z1260⟩,⟨Z2202,Z7263,Z2202,Z2202⟩,(R u107 Z3031 107)⟩,⟨⟨Z565,(R (R Z5010 u62 62) u126 126),Z565,Z565⟩,⟨Z1489,(R (R (R Z6454 u28 28) u88 88) u92 92),Z1489,Z1489⟩,⟨(R u109 Z2319 109),Z7459,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,(R (R Z5361 u62 62) u126 126),Z922,Z922⟩,⟨(R u43 Z1801 43),Z6849,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u65 Z225 65),Z4232,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1104,Z5716,Z1104,Z1104⟩,⟨Z2012,(R Z7109 u88 88),Z2012,Z2012⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨(R Z404 u88 88),Z4781,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1304,Z6076,Z1304,Z1304⟩,⟨(R u107 Z2229 107),(R (R (R Z7335 u16 16) u88 88) u95 95),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z616 u92 92),(R Z5078 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1520,(R (R (R Z6538 u28 28) u92 92) u95 95),Z1520,Z1520⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7536,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z969 87),Z5411,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1859,(R Z6917 u16 16),Z1859,Z1859⟩,(R u120 Z2666 120)⟩,⟨⟨(R u102 Z277 102),Z4496,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1130,Z5778,Z1130,Z1130⟩,⟨Z2058,(R (R Z7192 u28 28) u92 92),Z2058,Z2058⟩,(R u113 Z2921 113)⟩,⟨⟨Z477,(R (R Z4866 u62 62) u126 126),Z477,Z477⟩,⟨Z1338,Z6220,Z1338,Z1338⟩,⟨(R u43 Z2246 43),Z7402,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u64 Z3218 64)⟩,⟨⟨(R Z694 u16 16),(R Z5137 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1568 u78 78) u126 126),Z6584,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u49 Z2490 49),Z7603,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3550⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,⟨Z1005,(R (R Z5596 u62 62) u126 126),Z1005,Z1005⟩,⟨(R u45 Z1904 45),(R Z6959 u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u113 Z2714 113)⟩,⟨⟨Z335,(R (R Z4614 u62 62) u126 126),Z335,Z335⟩,⟨(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R Z5850 u62 62) u126 126),(R (R (R u87 Z1196 87) u88 88) u95 95),(R (R (R u87 Z1196 87) u88 88) u95 95)⟩,⟨(R u120 Z2094 120),(R Z7234 u88 88),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z2986⟩,⟨⟨(R u43 Z516 43),Z4927,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1360,(R Z6304 u88 88),Z1360,Z1360⟩,⟨(R u107 Z2278 107),(R Z7432 u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3324⟩,⟨⟨Z808,(R (R (R Z5192 u62 62) u78 78) u126 126),Z808,Z808⟩,⟨Z1625,Z6722,Z1625,Z1625⟩,⟨(R u113 Z2518 113),(R Z7658 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3660,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5282,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u102 Z1768 102),Z6797,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2556 113),(R (R (R Z7743 u28 28) u92 92) u95 95),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z189,(R Z4148 u78 78),Z189,Z189⟩,⟨(R u87 Z1083 87),Z5671,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u102 Z1989 102),Z7002,(R u102 Z1989 102),(R u102 Z1989 102)⟩,Z2801⟩,⟨⟨(R Z379 u16 16),Z4741,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1281,Z6032,Z1281,Z1281⟩,⟨Z2206,(R Z7296 u16 16),Z2206,Z2206⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z5020,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1498,(R (R Z6461 u88 88) u95 95),Z1498,Z1498⟩,⟨(R u109 Z2323 109),Z7479,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,Z5372,Z927,Z927⟩,⟨(R u107 Z1818 107),Z6853,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z232 65),Z4276,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1108,(R (R Z5736 u62 62) u126 126),Z1108,Z1108⟩,⟨Z2021,Z7138,Z2021,Z2021⟩,(R u87 Z2833 87)⟩,⟨⟨(R u65 Z434 65),(R (R Z4797 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1312,(R Z6108 u16 16),Z1312,Z1312⟩,⟨(R u107 Z2234 107),(R (R (R Z7343 u16 16) u28 28) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u45 Z625 45),(R Z5087 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1527,(R (R Z6550 u28 28) u92 92),Z1527,Z1527⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7571 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3816,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z980 87),(R (R Z5452 u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1875,(R Z6923 u16 16),Z1875,Z1875⟩,(R u120 Z2671 120)⟩,⟨⟨(R u102 Z289 102),Z4512,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1140,(R (R Z5788 u62 62) u126 126),Z1140,Z1140⟩,⟨(R u120 (R u102 Z2078 102) 120),Z7198,(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,(R u113 Z2934 113)⟩,⟨⟨Z495,Z4886,Z495,Z495⟩,⟨Z1342,(R (R Z6245 u16 16) u88 88),Z1342,Z1342⟩,⟨(R u43 Z2250 43),(R Z7415 u95 95),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z746 u16 16),(R Z5147 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1573,Z6588,Z1573,Z1573⟩,⟨(R u49 Z2499 49),(R (R (R Z7643 u28 28) u88 88) u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3557⟩⟩,⟨⟨⟨Z172,Z3883,Z172,Z172⟩,⟨Z1025,(R (R Z5623 u62 62) u126 126),Z1025,Z1025⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6964,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u113 Z2725 113)⟩,⟨⟨(R u87 Z346 87),(R (R Z4666 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1212,(R (R Z5860 u62 62) u126 126),Z1212,Z1212⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7246,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u43 Z531 43),(R (R Z4950 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1383 u28 28),Z6316,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2301 45),(R (R Z7444 u28 28) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3339⟩,⟨⟨Z812,Z5219,Z812,Z812⟩,⟨(R u64 Z1640 64),Z6739,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2523 49),(R Z7678 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,(R (R Z5301 u62 62) u126 126),Z883,Z883⟩,⟨Z1772,(R Z6825 u88 88),Z1772,Z1772⟩,⟨Z2575,(R Z7772 u95 95),Z2575,Z2575⟩⟩,⟨⟨Z193,(R (R (R Z4182 u62 62) u78 78) u126 126),Z193,Z193⟩,⟨Z1096,(R (R Z5696 u62 62) u126 126),Z1096,Z1096⟩,⟨(R u102 Z1993 102),Z7006,(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R (R Z2812 u23 23) u56 56)⟩,⟨⟨Z384,(R Z4753 u78 78),Z384,Z384⟩,⟨Z1287,Z6044,Z1287,Z1287⟩,⟨(R u43 Z2216 43),(R Z7302 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3047⟩,⟨⟨Z596,(R (R Z5040 u62 62) u126 126),Z596,Z596⟩,⟨Z1509,(R Z6478 u88 88),Z1509,Z1509⟩,⟨(R u109 Z2327 109),(R (R Z7522 u28 28) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z5379,Z932,Z932⟩,⟨Z1833,Z6892,Z1833,Z1833⟩,(R Z2650 u56 56)⟩,⟨⟨Z247,(R (R Z4362 u62 62) u126 126),Z247,Z247⟩,⟨Z1112,(R (R Z5750 u62 62) u126 126),Z1112,Z1112⟩,⟨Z2043,Z7142,Z2043,Z2043⟩,(R u120 Z2878 120)⟩,⟨⟨Z455,(R (R Z4836 u62 62) u126 126),Z455,Z455⟩,⟨Z1316,Z6158,Z1316,Z1316⟩,⟨(R u107 Z2238 107),(R (R (R Z7357 u16 16) u28 28) u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3125 45)⟩,⟨⟨(R u109 Z659 109),(R Z5101 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1536,(R (R Z6558 u28 28) u92 92),Z1536,Z1536⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7578 u28 28) u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z990,(R (R Z5479 u62 62) u126 126),Z990,Z990⟩,⟨Z1883,(R (R Z6936 u28 28) u92 92),Z1883,Z1883⟩,Z2678⟩,⟨⟨Z309,Z4572,Z309,Z309⟩,⟨(R Z1144 u88 88),Z5808,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2085 120),Z7206,(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z2949⟩,⟨⟨Z505,Z4897,Z505,Z505⟩,⟨Z1352,(R Z6260 u16 16),Z1352,Z1352⟩,⟨(R u107 Z2270 107),(R (R (R Z7424 u28 28) u88 88) u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u64 Z3270 64)⟩,⟨⟨Z750,(R Z5154 u78 78),Z750,Z750⟩,⟨Z1579,Z6640,Z1579,Z1579⟩,⟨(R u113 Z2508 113),(R (R (R Z7648 u28 28) u88 88) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3570⟩⟩,⟨⟨⟨Z176,(R Z3980 u78 78),Z176,Z176⟩,⟨(R Z1038 u88 88),(R (R Z5641 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u102 Z1973 102),(R Z6973 u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨Z356,(R (R Z4702 u62 62) u126 126),Z356,Z356⟩,⟨(R Z1222 u23 23),Z5867,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2175,(R (R Z7253 u28 28) u92 92),Z2175,Z2175⟩,(R Z2997 u126 126)⟩,⟨⟨(R u107 Z547 107),(R (R Z4964 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1408 u92 92) u95 95),Z6336,(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u45 Z2310 45),(R (R Z7449 u28 28) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3378⟩,⟨⟨Z822,Z5247,Z822,Z822⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),Z6755,(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨(R u49 Z2528 49),(R (R Z7691 u28 28) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z827 u78 78),Z5258,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6779,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7734 u28 28) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z181,Z4032,Z181,Z181⟩,⟨(R Z1065 u23 23),Z5658,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u102 Z1982 102),(R Z6978 u88 88),(R u102 Z1982 102),(R u102 Z1982 102)⟩,(R u120 Z2764 120)⟩,⟨⟨Z365,(R (R Z4722 u62 62) u126 126),Z365,Z365⟩,⟨(R Z1227 u56 56),(R Z5984 u88 88),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2197,Z7259,Z2197,Z2197⟩,(R u43 Z3016 43)⟩,⟨⟨(R u107 Z557 107),(R (R Z5000 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1468,Z6416,Z1468,Z1468⟩,⟨(R u109 Z2315 109),Z7456,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,(R (R Z5325 u62 62) u126 126),Z908,Z908⟩,⟨Z1784,(R (R Z6843 u28 28) u92 92),Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z7791,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4208,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1101,Z5711,Z1101,Z1101⟩,⟨Z2002,(R Z7059 u16 16),Z2002,Z2002⟩,(R u120 Z2819 120)⟩,⟨⟨(R Z400 u88 88),(R Z4767 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1299,(R (R Z6064 u28 28) u92 92),Z1299,Z1299⟩,⟨(R u107 Z2226 107),(R Z7323 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3080⟩,⟨⟨Z613,(R Z5063 u78 78),Z613,Z613⟩,⟨Z1517,(R (R Z6534 u28 28) u92 92),Z1517,Z1517⟩,⟨(R u45 Z2336 45),Z7532,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z959 u23 23),Z5389,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1850,Z6908,Z1850,Z1850⟩,Z2663⟩,⟨⟨(R Z270 u38 38),Z4476,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1127,Z5769,Z1127,Z1127⟩,⟨Z2049,Z7189,Z2049,Z2049⟩,(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩,⟨⟨Z471,(R (R Z4857 u62 62) u126 126),Z471,Z471⟩,⟨Z1327,Z6210,Z1327,Z1327⟩,⟨(R u43 Z2243 43),(R Z7367 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z688,(R Z5127 u78 78),Z688,Z688⟩,⟨Z1547,Z6574,Z1547,Z1547⟩,⟨(R Z2484 u128 128),Z7599,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3545⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,⟨Z999,Z5502,Z999,Z999⟩,⟨Z1888,Z6944,Z1888,Z1888⟩,(R u49 Z2694 49)⟩,⟨⟨Z331,(R (R Z4584 u62 62) u126 126),Z331,Z331⟩,⟨(R u87 Z1190 87),(R (R Z5841 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u102 Z2090 102),Z7225,(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z2975⟩,⟨⟨(R Z510 u78 78),(R Z4911 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1357 u92 92),(R Z6288 u16 16),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2275 107),(R Z7429 u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3318⟩,⟨⟨(R Z774 u95 95),(R (R (R Z5181 u62 62) u78 78) u126 126),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1591,(R Z6715 u16 16),Z1591,Z1591⟩,⟨(R u113 Z2513 113),(R Z7655 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5271,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1746,Z6789,Z1746,Z1746⟩,⟨(R u113 Z2553 113),(R (R Z7738 u28 28) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z186,(R (R Z4116 u62 62) u126 126),Z186,Z186⟩,⟨(R u87 Z1072 87),Z5666,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u102 Z1986 102),(R (R (R Z6993 u28 28) u92 92) u95 95),(R u102 Z1986 102),(R u102 Z1986 102)⟩,(R u120 (R u102 Z2776 102) 120)⟩,⟨⟨(R Z374 u16 16),(R (R Z4730 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1275,Z6002,Z1275,Z1275⟩,⟨Z2203,Z7281,Z2203,Z2203⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5012,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1490,(R (R (R Z6456 u28 28) u88 88) u92 92),Z1490,Z1490⟩,⟨(R u109 Z2320 109),(R Z7464 u95 95),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z923,Z5362,Z923,Z923⟩,⟨(R u43 Z1802 43),Z6850,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z226 65),Z4236,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1105,Z5722,Z1105,Z1105⟩,⟨Z2017,(R Z7112 u88 88),Z2017,Z2017⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨(R Z405 u88 88),(R (R Z4782 u62 62) u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1305,Z6084,Z1305,Z1305⟩,⟨(R u107 Z2230 107),(R (R Z7338 u16 16) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R Z617 u92 92),(R Z5079 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1521,(R (R (R Z6540 u28 28) u92 92) u95 95),Z1521,Z1521⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7568 u28 28) u88 88) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3496⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,⟨Z970,(R (R Z5415 u62 62) u126 126),Z970,Z970⟩,⟨Z1862,(R Z6919 u16 16),Z1862,Z1862⟩,(R u120 Z2667 120)⟩,⟨⟨(R u102 Z283 102),(R (R Z4506 u62 62) u126 126),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1131,(R (R Z5781 u62 62) u126 126),Z1131,Z1131⟩,⟨Z2067,Z7193,Z2067,Z2067⟩,(R u113 Z2924 113)⟩,⟨⟨Z478,Z4867,Z478,Z478⟩,⟨Z1339,Z6228,Z1339,Z1339⟩,⟨(R u43 Z2247 43),(R Z7411 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z695 u16 16),(R Z5138 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1569 u78 78) u126 126),Z6585,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u49 Z2491 49),(R Z7608 u95 95),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3551⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,⟨Z1008,Z5598,Z1008,Z1008⟩,⟨(R Z1913 u38 38),(R (R Z6961 u28 28) u92 92),(R Z1913 u38 38),(R Z1913 u38 38)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u87 Z336 87),(R (R Z4616 u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5852 u62 62) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u120 Z2095 120),(R Z7236 u88 88),(R u120 Z2095 120),(R u120 Z2095 120)⟩,Z2987⟩,⟨⟨(R u43 Z519 43),(R (R Z4935 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1371,(R (R Z6310 u28 28) u92 92),Z1371,Z1371⟩,⟨(R u45 Z2298 45),(R (R Z7434 u28 28) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3325⟩,⟨⟨Z809,Z5203,Z809,Z809⟩,⟨Z1627,(R Z6732 u16 16),Z1627,Z1627⟩,⟨(R u113 Z2519 113),(R (R Z7663 u88 88) u95 95),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5283 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u102 Z1769 102),Z6809,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2557 113),(R (R (R Z7746 u28 28) u92 92) u95 95),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z190,(R Z4156 u78 78),Z190,Z190⟩,⟨Z1088,(R (R Z5678 u62 62) u126 126),Z1088,Z1088⟩,⟨(R u102 Z1990 102),Z7003,(R u102 Z1990 102),(R u102 Z1990 102)⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z380,Z4745,Z380,Z380⟩,⟨Z1283,Z6036,Z1283,Z1283⟩,⟨(R u43 Z2212 43),(R (R (R Z7297 u16 16) u28 28) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z5023,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1499,(R (R Z6462 u88 88) u95 95),Z1499,Z1499⟩,⟨(R u109 Z2324 109),(R (R (R Z7502 u28 28) u88 88) u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z929,Z5373,Z929,Z929⟩,⟨(R u107 Z1819 107),(R Z6885 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2626⟩,⟨⟨(R u65 Z237 65),Z4280,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1109,(R (R Z5741 u62 62) u126 126),Z1109,Z1109⟩,⟨Z2026,Z7139,Z2026,Z2026⟩,(R u120 Z2867 120)⟩,⟨⟨(R u65 Z437 65),Z4798,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1313,(R Z6124 u88 88),Z1313,Z1313⟩,⟨(R u107 Z2235 107),(R Z7344 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3105⟩,⟨⟨(R u45 Z628 45),(R Z5091 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1530,(R (R Z6552 u28 28) u92 92),Z1530,Z1530⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7572 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z981 87),Z5453,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1876,(R Z6928 u16 16),Z1876,Z1876⟩,(R u120 Z2672 120)⟩,⟨⟨(R u102 Z292 102),Z4526,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1141,Z5799,Z1141,Z1141⟩,⟨(R u102 Z2079 102),Z7199,(R u102 Z2079 102),(R u102 Z2079 102)⟩,(R u113 Z2937 113)⟩,⟨⟨Z499,(R (R Z4887 u62 62) u126 126),Z499,Z499⟩,⟨Z1343,(R (R Z6248 u16 16) u88 88),Z1343,Z1343⟩,⟨(R u43 Z2251 43),Z7417,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R Z747 u16 16),(R Z5148 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1575,(R Z6616 u95 95),Z1575,Z1575⟩,⟨(R u49 Z2505 49),(R (R (R (R Z7644 u28 28) u88 88) u92 92) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3559⟩⟩,⟨⟨⟨Z173,Z3885,Z173,Z173⟩,⟨Z1031,Z5624,Z1031,Z1031⟩,⟨(R u109 Z1930 109),Z6967,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2726 113)⟩,⟨⟨Z348,(R (R Z4668 u62 62) u126 126),Z348,Z348⟩,⟨Z1213,Z5861,Z1213,Z1213⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7248 u28 28) u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2994 u126 126)⟩,⟨⟨(R u43 Z532 43),Z4951,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1384 u28 28),(R Z6320 u95 95),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2306 45),(R (R (R Z7445 u28 28) u92 92) u95 95),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3372⟩,⟨⟨Z813,(R (R Z5220 u62 62) u126 126),Z813,Z813⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z6748 u16 16),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u49 Z2524 49),(R Z7683 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,(R (R Z5305 u62 62) u126 126),Z894,Z894⟩,⟨(R u102 Z1774 102),Z6830,(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u49 Z2579 49),Z7778,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1097,(R (R Z5700 u62 62) u126 126),Z1097,Z1097⟩,⟨(R u102 Z1994 102),Z7007,(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R u120 Z2815 120)⟩,⟨⟨Z390,(R Z4758 u78 78),Z390,Z390⟩,⟨Z1290,Z6052,Z1290,Z1290⟩,⟨(R u43 Z2219 43),(R Z7303 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,Z3052⟩,⟨⟨Z602,(R (R Z5045 u62 62) u126 126),Z602,Z602⟩,⟨(R Z1513 u95 95),(R Z6480 u88 88),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u109 Z2328 109),(R (R (R Z7523 u28 28) u92 92) u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,(R (R Z5380 u62 62) u126 126),Z933,Z933⟩,⟨Z1837,Z6895,Z1837,Z1837⟩,(R u120 Z2659 120)⟩,⟨⟨Z249,(R (R Z4364 u62 62) u126 126),Z249,Z249⟩,⟨Z1113,(R (R Z5752 u62 62) u126 126),Z1113,Z1113⟩,⟨Z2044,(R Z7173 u16 16),Z2044,Z2044⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨Z459,Z4844,Z459,Z459⟩,⟨Z1317,(R Z6172 u16 16),Z1317,Z1317⟩,⟨(R u107 Z2239 107),(R (R (R Z7360 u16 16) u28 28) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z660 109),(R Z5116 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1540,(R (R Z6562 u28 28) u92 92),Z1540,Z1540⟩,⟨Z2435,(R (R Z7588 u28 28) u92 92),Z2435,Z2435⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,(R (R Z5492 u62 62) u126 126),Z992,Z992⟩,⟨Z1884,Z6937,Z1884,Z1884⟩,Z2681⟩,⟨⟨Z315,Z4580,Z315,Z315⟩,⟨(R Z1145 u88 88),(R (R Z5809 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u102 Z2086 102),(R Z7215 u88 88),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2960⟩,⟨⟨(R Z506 u78 78),(R (R Z4901 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1353,(R (R Z6261 u16 16) u95 95),Z1353,Z1353⟩,⟨(R u107 Z2271 107),(R Z7425 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u64 Z3271 64)⟩,⟨⟨Z752,(R (R (R Z5155 u62 62) u78 78) u126 126),Z752,Z752⟩,⟨Z1582,Z6676,Z1582,Z1582⟩,⟨(R u113 Z2509 113),(R (R (R Z7650 u28 28) u88 88) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3572⟩⟩,⟨⟨⟨Z177,Z3984,Z177,Z177⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5645 u62 62) u126 126),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u102 Z1975 102),(R (R Z6974 u88 88) u95 95),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R (R Z2757 u38 38) u56 56)⟩,⟨⟨Z357,(R (R Z4704 u62 62) u126 126),Z357,Z357⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z5868 u62 62) u126 126),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2176,(R (R Z7254 u28 28) u92 92),Z2176,Z2176⟩,(R Z2998 u126 126)⟩,⟨⟨(R u107 Z548 107),Z4965,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R Z6362 u28 28) u92 92),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u45 Z2311 45),(R (R Z7451 u28 28) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3394⟩,⟨⟨Z823,Z5248,Z823,Z823⟩,⟨(R (R (R Z1675 u88 88) u95 95) u128 128),(R Z6764 u16 16),(R (R (R Z1675 u88 88) u95 95) u128 128),(R (R (R Z1675 u88 88) u95 95) u128 128)⟩,⟨(R u49 Z2529 49),(R (R Z7693 u28 28) u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z828,Z5265,Z828,Z828⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6781 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7735 u28 28) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z182,(R (R Z4042 u62 62) u126 126),Z182,Z182⟩,⟨Z1067,Z5660,Z1067,Z1067⟩,⟨(R u102 Z1983 102),(R Z6980 u88 88),(R u102 Z1983 102),(R u102 Z1983 102)⟩,(R u102 Z2770 102)⟩,⟨⟨Z366,(R (R Z4723 u62 62) u126 126),Z366,Z366⟩,⟨Z1254,(R (R Z5990 u28 28) u92 92),Z1254,Z1254⟩,⟨Z2200,Z7260,Z2200,Z2200⟩,(R u43 Z3018 43)⟩,⟨⟨(R u107 Z558 107),Z5002,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1471,(R Z6420 u95 95),Z1471,Z1471⟩,⟨(R u109 Z2316 109),Z7457,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z920,(R (R Z5350 u62 62) u126 126),Z920,Z920⟩,⟨(R u43 Z1789 43),(R (R Z6846 u28 28) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),Z7792,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4216,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1102,Z5712,Z1102,Z1102⟩,⟨Z2003,Z7073,Z2003,Z2003⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨(R Z402 u88 88),Z4771,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1301,Z6066,Z1301,Z1301⟩,⟨(R u107 Z2227 107),(R (R (R (R Z7333 u16 16) u28 28) u88 88) u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3092⟩,⟨⟨(R Z614 u92 92),(R (R (R Z5071 u62 62) u78 78) u126 126),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1518 u95 95),(R (R Z6536 u28 28) u92 92),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2356 109),Z7534,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z967 87),(R (R Z5401 u62 62) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1852,Z6913,Z1852,Z1852⟩,Z2664⟩,⟨⟨(R Z272 u38 38),Z4480,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1128,(R (R Z5772 u62 62) u126 126),Z1128,Z1128⟩,⟨Z2054,(R Z7190 u88 88),Z2054,Z2054⟩,(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩,⟨⟨Z472,Z4859,Z472,Z472⟩,⟨(R Z1330 u28 28),Z6214,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2244 43),(R Z7399 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z692 u16 16),(R Z5128 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1550,Z6580,Z1550,Z1550⟩,⟨(R Z2485 u128 128),Z7600,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1001,(R (R Z5506 u62 62) u126 126),Z1001,Z1001⟩,⟨Z1889,(R (R Z6949 u28 28) u92 92),Z1889,Z1889⟩,(R u49 Z2700 49)⟩,⟨⟨(R u87 Z332 87),Z4588,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1193 87),(R (R Z5845 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 (R u102 Z2091 102) 120),(R (R (R Z7228 u28 28) u88 88) u92 92),(R u120 (R u102 Z2091 102) 120),(R u120 (R u102 Z2091 102) 120)⟩,Z2976⟩,⟨⟨(R Z511 u78 78),(R Z4912 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1358,Z6300,Z1358,Z1358⟩,⟨(R u107 Z2276 107),(R Z7430 u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3321⟩,⟨⟨(R Z775 u95 95),(R (R (R Z5185 u62 62) u78 78) u126 126),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R Z1594 u23 23),(R Z6719 u88 88),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u113 Z2515 113),(R Z7656 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5275 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1754 u38 38),(R Z6794 u88 88),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2554 113),(R (R Z7739 u28 28) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z187,(R Z4124 u78 78),Z187,Z187⟩,⟨Z1077,Z5667,Z1077,Z1077⟩,⟨(R u102 Z1987 102),(R (R Z6997 u28 28) u92 92),(R u102 Z1987 102),(R u102 Z1987 102)⟩,(R u102 Z2779 102)⟩,⟨⟨(R Z375 u16 16),(R (R Z4731 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1278,Z6016,Z1278,Z1278⟩,⟨Z2204,(R Z7294 u16 16),Z2204,Z2204⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z587 u16 16),Z5015,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1491,(R Z6458 u88 88),Z1491,Z1491⟩,⟨(R u109 Z2321 109),Z7470,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,Z5368,Z924,Z924⟩,⟨(R u43 Z1804 43),Z6851,(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4246 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1106,(R (R Z5723 u62 62) u126 126),Z1106,Z1106⟩,⟨Z2018,(R (R Z7128 u28 28) u92 92),Z2018,Z2018⟩,(R u87 Z2828 87)⟩,⟨⟨(R u1 Z414 1),Z4789,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,Z6086,Z1306,Z1306⟩,⟨(R u107 Z2232 107),(R (R Z7339 u16 16) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3102 u92 92)⟩,⟨⟨Z618,(R Z5083 u78 78),Z618,Z618⟩,⟨Z1522,(R (R Z6542 u28 28) u92 92),Z1522,Z1522⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7569 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z971,(R (R Z5417 u62 62) u126 126),Z971,Z971⟩,⟨Z1863,(R (R Z6920 u16 16) u88 88),Z1863,Z1863⟩,Z2668⟩,⟨⟨Z285,(R (R Z4508 u62 62) u126 126),Z285,Z285⟩,⟨Z1138,Z5782,Z1138,Z1138⟩,⟨(R u102 Z2076 102),(R Z7194 u95 95),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R u113 Z2928 113)⟩,⟨⟨Z488,Z4870,Z488,Z488⟩,⟨Z1340,(R Z6236 u16 16),Z1340,Z1340⟩,⟨(R u43 Z2248 43),(R (R Z7413 u28 28) u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3237⟩,⟨⟨(R Z697 u16 16),(R Z5143 u78 78),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R (R Z1570 u78 78) u126 126),Z6586,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u49 Z2492 49),(R (R (R Z7633 u28 28) u88 88) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3553⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨Z1018,(R (R Z5606 u62 62) u126 126),Z1018,Z1018⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6962,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u113 Z2719 113)⟩,⟨⟨(R u87 Z340 87),Z4620,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R Z5855 u62 62) u126 126),(R (R (R u87 Z1198 87) u88 88) u95 95),(R (R (R u87 Z1198 87) u88 88) u95 95)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7238 u28 28) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2988⟩,⟨⟨(R u43 Z522 43),Z4942,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1372,(R (R Z6312 u28 28) u92 92),Z1372,Z1372⟩,⟨(R u45 Z2299 45),Z7435,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3327⟩,⟨⟨Z810,Z5205,Z810,Z810⟩,⟨(R u64 Z1629 64),(R Z6736 u88 88),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2520 113),(R Z7669 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5295,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u102 Z1770 102),(R (R (R Z6819 u28 28) u88 88) u92 92),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2558 113),(R (R Z7756 u28 28) u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z191,(R Z4166 u78 78),Z191,Z191⟩,⟨Z1093,Z5679,Z1093,Z1093⟩,⟨(R u102 Z1991 102),Z7004,(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z381,(R (R Z4749 u62 62) u126 126),Z381,Z381⟩,⟨Z1284,(R Z6040 u16 16),Z1284,Z1284⟩,⟨(R u43 Z2213 43),(R Z7298 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3044 107)⟩,⟨⟨Z592,Z5024,Z592,Z592⟩,⟨Z1500,(R (R Z6464 u88 88) u95 95),Z1500,Z1500⟩,⟨(R u109 Z2325 109),(R Z7503 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,Z5375,Z930,Z930⟩,⟨(R u107 Z1827 107),(R Z6889 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2628⟩,⟨⟨(R u65 Z239 65),(R (R Z4306 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1110,Z5744,Z1110,Z1110⟩,⟨Z2032,Z7140,Z2032,Z2032⟩,(R u120 Z2869 120)⟩,⟨⟨(R u65 Z440 65),(R (R Z4811 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1314,(R (R Z6130 u28 28) u92 92),Z1314,Z1314⟩,⟨(R u107 Z2236 107),(R (R (R Z7353 u16 16) u28 28) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u45 Z634 45),(R Z5096 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1531,(R (R Z6554 u28 28) u92 92),Z1531,Z1531⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7574 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3821,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z986,(R (R Z5462 u62 62) u126 126),Z986,Z986⟩,⟨Z1879,Z6933,Z1879,Z1879⟩,(R u120 Z2673 120)⟩,⟨⟨(R Z294 u78 78),(R (R Z4546 u62 62) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1142 u88 88),(R (R Z5800 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 Z2081 120),Z7200,(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z2942⟩,⟨⟨Z500,(R (R Z4892 u62 62) u126 126),Z500,Z500⟩,⟨Z1350,(R (R (R Z6256 u16 16) u28 28) u92 92),Z1350,Z1350⟩,⟨(R u43 Z2252 43),Z7419,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R Z748 u16 16),(R Z5151 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1576,(R Z6618 u95 95),Z1576,Z1576⟩,⟨(R u113 Z2506 113),(R (R (R Z7646 u28 28) u88 88) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3564⟩⟩,⟨⟨⟨Z174,Z3886,Z174,Z174⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5636 u62 62) u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u109 Z1936 109),Z6969,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2731⟩,⟨⟨Z353,(R (R Z4686 u62 62) u126 126),Z353,Z353⟩,⟨Z1215,(R (R Z5862 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7249 u28 28) u92 92) u95 95),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2995 u126 126)⟩,⟨⟨(R u107 Z542 107),Z4960,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1385 u28 28),Z6328,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2307 45),(R (R Z7447 u28 28) u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3373⟩,⟨⟨Z820,Z5236,Z820,Z820⟩,⟨(R (R (R Z1672 u88 88) u92 92) u95 95),Z6749,(R (R (R Z1672 u88 88) u92 92) u95 95),(R (R (R Z1672 u88 88) u92 92) u95 95)⟩,⟨(R u49 Z2525 49),(R (R Z7688 u28 28) u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z904,Z5306,Z904,Z904⟩,⟨(R u102 Z1775 102),(R (R Z6839 u28 28) u92 92),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u49 Z2587 49),Z7779,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4188 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1098,Z5701,Z1098,Z1098⟩,⟨(R u102 Z1995 102),Z7018,(R u102 Z1995 102),(R u102 Z1995 102)⟩,(R u120 Z2816 120)⟩,⟨⟨Z392,(R Z4763 u78 78),Z392,Z392⟩,⟨Z1292,(R Z6054 u88 88),Z1292,Z1292⟩,⟨(R u43 Z2223 43),(R (R (R Z7310 u16 16) u28 28) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 Z3063 64)⟩,⟨⟨Z604,(R (R Z5049 u62 62) u126 126),Z604,Z604⟩,⟨(R Z1514 u95 95),(R (R Z6494 u28 28) u92 92),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨Z2329,(R (R Z7525 u28 28) u92 92),Z2329,Z2329⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z5381,Z934,Z934⟩,⟨Z1838,Z6904,Z1838,Z1838⟩,(R u120 Z2660 120)⟩,⟨⟨Z258,(R (R Z4461 u62 62) u126 126),Z258,Z258⟩,⟨Z1114,Z5754,Z1114,Z1114⟩,⟨Z2046,(R Z7177 u16 16),Z2046,Z2046⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨Z460,(R (R Z4847 u62 62) u126 126),Z460,Z460⟩,⟨Z1324,Z6174,Z1324,Z1324⟩,⟨(R u107 Z2240 107),(R (R Z7362 u16 16) u95 95),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z663 109),(R Z5117 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1541 u62 62),(R (R Z6564 u28 28) u92 92),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R Z2457 u16 16),(R (R Z7593 u28 28) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,Z5494,Z993,Z993⟩,⟨Z1885,(R Z6938 u95 95),Z1885,Z1885⟩,(R u49 Z2682 49)⟩,⟨⟨Z318,(R (R Z4581 u62 62) u126 126),Z318,Z318⟩,⟨(R Z1147 u88 88),Z5810,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 (R u102 Z2087 102) 120),(R (R Z7217 u28 28) u92 92),(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,Z2962⟩,⟨⟨(R Z507 u78 78),Z4902,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1354 u92 92),(R (R Z6264 u16 16) u95 95),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2272 107),(R (R Z7426 u88 88) u95 95),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3274 64)⟩,⟨⟨Z755,(R Z5156 u78 78),Z755,Z755⟩,⟨Z1584,Z6694,Z1584,Z1584⟩,⟨(R u113 Z2510 113),(R (R Z7652 u88 88) u95 95),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3574⟩⟩,⟨⟨⟨Z178,Z4004,Z178,Z178⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5650 u62 62) u126 126),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u102 Z1976 102),(R Z6975 u88 88),(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R (R (R Z2758 u38 38) u56 56) u62 62)⟩,⟨⟨Z359,Z4706,Z359,Z359⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z5872 u62 62) u126 126),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2177,(R (R Z7255 u28 28) u92 92),Z2177,Z2177⟩,Z2999⟩,⟨⟨(R u107 Z551 107),Z4981,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1410 u92 92),Z6368,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2312 45),(R Z7453 u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3395⟩,⟨⟨(R Z824 u78 78),Z5255,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R (R (R Z1676 u88 88) u92 92) u95 95) u128 128),(R (R Z6767 u16 16) u88 88),(R (R (R (R Z1676 u88 88) u92 92) u95 95) u128 128),(R (R (R (R Z1676 u88 88) u92 92) u95 95) u128 128)⟩,⟨(R u49 Z2530 49),(R (R Z7695 u28 28) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31687 ok31687)
