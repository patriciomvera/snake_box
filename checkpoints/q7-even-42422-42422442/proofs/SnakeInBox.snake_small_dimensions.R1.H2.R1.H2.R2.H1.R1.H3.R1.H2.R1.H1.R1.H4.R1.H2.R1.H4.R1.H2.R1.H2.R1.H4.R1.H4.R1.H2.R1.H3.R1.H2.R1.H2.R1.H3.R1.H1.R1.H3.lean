import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s39132 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1076488969238724782) (lf 7231970430594467725324) (lf 57349)) (node (lf 10671579283) (lf 3342697) (lf 10671579283) (lf 10671579283)) (node (lf 11437512784544503578662) (lf 15033171996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229322191048) (lf 1004410478438940684) (lf 1008921229322191048) (lf 1008921229322191048))) (node (node (lf 1122313) (lf 17114816699) (lf 7231862348601457147924) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 548908) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1548475) (lf 7822320299542938452008) (lf 1548475) (lf 1548475)) (node (lf 14564368537) (lf 130856044986478) (lf 14564368537) (lf 14564368537))) (node (node (lf 43431850270731) (lf 3490065) (lf 936856485370658884) (lf 43431850270731)) (node (lf 26941055131661) (lf 756683905188560912) (lf 26941055131661) (lf 26941055131661)) (node (lf 8412670172895966150788) (lf 116559910174766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976714698912) (lf 1062972120223285308) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 114910844690577) (lf 3309885) (lf 8707664936990316838954) (lf 114910844690577)) (node (lf 8781505959783715651726) (lf 1143997876692058136) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 139651399532616) (lf 114912724082829) (lf 114912724082829)) (node (lf 66527500509225) (lf 8560136001704948105224) (lf 66527500509225) (lf 66527500509225)))) (node (node (node (lf 1138823) (lf 16712114419) (lf 8781713105571002810380) (lf 1138823)) (node (lf 10551960982613777399830) (lf 3342709) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1499289) (lf 783713200876404766) (lf 1499289) (lf 1499289)) (node (lf 64327135043605) (lf 950357387439915022) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 92919001391241) (lf 8523735103) (lf 936838893184614436) (lf 92919001391241)) (node (lf 26940786663433) (lf 102265520652346) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705583) (lf 1116988373152940076) (lf 69823216705583) (lf 69823216705583)) (node (lf 679963) (lf 1044951123033391140) (lf 679963) (lf 679963))) (node (node (lf 113810124972175) (lf 3473693) (lf 6936741473815424745508) (lf 113810124972175)) (node (lf 59926403915789) (lf 102264245534736) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 1144014369366474806) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 6272523563778688778248) (lf 1892547) (lf 1892547))) (node (node (lf 46731190509587) (lf 3375433) (lf 8560136023695180660784) (lf 46731190509587)) (node (lf 11215841098488869093392) (lf 9372062965723380514840) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854107422429315212) (lf 9371954912317672259668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117020816129196200) (lf 8707502790911056789516) (lf 1117020816129196200) (lf 1117020816129196200)))) (node (node (node (lf 2483134469) (lf 16712130803) (lf 6272631653468280750094) (lf 2483134469)) (node (lf 123705863954585) (lf 9664225296) (lf 123705863954585) (lf 123705863954585)) (node (lf 34638576115755) (lf 927828389891932190) (lf 34638576115755) (lf 34638576115755)) (node (lf 581655) (lf 950352989795991572) (lf 581655) (lf 581655))) (node (node (lf 10403029131) (lf 3195139) (lf 801734202898137130) (lf 10403029131)) (node (lf 128104447402121) (lf 1008918479804039244) (lf 128104447402121) (lf 128104447402121)) (node (lf 1144019321196298414) (lf 954875276826345516) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1663131) (lf 1062965521677123622) (lf 1663131) (lf 1663131))) (node (node (lf 26939175854093) (lf 3211559) (lf 7010609514903689986084) (lf 26939175854093)) (node (lf 34637770743823) (lf 9150593946049359642640) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107668971721) (lf 1144016568389730362) (lf 128107668971721) (lf 128107668971721)) (node (lf 7852564517) (lf 846764700003172360) (lf 7852564517) (lf 7852564517))) (node (node (lf 3691241495) (lf 3293521) (lf 9002866895261339729980) (lf 3691241495)) (node (lf 11289920815357227327522) (lf 136347495268380) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912858267791) (lf 950352988990685192) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250155) (lf 1098966279404814348) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 1006706695) (lf 136905641238745) (lf 8560136005003482988558) (lf 1006706695)) (node (lf 1351717) (lf 1597468) (lf 1351717) (lf 1351717)) (node (lf 138001528610987) (lf 9372062969021915398174) (lf 138001528610987) (lf 138001528610987)) (node (lf 2023575) (lf 122606956314666) (lf 2023575) (lf 2023575))) (node (node (lf 42334217707533) (lf 3293449) (lf 1098975076840013872) (lf 42334217707533)) (node (lf 58827831877675) (lf 16644595832) (lf 58827831877675) (lf 58827831877675)) (node (lf 46734412161093) (lf 819750793988456494) (lf 46734412161093) (lf 46734412161093)) (node (lf 794719) (lf 950362887279837232) (lf 794719) (lf 794719))) (node (node (lf 114908697059469) (lf 3309873) (lf 8707655927592038826022) (lf 114908697059469)) (node (lf 105015240155279) (lf 10200907800) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893197963) (lf 927853678659469376) (lf 13893197963) (lf 13893197963)) (node (lf 7986864231) (lf 6494019600652427411464) (lf 7986864231) (lf 7986864231))) (node (node (lf 1261056275853262856) (lf 3375457) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1548453) (lf 1144016568389681180) (lf 1548453) (lf 1548453)) (node (lf 53331750412305) (lf 950337596096102412) (lf 53331750412305) (lf 53331750412305)) (node (lf 61030076637231) (lf 6936741460621285212172) (lf 61030076637231) (lf 61030076637231))))) (node (node (node (node (lf 90119) (lf 16577896691) (lf 8781496932788888633356) (lf 90119)) (node (lf 12550627467) (lf 3309933) (lf 12550627467) (lf 12550627467)) (node (lf 12819292339) (lf 17046683676) (lf 12819292339) (lf 12819292339)) (node (lf 1008921229187940496) (lf 1099000914021089292) (lf 1008921229187940496) (lf 1008921229187940496))) (node (node (lf 22541666230281) (lf 16846266557) (lf 8707655917696434176020) (lf 22541666230281)) (node (lf 96218610196615) (lf 11678277678) (lf 96218610196615) (lf 96218610196615)) (node (lf 35738356244511) (lf 9371873823335123632168) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711885001) (lf 1004393987374891044) (lf 16711885001) (lf 16711885001))) (node (node (lf 43433863667727) (lf 3178773) (lf 1044949473497514064) (lf 43433863667727)) (node (lf 59926403964965) (lf 92368640737296) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302181895) (lf 139649654702126) (lf 5302181895) (lf 5302181895)) (node (lf 942181) (lf 1044957721847988286) (lf 942181) (lf 942181))) (node (node (lf 7674638256168252850316) (lf 3440961) (lf 8560136020396645777450) (lf 7674638256168252850316)) (node (lf 26941189365801) (lf 8265060162915189489688) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306155323589) (lf 123158993305676) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751456828358694338600) (lf 7674701293364533772296) (lf 108807751456828358694338600) (lf 108807751456828358694338600)))) (node (node (node (lf 1204363) (lf 2040053) (lf 738678309348737038) (lf 1204363)) (node (lf 88521357615247) (lf 3424633) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711606425) (lf 6863008537417445982238) (lf 16711606425) (lf 16711606425)) (node (lf 102762974708232082422267924) (lf 950363984509779982) (lf 102762974708232082422267924) (lf 102762974708232082422267924))) (node (node (lf 6198790635083801870468) (lf 1148555360443678942) (lf 1098968479770247204) (lf 6198790635083801870468)) (node (lf 57727649128485) (lf 12482797626) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216607263) (lf 1116992771199516716) (lf 69823216607263) (lf 69823216607263)) (node (lf 104576584825608356753915930) (lf 1071979317867429924) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 96217938911367) (lf 3408159) (lf 8707628904894762926116) (lf 96217938911367)) (node (lf 34637904994347) (lf 1008885487811166224) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135754527527676485877828) (lf 113261912113206) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 7674476113383164837896) (lf 1925283) (lf 1925283))) (node (node (lf 10182981044251920580612) (lf 3375437) (lf 8707746005082144538672) (lf 10182981044251920580612)) (node (lf 97318524493969) (lf 954849988058529820) (lf 97318524493969) (lf 97318524493969)) (node (lf 61028331806791) (lf 139653010145376) (lf 61028331806791) (lf 61028331806791)) (node (lf 7315742763) (lf 6936642381429482881036) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 4630814725) (lf 17114783987) (lf 6494001589552452780046) (lf 4630814725)) (node (lf 123156108132504) (lf 1008895936929988632) (lf 123156108132504) (lf 123156108132504)) (node (lf 94902964506261946789871642) (lf 1144001175226941470) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827033) (lf 1004407180440879124) (lf 1827033) (lf 1827033))) (node (node (lf 13624270987) (lf 3260675) (lf 936842191719497770) (lf 13624270987)) (node (lf 11342749833) (lf 13826023502) (lf 11342749833) (lf 11342749833)) (node (lf 9371806279240076607646) (lf 13825065004) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6510321749) (lf 1004399485335765034) (lf 6510321749) (lf 6510321749))) (node (node (lf 44533509398543) (lf 3326247) (lf 8707709969688055742500) (lf 44533509398543)) (node (lf 61027123585063) (lf 9372062961325334003728) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443769540) (lf 112162668904506) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 6125057697579801018376) (lf 15638241477) (lf 15638241477))) (node (node (lf 12282175639) (lf 3473749) (lf 8560226102284798001212) (lf 12282175639)) (node (lf 12550856883) (lf 95661806960668) (lf 12550856883) (lf 12550856883)) (node (lf 131405532684431) (lf 1004406080123928584) (lf 131405532684431) (lf 131405532684431)) (node (lf 59930564993069) (lf 6936714439023520940044) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 2617434119) (lf 1121531563521933528) (lf 738678309751390228) (lf 2617434119)) (node (lf 10773348923201055662114) (lf 1008913529518686238) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 9224227824150620029082) (lf 7600878305864728363048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 5973385289) (lf 122607493185586) (lf 5973385289) (lf 5973385289))) (node (node (lf 81000833945388945089052676) (lf 3260685) (lf 1044932980823097394) (lf 81000833945388945089052676)) (node (lf 90068884532266470469812234) (lf 7822104113566684741648) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681079912863791333380) (lf 837765192497971246) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 1062972119417978928) (lf 1843423) (lf 1843423))) (node (node (lf 97317584773263) (lf 3277107) (lf 8560136018197622521894) (lf 97317584773263)) (node (lf 96218744414351) (lf 8264961083723387158552) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388921869) (lf 1144027563506122816) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040927463) (lf 8707628889501600137224) (lf 16040927463) (lf 16040927463))) (node (node (lf 10805780629) (lf 3514795) (lf 10805780629) (lf 10805780629)) (node (lf 2007205) (lf 123151745286172) (lf 2007205) (lf 2007205)) (node (lf 53331750363153) (lf 116009215295500) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503584176538450182190) (lf 8560054939110678544396) (lf 13503584176538450182190) (lf 13503584176538450182190))))) (node (node (node (node (lf 548875) (lf 2007157) (lf 7674728317161321299980) (lf 548875)) (node (lf 10478164980977407000588) (lf 3244399) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292327) (lf 92369580261406) (lf 12819292327) (lf 12819292327)) (node (lf 679955) (lf 122606285078542) (lf 679955) (lf 679955))) (node (node (lf 79790579942186610048679940) (lf 137455329968348) (lf 8560226080294565445652) (lf 79790579942186610048679940)) (node (lf 8486322024707362447522) (lf 12214255651) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823350956087) (lf 9150593959243499175976) (lf 69823350956087) (lf 69823350956087)) (node (lf 778333) (lf 1004399484933111844) (lf 778333) (lf 778333))) (node (node (lf 81605370723245044522893318) (lf 3375385) (lf 1071986464424575084) (lf 81605370723245044522893318)) (node (lf 33538393350181) (lf 1116971880478507024) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512007) (lf 102266795671606) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 950373883738456132) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3422724115) (lf 3547567) (lf 7674728333653995716650) (lf 3422724115)) (node (lf 26941189333009) (lf 8265096191712208519192) (lf 26941189333009) (lf 26941189333009)) (node (lf 130306155323533) (lf 9372062994310682837068) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899593) (lf 8707800026287440527368) (lf 136904835899593) (lf 136904835899593)))) (node (node (node (lf 1597587) (lf 2007269) (lf 801728704132038670) (lf 1597587)) (node (lf 105014032031887) (lf 3219847) (lf 105014032031887) (lf 105014032031887)) (node (lf 16711491737) (lf 9371765731446508404766) (lf 16711491737) (lf 16711491737)) (node (lf 9003002018649834406036) (lf 1062972117136277518) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 7379454317793767399558) (lf 9408965512754617893054) (lf 846768000148668454) (lf 7379454317793767399558)) (node (lf 11342766245) (lf 112161125400640) (lf 11342766245) (lf 11342766245)) (node (lf 105015911243935) (lf 12482723884) (lf 105015911243935) (lf 105015911243935)) (node (lf 2056413) (lf 1004399485067329574) (lf 2056413) (lf 2056413))) (node (node (lf 6420178585566483398790) (lf 3522847) (lf 6936768495413189017636) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 7527172381168909221904) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595147973) (lf 9371954895824997842998) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726437) (lf 7674485120582419595272) (lf 7315726437) (lf 7315726437))) (node (node (lf 14295408773) (lf 3359055) (lf 9003074054247129382960) (lf 14295408773)) (node (lf 11879694480) (lf 11274616860) (lf 11879694480) (lf 11879694480)) (node (lf 61028197523471) (lf 1004380791356112904) (lf 61028197523471) (lf 61028197523471)) (node (lf 7181262891) (lf 747685508469276684) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 13221568645) (lf 16577781943) (lf 6936741461720796839950) (lf 13221568645)) (node (lf 303139) (lf 107212987154460) (lf 303139) (lf 303139)) (node (lf 105016045559979) (lf 113260301500446) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728711) (lf 90170691575844) (lf 1728711) (lf 1728711))) (node (node (lf 1155085) (lf 3326211) (lf 1098971778305130538) (lf 1155085)) (node (lf 15637815465) (lf 15033172003) (lf 15637815465) (lf 15637815465)) (node (lf 4362575921) (lf 1117009263874179116) (lf 4362575921) (lf 4362575921)) (node (lf 6241820701) (lf 1004407181917274154) (lf 6241820701) (lf 6241820701))) (node (node (lf 44533509398537) (lf 3260715) (lf 8707800041680603316260) (lf 44533509398537)) (node (lf 91277957943850287122169870) (lf 711652308303462424) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769480) (lf 9150593969139103825978) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 7231862342004387381256) (lf 15906676901) (lf 15906676901))) (node (node (lf 12282224791) (lf 3424599) (lf 8707908141265799938108) (lf 12282224791)) (node (lf 16308986035) (lf 100059853537308) (lf 16308986035) (lf 16308986035)) (node (lf 8781650092566125265038) (lf 936823494854443016) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13429720636300764741676) (lf 8560027917512914272268) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 11208302727) (lf 8255332411) (lf 801728704534691860) (lf 11208302727)) (node (lf 11342749829) (lf 13087522846) (lf 11342749829) (lf 11342749829)) (node (lf 1548349) (lf 9371783751342576058408) (lf 1548349) (lf 1548349)) (node (lf 8120967257) (lf 122608298491966) (lf 8120967257) (lf 8120967257))) (node (node (lf 112709673787525) (lf 3211535) (lf 882808891795603516) (lf 112709673787525)) (node (lf 129204361715851) (lf 837748699420655632) (lf 129204361715851) (lf 129204361715851)) (node (lf 125907840344261) (lf 9371783754641110941742) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 1044951123972915250) (lf 1843297) (lf 1843297))) (node (node (lf 97316510998665) (lf 3408183) (lf 6567833617236861780010) (lf 97316510998665)) (node (lf 131403384971407) (lf 8264979098121896673304) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162573) (lf 17046683712) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 7674638242969750470664) (lf 16577847527) (lf 16577847527))) (node (node (lf 14563877001) (lf 3228003) (lf 14563877001) (lf 14563877001)) (node (lf 16443220117) (lf 13422362652) (lf 16443220117) (lf 16443220117)) (node (lf 114912858316945) (lf 950352989259120652) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773485263) (lf 7010555458514021908492) (lf 140203773485263) (lf 140203773485263))))) (node (node (node (node (lf 1138821) (lf 13724918087124272316500) (lf 8560226075896518934540) (lf 1138821)) (node (lf 10478164998020038557708) (lf 3178869) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 105015642841255) (lf 10603560990) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 1004393985898496014) (lf 1728659) (lf 1728659))) (node (node (lf 110510650499207) (lf 1126034063100707004) (lf 801730904363253796) (lf 110510650499207)) (node (lf 1384489) (lf 1116992774085738550) (lf 1384489) (lf 1384489)) (node (lf 34638576148527) (lf 9372062974519473537064) (lf 34638576148527) (lf 34638576148527)) (node (lf 1007711) (lf 950363985986175012) (lf 1007711) (lf 1007711))) (node (node (lf 87420906365063) (lf 3522841) (lf 8560036937906308562980) (lf 87420906365063)) (node (lf 59927477755949) (lf 6863008529720864587792) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259987013) (lf 918834384642506806) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876163) (lf 1099005866588143720) (lf 1876163) (lf 1876163))) (node (node (lf 12013723795) (lf 3260741) (lf 8707664940288851722288) (lf 12013723795)) (node (lf 35737416605713) (lf 9150593950447406153752) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132676) (lf 139651802185806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117020816129425608) (lf 6272532573176966791180) (lf 1117020816129425608) (lf 1117020816129425608)))) (node (node (node (lf 1409359877) (lf 8121147447) (lf 1062937482520002574) (lf 1409359877)) (node (lf 8191210140627843104910) (lf 3506559) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638710399019) (lf 9150422816960100646942) (lf 34638710399019) (lf 34638710399019)) (node (lf 729159) (lf 116009215361044) (lf 729159) (lf 729159))) (node (node (lf 2885787659) (lf 8120967233) (lf 1062940782262845478) (lf 2885787659)) (node (lf 97318121824393) (lf 548928) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551833775) (lf 1008916274136809516) (lf 140200551833775) (lf 140200551833775)) (node (lf 1728715) (lf 950363986120392742) (lf 1728715) (lf 1728715))) (node (node (lf 7600842271574581174406) (lf 3260709) (lf 8707655926492527198244) (lf 7600842271574581174406)) (node (lf 61026184060943) (lf 112159850332176) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 954865381221597242) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852630117) (lf 747685508200841224) (lf 7852630117) (lf 7852630117))) (node (node (lf 2080579607) (lf 3490127) (lf 7231979464182001549372) (lf 2080579607)) (node (lf 32439284424723) (lf 100059182366748) (lf 32439284424723) (lf 32439284424723)) (node (lf 100949364644900102929432590) (lf 950349690455752712) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 846764700271607820) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 11074183301) (lf 8121147497) (lf 8707655914397899292686) (lf 11074183301)) (node (lf 1351843) (lf 123158389325852) (lf 1351843) (lf 1351843)) (node (lf 138001394393259) (lf 123155906297886) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023647) (lf 116009618112550) (lf 2023647) (lf 2023647))) (node (node (lf 42334217674763) (lf 3457287) (lf 936845490254381104) (lf 42334217674763)) (node (lf 1400875) (lf 1144037463741677664) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 16643981356) (lf 1614019) (lf 1614019)) (node (lf 1843421) (lf 1062965521945559082) (lf 1843421) (lf 1843421))) (node (node (lf 10035389090457605734408) (lf 3457327) (lf 6936741474914936373286) (lf 10035389090457605734408)) (node (lf 131403519221931) (lf 92369177608216) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302214667) (lf 9372062984415078187066) (lf 5302214667) (lf 5302214667)) (node (lf 1892455) (lf 6494001586253917896712) (lf 1892455) (lf 1892455))) (node (node (lf 1261021641035644936) (lf 3391835) (lf 9003074060844199149628) (lf 1261021641035644936)) (node (lf 1466517) (lf 102258876825628) (lf 1466517) (lf 1466517)) (node (lf 53331750412365) (lf 1044951121154342920) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906676941) (lf 6494001588452941152268) (lf 15906676941) (lf 15906676941)))) (node (node (node (lf 13355835527) (lf 2056427) (lf 936836693356052500) (lf 13355835527)) (node (lf 30239724216359) (lf 1116999921246863400) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738221912093) (lf 954855485616947240) (lf 35738221912093) (lf 35738221912093)) (node (lf 8120901657) (lf 127557510103144) (lf 8120901657) (lf 8120901657))) (node (node (lf 112159850864778) (lf 3375377) (lf 1071960076145508412) (lf 112159850864778)) (node (lf 1053944578863022218) (lf 1116971880478375952) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412670172896167502018) (lf 1144009971319963694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123709622460577) (lf 1004407183125233724) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 114910844559501) (lf 3506491) (lf 7674638261661448142890) (lf 114910844559501)) (node (lf 131404458745999) (lf 918817891968090136) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827885064449117683724) (lf 116561655005256) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15503777959) (lf 7674647250169005228040) (lf 15503777959) (lf 15503777959))) (node (node (lf 1946378259) (lf 3178857) (lf 1946378259) (lf 1946378259)) (node (lf 34638307680295) (lf 1117005965339246620) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556937) (lf 950362884863918092) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773452463) (lf 8707655913298387664908) (lf 140203773452463) (lf 140203773452463)))))) (node (node (node (node (node (lf 90117) (lf 1990771) (lf 7674692288364302270476) (lf 90117)) (node (lf 10671579275) (lf 3178861) (lf 10671579275) (lf 10671579275)) (node (lf 11437512784544503578646) (lf 1117015860944044060) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 941365585509941392) (lf 1044957718492545036) (lf 941365585509941392) (lf 941365585509941392))) (node (node (lf 13745036271623) (lf 16846315707) (lf 6494001592850987663380) (lf 13745036271623)) (node (lf 88859811120682653817520134) (lf 1597484) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 109962437656616) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 134154579869812) (lf 15101272265) (lf 15101272265))) (node (node (lf 25840603766799) (lf 3522833) (lf 1062957274937262148) (lf 25840603766799)) (node (lf 59926672416811) (lf 756683906530738192) (lf 59926672416811) (lf 59926672416811)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 1013431976446263456) (lf 1098994320172548156) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 6493974569610265067656) (lf 3350935) (lf 7010609518202224869418) (lf 6493974569610265067656)) (node (lf 8781505959783715618958) (lf 7527172385566955733016) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871749) (lf 9372062992111659581512) (lf 130305886871749) (lf 130305886871749)) (node (lf 13282196222757368004680) (lf 8707709954294892953608) (lf 13282196222757368004680) (lf 13282196222757368004680)))) (node (node (node (lf 1204359) (lf 2007283) (lf 9003074034455920082956) (lf 1204359)) (node (lf 10551960982613777399822) (lf 3252619) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2039991) (lf 95668115193886) (lf 2039991) (lf 2039991)) (node (lf 102762974726248130400632900) (lf 1004400582968360974) (lf 102762974726248130400632900) (lf 102762974726248130400632900))) (node (node (lf 110511187435657) (lf 115457101795695841518534718) (lf 1044925284241702948) (lf 110511187435657)) (node (lf 57727649128487) (lf 107214866481210) (lf 57727649128487) (lf 57727649128487)) (node (lf 69823216705567) (lf 900819985864507436) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007691) (lf 1062965521542905892) (lf 1007691) (lf 1007691))) (node (node (lf 113811198713999) (lf 3490077) (lf 7010528450110397169700) (lf 113811198713999)) (node (lf 59927477723149) (lf 900799095143661584) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120437257) (lf 109963377180726) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 6493884492663606050824) (lf 1892515) (lf 1892515))) (node (node (lf 46731190542357) (lf 3408201) (lf 8707709976285125509168) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 86864371630108) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8707854109071898083468) (lf 136353669906516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117020815994978472) (lf 720657313635139596) (lf 1117020815994978472) (lf 1117020815994978472)))) (node (node (node (lf 4630618117) (lf 17114800375) (lf 6493992582353198022670) (lf 4630618117)) (node (lf 123705863954577) (lf 13087408144) (lf 123705863954577) (lf 123705863954577)) (node (lf 34638576115739) (lf 954849988058808350) (lf 34638576115739) (lf 34638576115739)) (node (lf 974871) (lf 1004399483859370004) (lf 974871) (lf 974871))) (node (node (lf 11476770955) (lf 3219847) (lf 846770199171924010) (lf 11476770955)) (node (lf 11879653541) (lf 13691543628) (lf 11879653541) (lf 11879653541)) (node (lf 1144019321196298398) (lf 1008918473160097836) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2056347) (lf 1071972720931880998) (lf 2056347) (lf 2056347))) (node (node (lf 44531361898509) (lf 3227943) (lf 7231970443788607258660) (lf 44531361898509)) (node (lf 61027123585067) (lf 9371954874934276915216) (lf 61027123585067) (lf 61027123585067)) (node (lf 119311039013001) (lf 7822320309438543102010) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 936836692550746120) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268893331) (lf 3375445) (lf 7674728343549600366652) (lf 10268893331)) (node (lf 11289920813158002606098) (lf 139646432804892) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405666967695) (lf 1004396184519131144) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 6125057699778824273932) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 2617319431) (lf 16712114409) (lf 8707709957593427836942) (lf 2617319431)) (node (lf 24741763391493) (lf 136350381572124) (lf 24741763391493) (lf 24741763391493)) (node (lf 102816351084699) (lf 11274649640) (lf 102816351084699) (lf 102816351084699)) (node (lf 9076798002143725928598) (lf 116010289201200) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 24740957888517) (lf 3326217) (lf 846774597218435122) (lf 24740957888517)) (node (lf 90067113590792198824411146) (lf 17046986878) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 46734143692805) (lf 100067235512366) (lf 46734143692805) (lf 46734143692805)) (node (lf 778319) (lf 1004406082808283184) (lf 778319) (lf 778319))) (node (node (lf 88520417992841) (lf 3162419) (lf 7010609516003201613862) (lf 88520417992841)) (node (lf 131404458762415) (lf 1143997876691894296) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772246155) (lf 13690830912) (lf 15772246155) (lf 15772246155)) (node (lf 7449927751) (lf 6936741458422261956616) (lf 7449927751) (lf 7449927751))) (node (node (lf 1261056275853246472) (lf 3408225) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1548437) (lf 112155286831132) (lf 1548437) (lf 1548437)) (node (lf 53331750395977) (lf 1004380791624548364) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291535) (lf 7010528436916257636364) (lf 69826438291535) (lf 69826438291535))))) (node (node (node (node (lf 155655) (lf 16443662515) (lf 9002857861673805905932) (lf 155655)) (node (lf 837756402512576650) (lf 3342701) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12282388647) (lf 6862945487022662680606) (lf 12282388647) (lf 12282388647)) (node (lf 1728595) (lf 950340894765252622) (lf 1728595) (lf 1728595))) (node (node (lf 40133852274697) (lf 16443613405) (lf 7674692292762348781588) (lf 40133852274697)) (node (lf 127005338443943) (lf 13087653934) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956091) (lf 116559507521576) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564270233) (lf 950352990869733412) (lf 14564270233) (lf 14564270233))) (node (node (lf 81604190059559036492267526) (lf 3195157) (lf 1062963872007028816) (lf 81604190059559036492267526)) (node (lf 33538124898317) (lf 79169132527632) (lf 33538124898317) (lf 33538124898317)) (node (lf 98531217785703672605851654) (lf 9372062977818008420398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 876647) (lf 1062972120357503038) (lf 876647) (lf 876647))) (node (node (lf 7674638256168252850312) (lf 3473729) (lf 8707709972986590625834) (lf 7674638256168252850312)) (node (lf 35737416622125) (lf 112160387203096) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724033677) (lf 9371954907919625748556) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915977) (lf 8781505937789120135176) (lf 136904835915977) (lf 136904835915977)))) (node (node (node (lf 1335435) (lf 136905641205973) (lf 747685508603494414) (lf 1335435)) (node (lf 105014166282395) (lf 3449251) (lf 105014166282395) (lf 105014166282395)) (node (lf 1384601) (lf 819741997895434270) (lf 1384601) (lf 1384601)) (node (lf 134704470204565) (lf 1004407180038225934) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 7379382255801213173892) (lf 1148555360443547838) (lf 765703206855852070) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 13087752250) (lf 57727112224777) (lf 57727112224777)) (node (lf 105015911309487) (lf 1144014369366392876) (lf 105015911309487) (lf 105015911309487)) (node (lf 1827037) (lf 1098994318561935396) (lf 1827037) (lf 1827037))) (node (node (lf 113810124955783) (lf 3440927) (lf 8781415881189735350308) (lf 113810124955783)) (node (lf 26941189349391) (lf 9664200720) (lf 26941189349391) (lf 26941189349391)) (node (lf 99135164195684672269221896) (lf 116560447045686) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 720654014831771656) (lf 1990851) (lf 1990851))) (node (node (lf 10182981046450943836164) (lf 3391821) (lf 8707800048277673082928) (lf 10182981046450943836164)) (node (lf 97318457376912) (lf 10603446300) (lf 97318457376912) (lf 97318457376912)) (node (lf 44535523106831) (lf 139654620758136) (lf 44535523106831) (lf 44535523106831)) (node (lf 8255299691) (lf 7231790286609372577804) (lf 8255299691) (lf 8255299691)))) (node (node (node (lf 9463472261) (lf 16577880247) (lf 6936723447322287325198) (lf 9463472261)) (node (lf 123156108132496) (lf 1008913529116033048) (lf 123156108132496) (lf 123156108132496)) (node (lf 94905178124558541550665770) (lf 7822320294045380313118) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1777863) (lf 950367283447365652) (lf 1777863) (lf 1777863))) (node (node (lf 11476885643) (lf 3285391) (lf 1044928582776586282) (lf 11476885643)) (node (lf 15637749925) (lf 1008922877850550356) (lf 15637749925) (lf 15637749925)) (node (lf 35738356260913) (lf 1117005965339246636) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321741) (lf 950357389318963242) (lf 6510321741) (lf 6510321741))) (node (node (lf 26939175837705) (lf 3162411) (lf 8781496945983028166692) (lf 26939175837705)) (node (lf 61026049777679) (lf 954846689523630104) (lf 61026049777679) (lf 61026049777679)) (node (lf 7969930299079227113608) (lf 116560715481146) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 6272631650169745866760) (lf 15638241445) (lf 15638241445))) (node (node (lf 10671546515) (lf 3539285) (lf 8707800054874742849596) (lf 10671546515)) (node (lf 12282388627) (lf 11677319196) (lf 12282388627) (lf 12282388627)) (node (lf 8781650092566125297862) (lf 950363984107126792) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 59930162339885) (lf 7010501415318493364236) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 79187223900077411688054791) (lf 2056315) (lf 747685509006147604) (lf 79187223900077411688054791)) (node (lf 88255274378863047984037892) (lf 10603487262) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224227824150619963546) (lf 100066832859176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8120901717) (lf 116011094507580) (lf 8120901717) (lf 8120901717))) (node (node (lf 81000834017446539126980612) (lf 3293453) (lf 1062947379332612146) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 83572547584016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 97926681115941660810297348) (lf 8264979110216524578862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827023) (lf 1071979318672736304) (lf 1827023) (lf 1827023))) (node (node (lf 114909770817679) (lf 3309875) (lf 8707709970787567370278) (lf 114909770817679)) (node (lf 131403384971431) (lf 100065759117336) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551710789) (lf 14227767360) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577798375) (lf 8781415865796572561416) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268876937) (lf 3539297) (lf 10268876937) (lf 10268876937)) (node (lf 2007189) (lf 524316) (lf 2007189) (lf 2007189)) (node (lf 12396576851988690042896) (lf 122606285062156) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13503516619794991923246) (lf 8707628891700623392780) (lf 13503516619794991923246) (lf 13503516619794991923246))))) (node (node (node (node (lf 548883) (lf 66528306159701) (lf 8560172032700990390284) (lf 548883)) (node (lf 10478164998020038606868) (lf 3285391) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16577454263) (lf 9371702681051725103134) (lf 16577454263) (lf 16577454263)) (node (lf 1745107) (lf 950349690858405902) (lf 1745107) (lf 1745107))) (node (node (lf 79791760533807327459983364) (lf 137455329968316) (lf 747687708834709540) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 12215148598) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356146207) (lf 9371954888128416448552) (lf 35738356146207) (lf 35738356146207)) (node (lf 761931) (lf 950357388916310052) (lf 761931) (lf 761931))) (node (node (lf 87420906365067) (lf 3408153) (lf 1099008062188847212) (lf 87420906365067)) (node (lf 26941055082509) (lf 783705504295010320) (lf 26941055082509) (lf 26941055082509)) (node (lf 15503843527) (lf 9150422830154240180278) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 1044951125180874820) (lf 1892581) (lf 1892581))) (node (node (lf 3422773267) (lf 3178821) (lf 8560226092389193351210) (lf 3422773267)) (node (lf 35737416622097) (lf 116558433779736) (lf 35737416622097) (lf 35737416622097)) (node (lf 130306960629957) (lf 116562057658446) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835899561) (lf 8781587002582412951560) (lf 136904835899561) (lf 136904835899561)))) (node (node (node (lf 7158066364012550996100) (lf 2007253) (lf 846764700405825550) (lf 7158066364012550996100)) (node (lf 105014031999119) (lf 3416479) (lf 105014031999119) (lf 105014031999119)) (node (lf 136351657033880) (lf 837756396404949022) (lf 136351657033880) (lf 136351657033880)) (node (lf 9002984002601856041108) (lf 1071972719321268238) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 7379454317793767399556) (lf 8523817057) (lf 855775199403425830) (lf 7379454317793767399556)) (node (lf 92919941079177) (lf 123158389325888) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866543) (lf 1144016568389681196) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810587) (lf 950357389050527782) (lf 1810587) (lf 1810587))) (node (node (lf 7600770206283894702214) (lf 3178789) (lf 7010555471708161441828) (lf 7600770206283894702214)) (node (lf 61026184060967) (lf 7822320286348798918672) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035271) (lf 136351656640566) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852597349) (lf 720657313366704136) (lf 7852597349) (lf 7852597349))) (node (node (lf 954846693886673028) (lf 3408207) (lf 7674692309255023198258) (lf 954846693886673028)) (node (lf 97318457376912) (lf 1116985074618007580) (lf 97318457376912) (lf 97318457376912)) (node (lf 100949364644900102929465414) (lf 950340894362599432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 765699906978791436) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 10000375941) (lf 9372063017957968363702) (lf 8707628892800135020558) (lf 10000375941)) (node (lf 319523) (lf 10939269148) (lf 319523) (lf 319523)) (node (lf 103916399648939) (lf 9371873817837565493278) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023635) (lf 116009483894820) (lf 2023635) (lf 2023635))) (node (node (lf 15944059559947) (lf 3350935) (lf 801737501433020464) (lf 15944059559947)) (node (lf 128104984289417) (lf 15033720928) (lf 128104984289417) (lf 128104984289417)) (node (lf 1441187619047702576) (lf 1144030862041055276) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241755165) (lf 950367284923760682) (lf 6241755165) (lf 6241755165))) (node (node (lf 10035389073414974177288) (lf 3309867) (lf 8707908128071660404772) (lf 10035389073414974177288)) (node (lf 97318524510375) (lf 8264852997332330070040) (lf 97318524510375) (lf 97318524510375)) (node (lf 8560262142083443753096) (lf 9371954898024021098554) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 7674584199774221926408) (lf 16443547845) (lf 16443547845))) (node (node (lf 12282159239) (lf 3473751) (lf 8781695117560772362300) (lf 12282159239)) (node (lf 8929061901273685835922) (lf 12214255644) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 950373879711924232) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429720636300764741676) (lf 8707601870102859120652) (lf 13429720636300764741676) (lf 13429720636300764741676)))) (node (node (node (lf 13355786375) (lf 8255266875) (lf 846764700808478740) (lf 13355786375)) (node (lf 15369314469) (lf 1144021518340046878) (lf 15369314469) (lf 15369314469)) (node (lf 35738222026797) (lf 900812289283194920) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510288921) (lf 116011631378500) (lf 6510288921) (lf 6510288921))) (node (node (lf 79174300680324) (lf 3244303) (lf 936852087324147772) (lf 79174300680324)) (node (lf 837765199679471754) (lf 79169132396560) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713432342661) (lf 927837185984954414) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 1062965522482430002) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 114908697043081) (lf 3424567) (lf 6936768498711723900970) (lf 114908697043081)) (node (lf 105015105872015) (lf 102264782405656) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 7822338331533634011208) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 8560081958509419560968) (lf 16040911047) (lf 16040911047))) (node (node (lf 7969714099905612644488) (lf 3260771) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16443023509) (lf 13690830876) (lf 16443023509) (lf 16443023509)) (node (lf 123709085573321) (lf 1004396184787566604) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773485231) (lf 7231916387398939181068) (lf 140203773485231) (lf 140203773485231))))) (node (node (node (node (lf 1204357) (lf 1675403390463279188) (lf 8707800028486463782924) (lf 1204357)) (node (lf 1302559) (lf 3228021) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 1144001175226777630) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 950352989393338382) (lf 1744981) (lf 1744981))) (node (node (lf 110511187370119) (lf 134156258083004) (lf 846766900637040676) (lf 110511187370119)) (node (lf 26940786663461) (lf 1116999922186387510) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576148511) (lf 837765192095219756) (lf 34638576148511) (lf 34638576148511)) (node (lf 778267) (lf 1004407181514620964) (lf 778267) (lf 778267))) (node (node (lf 96216999387271) (lf 3375389) (lf 8707610890496253411364) (lf 96216999387271)) (node (lf 59926672416781) (lf 819734301314039824) (lf 59926672416781) (lf 59926672416781)) (node (lf 40136939708425) (lf 927841584031465526) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876131) (lf 1099008065611399276) (lf 1876131) (lf 1876131))) (node (node (lf 7748434236364146507923) (lf 3293509) (lf 7010609521500759752752) (lf 7748434236364146507923)) (node (lf 35737416572945) (lf 9371954879332323426328) (lf 35737416572945) (lf 35737416572945)) (node (lf 8117504253868195217548) (lf 9372062995410194464846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020816129425576) (lf 6493893502061884063756) (lf 1117020816129425576) (lf 1117020816129425576)))) (node (node (node (lf 2483101701) (lf 7986896951) (lf 1071944681774759950) (lf 2483101701)) (node (lf 8191210140627843072142) (lf 3244417) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 33539064487979) (lf 9371783745845017919518) (lf 33539064487979) (lf 33539064487979)) (node (lf 974937) (lf 122606285127700) (lf 974937) (lf 974937))) (node (node (lf 1812062219) (lf 211114689232960) (lf 1071947981517602854) (lf 1812062219)) (node (lf 128104984289447) (lf 1597504) (lf 128104984289447) (lf 128104984289447)) (node (lf 140200551833759) (lf 13422362668) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056403) (lf 1004407181648838694) (lf 2056403) (lf 2056403))) (node (node (lf 7600842271574514024582) (lf 3309861) (lf 8781442902787499622436) (lf 7600842271574514024582)) (node (lf 34637770743847) (lf 113259361976336) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912455598217) (lf 1008908577555349562) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315693637) (lf 765699906710355976) (lf 7315693637) (lf 7315693637))) (node (node (lf 1677910023) (lf 3539279) (lf 8560145037491505184828) (lf 1677910023)) (node (lf 63225878470707) (lf 116553870049308) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644899552838074382) (lf 1004392885984198664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846282987) (lf 855771899526365196) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 13221666949) (lf 8121131113) (lf 7010609502809062080526) (lf 13221666949)) (node (lf 1368227) (lf 286748) (lf 1368227) (lf 1368227)) (node (lf 105015911276715) (lf 9371954882630858309662) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 122606687879206) (lf 1826967) (lf 1826967))) (node (node (lf 15944059559941) (lf 3178761) (lf 1044931881311469616) (lf 15944059559941)) (node (lf 32438747504683) (lf 16643981347) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630403) (lf 17046683692) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 1071972721200316458) (lf 14832804045) (lf 14832804045))) (node (node (lf 79724190736521) (lf 3178801) (lf 6936768496512700645414) (lf 79724190736521)) (node (lf 105015240155303) (lf 819738698689380376) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893214411) (lf 918844280247222336) (lf 13893214411) (lf 13893214411)) (node (lf 7449944167) (lf 6936723444023752441864) (lf 7449944167) (lf 7449944167))) (node (node (lf 10330573011789929414664) (lf 3440987) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2007219) (lf 1008908577555300380) (lf 2007219) (lf 2007219)) (node (lf 44535523155985) (lf 1062965519663857672) (lf 44535523155985) (lf 44535523155985)) (node (lf 130307833233612) (lf 6936723446222775697420) (lf 130307833233612) (lf 130307833233612)))) (node (node (node (lf 11208417415) (lf 2056379) (lf 1062937482922655764) (lf 11208417415)) (node (lf 56628540203047) (lf 1144021519011135528) (lf 56628540203047) (lf 56628540203047)) (node (lf 11658630518499585654812) (lf 1008898681950699560) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 15101272277) (lf 127558315409512) (lf 15101272277) (lf 15101272277))) (node (node (lf 112159649513604) (lf 3408145) (lf 1098981673909780540) (lf 112159649513604)) (node (lf 8633913991695749628042) (lf 711647908914774032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7822338331541218279556) (lf 7527172397661583638574) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1013431976714764496) (lf 950367286131720252) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 97317584773257) (lf 3178813) (lf 8560081977201117233194) (lf 97317584773257)) (node (lf 7010555477762724118670) (lf 927825091357048856) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 123158724870216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266164902) (lf 7010609499510527197192) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1946378251) (lf 3211625) (lf 1946378251) (lf 1946378251)) (node (lf 34638307680279) (lf 1144027563506122780) (lf 34638307680279) (lf 34638307680279)) (node (lf 114912724066449) (lf 1004406080392364044) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773255855) (lf 8781442889593360089100) (lf 140203773255855) (lf 140203773255855)))))) (node (node (node (node (node (lf 155653) (lf 8255348851) (lf 8560136003903971360780) (lf 155653)) (node (lf 12550660251) (lf 3195245) (lf 12550660251) (lf 12550660251)) (node (lf 11437512780695877238806) (lf 1144037459110920220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008921229322190992) (lf 1062972117002059788) (lf 1008921229322190992) (lf 1008921229322190992))) (node (node (lf 40133315338247) (lf 16846250171) (lf 6494019607249497178132) (lf 40133315338247)) (node (lf 88859811120685952352403462) (lf 136350381572140) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356244535) (lf 112161460944936) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711950553) (lf 134155385176180) (lf 16711950553) (lf 16711950553))) (node (node (lf 43432789811215) (lf 3358995) (lf 1071964474192019524) (lf 43432789811215)) (node (lf 33538124898341) (lf 7527028265980833103888) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302198343) (lf 9150593962542034059310) (lf 5302198343) (lf 5302198343)) (node (lf 843877) (lf 1004417078864248894) (lf 843877) (lf 843877))) (node (node (lf 7674566190327676371080) (lf 3375425) (lf 7231970447087142141994) (lf 7674566190327676371080)) (node (lf 8781505959233624260750) (lf 7822320290746845429784) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 113263388508236) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282196222757368004648) (lf 8781496930589865377800) (lf 13282196222757368004648) (lf 13282196222757368004648)))) (node (node (node (lf 1335431) (lf 16712114405) (lf 720657313769357326) (lf 1335431)) (node (lf 10551960982613777367054) (lf 3375481) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12282306713) (lf 9150368773764572102686) (lf 12282306713) (lf 12282306713)) (node (lf 102762089264516544363790356) (lf 950362884998135822) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 110512261177481) (lf 140204578824383) (lf 1062939682751217700) (lf 110512261177481)) (node (lf 57727112241161) (lf 1008913531397734458) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638307647519) (lf 1008906378532012076) (lf 34638307647519) (lf 34638307647519)) (node (lf 614427) (lf 1062972118612672548) (lf 614427) (lf 614427))) (node (node (lf 96217938911371) (lf 3522845) (lf 7674611236765148987428) (lf 96217938911371)) (node (lf 1433647) (lf 918813493921579024) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 9371846809433940754486) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 6936606350433440595976) (lf 1990891) (lf 1990891))) (node (node (lf 46731190509573) (lf 3424585) (lf 8781496952580097933360) (lf 46731190509573)) (node (lf 11215908654132681310224) (lf 86865713807388) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1695823) (lf 139652204838996) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 6051198665889813790732) (lf 1925227) (lf 1925227)))) (node (node (node (lf 2483200005) (lf 16712130791) (lf 6936714440123032567822) (lf 2483200005)) (node (lf 123705863905425) (lf 878301993096364056) (lf 123705863905425) (lf 123705863905425)) (node (lf 67624193450035) (lf 10603724830) (lf 67624193450035) (lf 67624193450035)) (node (lf 103367511432038938879508502) (lf 950362885400789012) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 13624254603) (lf 3227907) (lf 855777398426681386) (lf 13624254603)) (node (lf 97318121808009) (lf 13691805772) (lf 97318121808009) (lf 97318121808009)) (node (lf 1144019321196232862) (lf 13690830892) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9224371956932425629850) (lf 1098994318696153126) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 26939175854089) (lf 3260711) (lf 7674692301558441803812) (lf 26939175854089)) (node (lf 61026049810447) (lf 136349106503696) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107132035209) (lf 109963645616186) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 1062937482117349384) (lf 15906709733) (lf 15906709733))) (node (node (lf 10671562903) (lf 3391829) (lf 8560172059089269456956) (lf 10671562903)) (node (lf 11289920815357025861650) (lf 819750793317302300) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131405532717255) (lf 1004399483054063624) (lf 131405532717255) (lf 131405532717255)) (node (lf 9224444023324234301610) (lf 6272631652368769122316) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 4764803079) (lf 16712114393) (lf 8781496933888400261134) (lf 4764803079)) (node (lf 55528357437477) (lf 918841536971112478) (lf 55528357437477) (lf 55528357437477)) (node (lf 7010609527555859234970) (lf 7600842277067709333544) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777753) (lf 122607358967856) (lf 1777753) (lf 1777753))) (node (node (lf 42334217805837) (lf 3195149) (lf 882803394237464626) (lf 42334217805837)) (node (lf 90068884532267570048622626) (lf 17047249022) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 55531042086981) (lf 9150404811357684154414) (lf 55531042086981) (lf 55531042086981)) (node (lf 1040479) (lf 1004407182319927344) (lf 1040479) (lf 1040479))) (node (node (lf 97316511015049) (lf 3195187) (lf 7231970444888118886438) (lf 97316511015049)) (node (lf 131403519221903) (lf 95667712540696) (lf 131403519221903) (lf 131403519221903)) (node (lf 8634004080183119200394) (lf 1008919572671742016) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449927719) (lf 7010528434717234380808) (lf 7449927719) (lf 7449927719))) (node (node (lf 10805780631) (lf 3440993) (lf 10805780631) (lf 10805780631)) (node (lf 2007229) (lf 113254932676636) (lf 2007229) (lf 2007229)) (node (lf 44535388905489) (lf 950340894631034892) (lf 44535388905489) (lf 44535388905489)) (node (lf 61029808201775) (lf 7231889365801174908940) (lf 61029808201775) (lf 61029808201775))))) (node (node (node (node (lf 548871) (lf 16577880243) (lf 7231979437793722482700) (lf 548871)) (node (lf 33537050976269) (lf 3162479) (lf 33537050976269) (lf 33537050976269)) (node (lf 12282388631) (lf 756691603112132638) (lf 12282388631) (lf 12282388631)) (node (lf 696403) (lf 1004384090293698574) (lf 696403) (lf 696403))) (node (node (lf 40134926016521) (lf 16443613373) (lf 8560136008302017871892) (lf 40134926016521)) (node (lf 127005875364007) (lf 837769597188259894) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356211759) (lf 9150539916047970631720) (lf 35738356211759) (lf 35738356211759)) (node (lf 16711884953) (lf 1004396186398179364) (lf 16711884953) (lf 16711884953))) (node (node (lf 81605370723237347941498886) (lf 3277077) (lf 1098992669026058320) (lf 81605370723237347941498886)) (node (lf 59927477723179) (lf 1008885487811002384) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893181639) (lf 837769590544482358) (lf 13893181639) (lf 13893181639)) (node (lf 942183) (lf 1071979319612260414) (lf 942183) (lf 942183))) (node (node (lf 7674638256168252833928) (lf 3506497) (lf 8781496949281563050026) (lf 7674638256168252833928)) (node (lf 26941189365777) (lf 9371864807339775852568) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960662733) (lf 136353133035596) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835915945) (lf 7674728314962298044424) (lf 136904835915945) (lf 136904835915945)))) (node (node (node (lf 1597579) (lf 16712114389) (lf 765699907113009166) (lf 1597579)) (node (lf 105014166282391) (lf 3539321) (lf 105014166282391) (lf 105014166282391)) (node (lf 2039977) (lf 100066161770526) (lf 2039977) (lf 2039977)) (node (lf 9003002018649834406084) (lf 1044951121556996110) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 7379454313395251101828) (lf 1148555359906676926) (lf 792724804620124198) (lf 7379454313395251101828)) (node (lf 57727649128457) (lf 1144016570873266234) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911309471) (lf 918836583665713196) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810643) (lf 950352991003951142) (lf 1810643) (lf 1810643))) (node (node (lf 113811198697607) (lf 3473695) (lf 9002776810074652622884) (lf 113811198697607)) (node (lf 61026184060971) (lf 1116971880478670864) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485877768) (lf 123157516910646) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 6493893499862860808200) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14295408787) (lf 3440973) (lf 8707908134668730171440) (lf 14295408787)) (node (lf 11879694504) (lf 92363272028188) (lf 11879694504) (lf 11879694504)) (node (lf 61028331806735) (lf 116009483362340) (lf 61028331806735) (lf 61028331806735)) (node (lf 7449960523) (lf 8707529812508821061644) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 10000343173) (lf 17114783975) (lf 8781397854696597929998) (lf 10000343173)) (node (lf 1008894837821472912) (lf 10939990040) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 94905178124558541550665754) (lf 109961766567966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023641) (lf 1044951121959649300) (lf 2023641) (lf 2023641))) (node (node (lf 13624500363) (lf 3293443) (lf 1062942981286101034) (lf 13624500363)) (node (lf 128104447385737) (lf 14228414548) (lf 128104447385737) (lf 128104447385737)) (node (lf 4362592317) (lf 1008922871206674476) (lf 4362592317) (lf 4362592317)) (node (lf 6510321693) (lf 950362886877184042) (lf 6510321693) (lf 6510321693))) (node (node (lf 44531361882121) (lf 3195179) (lf 9002857874867945439268) (lf 44531361882121)) (node (lf 61027123585039) (lf 10200776728) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560226109437932765320) (lf 9150539925943575281722) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 6493992579054663139336) (lf 16443613413) (lf 16443613413))) (node (node (lf 12282159251) (lf 3359063) (lf 8781587031169715273788) (lf 12282159251)) (node (lf 16308953267) (lf 1116988373152940060) (lf 16308953267) (lf 16308953267)) (node (lf 8191291231262545068174) (lf 1004407179635572744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639370194860933196) (lf 7231862344203410636812) (lf 1639370194860933196) (lf 1639370194860933196)))) (node (node (node (lf 9597689991) (lf 8523833451) (lf 765699907515662356) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 10940039198) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 9224218816401005428890) (lf 837761893963087912) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973385241) (lf 122608164274236) (lf 5973385241) (lf 5973385241))) (node (node (lf 81000834017453136196747268) (lf 3326221) (lf 1071954578587369522) (lf 81000834017453136196747268)) (node (lf 102816082649227) (lf 711647907975233552) (lf 102816082649227) (lf 102816082649227)) (node (lf 97926681115943859833552900) (lf 102266258800686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2089183) (lf 950362887414054962) (lf 2089183) (lf 2089183))) (node (node (lf 114910844559503) (lf 3326259) (lf 8781496947082539794470) (lf 114910844559503)) (node (lf 105015105904783) (lf 9371765728147973521432) (lf 105015105904783) (lf 105015105904783)) (node (lf 59928820162629) (lf 15033172032) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 6936768480020026228744) (lf 15638257863) (lf 15638257863))) (node (node (lf 10805780617) (lf 3162467) (lf 10805780617) (lf 10805780617)) (node (lf 12684927125) (lf 139646432968732) (lf 12684927125) (lf 12684927125)) (node (lf 114912858317001) (lf 950349690724188172) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503584176538449985582) (lf 8781415867995595816972) (lf 13503584176538449985582) (lf 13503584176538449985582))))) (node (node (node (node (lf 77978150488493595035746308) (lf 66528306045013) (lf 8707745985290935238668) (lf 77978150488493595035746308)) (node (lf 10478164998020038606860) (lf 3342703) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12282290327) (lf 837756396002181150) (lf 12282290327) (lf 12282290327)) (node (lf 1728707) (lf 1004392886386851854) (lf 1728707) (lf 1728707))) (node (node (lf 79791760605864921497911300) (lf 137455329837244) (lf 765702107344224292) (lf 79791760605864921497911300)) (node (lf 8486322021408760414342) (lf 12214362166) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956079) (lf 136350717116456) (lf 69823350956079) (lf 69823350956079)) (node (lf 1007709) (lf 950362886474530852) (lf 1007709) (lf 1007709))) (node (node (lf 96216999387275) (lf 3424537) (lf 6494001601647080685604) (lf 96216999387275)) (node (lf 59926672416805) (lf 8264925050528321617936) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893165191) (lf 9371783759039157452854) (lf 13893165191) (lf 13893165191)) (node (lf 1925349) (lf 1062965523690389572) (lf 1925349) (lf 1925349))) (node (node (lf 82814444134824463330082835) (lf 3195205) (lf 8707800044979138199594) (lf 82814444134824463330082835)) (node (lf 35737416605737) (lf 9150539907251877609496) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886822541) (lf 123159127523406) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108474212521) (lf 9002947931467330224136) (lf 128108474212521) (lf 128108474212521)))) (node (node (node (lf 1089541) (lf 16443547861) (lf 855771899660582926) (lf 1089541)) (node (lf 8191075032088930599054) (lf 3359103) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1531963) (lf 8264979101420431556638) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 1098994317085540366) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 1138699) (lf 8523817025) (lf 882796797167697958) (lf 1138699)) (node (lf 128104447402149) (lf 524323) (lf 128104447402149) (lf 128104447402149)) (node (lf 140200551866527) (lf 524332) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056415) (lf 950362886608748582) (lf 2056415) (lf 2056415))) (node (node (lf 7600842263877932630150) (lf 3195173) (lf 7674638258362913259556) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 109960827043856) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455614601) (lf 139650191573046) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 7674512142180183867400) (lf 7047258181) (lf 7047258181))) (node (node (lf 1237015) (lf 3440975) (lf 8707709977384637136946) (lf 1237015)) (node (lf 11879645328) (lf 1144006672784883740) (lf 11879645328) (lf 11879645328)) (node (lf 100948774286038799349235726) (lf 116009215262728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846266603) (lf 792721504743063564) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 11074117765) (lf 2039929) (lf 6936768483318561112078) (lf 11074117765)) (node (lf 352291) (lf 112161125400604) (lf 352291) (lf 352291)) (node (lf 103916399648923) (lf 116558836432926) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728663) (lf 90170691674148) (lf 1728663) (lf 1728663))) (node (node (lf 24740957888523) (lf 3514795) (lf 846773497706807344) (lf 24740957888523)) (node (lf 15637749897) (lf 15033172035) (lf 15637749897) (lf 15637749897)) (node (lf 565315) (lf 15033172012) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 950373881993625642) (lf 15101305045) (lf 15101305045))) (node (node (lf 10035389090457605750796) (lf 3326251) (lf 9003074047650059616292) (lf 10035389090457605750796)) (node (lf 105015240155307) (lf 86871619387416) (lf 105015240155307) (lf 105015240155307)) (node (lf 1663051) (lf 136351925076026) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 8560027915313891016712) (lf 16443547813) (lf 16443547813))) (node (node (lf 6715326495144419672198) (lf 3539287) (lf 9003056046445689634876) (lf 6715326495144419672198)) (node (lf 1548467) (lf 1116992771199516700) (lf 1548467) (lf 1548467)) (node (lf 1712209) (lf 936823495659749384) (lf 1712209) (lf 1712209)) (node (lf 1639370194458083372) (lf 8781388846397831544844) (lf 1639370194458083372) (lf 1639370194458083372)))) (node (node (node (lf 10134610055) (lf 2089211) (lf 855771900063236116) (lf 10134610055)) (node (lf 1026913085091496068) (lf 1008913530189774888) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738222026781) (lf 918826688061112360) (lf 35738222026781) (lf 35738222026781)) (node (lf 8120901705) (lf 116012436684880) (lf 8120901705) (lf 8120901705))) (node (node (lf 918813498284261508) (lf 3293455) (lf 1044938478381236284) (lf 918813498284261508)) (node (lf 1053944579064422562) (lf 900799095143366672) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 125908377215173) (lf 954858784151830574) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890961569) (lf 1098994319501459506) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 97317584773261) (lf 3359035) (lf 7010555475006696325162) (lf 97317584773261)) (node (lf 131404458746023) (lf 9150422813661565763608) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 112163608428616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 8707655911099364409352) (lf 16040911015) (lf 16040911015))) (node (node (lf 1269787) (lf 3309923) (lf 1269787) (lf 1269787)) (node (lf 1098981675118133396) (lf 1117004865827602460) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 114912858284177) (lf 950356287794053132) (lf 114912858284177) (lf 114912858284177)) (node (lf 131407411798191) (lf 7674638245168773726220) (lf 131407411798191) (lf 131407411798191))))) (node (node (node (node (lf 1335429) (lf 1675405039932047444) (lf 9002947933666353479692) (lf 1335429)) (node (lf 34636696838159) (lf 3277173) (lf 34636696838159) (lf 34636696838159)) (node (lf 9076653868811560468630) (lf 6715398556030482104350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327403610133) (lf 1004396184921784334) (lf 64327403610133) (lf 64327403610133))) (node (node (lf 110512261111943) (lf 2089087) (lf 855774099891798052) (lf 110512261111943)) (node (lf 22542605918217) (lf 1144014371850010678) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216705591) (lf 1008901980485435436) (lf 69823216705591) (lf 69823216705591)) (node (lf 680011) (lf 950367284521107492) (lf 680011) (lf 680011))) (node (node (lf 113809185431687) (lf 3391773) (lf 6494019616045590200356) (lf 113809185431687)) (node (lf 33538124849165) (lf 100065222246416) (lf 33538124849165) (lf 33538124849165)) (node (lf 44535120453641) (lf 954863182198341686) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925351) (lf 5239505895649074839560) (lf 1925351) (lf 1925351))) (node (node (lf 1220629) (lf 3342661) (lf 7231970450385677025328) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 136349643374616) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8707800064226900869260) (lf 123159530176596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1049465172316979368) (lf 6936615359831718608908) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 4630585349) (lf 8523800679) (lf 1098966279539032078) (lf 4630585349)) (node (lf 8191210140077751713934) (lf 79169333854224) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064422427) (lf 900806791725056030) (lf 33539064422427) (lf 33539064422427)) (node (lf 729111) (lf 950349691261059092) (lf 729111) (lf 729111))) (node (node (lf 2885804043) (lf 3162371) (lf 1098969579281874982) (lf 2885804043)) (node (lf 11342766217) (lf 136350381572160) (lf 11342766217) (lf 11342766217)) (node (lf 140200551768223) (lf 1117002666804314156) (lf 140200551768223) (lf 140200551768223)) (node (lf 1728667) (lf 950367284655325222) (lf 1728667) (lf 1728667))) (node (node (lf 1187857) (lf 3326245) (lf 9002803831672416895012) (lf 1187857)) (node (lf 25841409253391) (lf 116557896908816) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668906181) (lf 12482773050) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315693605) (lf 792721504474628104) (lf 7315693605) (lf 7315693605))) (node (node (lf 3691192343) (lf 3211601) (lf 8707718990081450033212) (lf 3691192343)) (node (lf 63225610002451) (lf 123151745122332) (lf 63225610002451) (lf 63225610002451)) (node (lf 131405666967755) (lf 950350789967396872) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 882793497290637324) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 13221798021) (lf 13872496543863466164312) (lf 7231970431693979353102) (lf 13221798021)) (node (lf 1400995) (lf 1335324) (lf 1400995) (lf 1400995)) (node (lf 105015911276699) (lf 136350046027806) (lf 105015911276699) (lf 105015911276699)) (node (lf 2023623) (lf 93469226459178) (lf 2023623) (lf 2023623))) (node (node (lf 24740957921293) (lf 3211529) (lf 1062946279820984368) (lf 24740957921293)) (node (lf 25841543503883) (lf 16644333688) (lf 25841543503883) (lf 25841543503883)) (node (lf 1663171) (lf 1144050653250650156) (lf 1663171) (lf 1663171)) (node (lf 1810645) (lf 1071979318270083114) (lf 1810645) (lf 1810645))) (node (node (lf 88520417992845) (lf 3211569) (lf 7010555472807673069606) (lf 88520417992845)) (node (lf 97318524477583) (lf 954846689523761176) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 927851479636181056) (lf 13758980235) (lf 13758980235)) (node (lf 7986815079) (lf 7674593206973476683784) (lf 7986815079) (lf 7986815079))) (node (node (lf 1261056275853262868) (lf 3490139) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12685041829) (lf 12482723868) (lf 12685041829) (lf 12685041829)) (node (lf 53331750412361) (lf 1071972718918615048) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 8707610877302113878028) (lf 1957999) (lf 1957999)))) (node (node (node (lf 13356032135) (lf 17114816755) (lf 1071944682177413140) (lf 13356032135)) (node (lf 88858040197222780681601030) (lf 123158389325868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1423172670715281452) (lf 11274813480) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 14564368585) (lf 129756533358700) (lf 14564368585) (lf 14564368585))) (node (node (lf 112159850864772) (lf 3440913) (lf 1062953976402378814) (lf 112159850864772)) (node (lf 26941055131685) (lf 711647910256951312) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412634141899923931268) (lf 112161863598126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8302034753247350751392) (lf 1044951124644003900) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 114909770817673) (lf 3244349) (lf 8707655929791062081578) (lf 114909770817673)) (node (lf 8781505959783715651750) (lf 954846689523925016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114897932) (lf 9371954905720602493000) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1908841) (lf 7231970428395444469768) (lf 1908841) (lf 1908841))) (node (node (lf 3959660571) (lf 3228009) (lf 3959660571) (lf 3959660571)) (node (lf 65425170161715) (lf 14227767324) (lf 65425170161715) (lf 65425170161715)) (node (lf 123709085556881) (lf 950363984375562252) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712696983758) (lf 9002803818478277361676) (lf 1144045712696983758) (lf 1144045712696983758)))))) (node (node (node (node (node (lf 548869) (lf 7852679219) (lf 8707709956493916209164) (lf 548869)) (node (lf 12550627475) (lf 3244397) (lf 12550627475) (lf 12550627475)) (node (lf 11437512784544503480342) (lf 16643981340) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1008921229322158224) (lf 1071979316256817164) (lf 1008921229322158224) (lf 1008921229322158224))) (node (node (lf 13745036271621) (lf 16846332141) (lf 6936768486617095995412) (lf 13745036271621)) (node (lf 100617059377319) (lf 136352529055788) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244527) (lf 113260972589096) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272217) (lf 950350791846445092) (lf 15101272217) (lf 15101272217))) (node (node (lf 43433863553039) (lf 3424531) (lf 1098986071956291652) (lf 43433863553039)) (node (lf 24741897609229) (lf 7822176171160722800656) (lf 24741897609229) (lf 24741897609229)) (node (lf 6912860231) (lf 136351119769646) (lf 6912860231) (lf 6912860231)) (node (lf 876645) (lf 1044951124778221630) (lf 876645) (lf 876645))) (node (node (lf 7674638247921714299016) (lf 3408193) (lf 7674692304856976687146) (lf 7674638247921714299016)) (node (lf 1450033) (lf 109961363914776) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 116561923440716) (lf 121510062301381) (lf 121510062301381)) (node (lf 13282128667113555558440) (lf 9002857859474782650376) (lf 13282128667113555558440) (lf 13282128667113555558440)))) (node (node (node (lf 1597575) (lf 16712114389) (lf 6493920524759159963662) (lf 1597575)) (node (lf 86441664369572064459407374) (lf 3408249) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16711606441) (lf 9371729702649489375262) (lf 16711606441) (lf 16711606441)) (node (lf 102762974726248130400632852) (lf 1004406080526581774) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 110512261243017) (lf 140204310388927) (lf 1071946882005975076) (lf 110512261243017)) (node (lf 26940786647049) (lf 12482723875) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216672799) (lf 12214255660) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007643) (lf 1071972720797663268) (lf 1007643) (lf 1007643))) (node (node (lf 113810124955787) (lf 3359007) (lf 8560054952304818077732) (lf 113810124955787)) (node (lf 26941189349415) (lf 927820693310537744) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 112162400469046) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 7231754255613330292744) (lf 1925315) (lf 1925315))) (node (node (lf 10182728842672787832836) (lf 3457353) (lf 9002857881465015205936) (lf 10182728842672787832836)) (node (lf 11215908654132547092496) (lf 927828389891653660) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 44535523139655) (lf 136354475212896) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449976939) (lf 6493920523659648335884) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 4630683653) (lf 16712130743) (lf 8707601871202370748430) (lf 4630683653)) (node (lf 88521290481808) (lf 89620398735384) (lf 88521290481808) (lf 88521290481808)) (node (lf 67623924949035) (lf 1116979577060065310) (lf 67623924949035) (lf 67623924949035)) (node (lf 1777875) (lf 950363984912433172) (lf 1777875) (lf 1777875))) (node (node (lf 11476787339) (lf 3252619) (lf 882798996190953514) (lf 11476787339)) (node (lf 128104984289445) (lf 1144026466477916236) (lf 128104984289445) (lf 128104984289445)) (node (lf 1144019320927797406) (lf 1144026463994478636) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1810525) (lf 950356289807319082) (lf 1810525) (lf 1810525))) (node (node (lf 44531361898505) (lf 3309863) (lf 8560136017098110894116) (lf 44531361898505)) (node (lf 34637770711055) (lf 139647641436176) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107668906121) (lf 9371846811632964010042) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 1098966279136378888) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268893319) (lf 3424597) (lf 8707746011679214305340) (lf 10268893319)) (node (lf 92487031319406406267060242) (lf 837765192095219740) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 131405532717199) (lf 950362884595482632) (lf 131405532717199) (lf 131405532717199)) (node (lf 1941613) (lf 6493992581253686394892) (lf 1941613) (lf 1941613)))) (node (node (node (lf 2617368583) (lf 16712016089) (lf 9002857862773317533710) (lf 2617368583)) (node (lf 10773096719422698307588) (lf 954870333990141982) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 9224227824150620029098) (lf 95668786282536) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288981) (lf 116010423418930) (lf 6510288981) (lf 6510288981))) (node (node (lf 80999653353768227677749252) (lf 3244301) (lf 936846589766008882) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 684626312492679184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734412128261) (lf 9371765740242601426990) (lf 46734412128261) (lf 46734412128261)) (node (lf 778271) (lf 1044957720908464176) (lf 778271) (lf 778271))) (node (node (lf 114908697059465) (lf 3227955) (lf 7674692302657953431590) (lf 114908697059465)) (node (lf 105015105904807) (lf 819738699360550936) (lf 105015105904807) (lf 105015105904807)) (node (lf 1679437) (lf 13825065024) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 7674611221371986198536) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268893321) (lf 3490145) (lf 10268893321) (lf 10268893321)) (node (lf 1351829) (lf 116553870213148) (lf 1351829) (lf 1351829)) (node (lf 53331750395921) (lf 1004384090159480844) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438094895) (lf 7674611223571009454092) (lf 69826438094895) (lf 69826438094895))))) (node (node (node (node (lf 155659) (lf 9224480056519836713138) (lf 8707718963693170966540) (lf 155659)) (node (lf 10478020865789331144716) (lf 3211631) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16577388723) (lf 7600815249972386922526) (lf 16577388723) (lf 16577388723)) (node (lf 942163) (lf 116009215311886) (lf 942163) (lf 942163))) (node (node (lf 40134926082057) (lf 15906611389) (lf 8707709960891962720276) (lf 40134926082057)) (node (lf 6715398561535624495238) (lf 1008913531129298998) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356211743) (lf 123156577386536) (lf 35738356211743) (lf 35738356211743)) (node (lf 9150593986187708924056) (lf 950356289404665892) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 81605370723245044590043146) (lf 3293461) (lf 1062977066146562152) (lf 81605370723245044590043146)) (node (lf 59926403964941) (lf 9664036880) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503794375) (lf 8264979114614571089974) (lf 15503794375) (lf 15503794375)) (node (lf 942187) (lf 1099000917376532542) (lf 942187) (lf 942187))) (node (node (lf 1204243) (lf 3522881) (lf 8707718980185845383210) (lf 1204243)) (node (lf 35737416622121) (lf 113259898847256) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510062301325) (lf 139651667968076) (lf 121510062301325) (lf 121510062301325)) (node (lf 128108608430249) (lf 8560226073697495678984) (lf 128108608430249) (lf 128108608430249)))) (node (node (node (lf 1335443) (lf 16443547861) (lf 792721504877281294) (lf 1335443)) (node (lf 105014166282383) (lf 3187075) (lf 105014166282383) (lf 105014166282383)) (node (lf 2039961) (lf 9150404802561591132190) (lf 2039961) (lf 2039961)) (node (lf 8117540287063797563540) (lf 1044957718626762766) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 7379454317793297612932) (lf 1148553160883421374) (lf 801732003874881574) (lf 7379454317793297612932)) (node (lf 97318121824421) (lf 1144021520219095098) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551866551) (lf 1008908577555300396) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810635) (lf 1004396186532397094) (lf 1810635) (lf 1810635))) (node (node (lf 113811198828687) (lf 3490079) (lf 6567833613938326896676) (lf 113811198828687)) (node (lf 34637904994343) (lf 1143993478645547024) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135754527527676485861384) (lf 9150593966940080570422) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876069) (lf 6936615357632695353352) (lf 1876069) (lf 1876069))) (node (node (lf 14295441557) (lf 3457357) (lf 8781713125362212110384) (lf 14295441557)) (node (lf 97318457376912) (lf 1008898681950502940) (lf 97318457376912) (lf 97318457376912)) (node (lf 61028197556239) (lf 1004379691844468744) (lf 61028197556239) (lf 61028197556239)) (node (lf 7449960491) (lf 738678309214519308) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 11074084997) (lf 17114783927) (lf 6494019603950962294798) (lf 11074084997)) (node (lf 123156108083344) (lf 13087473688) (lf 123156108083344) (lf 123156108083344)) (node (lf 94905178124558541550600218) (lf 112160789856286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777815) (lf 1062965520469164052) (lf 1777815) (lf 1777815))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 1071950180540858410) (lf 7453250302387237781643)) (node (lf 11879653513) (lf 14228676692) (lf 11879653513) (lf 11879653513)) (node (lf 4362592305) (lf 14227767340) (lf 4362592305) (lf 4362592305)) (node (lf 6241820749) (lf 1004406082405629994) (lf 6241820749) (lf 6241820749))) (node (node (lf 44533509398541) (lf 3244331) (lf 8707718976887310499876) (lf 44533509398541)) (node (lf 91277957943850287122169894) (lf 1116976278524887064) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8560262138234951729288) (lf 123157785346106) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 6936714436824497684488) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671546503) (lf 3408215) (lf 9002947960054632546364) (lf 10671546503)) (node (lf 12550824083) (lf 837769590141796380) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092566125297806) (lf 950367282642059272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1639370194860933164) (lf 7674584201973245181964) (lf 1639370194860933164) (lf 1639370194860933164)))) (node (node (node (lf 10134560903) (lf 8523833403) (lf 792721505279934484) (lf 10134560903)) (node (lf 10773348923200854310916) (lf 10603749406) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9224227823600260169882) (lf 8264979106917989695528) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510288969) (lf 116011228725310) (lf 6510288969) (lf 6510288969))) (node (node (lf 112709673787531) (lf 3162383) (lf 855787294031331388) (lf 112709673787531)) (node (lf 129205167055019) (lf 783705503086903312) (lf 129205167055019) (lf 129205167055019)) (node (lf 117111747322053) (lf 9150422825756193669166) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 1004407182454145074) (lf 1826975) (lf 1826975))) (node (node (lf 88520417976457) (lf 3359031) (lf 8781532975879558823974) (lf 88520417976457)) (node (lf 131404458746027) (lf 837753097870065688) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535388872717) (lf 16643981376) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 7010555456314998652936) (lf 15638257831) (lf 15638257831))) (node (node (lf 14563942553) (lf 3195235) (lf 14563942553) (lf 14563942553)) (node (lf 16443220133) (lf 954873077803057180) (lf 16443220133) (lf 16443220133)) (node (lf 123709085573325) (lf 1004392886252634124) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584176538181550126) (lf 6936768482219049484300) (lf 13503584176538181550126) (lf 13503584176538181550126))))) (node (node (node (node (lf 1106053) (lf 1675405039932162148) (lf 9002893890470824935436) (lf 1106053)) (node (lf 85837127663780156267462668) (lf 3482023) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16577388711) (lf 918821190502809630) (lf 16577388711) (lf 16577388711)) (node (lf 1990867) (lf 950350790370050062) (lf 1990867) (lf 1990867))) (node (node (lf 79791760605869319544422404) (lf 137454792966332) (lf 792723705108496420) (lf 79791760605869319544422404)) (node (lf 8486322024707295297670) (lf 13087719478) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823350956063) (lf 139649252048936) (lf 69823350956063) (lf 69823350956063)) (node (lf 761883) (lf 1004406082002976804) (lf 761883) (lf 761883))) (node (node (lf 113809185431691) (lf 3473689) (lf 6936723459416915230756) (lf 113809185431691)) (node (lf 33538393350157) (lf 95667175669776) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 900819985864589366) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 1071972722945146948) (lf 1990885) (lf 1990885))) (node (node (lf 10403094675) (lf 3227973) (lf 9003074050948594499626) (lf 10403094675)) (node (lf 26941055115281) (lf 123155503644696) (lf 26941055115281) (lf 26941055115281)) (node (lf 130306960629901) (lf 136353267253326) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835670185) (lf 6051171644292049518604) (lf 136904835670185) (lf 136904835670185)))) (node (node (node (lf 872488965) (lf 2023543) (lf 882793497424855054) (lf 872488965)) (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638710399027) (lf 102265185058846) (lf 34638710399027) (lf 34638710399027)) (node (lf 778329) (lf 1099000914155307022) (lf 778329) (lf 778329))) (node (node (lf 1006739467) (lf 8523620417) (lf 936839992696242214) (lf 1006739467)) (node (lf 11879653543) (lf 1335360) (lf 11879653543) (lf 11879653543)) (node (lf 105015642808479) (lf 954873077803057196) (lf 105015642808479) (lf 105015642808479)) (node (lf 1826971) (lf 1004406082137194534) (lf 1826971) (lf 1826971))) (node (node (lf 7600842271574581174410) (lf 3227941) (lf 8560081973902582349860) (lf 7600842271574581174410)) (node (lf 61027123601455) (lf 7600977371862391160848) (lf 61027123601455) (lf 61027123601455)) (node (lf 128106595147913) (lf 900822184887844922) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258149) (lf 738678308946083848) (lf 7047258149) (lf 7047258149))) (node (node (lf 1677910035) (lf 3457359) (lf 8707718984583891894322) (lf 1677910035)) (node (lf 1466419) (lf 95660598984732) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 122606285029384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 801728703997820940) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 13221601413) (lf 8121147509) (lf 7674638246268285353998) (lf 13221601413)) (node (lf 417827) (lf 113260637044764) (lf 417827) (lf 417827)) (node (lf 103916399583387) (lf 9371900839435329765406) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827015) (lf 122606553661476) (lf 1827015) (lf 1827015))) (node (node (lf 42333143932939) (lf 3547567) (lf 882802294725836848) (lf 42333143932939)) (node (lf 8560081976655523119240) (lf 15033983072) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 581699) (lf 1144037459110920236) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 1044951123436044330) (lf 15101305037) (lf 15101305037))) (node (node (lf 10035389090457605750792) (lf 3359023) (lf 6494019617145101828134) (lf 10035389090457605750792)) (node (lf 97318524510351) (lf 7822176175558769311768) (lf 97318524510351) (lf 97318524510351)) (node (lf 5302231115) (lf 139650460008506) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 8707601867903835865096) (lf 15369543845) (lf 15369543845))) (node (node (lf 1253401) (lf 3359067) (lf 8781713131959281877052) (lf 1253401)) (node (lf 1466533) (lf 1144014369366392860) (lf 1466533) (lf 1466533)) (node (lf 44535523156041) (lf 1004417075240370184) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906726093) (lf 9002749775282748817420) (lf 15906726093) (lf 15906726093)))) (node (node (node (lf 11208351879) (lf 2056435) (lf 882793497827508244) (lf 11208351879)) (node (lf 1368103) (lf 11275624488) (lf 1368103) (lf 1368103)) (node (lf 33539064438813) (lf 927833887450071080) (lf 33539064438813) (lf 33539064438813)) (node (lf 5973286937) (lf 122609506451536) (lf 5973286937) (lf 5973286937))) (node (node (lf 918813498284261508) (lf 3326223) (lf 1062952876890751036) (lf 918813498284261508)) (node (lf 1053937981793255562) (lf 9663905808) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 125908377247941) (lf 11677466670) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709890896033) (lf 950363987596787772) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 114909770817677) (lf 3391803) (lf 7231916403891613597738) (lf 114909770817677)) (node (lf 131403384938639) (lf 9371783742546483036184) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 113263120072776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781927) (lf 8781442887394336833544) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080612379) (lf 3342691) (lf 2080612379) (lf 2080612379)) (node (lf 1499191) (lf 13825064988) (lf 1499191) (lf 1499191)) (node (lf 123709085573265) (lf 1004399483322499084) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773452495) (lf 8560081960708442816524) (lf 140203773452495) (lf 140203773452495))))) (node (node (node (node (lf 1597573) (lf 16712114419) (lf 8707908114877520871436) (lf 1597573)) (node (lf 10551960965571011592206) (lf 3309941) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1499305) (lf 6862972508620426952734) (lf 1499305) (lf 1499305)) (node (lf 64327672045589) (lf 1004399483456716814) (lf 64327672045589) (lf 64327672045589))) (node (node (lf 92918464454789) (lf 8523833455) (lf 882795697656070180) (lf 92918464454789)) (node (lf 57727112241189) (lf 1144021519950659638) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576082975) (lf 11677319212) (lf 34638576082975) (lf 34638576082975)) (node (lf 1007699) (lf 950373881590972452) (lf 1007699) (lf 1007699))) (node (node (lf 96217938927759) (lf 3440925) (lf 6567806592340562624548) (lf 96217938927759)) (node (lf 59927477723173) (lf 837748699823554576) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729259986953) (lf 12214337590) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 720652915320127496) (lf 1990887) (lf 1990887))) (node (node (lf 46730922074131) (lf 3293511) (lf 7674692308155511570480) (lf 46730922074131)) (node (lf 11215908654132681343016) (lf 139648178307096) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8707854109071898132620) (lf 9150593983432754987092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150634525732254580904) (lf 7674485122781442850828) (lf 9150634525732254580904) (lf 9150634525732254580904)))) (node (node (node (lf 1409392645) (lf 8523800631) (lf 6125057700878335901710) (lf 1409392645)) (node (lf 88521357598865) (lf 10939924496) (lf 88521357598865) (lf 88521357598865)) (node (lf 67624059232299) (lf 918821190502973470) (lf 67624059232299) (lf 67624059232299)) (node (lf 974931) (lf 950350790772703252) (lf 974931) (lf 974931))) (node (node (lf 9597722763) (lf 3187075) (lf 792727003643379754) (lf 9597722763)) (node (lf 15637749927) (lf 13423370312) (lf 15637749927) (lf 15637749927)) (node (lf 860289795624386718) (lf 1144024264971190316) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 2056395) (lf 1044951123167608870) (lf 2056395) (lf 2056395))) (node (node (lf 9346855575561) (lf 3162407) (lf 8707664933691781955620) (lf 9346855575561)) (node (lf 61026049810471) (lf 123154966773776) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 1116994970222854202) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852564549) (lf 801728703729385480) (lf 7852564549) (lf 7852564549))) (node (node (lf 2080563207) (lf 3244369) (lf 8781505966376422457404) (lf 2080563207)) (node (lf 11289668611578869858322) (lf 360476) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 131405666967751) (lf 1004393985495842824) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 1062937482385784844) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 1105927) (lf 16712130793) (lf 7674692289463813898254) (lf 1105927)) (node (lf 1466531) (lf 548892) (lf 1466531) (lf 1466531)) (node (lf 105015911211163) (lf 139648580960286) (lf 105015911211163) (lf 105015911211163)) (node (lf 1630359) (lf 116009886548010) (lf 1630359) (lf 1630359))) (node (node (lf 42333143965709) (lf 3227913) (lf 1071953479075741744) (lf 42333143965709)) (node (lf 32438613270539) (lf 16643981379) (lf 32438613270539) (lf 32438613270539)) (node (lf 1613893) (lf 6863008546213539004462) (lf 1613893) (lf 1613893)) (node (lf 1810637) (lf 1098994318964588586) (lf 1810637) (lf 1810637))) (node (node (lf 97316511015053) (lf 3244337) (lf 8560081975002093977638) (lf 97316511015053)) (node (lf 131403519221927) (lf 1008889885857513496) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772278987) (lf 13422362688) (lf 15772278987) (lf 15772278987)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535))) (node (node (lf 10330573011789929414664) (lf 3318163) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16443138213) (lf 1116994970222805020) (lf 16443138213) (lf 16443138213)) (node (lf 44535523123217) (lf 1098994316682887176) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438324303) (lf 6494019602851450667020) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 7305658333200028598407) (lf 17114816747) (lf 1098966279941685268) (lf 7305658333200028598407)) (node (lf 88859811120685952419553314) (lf 1335340) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1423171021246398492) (lf 1144006672785080360) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 16711885013) (lf 129757338665068) (lf 16711885013) (lf 16711885013))) (node (node (lf 1171471) (lf 3457297) (lf 1098982773421408318) (lf 1171471)) (node (lf 33538393350187) (lf 86871082516496) (lf 33538393350187) (lf 33538393350187)) (node (lf 8412670170696942895236) (lf 113261375242286) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714764448) (lf 1062965523153518652) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 114910844559497) (lf 3277117) (lf 9002803834970951778346) (lf 114910844559497)) (node (lf 8781442908838841073806) (lf 10201071640) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323595) (lf 136352864600136) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500738633) (lf 7674692286165279014920) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3959676955) (lf 3309929) (lf 3959676955) (lf 3959676955)) (node (lf 11437260579116744491030) (lf 1117009263874179100) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709085524113) (lf 1004407179904008204) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144045712696983726) (lf 7010609501709550452748) (lf 1144045712696983726) (lf 1144045712696983726)))))))
set_option maxRecDepth 524288 in
private def p39132 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x246648c80b5001a491c9138f6704aa496c92f89411186253417192a988764aa292fc0b5257e497c0069247244e3d747b3825524b64a9414c827f245a0fdc1fc8f311f1204941bc8f930f5e0b9c4a6894f1186231c50789670fd2227426188cb886a232a962c94f24ee48b295fcf5d257e4a92961c7af1f254b0639287fea4bf3d74952925f257f1d7c1658f8ea4bf02d40068f6704aa496c9239227257e10d4171894d118625047ae92a5053248b479880bf07ce3cd49548f29001a3d9c12a924724be3dc295fc00d248e489c64d48bd917a005264dc00d1ece491c7b883e107ae3dfc64d8f7895030da403b82f70e3a0a5a51ec1410739280e1038468801b280c3df800c94074a941588f5d04a60b2c7c7925b1f260fa41eb8f951ef21ccc403800d0f723e445408a02801b0f847bf800d07ae3de421b8f8907ce3cd40c892a5086a0b2c7c782b11eba1d7c129925b0532491c7b8825905ea0be495e836d016a030c4a08f31030e3ca44618067028228f401f88c191820052006c00d12314ae67bf9237899611f24f9c22f1e85003600688cba54a0ac47ae825307d20f9c7ca8f35100e06441e2400da54a0a641588f5d05963e3c3af89651186250495e92471ee2096491b800d257108ce1198130801b4a941588f5d12ca230c4a0825305320b2c7c7875f0502019c79880c7001a4af44b488cb13e6096439988070e221e9417b52bd84a60c9413f828107f2019c7c4836d1e61496e92d92b987d23e5292dc3e11efe491c7b883191f220bfc7b387b904b20c5c79480c305f210d495c8f8d254a1cfc15882cb07ae0f9c7ae854d1ef23cd4129925b100e06441e292bb92c622fc50c881aa573015495bc59501f54ad6447888923b94ace93683a4a563186c3108f8d255f1364956c5950a014aae26a873f0c4213b22c9c67d0c61160e2c985830d894aa61f08f7ea54b0f847bf83e91f2a4a8c01a80551e5201747c68059254a3cd2953ca2f12c54a96310873f041a4a94950819112314a96403891987ae3de246bc8d712314a8e1f083e9253a224a950c81b03564a7e4678a1ea53b09643a88274a537259c511894e94071e9c3ad87cf0e22280c51789eca5174a2c4b1489b86ea3e22449c8930d62226a94cc4d90a014a5e03e8662a52b1da43ce52938ed21e6a948c4d509da206c947c999251b284c50e528b945e25ea944c07705254a1e1d1928591ca4a0e518895ca5030a3c14880210e3a0bea92fc4d124bd1f563ea927f91a6282a93eca2f127d49ee2b987d2a4f30a040338f30a4ef231c4a152758e22234c4fb5273911a3e5291cd2391ecd49c63d482e4a4df1ed43db86c4a4db24fc517895aa4d702e418082e2a4d32504933ca3112994936157825906a6499413a87130e2a4932932c01700320a4c38e82f6a4c70d4c17a526183220efa91ac33b1ece0c941a483472469497e10680b9061611ec171925712f5497626c805d0eae13f292dc61b0c423e3492cc4d900ba1d5c27f490f8f720be2467c8cf121d495e517894aa4ab1ee43ed5253928249465188964a49f05d47a1524d8526168e01082f68b3b168c357859c91d7277c475524b91ce265e5118996a48f0b0c12c92451f1a491c00c803500aa01647948f3507ae0fa41f08f791f2a3dfc12b8191100e188410681ab121222fc4b183c5086a10ec21b8f671f1249261aa82f2a48f0b0c9228f8d04b209d41f383d707d20f8438a872f1e6a3de47ca8f7f0322188412b88071036286445f8963078a10d421d84371ece3e241aa82f4a48b096402e875704e9490e5039241944624da91fc1691e8548f639e804504dd48ee3e180cd05f148e62298f7ea46f0cc419992359e623e4c919c0c724631efc17b522f8daa19ec37e522d84aa019c19e82809f1723e47bbca37124d3dbe3a78890827319144958a2b13a104de09b802102713dae031875f05013d962938d7e86533d941948f6f06863dda194c32d06523e2a7b2cf611ed60cdc7b2522b818e1ee417d52298dd21be445486bf0b95326e17f843b1935269e50b89a6a44f3d747b883271ecd489637486830bfe1bf23d1c7a30e261e82911c39316c948861c68cb4a43f1ba4309867b0cc53d56151829b1ea9487637486850dfd47fe37485ef0ab617326ffc6eb23fd37f606180f28a7b0dac44245318a7a14c433148858f7e2002441cdfd1bfe198a2a9c88511061cb22a6c5530c96153290dc4d90c561d4c28052198e66216c3c447bb8f7a1eec362521793c6485651989c4a427080c06752118da21894108920f938e4836515891ea4171b3410886f32413247451989e2a40f155c2bb49b98ac2174a46ac8d51371481634186e90be647f435786faa4071da43ff52018dd614342ad85ed0b9947fe28685d0a3fb14348fdc6e90be617328fcc881115947de37485f90dae1bea8fac6ed109e2204458837108d547ce3df82fa9473249c51b8910937b24bc4f48a3888af115c06582f888cf265451889bc88cb119c3618464a3e31ea43e751ef8eb61ebc3f551ed8396080411e51eb86ee0a5a8f4c7470f31479e3eb87d90e592f6e8f28bdb08e62ef28f2c47508f232ba8f1c6e703ee1a428f0c205046d1a4624791de8c6f183431b86910c4d477e0e08220a3bb030406286c4a3b709541a1843905c93d46128826a9e4f3d44020803b1e4d3d467e680371ea1) (ReplayFast.packedGroup 6 0x20363d2800d1ea61d0407680b91ece1ee492f401187b23cd41ea8f7f041a10f40068f5304a20f6c7ca8741008a09bc49c8a13121a24dc51188e7126a28c44fd8933145e27b4034825f05320b4415b841f1f1e3d741e9875f003600c40c781ab0c3618847c6880d0e2a1e9428084ff0ace145c07687890022204c388480d8c423e3430d875f041a00347a982510e82011413789371446239c49a8a3113f624cc517893f143a03b42b384fb0a2e486221ec3db1f2a0f6479a8069101a10f41688dd0943b00347a98251016a002405c82811ece0c9417d443d87b23cd41ed8f95101a00347a982510e82011413789391426287421e8dd190b63e3a4b8c51100652036401800d1ea609443a0804504de24e45098a1d102d10f6401871f0e2e00347a987410f36215440b406984be00347a982511ba6375c7b8806905320a6c1548f5d1f1e102c3b782950042008c03e807b087a0f4c1ec83db0e2e1c944068f351f2a4aa433180450e8209bc433893b0f3e277c28b85311336231e7c6880b89aa1884275443d9ee200347a9806905363d7414c840b04be0aa47c7876f052a01dc798802705220c94128843507a20f641ea83db1e6a3dfc7ca80450e8210f41888f6704de0bbc49989370e5a28bc5118745129625f495c8f90887b094417e80bd05c6253c088ca23126e09ba034cf7100d2044421a88c7064a25c47b3843d254a00347a987750ede3e4c7c78737101525c67b880690222231c192800d1ea60d9c22992271f11231e21a840b04be00347a9843d051e0a5c15f87751f1e3e4c39b880b1ece114c22d8f7f1f120c4419b8dd4901700347a9825105fa0cb43d782e5129e288c49b8268887b10d40068f53002e008403b8f3107aa3dfc21e8933126a28bc518894b12ba202c7b3832b017a47c2405c00d1ea60c4422d8f89066a132c1ce813d028203cc794411180d2102c7b8825f001a3d4c12889711ba248dc95692a905f63d9c958871f1006202c14b82911f2a017c03b82bf0e823cc47c783d5017a09a47bf8933145e252c47789ed23e2231c21c8f931f1212fc400821b0b4a0442958cdd104be102c95682fb1ece4aa44b883d307aa008c7bf8297087a1d643ba89331f2628bc3d78a0d1baa1fa47c4889d09814ab612f871d0e4a0a5c01183d2a46f3dc4034840b12e24b5495680771e620f547bf843d126628bc4a592b1246e3d9a96acf7100d23744205897104be00347a982510e3a1dbc9548f8f246e0f5439b8f6704d23dfc6ea89331f1228bc1b9894b1e624ac605e889aa55b3dc4034840b12e248dc7b392a5a54a2462463c7af0eb6231a952c00d1ea60bf4205825f087a24cc517894b113602f479891eb06e63e4c7c491db8f5e476a91bcf7100d2102c4b8800d1ea60d9c7c483d5244f3dfc1888dd5887a132c9524dd1881625c412f800d1ea6008401480b507a60f641ea871f1e6a3dfc14b8045062210f44998937145e288c4a588e711363d9c1b480c31e623ca464dc20d2599226e0068f530622094417391f10f5e10e444d8f9292e3097c1928971004200a414b871f07a525c6192825f12e20a5c011807707a63cc4392832b193525c6192871d0eea0bec7c9832d1ecd01a67b8825f1eba01a41928331244e0ccc1978f311f263e2406387bf08b60bea034cf7100d228bc499843d12330f547bf443d801a3d4c188843d07b63e5221fc74d001a3d4c01a8049008a01047c68f351e52136431592ac887b09443a0826880d33d747b883b704be00347a98251127e252c1ec83d507b63cd47bf8f95008a0c4413389371446281c91b92d51ece4b2c21f8439087a24640068f5304a201141338939142628743a08dd51ba24ac4173870b0e1e1ec413f8281102e206c03488390c3e100c354897114662762958c00d1ea61d04128800901720a04794870d0ebe206c7c786210e8a3e3402b92b0923300347a987411ee20c4448c52d5801a3d4c1288f711efe0c440228267126e288c503874125aa1efc3dc92d0a5ab00347a982511ee23dfc188804504ce24dc51188e725a63ca410692cd1e62031c17c52d381860be2968cf911f264b3e3d387cea59b02dc0a080e6a46f00347a982511ee20c4479a804504ce24dc511897d1eba10d496592371ecd4b2e4a5893f05ca0b8c3858009050148de21a845b246e3e2295cc435001a3d4c12892711ece116c22992b91f114b262c18500a55300347a982fd05f23d9a952c935146225741cf525b926e288c923c97d08f947c612882fd05c5326e17d8f66944319f433149fd90c61e6a4f9c7470f3524668f88f9091a701f414a400da54a0ac400648cb91a62882463c2e700221c42461ca2313f922fe1048207006500361eb8f5d254a0b2c7c7875f001a491c9138f6704aa0a647bc92a9129a253c46188c71282259c13f8281245a0fe40058f311f1222fc38787af078a3e4c21a8379193522fe7bc92a9129e231c4b3800d248e489c45f88cb193522fe7ae92a5053200347b38255248e489c1658f8f0ebe4aa44a688c3128209fc1fc8f89245a3cc4140805f141e252c45f895b1232496c7b883791f260e843f5813d0b4a27cc09952a99eba4a941658f8f0ebe003492392271ece496c14c92a904aa0b94171870f0012003c140925307894b1e12a893f12960a0400482e691cb28c447252bf8dbe225292fc7d31f21)) (q (ReplayFast.packedGroup 6 0x413e52b7a5724adc7bf52b9a5623d9c0068f53060a374295bd2b71ba34ac47b3800d1ea6486c91389331e6228bc1bc8dd11f254ade9588f6700223de40068f5304a20bf47b8836106c63cc47c987af0eca48b449f8941145e28c449989ef111a3e543a0880704da001e0038710a56300447bc800d1ea609741aa836f1ee23e4c3b292bd127e28bc499921b06260c4418a8f291efe3e442288408a43700347a9825104ce09a401a8049008a010439e87411f1a3cd47948f911f2a165490d5283a50624d291fc76f247d4ab606586c4a54b0d543dc82f4a493030c924527986c64b0c0068f5304a20c941b082e7017a3cc207ec74d112903e607c801901f9498e192835305c63d9a92fc6890cc5168e3ba87bf0b460a5a923c7b924c548fe03b8296a4731d143b782bb0f35106612f84190ede0aec1ad82909ba31ebc6e852379f263cc491ac7af068a02f4173522986ba1dbc15d9288a44f019c19e8251244e0a04382870b04d204446ea522784a224fc4a08a2f146224cc4a682690e0e375290cc64b0c9a48a24bfca1312fd375605e833d05cd374619f8765258d25f63b287e892331b54318480d818e37523e9c20d08fd117636e889485c700347a9830504a2476c1718f93017a0d9479844558f4e1f4a21ec70b05090ba63b6854a80d313542b984ec802301a41e48010831f014c076d2b501f501a6008800d1ea603b47c88069063e0c2491c4069923200347a980691e5201041ed8f950e82004421a825104de24dc511897d1ba211fa034c00d1ea601a4022880c80d300347a983db1f2a1d04008843504a209bc49b8a2312fa01a47b3845308b63dfc7c484cd08f901a64998a2f129603b47c8800d1ea6004421a806904a21ea493882e9064a02f4798815f0761044692b893281db00347a983db1f2a1d04008843500d2097c128811101da082422a8463040a11747bf8f671f120c140c7843d04de24cc517894b23b60b8c7c980b9017a3ca4798815f06ca03cc00b8130887b00347a98035009201047c692b71e51063e1a0833b087a3cc403b8f5c822321ec00840ed802201a412f800d1ea6374c6eb818f0ace160c2cb8f8d1e521d0c0249219022203b46e889189337277c4cd4111801a3d4c183831d247103b60068f5304a203b408888e6a43302d405c80b71ece3cc43dc8dd586ae0bda6e8c20d101b0f6479a418f8022097c0068f53031e114c22d87b91efe3e246e882f701863ca418e80411efe004421a880d126e288c26692469ba31ee4034800d1ea60944192835306b20d5c7ae8f931e621d9403387db0e5e1d3c3a28f8d1f1e012414f826d0502287693e8932831f00347a98f67031e0c1448c418f831e00d47b38011086a01a40068f5304a20f5423588c71eba20344998a2f129628741d683b105324b2c19e923f1e6128760068f5304a20c941b192c305c92036034800d1ea609444068f8f05a21d143ed871d121f1e6c4318f950e8209ba463c2b706b60eb20c7c3d5031d20360068f530ac71cdc280c25104dd063e0068f53031e3dfc7b3830500d200444068f29008202d401684351ba63d0c4638169019e1abc2b187db0e9a1d3c7ca83d91e6a18d4280820d1775231e0068f5304a20ed41d8829905a20c947c782e30e6e253c920826a901b01a492780fc831f3d9c034818f1e52493c07b418f801a3d4c02083d51efe0c140348dd31bae20343ed87270f6e1b141ec83db0dba3cd47ca8501031e2eea406c011086a01a40068f5304a21cbc1ec826f1e6a24dc0c78a2312fa11fa392c7170e4a1f6a2cbc5850b2e1b120c7c20d1e86063c79445019ba6375c30d86211f1a1d3c964443d864a0cec7ae82b7051d103e15b82948023097c0068f5307aa3dfc008831d060a0c7c7948f671f221026061890e802300347a983db1f2a1d041ec8f35008a0f547bf806904be09441378933145e24fc4a5843d0022103c1e983f70812102c7c48f5d0a023d9c06182f905e648d43df83571f263cc43b287a180ce0a12280c33b08720b94171870b00120a12207c02900363d0c0c7c17501e5004621e800d1ea609441ed8f950e820f6479a804504de24ec4ef899b1272284c48689371446239c5038933145e252c1ea8f7f04be374c6eb8f29041a004450e8f5d0f420a7c7c7840f07a6006c018818f033206ac30d86211f1a14043a484ff0a621dac39645018e2a20342b38500881f00347a983db1f2a1d041ec8f35008a374c6eb8423081a103c3d185170a62231a50ec06904be102c1e98023051e0d7c1ad83531f263e248ed8f668f433ca400883d91e6a0f547bf820d087a00347a9825107b63e543a0804504de24dc51188e7126628bc49f806904be375c50e8dd11baa1d643af87651f1e3e4c1ac888505f6158401480c70b9a0f4c28684230f41375612f800d1ea609446ea82fb0052031c1e98f3107ee019c1414dd5801a3d4c128832506ae49e26e8cf29129624fc7bf800d1ea609447b380b901ce04f46e882e725961c2c21c922d1f123cc41b083b2943b3ca400883d91e6a0f547bf820d087a00347a9825107b63e543a0804504de24e4509890d126e288c4738a07126628bc49f8069101a159c50e80e7027a0ed26e8c325075528763938715001a3d4c022825f04a2002400780b903563d9c30d86210f7e3e347c985010eca006c14183f707a5) (q (ReplayFast.packedGroup 6 0x3cc40a0843d05320aa47c7876f12863e443d3873d064a25941d1895d146228143e74965800e3e2400984cf1ee125163a485310f3d250e7c480111ef211047b3825d086e3dfc21a8dd70f72115c17c8021052a105411e8afb09122c2a21ec0131ee2001c7c480111ef211047b3818f06d23cc40768f29028200347a980410626061c128843d04d61cdc7c782bf160110f60098f71000e3e240088f7908823d9c0c783691e6203b47948141001a3d4c1898325081f24d4518895d07410f067c782e38e8a1f6a076c0071f1200447bc84411ece097421a80131ee200347a9840904c63e443d2873d062a03b413fc9371446281c3e740ed80263dc40068f53000e3e240088f7908823d9c12e843508123e4418a84371efe094491e80ec831f001c7c480111ef211047b3825d086a004c7b88325001a3d4c1288f5d07f20a6c0c78f3106e23e4c3b2827f127e28bc49982e31e5210247c8831524350b8e0068f5305360c4c90d418f80263dc40068f531eba0a6c0088f79000e3e241fc84411ece10d4192825101fe019c1c1827d0f7e24fc5178933031e486a131c25d25a5063e12e800d1ea60c4c95480c31e51004e0038f89064a00447bc800d1ea609440c78f95100e004c22084371ece3dfc1ab835306b23cc47ae8f9300ce0fe43b28285128228c44b283c3032203b61f18f34802700447bc818f1f2a201c0068f530e820c941288dd31bae098c7b380ed1eba096c1af835d12863e4c79880bd05d6253c511893712ce27c41e083c507ee0014009826f0e220c243ac875b1f22103c7c7923900fa01ec42f88670cc503b61318f6700223de40c78f95100e00347a980071f120c9412883f9078225a4509894512a20b8c79883651f261ebc3b280ec85c702f4033843d05d5098e0088f79031e3e54403800d1ea6001c7c4832504a20d5c1a983591e623d747c983f900ce1d941e092530509063e0038f89064a00447bc800d1ea6094450582630e5e1c143a1873d1f1a3e440c7835706a61ee47988f5d0fb60fe40338595111a0a147948f7f127e0c7421b84cd145e25ec23e418f9416098c0038f8900223de40068f531ece11040c78f3106ba3d7417183f9129e288c21f42e3800e3e240088f79088200347a98a0b04c61cf47c8832505c510fe3848251087d063e0038a0f001a3d4c50582630e6e3e3c39e8f9101fe063c1c24a0f9416098c38280071f120c940088f79001a3d4c128835906be0d947b38f5d1e6211041fc8067017a0a1493482ea9417001c7c4832500223de40068f5304a21c2c4a18f5d07f237447c9835906ca283c7b38f311f2211040338285128228c44a682e385c6282a6e8c0111ef2001c7c487a71f22374421b8a0a9ba30c940068f5304a2250c7ae870b00223de40038f8907f21ebc7b383571e62019c14289411462259438783c092870d4c1af92c31ecd098e0038f8900223de4131875912860fe47ae835f056e3e4c3ad8f8f13fb1d1c4fe49438eb2001c7c4832500223de40068f5304a237447c9835906be0d947b38f5d1e6211043af8067017a3e3c1758747129e288c4a1827d053227f26e8c70d000e3e2419280111ef200347a982510eca3d741a9835d1ece3cc422080bd05d6253c511843f92ce0f02131c2631f22283c21f8f92941f001c7c4832500223de40068f5304a20d641af83651ece3d747988a1107f2019c4a79277050910fe1318f91000e3e2419280111ef200347a98251141e28c44a68a111ece0d5c1a98f311eba019c1fc843f050928461288441061249c2507c0071f120c9450789f6941722347bf49f791421fa23d0c15f01e510fe4a188a1144628443f44263887e001c7c4832500223de40068f5304a222347bf8263060a0c747b38f2906ae0d4c7988f5d00ce0fe4142893f145e24cc136924f05320ed2131c0111ef200347a980071f1210dc192825104de24cc517893f12960b949318f671eba0d5c1fc87a11e61063e431923881db0a1400482ea800f0c940068f5304a237440c78f67000e0bf41848305060e09947b88f911efe3ca41ad836106c63d747988f93017a1ebc3b2826305d6253c51189f107ca00447bc800d1ea609447ca80ed100e1c42131c00d1ea6063c7b3800706123e4417e8f711ba20d6c7ae83631f261d943d783611e6202f403383071e520c147bf826504c60c940088f7904a222347ca880701da1c444fb89831292234414283b9002903b66e98dd709aa3e342ca805701d9063e6e8800d1ea60d541b38f7105363d72003cdd1001a3d4c12880071446253c93c8f7105363d741ba8373246d001e0088f79001a3d4c128893713e24ac40c7835b06c63d747c987af0eca001c7ca8a0b256e3e42003c251100e001c1374a0b801a3d4c12892bc831f4ac44b389371ba200347a982511ee20a6c7ae837506e63e4c798923512aa260c505818f25a14af61f5923d1e69063e0088f79001a3d4c1288dd31bae4af47ca880704de0014024804500820f147c68f351e5210ec2ca818f1efd4af60068f5304a24ade21f826ea563259c0088f79001a3d4c12887090e823e549588f3503220f1421d83e51efd4ac60068f530e820fac7ca4dd1801a3d4c1288dd11eba0d6c1b3837506e63dc47b38f931e620bf491a894f144624dc90d4dd1801a3d4c9588f67256e3e441848dd0a573094449b894304d6) (ReplayFast.packedGroup 6 0x18f431d8406a4d3184c934531d81be176c0aa447d8c2611f298dc7810cea023428285df0a594c561c7848d09a52c362408b0c993b1b7c4484b0da62a306443d84b5040a11a412f91f5263e10cc43d84b526420814234825f23ea329465a846b0dda071444d823d047e031c540931d18c62c341cd931b19394c8665a887b096a4c7c102846904be47d445c843310f612d498f820508d2097c8fa8ca908d61bb40e2889b047a08fc0638a81263a318c588839b2636328298fc6ed108622aa2c9c6130dba20cc2c951f5909e47d4954531d86e247e298ad31519b54c6e1d5848d22b94c5698a8cb4a5bf209c96f5319871e327a98bc11f049d457613c915ca62b22dc66a53138cda4ba20d7c6130dba06ba988c6df112d256650b8958a61f1b7c44c530d94720882919c1a3042547d644084af040a4c2423591f52465483636980df122a4834108530b836206b401953098dde0744102823ca60f037c10853058ab61b12981c6d1034606e44f85301909e3cc2505c6ef14154bfe37492f6a5fb170c09b4977946625da97dc60d09c2188a97cc04b01ed25be51b896ea5ef1a1c37f52f58fe64bc2979c505139b28dc4e68644a5e32124426872ca5df1ecc976c74d0fb5263e4c8898e936f285c4db52eb8116078222ec83308b94ba60d181dca5cf1ba44a151e18dde12d48f041af835e18c2972c6170d894b8e1008032a5c319bc2f486f2a5bf1b7431852dd8246480248cc613123124c64c88930a5b71b5c2fe86fca5b31b0c44a52d7945625ca96ac9e525a728ac48a52d1908a210439652cb8db221ec44a52c98c8a244451b89cc9437288c50d52c7837a126c9614dd39ba6249a961c6730dc207fc7c98220a57b21fc43e872ca57300a407d52b78c2e21f440752b1868a4692954c6ed110212d4458527982421732939c6130db618c2938c6130c6149a6277862ca4c717c42ad859aa4b7184c31649e793d2279a927c6df246f1ecc1715231837219b40ee522f83fa11d4109521b842647c64a58912921f07dc0dc890f04413e4e51c81dc816706e44fe40b18162005c0594f9190ea3e3636c88949f131da43a2879c9ee31fcc3fc872c9ebb022c2954963834618344b14f538792119279ac8431e631bb443a88aa9baf0f242344dd3946e27826e8c203022608d24f8c66d0c1a27c2585c9e7160327a44c64afb8f720bda51aca371469283e09f8210941712b40e891e081db12bc07649658dd22592502c50d0aa127f6373848903fe08824e3ca2b138d27c631381dd12f72714519891292d32714519892892cb1a144a149638c4e271c515891f042525463b488a8929b207c412872c929728cc48e49438db21bfa49fc927146e261249bc1f723c6243e10988d3924e28dc48d489b838a47823bcc6e9245d1c1e282852a8e0b19cc379426b809209aa23ec6db09de18ba22cc67903c110fe061836b24610f0604a893f145e236a1cfc7790eee198a0c7c7bf0ffd03b64408013909e22aa005c73310b61e12003c25b0ef2234a001c0111ef200347a982511ba6375c0098f7101da000c17e831506260c447b38f911e523dfc12e87b90812030c22b84590b2e001c79a80450322002c0c7826d126628bc4b183c5100e49ca0c7c0131ee200347a98003062a3e441888f7f0e8249ca005cdd71ba6004c7b8800d1ea6000c18a8f9105fa3d9c1888f7f04ba1ee422b83131e52102422c859705520f02003c05301f5000e07680131ee20c940088f79001a3d4c128818f027a002c7ae80031f1e0aa490d8933145e252c4b18007078a003c0c891f1129a3cd2137c05301e5001e0098f71001a3d4c0018f8f0552486c49a8a3112ba24cc5178a0d12c6252c0058f5d01da001c7c4832500223de4128870f0e1a0b947b3836b1f261fa41cf849124c2259479a4003801a3d4c128894300061cbc3a4826f00923e32001c0131ee2250c0038f89087e3dfc26580ed00223de40068f53121e3cd4001870508fa25ec517894b12c91c1612887070e1e1c12001c0131ee2063c4a1843f1efe002c7ae813d064a00347a9825112d2284c4a889650e0e09bc01a80030082226c49b496580163d740c7813d01da004c7b88325001a3d4c12882e5129b3d9c1b48f3102823ca40298dfc921f250c0058f5d057e1dbc0068f5304a201144874943800e3e240098f71087e3dfc26580ed24b510fe07680111ef200347a9825112863e543a0880707c63cd40228191087d250e0058f5d057e1dbc4fe49379e5237f47b3418f80263dc40038f89099e063a005c0131ee200347a9829b00223de40038f8907f203b41928251243624cc517893f12c609f400583be887f09bc1e2839da54e24ca0c7c0ed00263dc40038f89064a00447bc800d1ea609440c78f31073a3d741bb83691f263d9c3d782e5129a28c44ae83a2873b0fe414d839d12be288c21f92b8831f004c7b880071f120c940088f79001a3d4c128818f1eba0fe414d8067073a49b413e443d8e8a1e6a0c7c0ed00263dc40038f89064a00447bc800d1ea610f47c9836b1ece02f48f8894d146225740c7470584de00141e2443d84a222841d1895f12b6288c517893712ce283421e826f000a0f14387870d0fd110f638287070fd1063e0098f71064a0e8a076c0071f1200447bc84411ece063c1b58f9306d2004c07681871ee200347a98f290626)))) (q (q (ReplayFast.packedGroup 6 0x1bb48fc49b98dd626e27bcc25d23e513e626c84f889ff136427f480f8c2e203a22bc25d08ad066e30c819a84eb096413a429584b60a5214bc25b052d0bce12e82f28e031ba438046ff8dd21bfa37ec6e90df91bee37486fa8527096c149429184b60a42147c25b051d18d630986348c5f184c31746338c2618ca2b2c4dd0ac913ee26c84fa89fb136427e45cd8dd61732381c6e90e050bee12e82fa85eb097417a42f984ba0be217bc25d05ed173e37585ce8b971bac2e545d18dd617422e9c6eb0ba522c637688b091531bb445448ad8dda22b2008c0111ef10f4e12f83d284771bbc11d42358dde08d211bc6ef046d08e6377823891571bb445548af8dda22ba5b1c68316c54c1e2569308a56f212495b440984ba1022914c25b245148ee12e923aa3ef1a0c8fb51ed8dde47b2297c5e50a5d08f6377823ca5d307fc2418cb8a5bf143c33152d5843e1a942da52c38a1a17d42a847058ce61b840f092d50e0949e62ad859ea49f012c0544dd182fa02c24a8c84d12a1337643a801299ab1bac286866299a73c947ed82a5200933364bb892899931bbc6e84cc58a6e198a5b1c6e90dae17e437e4b5f8a0a4ca24e2c9c51466244c0ec4b0f8e961e7208cc113023200ca4fec1c523c1247690d81d8922b0904505489b8dd2090444d40ed98c603b465a8b0f123a27f448a867f0d0a1a245af491596c621d44fe931f090624745878cb501da24546314cbb8bfa091a48accd5122a32c24fec91d161e32d40768c63196227f466a86830cf632ea65cc6e703720882543c6d1034648ba4fecc6301da32d45b18b0f123a32c443a86ed19aa2d8436c89430df627f45438246923b2c3c5b18cb501da318c65c891d0cfe1a246588cbb96c2333c6618cba923b21d465c931f09061b346588475198a134c4c38a33123a48bc0ce92df16c2068c6674cc590ea4c7c241931916c212f460c81b9258606740d19346961f32d4587868d0d0e32e466a4b0f885e32d4666847516c632e43768c6319b2335436c89430482091437d8c1926560ed458785d50912493c26991f70be6262c6628cc9142e037c08288ff02a933360768cb0997322e466c4b63996a03b46318cb91956333433f86850d122d8c5af4ccd996a32e463180ed195632c49928cdb0916335448ac6d90dd21bec973847516c227f49958b0f09a602244c48ca91456333c48a92df197f06740ec49fd848617fc60c89fd197532e62178cb5195732ac66d4caf90f221dc39649a594562692312c60d034648bc907862496bf32e46578ccd19862d7a5b1ccbf116e2d8a668c429097d332e396894d108221a2580c4d326460782497c92f1602134a65fc8b71965264631e84d2924b26444924b6396c632fc6698cc3811e32a636881a303b247c49174ca188e222524fec677011e06e40f08a3913f92c464c284d2961b071411f80a303e5259e5118966950f004c21946818dde14342fa92788a5f1e0404684e10a5d06be34081ae80271bbc25d80128c7703c401946318c1a1892316c0df042903b631886d9266203b227ac62d24d213d43ed40ed8c6232d431d8cab0dd2336c0768432950b1b444f8c1a313e125ce04681588c7718c431d89278db24cc231ec94b130d18ee3188687161a32d436c86e903ee1b9c43d8c630dfe0914588863d0c7632ac99592e9150e2a1466e80ed19521a442478927125628dc515898512e6134c203847104f2225444b8ca1106212cc45591f9197b1ecc9784b118c621a1c36c86e90df6175437f8245161a32d40fb86e710f6318c661932b25d22c4466e80ed19521a442478927146e261447c89c309a611c444a88111066334430686d10c4e08340aa8159020a023466585f319794ba631886870dd21b6437f82450df6330c1da8c63196a4cac586821b10f6493c8fb85f301f22c3c66d8481112a225c41887db0f6647e42598cc5199204dc06f81051f35493e631932b0f4632ec5878781011a07b47b94cc3996a32ae45a8cd88a5b14142964ca5936223e25adc6d3260d18c658681f710f64d0c65a934916b62d7c0dc8ca5124e28dc488891b1956199433b866d1972333430988270dba49a466186d30c6132960fb86e723c6088465284972672335a655d2e903ba3334651c19d16bb19fc96f4b5ba6924d0c5ad86670ce6328c5ae4b5ba686108c9a18cb5105222dc5ad8cab249e19fc6674cab99a6328e36e933096b72c3465a9349116e07dc9a18c6310521b9c43d8cab263e120c927868916b61a440e08927146e24449748b6096b71b9c6518b5b011e06e498681e0a49f21ec42186ed115221a42409331249e224a655c1f70dce2d8c65581b903463e4c3485349885e4d0a9a3d2df199d4d0e9a18cd4a68b24ac96b8406a6874d0c66c48cd802a277c46641af906606ba9a1c8b919694d063a2872ca67f06e40ee533d84121574362533b81120782318c6dd112a18c4238819d0425477e37384a723bd4ce637680eca66f1b9c25291dea66b252c47d532983b214b44d38916961b2c349948c189207264448153298db24cc49945333a5a623f24d8ca3713614cc643d8481265f20a444a5329840a4c9c9948433265b21ec2408dd6a6570e6c5875329a64e12b42194afb809603ca0f1c25d15f507660f1863d03b14c9e36c92f78dd2090497b5325916e336a991d2d313114b7e30992dea643) (ReplayFast.packedGroup 6 0x502a28dc51b0a4a2734512885c972319ac33c8b908a8315042998662a8831db43b586629b3f1b243134b95972a19cc6cf543f935615eaa0dc7472835132637786ed099150f60de81dca87713843185439a1c205047e0543790f6225c0f1846ca86b06e46175267a4ce2572a19c94b042950a60dc9429274550c64918978a85f374ca04542d81120762a15c1fd123950a6910892aa84f00640554a0f837207dc33681a30da24ca431389c313963ddc4928a0f043d50964e7891aa69b20449a6542381be034ca10c4e9133a0052a0fc05501e5027604e8032942f031c50b541d8b9a2212a0dc745112549d693a8083002950663cb8608a82f1efc1b582f6a82b1abc37d5413a5a6076aa08c0c305ed503e038924ea81b1374362540b8a322172a04c6c90de5501e3b492bca80b198411e5403894a040c1125401818e0bda9ffc49f04454ff6102932ca7f71d349fcc7b30e594fde1e4888108d14ebe08293af0b6d4fd6352857aa7e7041410f53a383fe4e8a9f8c50127df267449e53ed8fee1fc439653eb8e9e13f29f4c661115524c645488ab0fba120c49885b8a7cf07dc8ef53e583ee08829b3c62326ce15f29f1c6cf240e4d9c3114931937624c411153e192363ddc4d893b5a76a087a9efc75309f14f7605f80f2a7b7220445853d98cba15429ebc50d0b954f568f38caf11214f4e0fb8212a7a30dc444253cf8aae273a9e6c841101d4f2e326866103e54f26282930ca78f13fc3a7859e825308f409281290065277603b89dca78b374c37953c390ea4f0642188a8a77f21ac9dec7c711211e4e3c9872ca7771d5c94c53b98bce1bca9dbc631242a278c37953b58c8216d29d9c5d926194ec624d81ff26114ebe352821ea75b1fe43f9894ca7571b649cd53a9811607629d3c6350116137c29586410e09212e06f884aa74b12ec11b53a3894632e29d0c05709f94e7e9698dd4a73b02fc07b5329a652189a9cdc6830dfd4e6633b88110c6a137c9c0d3810a554e5e35f85a0a72b213c25d88b0a72715ec9c8c9af12414e3e03680aaa71b12d49c5c88111554e2645588a909061f7411285b7136e24b29c3c59900ae13fa9c2c0bf00ae03ca425c6d3129626ac10886a50aed0f3642583cd101d4b2696481daa707081411e43cb809a02aa0e6c1cd0795375649589b51ba94e0632081e0a6ff012c07b802101554df63dd85c70ac94dee28685cca6f332bc44a5377837a07829bac5050b694dce05f80fa9ed7074c7b553718d0a1bea9b7c1b903ee087a9b6c8890d894dae469821ea6d30294344879725854d9e4d789c8a6cb12f479a53638cf64b9a9b0c1cb00654d7e36085d287970f2c0cd535d8ab6172a9adc6d90e014d663428702a5073d4494183a6a6af1a942da53558752062a9a9c1cb03354d463dd8800a69f49047a8534d8f8e224a9a5c87511594a0636981a32501275646689d4873b0e741e153498db24d1e34186faa6571d2427e532992f6076a98fc6d50cf61bea98cc87511514c362ab85b2a5c31b3496d52d5a4b649c40d884fca54b016c27e52918ab61732940c4e124d718c44e588d7262549962bf86c4a4c31b5c37d5247837a4c4a91ec6d125b62794910d2d32625484602680510c5d01ce0398662a41713dc92d51eb8e9a1d3c434865d0a913dae0e680329eab15d42d989b11351375637192d489eb184c27a4a818f661f6a487c6e7121d258e3688962946f1cfc9484a338c1a4842518c6e1241514be334852e93ef1d6c4fb4a2f872a4caa515c6e125c109ae3a1826a9453096c9234a2384ba4a0250bc25d1501285612e92a49427094c6ea40698e7601a22d1c25d0b4528361508f5494030e4c91049f584ae49824f7c2a51ed527b612a926a93d3097493249df84a248f2111c6e7044509f6129827c93bb096c8f543c784ae0f1a1e1c25707850f1612b83c4877f095c1df428184a60a02142c25305090b9e12a82e685cb095417242eb84aa0baa274c4d509d113ae26a84ea89db135427646298c1a18a2134c25104d116d637185b48c4f183431346238c1a188a113c6e7044d087e373821e844b1b9c11248a38dca228a2ddc6e30b7516e637185b88b671b8c2d945b78dc616da136c25104d9099e128826693a327a44e8490193d22402491c9e91245231651188c491bf288c46f49d39462274a460ca31118126565188994921728c44854935946224d2035ca1700d526be50b89ae91ff285c47f4905945624120caca2b0329276e5158a28933f28cc4cf49ab946626aa4e7ca37139d234651b88d092eb28dc4ba4957946e255a4c1c983142927664c18a00933b260c4ce450b93be142a4e0c9df138123d64ef88f491c3277c470490d94262432388ca2f0e2122f651788bc93af28bc50648ef945e23ba388c9ed0e2127564fa871093a727bc38846a993b61aa24e8c9dd0d51273e4eb86a8933f2764354464593a61912483c9d50c8924164e8864491b3273c322450b933e142a0cac90703292346482819480d72364035401591a20052464c8c90029231646280148507094c1415309838208863738220a5b719cc379c6e10de549a633e86db24d11a46373869092a31bb44a852ab8dd24b6a586c68b1619250e3768942a513011c955523f84b648fa91ac2552469203612e880ca457096c944443f84ba10fa8fcc25d245514f63ba853ca3e7)) (q (ReplayFast.packedGroup 6 0x1c4149554980e20a3aaa3c76f052555161f48894aa87018404a5541827e0184048553f937a228aa9eca1d2a0154ee37486ef2a7310ac1245537aa5239c2a9ac7412a67201c40b552f8dde54bca98c4970922122c614552f8dda1bbca978d15091230c2a97c6ed0dde12142478c3aaa27544c772552d8dd21bbca86540ba816039aa95ce9109a23a5aa94c6e90dde092aa93c3eb18dd54961248c7f9cda13447324c718526009c3964c6f8d6a1aac44a4bb5975e22dc5da4c1398de22dc6384c0b8dda1bbc60586ed0dde304c60684a318fd304e37686ef0912122c6095523894e127461955218dda1bbc6748c21094633e2200c3690801547e031950eaa3b126c6a0551b893e128462455198dd21bbc0bd824aaa2f1bb437784950926121c61d551580c60a0aa89c4d11df136be37586ef017e36ba704c6eb0dd21644701c1730c09380620884c69bcf1ebc1734daf82b653e2315c75b0f0d09a613382690e82382439b8e030e86380401d80451b5e18ac6f3550180ce0d2ca875227a44e0d841ad8e18a44f38ac1ae8eba9dd71bb43779501098d00260048eeb06ea0de475892271c3d002619287af246a0b9c70f800906e6543c7584c6d80e200ca605cc6d1816125c638462b8c565362a88c7690dd61bb43d987fcaa1f1d941405501aa021312a86c4210491542e033875f050154260638f78aa0f07dc3668210aa0b10bc124550393c25022a80c6b70d6a5402a04c667281154061e4846ca9ff0a04a7ec78729f727644a454f980da04caa7bc775245553d61f48898a9e70f8472b464382220b9a200c6eb0dde031c03b813a87ff100432183fea9e31a2434680aea9df031c1b482f6a497010c274924b01d153b601d8f50901b1ee440652678172499aa75c0411ea1499e3d7832d0742499c17354e780ce539aa74c37105ed4a161d0928501d5539e3af926d86620e849368280a9cb00e4291928929c70254a70c99d11c5537e34382452555537628285dd0b69106e33088a911561dd41ba841b052d3616025815b273935de6bb8d750bba36126bbc5d90bc635daa6dc67f0dba209c92d54d98a7e1d2402884fea9af189c9078b5aa6cf19a49b354d58e8a1d344344dd380ee51fa31cc6390c821bcc6e98220a9a73fbc8988321234553463dc94cf8ea21f6aa66c05501f5532e1ac82f6a9931b7436f9298a98f007401580f2a25f18846454f598e9e1d4c4494f499eb20aa415182ad1e913d6689782ab053e3d62897d12f1e99531689e831d1ff9530ea619189228e0bf48d054c3a9860bfc1889126a98744dc182917aa8231efca0854c1a97e451c8028313234152fea5f8ff706223f42a5fc31d062e44daa5ec6df0fb2225aa5dc04d015d43a684c90af053e43a2a5cd4b9228a0c1c80154b986160c147e754b7a30e3f9c18e9124991b216c3108c8ca93352dca4c8fe106123f22a4cc30f293152de8039149060e462aa5ad4b506160c7489454b59fd60c147e954b3861e472aa58c811150952be0af81790b9952b614f82a3226152ae016801f01f552a62c880f8a94f082c3624025804a009c97846978ea21a5c13a54a5809e4a727d5c045009201047d554a387d2224aa50c36b052150be333942ea93f17bc37d549da8361e6aa4dcfb3060a3ebaa4cc321224150cea198928a92f47741374f6f8dba20bc7b7925aa92b244c4a5820ea2ab482410a512da25a4554181913ca9270d648b85199a4761efc22b86c4a2e31efc17a513f861241ea897c2a52229447e88f912f23320bf489f512f86060c24897511fa30245c418a911e93bb0a6c6314697803a007c97842178da6039410b42198eea2772107c20f0d2e0862a48c54905aa152aa47c82f0e9e496a862c49921895236805885b2009522e45688af109a4af2a44c69d1209521e02b939ca90b030c07a548393fe1e1aa40c715100151fe14b884d0eea22c2202c25304ae1012a1fd43f13c551f649689b712561b9c0828505120a51ee34e85b4a8f31fec8f954778cf20772a3ac6dd24e151ce32f81cf0b9a51c62b08032a8df1b0411e447d8cfa11f2a36c87b0d8951ae19890baa8d31c743cc5467936e1912a32c74505ad046e97888ae822b045408d8032a8c702fc09a5461a57a4bd645592f5115949ae26f926aa8bf081411c545d93ca4b82a2dc4e928b32654478411d8a2a04742e6535384024d4aa2bc6670d9a24a47bb894b242a278410886310ade1bca9a6c6670da2179c06f86f31462278c35289ab242a15ec9a68626a847036ca11534f8f0e02544afc8e113fd0e9e1d3873d269e257aa2ac5c30c09514e06192f8a86b06f4a1a5361839e4d82a23c6d7288d3e4e0d1866d03ee3e4aa28c66b0cea2e12a27c11f04754bce37192f28a53269442d8528a89b17fc05286830aa1512e34185ff0e0527c636881bd13e151260fb8cb8a88f17f438054458cf2022c9bb53678d9e13849b354438aae34a27c9c1c11f264c22a05d24111cd2e4632786fe945b45fc42d917a8c6f18dc5c88a2d22e60c747ef4b9185fa0c4c1888fe0945b0c141838fee8c6f18dc8988fc70616447231bc6371f8a0c5c8904a2785fa0c54188918a944b0c1418491a28c6f0c0417f8fc88a3719c45c841df8c1a146c4e189cb242a273446b8a2703be147c42e462983723e4c65c451b8c1a18dc314851b03be244446b89cd145a) (q (ReplayFast.packedGroup 6 0x1ad46eb83c92abe100423744518cae1964374865b0dde192473888831d363c341268dcd02d212a45148ee485cb09a400486570cb2196c32484511e1a0b944418e9b1b9a54ec2548c6306420c1c1898f0b1da2203477244a985560a9c14e8f091dca48a475d42e585ca1204a97445185ca0f5413480090d6e1ad46f58e571ce2559ca978321062611bc73f880d1cc90b9613480090d6e1ad437782e508d611a420083d908a237ac72b8e6d1c7639c418e89dc88a30f643778f0d2a5254ec0b48451095237dc7718e4317822776106957a8953132c6df8dfb1782318a228c6570cb2196c32488831d363aec7728bc113b90b96004845084d3002426886b70d6a0f841eb846904d20b94228d52f1ce254a40b4951285cb134400483e10d6a1adc1eb846904d21964374865b0dde108420e82e504920d7425442698dd21bbc7158e112a1a54ba004c4d10dda1ba4377800907c20f5c1f383e904d2378c7088e271c46383471b8249007e08340c8880703ae10840d384c3121210d495383c484d300241f483d707c21adc35a86ed0dde09a417284c709860db423642e587c21ba43778421049237ac7328e6d062e5482134c6b50d560d84775880d1131002626886eb0dde00241348e571c2a05a41b0813684d3134400484830dda1bbc1348de31c2254646d882e508a2318c14e92271c023862228c6ed0dd21bbc20f842b098e0ea412642e5863a0c841838e271c6238742288a1484d3134400486eb0dde0d8409b8169264a37aa004c6ed0dde3a940048deb1bc637dc6f78ee91b86131c2618269064a0db41bc8435126637cc70392570f5e0b92004cea51b7601044f68e651c3e3c346e2800905323b9c14e8eb106e63aa62088e2f8ede0a42004c6ed0dde318c133841f1266131c93e925706da002476449ed8dd21bbc4f68e111c5e54e46314e89900e0f12717c2a9054e0a6c7178db12b1a38624f6c48313da0a9c6e195652ad636da6e1c6ed0dde3c347748dbf06e6131a4f6c0410dda1bbc6318267083e24cc26384c324fa495c192836d06f20dcc21a89ed1cc23abc76e8f0d2a3e370a6ddc6ed0dde395c70a8e911dd2131c261832506da0de41b984351d1a3aa474489ed129e49dc7868dbb1b7e547a786c6e90dde07b40b1824c9dd31ba43778411083e1084631824d02c636fa752d52717823ba470a8e9106360c047528f0d1d193ba61908313060e3ba470f8f0d1d91549e6f18df71bde0c4418a82fd1bf638146f98f0d8f720db422882f49e0b2f046fb8dfb062237ba5e0cbc11d220c5c74b4a298626318a268d5790dd21bbc514950d0d6e1ad437686ef0d56131c26184812a7622541f483db08da0d545de84d1178254aa268cdf709a237ea5e0c313063a3b8a5dec6ed0dd203b45de88b7178528a65e083e507c21bac35a86570cb21ba432d86ef0d5619241258249027a10840f6842b09022244a9788831e1e3a6c6e680b70e82502c18983071dca3b440c0949314523c147868ebb0b5a0a74643540b808203b4a054bc18d6e1ad432b86590dd2196c37786ab0c92549c1248421085e22541f483db08d254bc4418ef91d3639245ed831d041a22e45e0558d88220b0264cc6ed0dd21bbc24084c30846324664c88b5116e324264cc6ed0dd2324c45c8c98ab1707fc65c558981420922166c74b0599561e1b384c6859b0b34aacc04f04e90b061609558aafb55f4190831d1e01561604a958391c224eaac0c79d2aff1c743ed557d9d2e0c8c75255799bd64c94abc557b9746123c5dc55218dda108c20f80ed29e72f0c45a8bc0a64b4c94a7986b50d5639b418e957ca64b559c73684cd1ce24c94a90957aaafb551472b55218d6e1ad435583552a4211b2abdce6d099a39c437686ef098e107c1d653258dda1ba49928bdaaacf1bb437783e107c60f541f28e571c7639a474280410e8214040c8880712664a9c1e183c507ee10d42429566aaf337ac37686ef1cca13442678e6d1ce20f841f183d507ca395c71d8e691d0a010418987410a0206444038933254e0f0c1e283f7086a130a933c30124cd55de16783b4aaeb0b4c1da54f3aaea1204738952f184e557c1a994f2aaeb55d422894f2aaeb1bb437784c506aa53ce730830729e555ce2d68b3aaae337241538e96aadf01c4ab6c7750529326e01f8c9aaad70a6472b829b0552396caac8e7aaad315140565567898639c2ab2d565082239c2ab2ce5b0536395aa05d40b0a013b9e7488dc505563b9a637c3db18dd558e3b78294987b310c2708c3caa5f1bb4377952f2ac6548ca8ed51d1891558ea9786ed0dde30ac690956189463432aafc6590cb60f5420e46438c861402aaed235129e49044ef555b900e06441e155598ede01c414a439d900e06441ce8500aaaf11a4a90c3db112912a62548e70aa37396c72b829d1b6d12a637686ef184e12a4a8d9520aaab1dd41485553869a2284684498191d62602aa8c3d708d1545e03b828e895312a4613d517184d12a637686ef2a4230cc2548d40aa9f36fc7588dc5053a3a426dfcdbf05360a846dd4dbf9b7e0a9c74455218dda1bbc67c95211bae553a679ccf3020a2c4aaa7d54f1842124460e554f892e129c6704c278dda1bbc6138cf1092e307a613c6ed0dde12242458c26aa9b1ba437782489baf1adc35a8dd69d6f3a5c771829b1d6d31c63b78c70aa97) (ReplayFast.packedGroup 6 0x414e517839918c5027634185f30a1a15242a88051013928e624481b92b1628e422c501789724c02809d139144a45f27fed063208e0c1482944398872463c8db843b237910e621c918b086e460221cc441087246d27d3c4db0c2a198a7afc43d0e8a55fa7aad12d1eaa0c5417e91969eab46c4184917e9e933ff43108fa69e1f46748d38621210d3c368dc862123813c2e8ce919f0ada468a618c48918613c26036804b01593be630686cf133d3bbe244848f16313bae0e3809b03e53ba6973864d1dcd2e4611c823b0d662e42773c875097a22aa772c1231dc717d49bd4edd90ea22ac97a864d1edd2f5e245848517ad3b460e884b704753b2609187fb0ba13aee2fb86fd0c96193c2e686c104693ac6367943a986312142458c3098e3096c6384eaf8546539a316c6d30c593a963a291ea9d3705fcaba4e918922548a512c2fd14492e5628d8b949d1b0704a014e7b895e4fda468c67926ed184636693d2832b18440ca450b8c22234226bc4d70a1537be3768dee94eb0ae453a4e6d8ed210f2724c7752941390e36b949e883701ec20d4e378f7e532a718c0c3299938ae33c94509c4707449d244ad895a4ff2135c25104d5387e12e924880d3010c03445a386d6168a364c6670d924eda609c67b1825387636c93709c3321ec240845c9c2b0f4495b4e0d8ba2173c28a94709443184c5104e078bba14142d945c5a43e1dcc2e2880081931b14064937c9c0b155c7aa4e01840a1bbc43d86df0d8937de10282349be7155ca6e4def8c2a136c34688430cc537ae05286009bc720a44494dd78e421c643cd4dcd8cf61b5492d4dc58ffe174a6e1c2c504e931fe3618896941b3d2463f8a0d22320a9c7af4dbfa97252da6ddc5570dca24444898a35139a26ac45185a90af536de1309499063e52d26d8c45f0d89072642781c899671b2c2ec8557287e502264cc4d909b6028c345854a9923405c42d901298ff3d247b99137053a457a637c6c922aa502262dc2c7095130d60fe8962984f1a3430a84db108e07260e48662983750bc1104c1581ca083a0eac1d50cc515864c88a86822f045c2b085cc98271b54317444b89664e2a224c44b0d4e11223c9c78d0f25258e336896298171a1c4a14c05818e1efca744659980a196476783111d19196617f8658980b3b8c74883051d912f06ab88ee293df015c3a792ae801327bc00486b50dd21aac44a88291ade29ee4598d6c93df00243768d709107342468188b31a0d131e17982f50032220a255d57d1bf637bc18f8e0484d311740d9419b8186078a004c19b0dd2002421586ef049209a463f43eb80ce49b2141c25313dd09a6004842b083e0a6437486ef05a20b3c15b82c304d2093437686ef1cb6395c6db8e7b04a600ec03187370ebe09b4499927d13de0a0c192848d098e39c2134c009083e09a435b86b50dda1bbc35583a9098e555c0cdc48104d10026004819b09560fac1da817102ea396c6db951b054a12a473d44ab87d600240cd826914f60eac0b8817509561adc72b8db7055639ec3b7829108224cb25dec3c9098d29ee35b86b506b60d4c2358a7987aa11ba53ac171281d27b603880a8833709a4240819b04d231bc4f64a298e3a0bda4f6c6b70d6a1bb4377846908da1044ac344ab84d2002435b86b507c201541eb827508d211b438a80c306ce0bda0cdc0090336012c02a954f07d70fac3748c908337066c1f5c2690d564cc20cdc9ed04d2002435b86b50cae1bb4374865b0d56120444a8c7f07d60f6c0cd846908da0974061943709560db421981ed00fe00cc53d8a75116629e24f6cbbd072a3ac413480090d6e1ad43558481112a31fc1f483db1d2211a4236829d01863714a1b81ed095610ca32cc2fd1d2d100600e80fa84d31bbc376840109861084211841f04d20024374865913da05d4a908e6d17b611cc45c8d5493db09a437786ed0802130c21086e92a49196637486ef076a093463f44018cb20a641348009080239c4aa681ed1b9a27b474d82a71dca05d41da49ed8d6a1aac02a83e904ea1d4444c49dd80aa4a72441c71504e91006266865904d2002437486ef1df21004a9783951dc6108473681750499196644186591ce1220e13480090dd21bbc32c8ef9110610ac12681752a25220e37686e918c611cc6094659aa5e107c60544d181860bca254c74b05cb015413a42698dd21bbc134952f08460b94254848b186a22e461c44a98dda1ba43778c611172316a172c6ed0dd2125c2448d591172354a134c6ed0dde09a4172952109850b9613483e507aa0f8c1f086e90dde3a6c7248eef1e1e01140c887410a0224e44868e712a7609240eb80ed034d09a61f0800904d23a6c1728ee52a6e05d4738445180c216b408642e5862a0bf478584091da109a637786ed0986107c21083f707ca0f8c1ea83e10dd232641248e5704ca1ba437782491d0a39a471d81910dda1ba440383c312da232c40d8817116a22e460281a31735002626886e90dde002413482e51c5638546f18e112a5a54bc22882490dde10ac076957a88a30c742408e2688031bb4377865885cb09a400486ed0dde0b9420f842108a212a420086598cb2306c2448cb28cb3125c2458c148803002413482e5083e108422884a91816309c37486ef072a1004aaf82491bd6395c18e8e6c880310041ae8ec91bee0c1c74844a98d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x4db6447936ca8ff018401b813f0129501639a8283250b13a44ca8940a09b052c7a04c81a9a63202064c0c9280939de1028881255230142354dd3a8fe374c0e7823c8f831f0417c4e759cea39dc362503f8f721ed42354a0780420a4a3eac73b0ae6010c3ea87a70fa2281c504924111d603ac05b8501207d1f5639d8573209a1f5447640e7807e0834073516f855253aa826d16f209a010c2b980b701d54206033833105013f3603882b3015d3eae84b928521493e967d590811f4a011c7e65081807e010c84054d3ac36534c1888313200d534eb0d8ff9063a534ab0dc31f06420c547f74c81ac3632047e3832329a5320618c8c80ac3744e47e9831722914a168539029213e3ebc19c80b7063615cc9425619907e101ab0bc7c105e94c764d88f772ba132962ab85db020e16dc652931cac2b1b7443a88909d1b179c9e28e8cac27213c4585611a672213c17d87c111513aee0908ebb04861abc35985cd0cbe08d2b07c8811151582e208960aac1b1494274560b86e60ac41475609827a57946b656078f860bdaa00c7b9280158160d18628ac07068c487560183fe122411154d7909e1fec25c88aea75f22dc6d2520b93623ddc9d74c3b905619fc9054c31987630c275dc2431d753a963448ea49b3f199c6cf4eb18cd23ac2784c15b1e113bae3458eeaa7a71f0c9e941df8cee077aa3ec6d129ad51ce2ef947c8397072ca3952818cda4a02994c66d265157fe4139268aa072cac45b8b46a7b717849ed9502abfb22049e055fb85760eca9edc5e12be1415e25993da99030c6c7e44b07960e022c6404f9f9f3e052c82b55f98ff6578aac7d58f102d34360848d0c8a27144c2e655f7a4020d942f652498ab64922ae2d5c51abd57d62f88186abe700f44ea52738cfe49caaf8c9b11eee041411282230c824d5aaf7c393163954be081952e822f17d408b55ed80aa5212686c4930449127e24f8d0cabd70e4c676540d8c2a5032af4c39902a95796af28d5eabcf1dcc40055e58bd22caaaf1c1230be257862ad85ceabbf06e4a3b55dd921a2662aedc399194d4ed62f08d2898c70e641cd8c62a60b1bac98246a793623ddc35386a3276957662c885850b95575e4ca89faa75f04149d786410b714ffe0ff93fe8bdb156c2f693d6abab12cc97a49599eb232ba1a8c22306a2256449653b98d964ee2972c72d0aa64b92ae9c5572ba304149da53ff82064ffa69dc4771a75573e2898662937b26f411355cd88ee32d2ae5c1a30c4d34e669c849b1a3957268ee80faab8f11dcac655c58bba359aae1c74f2531570618490c2a58f067496355bf92a2539c8f48890ab7b0c8486e55bb96ca0e2c5b04835891e20d2adcc64b0b9956de4c18948ab6b023c51c53bd90224ef2ad9c1c1091e089261dc497187556c64198918ab5f12ccad6c9430c9a3cc2ad5c2a12a3d4d560529354ab53097c12e8464ab4f104445555a588f25632ad1c11d117d568625991f2ab3f01dc14a53458382129499b82792689567602981b2ab370784040818ca52317c494855998bf613bc2cd4ccd999a113aacbcf77237156560368032ab2700ec13653c7a78e166aac8c69304291de62fe8778ab1f1c4450c558d8da6039410a5519aa32088a0abc39302ad337e42784b9115520d62498cde89ef20d427b8634a0a7156c2f8859e945f28bc8298b088e130f143848500ab0f037410a413180ee04c2abec41f0525272627089c9279155ee0688188a793175c9e45579a4462baa9c8c557272215daabac4ef0cfa25c404c854aaae3028c2a653b78bfa4eda9f0c1050aae4f8410a48d591aa26329c9c0df272618b2ab2c48f1a215586253956093932724ab2556b89c25592ab3c5f31abd559633586cf0c454b7e42892deaabf213c25793daaaaf1d3c27c554f9062208c396554d92a21e62a9dc555133d54de93b88e6a9d31a0ca7455318f861592903c5db240d54be1c98154aa5b470c2b9900285b30b64227552b8bb616d2a94c6531151549e3898800923319ec48c55258d0614342f9854a92e3136c4b8552390f611ac17787da9ebb1f1c2bc45e58bca3d72a90c74f0e8a152246ec8e511b9546e4e38622aa333e2c0aa5513909e22a2a86c5f7023953a62f986faa9cf1d143cc4ef98aae3be2a66c497091e34c2a65c28300c60f02a5ccd03071e323a5dec46d177a11aaa5bc83110463dc2a50c8cd128d527e2fa8dfea90702942a849c9936e2722a38c39f05291cae390872b10a63e9aa28c7190e421e626e2c72109b61c9c26e8dc4a87f02fc5abc06d02612ba65ab808d15d14eee02e93baa8772414354543792a25272999d33302ad50be38a871d0f35503e3a69254a80715143d153fd8e361ca43ed53f7851e0a4403d839ea7a7033417d457d8f720be22bcc5790d2615f2995c53926554ede2fb8564a74b04142da537d80da02a29bdc66b0cf22e4a9bbc75505c94a2e945847aa65b1d4c992c05725314abe42788ae8c931924362529d8e9a1d3c31a526d8f720bd2924c5150ba5489e43a8896a43f1bac2868a20a3d71f1c9b344d789ae520a8e0c9ab0aed46e624f958aa36f040c1c68154a32f17646b3518195262a5c01941178a1a045a8bfc0710159457e2e785d30a1a1822896c08b273114be4d2852ea233040c111508785b6113a27ac67d09e930ee24784891a2930c6a988c311875) (ReplayFast.packedGroup 6 0x1f6c3d28d951c22395c72990d69c2321540c88fa31c3e384470790d69f4743447308e5f2a6a440450c83f7254e590a70fc855017a387c4a78a1b2a6a3a0c74290d69c3f0bac1738441060e3eea6cacb5d02e205e44f7854b0846001a5b1cd671b2a22dc6cc48bb8ede1e7491c8867076a096c2fd888f23ce136c26e84d91932152c53a859a88a3064458280d91cca131c84980451f4642c445d90b90e8a22241da83ad1476215443190bd08a249cc5b14451900e1d04192813d0fb649543d990ab102e42ec50c928d11de4a9c49c83c50a020b7c220830721663ec41b0817102f240ac79c8451216d2d8e2b388070e82011472c8e5b0fae205cb15928d216a24e44f785830a023ec422b8307215528ee44487a3087a3d7c5b194389177399458280d91f4642c445d83e5217922ee5828e6501b2131c849804511763e9485d87a70e7a387c49e927f0f9e0c841848fb1147642aa70fc4c72126011445d8fa50e7a3f044ef90ab06423ec451dc80721761e9c0c88a3b086a0f144b6927f11961f3440d85670c36188485a8749264928eea17826291771cf40c8885510c642f4403881714324a3450d92a7127228ecb2183c51f82277c21a90ab0642524c7d890bb1c3e42cc450848511753e8e263909303223e8c42a8863217a1d04403881714324a349538939078a434c7de90b89f47131c84980450f46145c7d1872f0e921d1c3a290b5217a42e431090d327de13aa7d1c4c7212611c41db83f5008a3e9485d87a30f363e8c85c888b110e4e6ca1cc951259f29ecb0f50d3863e277a7dec435086e10ec8598a1521553e8e39e8fa29f4b1da47de44c79f4a434c83584c7259d434e967876f0e9650e471d8e392576434aa1ccfa5098f131ca1c4fa587c241cc85892cf098e3e92a1cc74b21a606443a58275248a12a41f48035216a3ec485e873f0c420834950c8072541131e0c8885510c6219c21183e1001250e4a3590bd100e54f440b8a19254e0f1421a8437087642cc8558355098d54f639f9245216951ae3b791010d5a1aec44a5439a16239ac3b79100a59f50e496784230e961dbc14a801704e950e67d292cf87ae42ba869c76f0f35399606c8b05215a39948694fa58ede3e92732c74b0ede1e6c3b78e651cc64aee43390d788464402869d0ad0ede3994731906f01b22c1484b90d710aa218c43390e10e8244041fb840b21a606444039643248725b44658816a203001c14a807b0cc5435e8379097215a1dbc06c8b0521ae0a54775c4331dd61e8a86bc76f1cca398c1fb84150816251486990d7220227cc87051018e860644310880710a74aecb2140d990a60364582841710be193433081f30865214e582906b215a214c8805105933628243e651019e7200e43b5885f087a42e432e864d0f461e6c28b872f0e961d243a39093216a152c85e862109d6266c49d89df06423ec481dc17907693ef621e90b90f461e6c28b872f0e961d243a39093216a42f431084eb133624ec4ef8fc1064242ac7d88fab818638da429d06b160a42b442f876b10a642d402383b510be1dac42990b5087a42e409e816502e205fc8158fb1216e02dc2b7873b0f461e6c28b874b09d2424c4ce832111da03aa7d2c74b0f353e8e18f92cf24861402207c36106c6103a582c2d1057e42b2429c53f2c651f56a9e826c8827104c86f946b2075104e2098339069642b2209d02f066640aa207c41301b2217c3b582d5064a591421981d703d607b41f083e507aa1f543d1879b087a151429f87150e2e1cbc42984b3220a0d541318fa50b3a59345828fab081e3ef40a79100881f3e942078fa2a20b0ed41bf50378e764a7a7e0c30913bd3ede02390c12c564342207cfa52c9a103c0a09025207240c481e85732c551f5616a885f0826592c219440f9f4a59347d58fb721523f043ea840e9f573edc7d28fa3081e1f54834929f21311f56189829b0faa42e2207cfab04da0c4c2074fb79f7a427c81b9105216a0c4c3b2829b07d53e8e7d1929f1f6d2c16889903d2152441c7e090bd287215cc14d8b04ac9b435c87090d3253e41bab25c0a30f45592601080190159591e86a829b216152d6010801901515266a4c94b506460c347e2564585aa506c42f876b0f3523260b883b481b3105c16040d7809637f200ac62104a21cfc26a80d70a02036400a88c9133a243494495dd81ca06aa06cc0d501b257740d540d78c4213544998939127622f4486899b0356035c94441a9832206a2b21c807078559063a0804504d9541e01e9507012948d605e9235021a23d44a9563f803209d2b1ec73704d958eea438d850a9558e60e896132c6f1b0c11e5635892e243aa25c2432895089608481c1044958ce3a4879ea68f17fc9a352ff848a4bfa975c67725d5026e34589710066026c2a556318d96179c96d562f80da518ab16c9c51d61574e4d88f7703ee574a9c8c6d3123237340ce84df2722083a75dc5f71d754a7e0c88621100e06a494f881aabbb5774276562b8c4228de4038a36ac53143c2a747538ea64e82b13c6890d0a1822b12c55f0ba5588e58b839b19ed58862938b34ac3f35bc6d388b71b5529eeb0e8a7b1ae1587645a88b91b51560ea20949caa0f560c135536b83ee4daca83561b992a323c4598c96a44b090c91254eb896a08149c591f30cc2301411e54e1a9c213a2a69c0c705e5)) (q (ReplayFast.packedGroup 6 0xa540f3839e960f2c1c84b4b33861e4472583d0bf060e3ed2582c7412b252ba66748c210936338241bc5050dc619dc30681a30da24ca40ed88111222245c4e689a7106e14b43be8868920f18345438925120d28ee99c961722e222a23b5c76b288214c427f867f0f4528963ce879b108e497a50dca1b144e28948b94a1ba26245241819120942303e436f91dc93e721d4a1b4945847e27f2486c6810d7233520ccc24103312086396879b0aa620841e893cc918f0afcab1478980721ccc292862109d6575c3c448bb83de079433148898a0a19e448388d725d5207615d9546900707f423b90868fa73e4436c887b112e1d347988cbd23e51f3e25d8f348e73185c3314703a5e24c6235ac685108621a229fc92f2611131e0e8847f846e4c5c11e446388ea573222ad2c51425106642188ae881b4a7431a92710b2a19f49d043bf86d21dbc91540e78e7e115206cc0d9160e023c0448b3281b32ba45c2405f8e9213fa022c56d0a4613a200acb0501b239942638015077e017c073840d008a3bacab14045881a1064914876f08161054734909920621ce44a280450e7a439c872856d08c60a4c01080711e7e148c0a384e91336265c49d89bf1f820444860941721d9118e1a9835f08c5103620c92290ede218c433888906a60d7c2069101081642648188463a18243b4184955c881b1f1c35a40e780be0efc2639093215e1cf4073885510c642f41ea90b1063e434c49c893d251a49fc40b870f0f9d069e29c84f883331a1c38140e7898e424c0228fa521761e9c39e80e704fe1402073c31f07aa42c202fc3bf098e017c72d8e59212642bc85c804503321e8c28b8a3b2162118c23f90b50a7e14c429c8f39081a0f6c85b90bd0e82140449c893b121a23ac0d38fb101ce075c21941a78b2a3d7a073c20d029a039c00781a688ff01143a193f110160f6c85e44639cb2396c182831d1ebe42ac7d8840910f6118c2cb41998e8a131c8498e591cb621544318867217a1d043e9879d0e3a1c7ca20840d03320f4c21a83d5216211fc85a8621103a287c4cd92890a67159c3ed447f8e8201142998501127225fc946847f103a083430d89ef1f611f4e43190bd0e8221543a280451cb2396c28b842307aa42c422a90b50a6206642998501127225fc9468817103a200c30d83d313de10d43e98fb08a670c1418e90ab1f62165492a44558c42202c947881c88731884405928f1031017e02f8419117639a41ea800888331dbc30c86170d761af4733840b08320a441e9835307aa11aa02fd2290ede48e485290eb1cfa39fc81c8045081639bc16082912ac61ce44a28f45064a0d4c1af805f2216440c866911107b6148c0a38743017a16b4889810d28b2202a1dfc4c71c7638e4834907120d6102c3b79101077e219c91c907a802b2c1406c8e65098e005471d8e3920d241ac3b792291cde409421c907b0e8a48e4433879d0cc6440466a853300fa104483c870305260d7c83e88af08a316b45b14439a452409471c8e3b0ede39bc39e83bf082210e4149807100fa3ccc331803b10ce1ce44a2907920ee148c0a3856d09d2265c4df811120fa1e6c38a87ff1002173435f88aa88730efc20890750e7a38e471d876f1cde0c941a9835f20da41f41848a11129e255450d927f08722154431953320fd10e671c8e3b0e72251483c90770ada11521dfd229204a38e471d876f1cde0b04148956322023ccc192835306be017c433906d20fa1ce41849079028e16b491a4015960a036473284c708a21dbc21c83bf13e60052429d029213a0d0484a41118b5a17aa00ac439077e48a43b7819104ae005474190a9207a3a147378945008a1cf488384d50e7244342b681111e8e018429184e913264a9c45e80b5017a43441a982f3052210d41fb89f482231dbc160807108220a4c192835302211ce62a087a2802b10e41df92290ede064400a829105263aa41fb84150042590c95389330e720bdc38a879a8e73201c0c883b70e723f04814909d0682231a39cce611cbe251470f90c6802b1ce440383bf24521dbc0c8832506b60d4c4638d951cc2397c7378945218e188400a83f710a5005672f8e610ede39bc4a290c7008a0644ab180170042017c00a8fb32c56159c2b690c902f203d2737c64f082a440270fcfb70ace15cc2b68fb3219238460bc80f89b2b3f043d483091266495c50882e7017a40d2463d029213a42543d48d94877f1dbc42a886310ce2224192835b06a6044438483f7000e558c03d83be822342a487f90d11f82044450847098322201c7089642877f064438488c7100e38441df84411f464252708c7392485231e7418e850cc5222643388630ede0a44149841500fa1f1c44486630d6b1aac35a889091131f1c35686bb11211c267388e6f0cc510e61d683b7118e22241ad835306be10e491c886307e90efe1e283bf100e0fdc7418e85220110e60c883b7214a43dc87e8439219a4444022830523b6253c92089670e11231e914876f03221cbc3a487470e8a440c88990a52072201c463832506b60d4c1af90fd219a44443d78d95817a1104175929b0789231e310804703220a4414983f700e2590c7a2896b254e266c467893309d606a4047964091131dbc444879b1cfe39f445dc76f25752226914876f076e48e444483b510c6219c1d6879d118e203c19283531176) (q (ReplayFast.packedGroup 6 0x18cc695866d17a6068c0ab80ff163a2a5454894090d9227ac39f890312fa034c0a98a31010e022c04181f903f650824becbd300d62dac58e86331a5650244f1894b0346037c1078471269918ce0ab80ff10222f4c0358b6b163a25f46968633025e37cc97089e513d6347c4d292d3120630a483b815501be349a6f9c5e90bce41d2319c06b16d634b44088bd3163a34a49da8e3b25c227949698633033a37cc693907da4d241f26f9c06b16d62f4c97089eb1206278c4d589e11362037c2ab88372a5637cc0a984df0a06348c040867d0a9518ce0358b6b17a64ed497089e525a626944f189ab13c226c4694881120ee349c41b8df309be348c33e8632a0ef20440358b6b24d21b6c83b497d92fa347c5e990b788f2329a4bec8111b9a24640ce84df0daa19ec0ab80ff17a62c744be820f12421c1c47f8d29025e347c61481550baa1bea4bec97d163940d62ef937482af204481a907b02ad42d69c88d28a0f72c7470c8d111a3e373448c819d09be1b5433d907b123e1c1c9698d2900d62dac37d85f320fb4ea4691507b97a611d448c819d01a6083a2f2c06b16d6140c2868d230cee1792383c921135e247c4d2806b16d62f4c41b8d2724d2348c33b808b0bbe1c1a41bc6d301be481a0abd0350db240d46958d1f10222c7483d8d330d0a1bec2ea8bd300d62dac0d1907d1a6a42d4691808b19520764b168d11122e349c47f85ef1a5220dc0da93830962338c0838156a16b1a1437d8bd300d62dac8fb85f31a4e34a42ab907f215f4cc4688507f8dca1b4430681fd150e21bca12507d80d62dac5e98843271a21a46888ca901160224691879718d541ee81a8d2b1a3e01ac5b5866d17a6068c3688811163a387c68881fd150e11d465488b5123e02040458d35138e348c43a86310d0647dc44884df0df6349c3e395250baa510c9c95079811632a281ad0351a562c746968fa320f234445e9806b16d61b3433986f313ca4b4c1278df7036a4c4a83ccbd300d62dac0d1867303fa034c5185035a06a347a83bcd23011632fc9cc50759a4e49a4691503d8dba1b1281acd2d163a3e8c5e9806b16d61b3433986f313ca4b4c4d289e31296093c81a8d11040a08e425a8900a06b20445e9806b16d607f423a922f0c5a067469392690db644b4691502b904e39927e0c24512c901ae68f806b1a6a22d48154fa39f4617a46914973872e25ca7d2c4df033a212a7d1c5e7276a4804693497d81a62f4a351c19d16b501ae68f806b1f4634b2173c6ad0cc501ae03581bf8482302a035cfa51a5a01ac8188b1c80d73e94696868700d6175406dc6d90df501ae5e98d1f206a344423a8c2d03923e94696868703ee01ac06d8ce324c2349c36980df042a40fc48d8d291eee1fec11180ff282a173a06dcbd303ee3e2c06f903c80d72f4c68f8c2d03ee01ac7c580d381ba329a035cbd31a3e40d46888475185a07247d28d2d03ee227454a8a911f82036c06e80df01a6349c2fc85ef1a4634a428281052be2580448d8929125a25dc4db85b9274a1eb43518693089e113491782e70322253c4aa88c5130602140df897d00d53f066538d1f206a344461681c91f820e645e9847503ee1b44838c991042941ae4c384d2a06b2f4c6168d1f1f4a34b434381f715262a5c81a8b1d0db21bec2ea8ca701ba3e2c6718fbd89661f4e24087d29f173ef47c5952ea07f07dc06f85db27c140f637d86d71a4d40e68fb8d26a06b3e946969031848a302a815c42f1a6540969d693c29f8306bc6954fbd8926446249fc4d3127e02ca480c8b71a691dae4b288b51a6515963de85648d6f24044c64511a07e1f6a279c8b91a3d13c627986b70d7a17ec5498a970a222daca6f80a30d1634b47de8c2d0402080c9b08971013610ac2a884f10ed610bc3cd4511952e2a4c7e08d2b09e617ec0d1866d0a2234b47de8c2d04064d847a245118cda068c36886b315262a5c9128683185a347c0dc9025117e0264288926b0a9540963688d11039211d4b014fbd952e2a4c7e08fbd1a553f0627986c10d6617ec23e9599032e03bcaba930a9f7b3ef40d18fa516d53ef60fa8fa516d63ede7db8d1e9f77488448f4fb78cce22e445b8d331a6a3cd424186289f4b347c7d1c42f1ecf22e469944f38d821acc2fd84f31f453d165e986cd040a344410182010d821af40fa86b30dde2a4c3408d291ece1bcc2ea85d91a4e3d1448f89c71a3e22e445b8d331a6a1a24aff88431a56198c318897109be3e8e078859a9e8b3d141094f67840a34445e989e312963d1e9178d1e9e8b11dc6534f3f8d121542799c58b290d3c9e39a960c9427081444084b508d5195e93e9257245a1c2c50945378cae192c32f865128820b4c29b879c9dd70b443ce4e85a31245a419e90608f0b0a04a7d87849d0746442928f669cff00f47934e71896a3cd2734c4bd025e22c435f86c30ba6197c11e4e678bc65022732d36303d224622ddc92d136e24ac3738505021252242dd4e6180ee0da41474e5ba4761ee495682f89c77181493486069c3f12049654d95891e122468944558f521152674c25f04ba11ba670c8390382126c33a810503fe089ea398226997b341c1c98b44985357bc6714c1f945e32d460ecc7d072e2caa41ac835183e30a42438c1c983f12142468c1e83931224ab241c78dda0722039c1c700e520d62448834970b) (ReplayFast.packedGroup 6 0x24343448f668133347c48084e31a46271c6cf881117a61b340358b6b0ce618c426f84f113c6252c4f089b101321cfc1e58d270bb2139c91e8641036e06ec9d985b5017617921e5c87517a61b345498a970dbe224444a87d90fae11c497882130c2207f41e58c2c89e321d42d28bd30d9a01ac5b58a93152e4b842ea85d91a4e1b7c44888950fb21f5c23892f1115222ac2419603185a3b9c4008d1f0a1e254445c85490d1234ca04ccbd3010615542ab8d270dbe17ec278859b01e203bc3138d350dda21d436286470ca218642a580992301189e45b8d1e8aef128440144e397a61b340358b6b0bba4b844f1894b09c61a941098ca708f2347a271c06b16d62f4c2ee92e113c6252c4f089b10a0a1b3433989c70c62138c6cf873f1c0e53742bb80bb0bca06dc91e40bb816e02ec06945e58fba18345e986cd0dc2020c09e806b16d62a5454888c511e6179431389d5100a204c4e78d3303ee4f0c08587e71a69189e36686e10f561f844e781f70215179633986e10fca1d8408581b9120915de03081bb03b513be4e189b12791049e421938a81072c7409385d501064c7c6968fa30bd2179c9da8d231a4e156c28684ef0cfa1b6c2a5859b24224f72041c127163a34ac2bb8d2d0bce349c36f85e51a6642bc0358b6b0cda020c5e986d10346189c4e589251e8d17962bb84f389e634b22bbc06b16d619b40418bd30da2068c31389cb124a2c745078c2d024e175470e86d91a661bec68f88b50c9a2a1c69a83cba71a34420fdc6d12b95049e1e58d33163a2f4c0fd8d27024e020c0358b6b0aee1794695866d28fa07f44938d108bcb049c1e58d33105a41ea2bbc68500d62dac5e9819d034634ac36a882d24e10f2e58e8bd300d62dac1e5808b1a4615dc0ce81a30b2634aa2bbcbd31a3e42dc58e806b16d60f2c0458d230cf22f4c0fd8d2701be1b4c0938083041e247c4e395cb1a564c7c2f9883321690f2e68f806b16d619e45e981fb1a4e1b4c093808307960764489894b242a48bcae585599a22386469543cb80d62dac5e9819d034656c469541fb824e01ac5b58b1d23ee348c04581fb1a5619ec7218d290796055c0ec43cb80d62dac6918505163a022c33b8127122e269c29584df043f20cc6e641fb963a01ac5b5812723ee348c045867701062f4c36881a3138a572a0fcc1a30cda51f20abc19d2b61049e041806b16d62f4c69686cd0ce64b844f192152b9634ac0938d270db627944d28b1d03f249a40ab8d23033a4e9a0fcc08300d62dac5e98d2d0d9a19cc97089e3242a572c4198d2a82af020c0358b6b17a634b4366867325c2278c90a95cb1a56049c69389e525a641f458e4127810601ac5b58bd31a5a1b3433992e113c64854ae58d2b1066049a095c4b12705049e58e8bd301be159c696808300d62dac0938d230c12022c80e937f1f29049e041806b16d62f4c366867325c2278c90a95cb1a562c7433e86dd24e23e9492d408397a601ac5b58b1d1022020c61681b903ee049c095808b1a46055c69686cd25c227844f18f771296087c09f80d3042234ac0ce867d28e9055e58e806b16d604ac0458d230102049c0418c2d102240e45e981f700d62dac06f81571a56068c3368a3301a6137c48d95252ba634a20abcbd301be1b4c0fb806b16d606e46e6891909be06744258b5b12522484383821f135e34a407f85770aaa47f2095c12717a6020c61681f700d62dac0dc8811163a04ac69581571a4e1b4c06f81f91b9a246426f819d10962d6c49489a312262484383821f03b626bc69480ff0cee15dc2f28d230aaa47ea0fccbd302ae349c3698127010630b40358b6b03721c146964157963a020c6168127025634ac0358b6b037220445e992691a4619dc0ab81db033a246483b8d2d134a51720abcb1d010630b4093812b1a5620449348bd303ee01ac5b581b912224b4c7bb89e527e6087c9708d2901fe040c69691ff0bde338c48c85150796000a095cbd303ee01ac5b581b90da2068c33681db1222244c9698f77129648544f293f301a62d6c31892e11a52034469384df1a5a156c36b85ef0b35049e5e98083185a07dc0358b6b0372204458e8127025634ac0d1866d03b624444898f771296087c0a180d282572c7440885d51be64c7c696412797a607dc0358b6b0372022c0a681471a46087c494894b01a634ac6f992691a5a349c351891881a71b440d1821081072c740358b6b0106034c040808b011231ac69185d5024e4d2469641279a4617549da850d024e13cc69941278f2e3cfa069cd1f00d62dac3198d2b17a6034c6548d1081a7020c5e9806b16d618cc69581a302ae2c740698d2d049e179c9da8d27024e04ac2ad8e010c3238e46da804d2301034e4088e1e810718cc69580d31a5a020c68f881103f2387c68841f997a601ac6548b6a8107347c58e806b16d6022c69180830102034c69686331a5619b45e981a30da2055c07f8a95152207ec0fc88f911f623f44d8921525a618c40a984df0e7e19040db9525284634a49ab821083f701ac5b5808b1a46020c04380810cda2f4c0d186d1152a2a4448d891f13624b4c4e381530c6219040db81fa83f3034c696815701fe07e20fdc4df0e7e549469485b50aae1564a1041f9963a01ac5b5808b1a462f4c0fc80df207107e658e95db02a9054e0358b6b26262f4a069c06b16d6)))) (q (q (ReplayFast.packedGroup 6 0x135412a84e9132649f445e922d03220f5487445b7a7ba40a22b5c09104c20c3c7d7819f006a00f40238f3720d205c407981eb2969067e1308091033e00f42b585b7059e3cda2dbc2c30ad70c0c84b82c91e79067e13083030122067c3af8645058602440cf875f0ad5135e70890a0833f0984181809109ae067c2db8645a12e0ac485645b78586024426b819f0ad70adc84944d785320ef439d8261061e0244916856b13f627fc4ca88e109d2159c2db84d700c2025409e8645055e03e47d7464581f23ec22dbc29904c20c0c0489097215a1f84159813d2a863cf22b5c29911f9135e26b8f39055e3cda26bc2b9058a424a1dec73b29f9067e14c83bd0872098418783030122067c26b82c51f5e40a4285c04b02e24f7226bd0971f6a40bc0278b30877b0a6439d8261061e1ea4181825501220b7419e833f02aa067c3c389fb132a13a42b3856d077a1f847da817321b10ef61628faf2052012c0b8939c833f3cdc79e8f1f1e5601543d041558e76135403188fd13f227ec4ff927d0e2222f44ca88e12a2a183c0228f2709d6025c04a81bd077a20ec2b5866d033e055447c88ff1362142c2db869b09ae191247ec73b0f0d039e1308303061a02443e38b5b21aa0b0c07344398ebe149439d94fd0505039e3e3809116b623f4130830d0606435439d84a926ee43d487d83e720e6011c1eb90e3100e039c28b885b0871039e42d8807008e188439d80e71032149450f8f41119e05c40d481d70161039e02380e684c302443e3909504c2145c58e90c716d623f48618319217e0b0c4cc83e720d92dae04883e12129266602389989017011c4054b1d8122425492282c316d50986048909517a60b0c04890950f8e098486584a916390986048909507ce098479d8091212a49148638525007a1f1c8368b1d13334914863873b26ee4344310880b13324a3440d880707ae43025e9c09116d64252130c091212a09845b5d0bf06320f848614b3182b64f72130c091212a013c3e382c504c22c761f088fc84c305c41304091862a0c2419090bf1f66024479d8a9582e255da037c06f03ce02a2548c29f0ebe019ca7f4a37804203ca3e6c04b04c359240794091862a0c2485f87c704c2024458e83211f661f3416883b5146e05e429190c8946f00ec39e83b5075a04f40af8179146e40b4864829d008a15b4855899706be26fc08890ce946f04f40af8179205a432403094e300891f363e38a9104c2024458e8525055600ec39e8a370ace13a44cd8a0913fe1e1c38587cc946f1f1c548826101222c74292808106120c847d98315217e03e40bc90c90a9a15b46ba40918f8e28dc18a830916d602440eb90bf17a62a541f28b312c8224cc49c92a7251a0f5486081912c860fdca9a885508660b4442d8a90985306447444bd38f8e0f8c51b4b6b87c62daa048c30906423ecc18a90bf0e7a015c01d809104d92dae155829d002a432a048c93b11c22dac048813d00ae03e49ee858b205a051c8644b6b80c240b43d0c0bf0f412c7658e909e91fb23f47dc8fb3061a3efa5add095214a0c3484d4b31a1a20c248894b1da2060c248634a95a27e41b2549c36326312a468658309221d28de51b831f2b8128de866830521ed27ae3af8784938b013c6e147838e66216c3c149a39672039457b497d8ade0534598490d85a20ed2481c903212a0c74861490386160c1c84d49018586491247ec8fd219a0c2c87b48fd86460c3c861481381f21f8447d83e110251e2642d878891f723ec7d982fd1f5d23ee18983012129204e3f28317100b0c0486147e59f720bfc7d947e181f242fc7da8307212e0c2c1f090d48fa7398c17e8e528f571884023819125411dae3108047146d1d863b0831b061e42fa3b0d0cd06024372383cfb51f7e0c0c7d94705820a07dc06e839902aa23e447d931d129656422f2c2430bc91a8e99184d28c8311cc8434633810e49d2277c4ef1d6118c671186c30025189e71186c32729179608f8ed08b73093c12581c5270516d62478f928ab31b440d1848908ea243a279c489125e4ec2113c1c1107e129c11344f18a0a177c2dc44e38d764f021e6c4b111350f2e247849b1a79072643b83cc837711e41c584d28133068c31840838dba184c5ae882729b6224402d858327d501ae041819d17a601ac5b581a31a562d7469995b109e5020e68f80991a5a1b64041806b16d62f4c0dd8d35268e348c0e48c2d048656b49b19447096a34ac6938d111d62483c54341c9813234b40dd8d3515262a5c1e584830fa607221e5cbd303ee01ac5b580991a5a1b6404193471a4619dc31441bb97a601ac5b580991a5a020c0dd8c2d037207dc24b8221125224ac4a5921525a651dc6998e1d0bfe17f46918d270da63ac4917855883770264696808304861daa04ccd1f013234ac36e88b71a6a21d445c8d3302a72d7441380bb87c6225204cc06b16d62f4c04c8c2d03ee3eda04cc0991226252c05d409980d62dac04c891f02a606e461680bb9a3e2f4c366922f117222dc6888d331ce234d204cc06b16d62f4c4e380991a524c4c3758bd30d9a01ac5b586730c62137c0418a93152e06e461681210176348c7588d270dbe17c42ad85cf0b9a04742cd85990ee6194407880ef0fb232bc97186c48177020c0358b6b037230b409081b50ce617d46ff8f45047a347c45b8d35114e) (q (ReplayFast.packedGroup 6 0x3732613c4bb2c712a7e21a8a738dda1b6443a93270fc129a60fe86cd25c2037423b9154844f089c55d4a6584c236dca4c4a519a4e44cc89183011f9529169e293e4878f090c4b24227878e089c5288423148929461138a650dd2309c035422795920f1c5398a7114ca293c37481ff086a326436c87e110ea2a7c0828ac514d22b945288669044d32665308a691f8211d4368903f148529965328ad694e729941e38a4f14e62b5a54fca4329be2b12539c24112c929965328a7114e612240ff88b7193229a460d81b5038237bc2148a9e99332b242ea85dd0bc22afc64c8a4294e70f1c5274a65916e2b941e38a4f038a37ba1e3c3c714ca2b5c1e38a73037a22dc5728b5b99ba01aa539ca6714d31364a6d8ace94cb34d45328acf14cf26645304a658d0a34ac0de806a94a347dc55f43c7878e1364a6d8acf0ab22982175c5d905d50f1e5648b5b09b229cc43a94db0dda299c21a8a510fc22a1c36c86df129629a453289e3078d2d6e5388d9f1a6a29845ad8ace9b3f22dc52c8b5b09b2536c5654d3589b220b46e64d33a4364cfa696c87b0dde0814a064d2b908e34a637781d11f4d349e6938313060e45d2693cff105fa3f8a691c7b929dd31fe5a38c5f020a36623f7c4772b0d1fb63598c7e8e171fb438587ee9a2312246ab4cfb82ee03e2671c58b01e9337e1f48868946707f433b84e101be068c5194cdb9e9e0a8488b4cbf896a56b2658c827112932ae43a95be8393208c0e44ca783f6026439f958e994b1b042cc4c6b8976074423f86c319bd30b61b283b0983326a42bd4bd3943a0a0a5b5c053257206ca5b0c105044d1a86a3989050d424fca5adc49710a52cc625d92ae963b27344e1956a961704142ef850503724e7c9754a958f66549c5404a7f907229fcad94a838da6037c0fb94330d2129fe0e094728b57041c2d54a79845e04da308c1f712c508860fb861111a6088253ac5450c11287e8f881da93ff21dc95f87248d971b2c74649d78d9a07dc9e293368a5314a44da49999f762a1a4a9c03d1e4d253e41996148d471a8c9754225894a089247ec8430832501c45548f9929618b247bd15b20aa0cf48b944e38dda555427193f691bf0dd4aaa48d5997e304a35bc6b709a5230e0de92ea911349bc27a485383ee19b4b02426184c22efa41dc2912aaa213498c426184c203b23f0c02d0062082ca0647cd90223e422b5d4f319690986130856b084e32d49808caa8f531b44b0147a18da640fa2b5c42b085a15aa3c1ca79142515ae65a856b19551d768f8943c8ad732d42b586d904c23cc443a884d043a22b438687b3194e29fc541954f1c3e2d846588ccf177e1c4692391f1150d1c3644b83e511211c260fb862884c310b465a856b0856107c66c88b5177e2d846538cdb10ea08746678261248e306448984b512962a1c658469b9c3e191640889f08b6f1b8c44445ab81164ccc975456b885a4d0a26bc4d316165022220c32709a510e646a84d2878f176497042eb8d961bca16ec3930fce3292130cb61194e16d45df421d88ba07ae1f195b081cf33dc68188b9116e341c9e18d088127162c99540918e924e8200ac17903b900160738261061e0c0c18680910f8e00145ad90f112024352002c3e1002a425c7d7909f0126001485081dd8b1603e2002c093000a55dc79b41558cc6105ca3840058126015c39887a9000a16da05ec75b0f0e27e493e833f0505001604080ff017a01840a3800481271cc43d4813d02e2057c0bc8f372052428405e8061000b001485383450b5a47bc0aa810c800b3cdc814852703d6424c15b8061017a394472a8e571ca60d7c3ba955505260fdc20b840b082a104403e9099213a214c33184410cca0bac4a7895312ce230c46f88f5021a042c2d5821d05ba1c343ae83c7139a00140c8891103ba024a16ec78307ca42a20f5c75f054a1e1ca7d922c802b1ea40f583e1212e3ebc851909f05a21d2481d90a107ca0f8c1ea90a920d2005484c8063076a04f40af9029017a0cf41d682dd214e1da41b1879b213a21541fc870885bb1d942d6810d0fd605564c188f681cf098418783030122039c0aa82dd07c200f439d87a9212e3ebc85182d1207642842b68523008a264c4cb9257137e0ed41d6813d02be0c9481480bd02220bac8538363213a11041ea9098877b095405e806111790b760738261061e0c0c04881eb87c2425c7d78a951e6d05560738261061e0c0c04881550a2e149429083e1212e3ebc79b81eb059e1f320f5c17102f23d0a0aac0e704c20c0c048815507c2425a0aac0e707c205520cfc2a5087105560cf8261061e02447d7815521260b7481481eb077a135c1a28853214e142e208955489af0ef43be84df075605c40bc90a10a9a15b467d43bd8a160c941ad835f213a429c1de856d09ad0ef639d83bd09d1142e01e8f3702e203e20f5c09104c20c3c7d7815521261cec2b3850b064a0d6c1af909d214e0ef4274803d008e3cdc83481eb14e90ef63d483bd1325142e2b3826101220c3c7d7873b0f52142c0b88f37007a4414793450b833e0eaa1dec9d713ed0b760af835d075d0556130830f0f520c0c12a80910ebe15ac2858f37054a0ef421c922d05ba0cfc0aa450b8ad61d7c0488261061e3ebc0cf877d01ce1cec0b8804b0a1640a407c80f30ace52d432281eb20d1191603380bd04ee) (ReplayFast.packedGroup 6 0x3b5c25483e11be20f5c7668ecb041a1eaa06cce410c923a2c16192451da6188476d8dc10072194432a86470efa14942a780d903ae07cc5f78df113ba3b641eb90371d952fbe3098cb70d721ab40688bef1ae6166c0c083b497df03945f740d98ca2191c76d877d0a9e370476985250d72184c35680d91cbe05d40c08df11daa166c2b78d729db7192474586bb0d5a0fa44e2875107c2226270dc75f2101330639b829f19810e8619883a099831d7c3c34bd3866656aa565c7692051206e31085731981192632488110d761ab44488acb17a61924408881b0ca6191c967886929aa0b4448683ad1dd63fec76d881b17a62b2c35c86511daa172c5b185ad1c3605a472f4eeb8f661da45408eeb25ba1ff2565cacb1d9a19243a0881110361aec32986ad115222ac1ea83631d96224481083ad05320b441368ed71272216c94695349d5b10d46144bd39036191c35686fb0dfe060432488110d7622448108bd2994314947a24acb8c92204435d86ad1941192676f8649111a3b3440d8ead04c20c745658df09d5b1924810881b17a70ed41d8829905a20b3c15b83251dae37047568bd32c79192676f82610c920f947664acb82ea397a40dcec7205a206c76f888d15963b6240dcec704c20c4c18a8df11db2206c14c82a905360a9c76b8ead1b82096c3b782c12a963f7481484110701206e8108741205a09b449c928d0c2627bc76983d507c63b2c72088070c42206a816cecd06220982814c6170c2a1d149fc50218c2601240208ed313de37c280ec7b310013fee0c08e5e9fe301840a2809499f7164467d4fdd8096185430c80bf2b29192618f83051db117ae323864888cf13a423385ea8fd71d94a8095b70fd53f4e2d69501128e23d40864fcd85fe401a7e2cfc51f9a3f7c1868fee9f9b0c8c18791729f8b3fe48be830b23453f0e7e1831306360c048944fc39f863f4c17e8fea9f870c0c18a8fc49f6f0c4c18d8ea29f671c4c38a87fe9f6315c478a4fa586c205a41d84fa38cd24bea4bec52312f93e5609d824a898b12fca8984c49b6311846d84f49a012452c19091d6960f3d247f948fb91f62c1a7c9d3ed278513ae29284ea9cdf19847374f6791025752574c83515d13d1e0a896209cef12d473b4f45807a50127a1c0372a813cfe33c943c8f571cfc3d540998cda026251dc84f1475011639d80449e7b0c4c8b74f1f8e863c7a285c3750a1539fe0408e7e9e77056ca1f41fb8cda07ea405c73f10153ce60278fcc9d530afc7544dc59b8a009a066c0cd2a613cde066960698771b6c61d4f2b86d248ac38e94ee9e4f125cab04f1f809213b253eca7d205d3a360f682d69cd3234c31644c989920a5c03d9296948b1b345224e5788f2561a711c04b27b937ce64082609bdf012c061817301e536de1bb94f6982b0c5418d8fae963b0c4c1304acb862a0982564c11f29a52b0638a8ab380320be2557d4d305e6080c11c4aab8e7a53b2552c0e101ba2fca551caa3062a0c847ec8ffb06963e6a551caa322c246bc1a5905895470c4c7ee833320412a5e54b8aa515460982552d11522760d2c8214aa386363f0c1998fd4952f44e488d8331208d2a3e1b8950894fb534c85f4a73a162435419990f894b3478433092a892e31fec73449158ff6071425e812f1cd208f432e935e8e4f4d84019897100fd088e0848493044519f6335860d0dc6141458e413b8db200c638080db0d0e091a016c64d2631009e6f7867d26722a5c5308def09022aec6f980311bde19f45398e5503ea1a447bb8985091e226c2698839038224ac96b84070db221ec3938719112e009c225864d04c21f6c06d83990bfa290a013c03104362b24393802d0e42009c09d8a8b100204241999064913711e4130467d957636dc6f9403180622aac72b867d113629c46f98ab3095a29645258e8d1596068c26e86151c022b0433c8a8f287a244c4a58a7d08f2305244dce2314e11cae330938c8cfb29c43778df310aa0714551889b0cfa1a1c48a872a8cfb226c72b8df30cfa2aca44dca711546395c25a889b15ad2a8e5388e5700622a943438241128600c45578df3116a2a8a768c839037a2732317d25b07e618ba746c6dd1a5916e62dc945e9d1312d4102844b0cc211fa72bcdf311722aea72ac6e909ba185436c946c9be737bc6f9892715c1394623c87049c77129c41f953f27cd38e600290dc9c471b646964df39be62b5a703c6d7048648726f9cae11c0e00c46f98aaa9c0f2b9445b8aba9be71c9c39088432786112c4004def80622aaa6ebc843089534d636f93309a571b349194d298d16136426d85490a96029c6eb4ad985b62a7e13c838922ad299e8c391790622449233ec8b515b1089e11f81c51a5500c669a80311576089c33e8abf14c2185426d868314ce2a7c52781c71b6d2a7e2ac88b514e22b944278d2894cf01ac45a8ae5153e293c0de8a668cfb2b3c018867d1b87136436e883324b534d61138ae09a5712f4a2740318062089c562cabb157f2b84539c8b915ad00c61138abb1b86514421a8abf15c229cc53081fd08ea19d400f8031149e087c56781b30da2068c69a8625195234ac56285230a4a290c2fe9090843f136410f4dc3844e2aec5708db7916a2b926cfc243288d34d636984e10c4934ae045891c9a4f1b4c9c94c998d0e0914973477984861de2609cc1307e6))) (q (ReplayFast.packedGroup 6 0x36412e82992a960bc401980510f720a541fb836907423a847098ea3016e1cc41ea83c2886f01a423d83a105da0a6413387ab01b210dc2658ea70ac60a342088e99066e2eda2b1c6bd0d76194c32a8e612a920d9c4588e99047a1c3a265c03f05320aa41ea83e51de2158c78c8191126624ec95388eb2c864b341fb8e611c5910de034847b07420bb401f829904ce1eac06c86bd0d76194c32a8437055239e41ea83e503da3bc42b18f190322201c49989390e824a9c9468c292c8610d41fb8e612a9210cc1b3885511623c1c11e8819186212740d18b80886f11ec14c8ea71ca610dc14684111d320cdc64f443783da1af432a86ad1cc255242198367047a091c124817d26e10e8603482ed04ce1eac06c8ed507421dbc40d820d08f600fc14c86bb0ca610dc7309549064a0d9c45888991c263a640a092cd09964a1a44cc6550532398435e954906ce08f4154870f1e0d206e74a82a91df910de1fb881b0816104474984371d31206e1fb82a9081610447788f07086f10dc26589f488f711ec15482a71bb111ee6dc82ad1d410e8603482ed0532099c1d0954b052211ec106881b082215aa40dc4cb1132206c7534899854e377440dc33717910e860348ed50d7a0bb414c82670f56036435d86530caa0da41b388b1047a0e8414a80710ad61c3c106847b88f63a52387cbb91786129c5d1456b9d320a9c6e543a18f5603641b4836704ce194c35d88b100d20bb421183a1062e08342b543a19d2a0e8423dc2a71b8d0e8614c86131d2a389418982a9016e050477e94d91df61d0ca05406985da0a643d580d904ba034435c86130d5a0e8423d889900d2239cb1f92450eaa16841f08eff1e063bec18d881a80d31eac06c83a108f60a641f480691bb6377c18d924517de373a034c89907d21eac06c83a108f60bb414c82ad07c200fc0688eff1e063bf41eb83bf0e1e3bb47128efb04ae064405b806109aa188445e899300d122663d580d907422262473c6150c32013c636489988f60fa435686bb08e22262387c6b90c261ab49dd92590a72167a23dc25d0c2e18543dc87510e590e8617682990c261dbc1d082ad07d20f8478c8efd062e08349228bbb0c423c4a1d0c2ed05320e846a18317041a0fa46ef8613248a2eec3108dce87430a64389955885db0a643d580d907420bb4389876f1c9a0ab4aac8db285db1eac06c83a104ce0a6412e86bb0c2e185435682ed1b660ab472683e907c21d2c39687b911310bb612e80d10d7a1aec35c86150c32194c32a86ad009e37c4038803306d20d9c176963f116208f472392450ea2393c38785a1063632b460b84a3198d0e8614c825d0c2e18543098ed31c7a0c4c15482a71c9a36cc1df876f29b2382c72580b702821d0c280893b11d603ac387832f8f724d02133c7ab01b20cbc23d8e3d04ce0a6414d82a71c7e36cc3ba836b2a95099e3d580d9065e3b4c23d8e3d0626259c7058267126a25741d088e71c7d259e3d58c0501b111ee3d580d9180a11ea476c29b1b8111ee6b9847a91d30a8c70d43a182820e8223dc32f0f56036423d88e7163a3a1a473c77506d6505c2d180212af911ee1978ed30f56036412e80d10d72184c356847b05360a841518e951d4236e41f28acb29b23aac7db88e71d4511ee3df825d08f623a458e8e9491d3034435c86170c2a184c35683e5163a3aac750876915961cb47db8ea30e92239e2d0881b1d3911ee3af847b07aa0f944738e131c4238d41898267032224cc9538cb51852590c21a848522e20dbc71448e79d9a1d7c8408941126a494479e8e931d5606446148c9b086a3a641b7917088f73a54712831304ce2874840432f8f5603643df825d12ce0f5c1f483e1065e0dbc23d8d731dda3c0c7228efd1d6a0a8c3af8c051c4a42044a09251185210d48b8447b8562142a197c3e107d20f5c3d580d904ba1efc4b386bd0d76194c32a8469151e3b5c20e8eaf062e0cbc75c8e3f1d66385c265803f041a10dc4c092cc865f0c5c35d86bd08d211ec19788e688f738a478388ed054654dc70d432f841a0cbc710843707f22f3a197c32f0996083401f8317259a23a4475897f12c211ec51e843705463bc2757ceed1e06391477e8ef71c4a3abc75a4ed786d645c2757c19119370fe41518e1b24a6590a4b3c6170c2a1da43a5872c91cf382c4738e4c91db3bdc7238c9b1c51239e0a08eae8e1f393c2b98e4a87873b4c71e8e131d463a4c74e8141032215cc07588e711da259c93f83c30e1e1f4276ac313062e3a522b1c5630a021d0478c4ed3808200fc71e4ecd8e6e1ccc7554ecb8ade3ec2763c7b3299d3a2e1f083e51d263bd43a085009303260423d4e5f8eea0dd414b4e418c2e18549fd4df18566552a4aac22f049119263d786490eb625544c187e89bcf1aeca944dc185463a826a1c3e11b8d2fbe06886ad09be1ae42d086131bb6206c6d947ab86020982324c32d1bcd03663248e8b07c20362236d5d70f0d03663248e8b07ce03643248e8b0d761ab4a7a40d99c82036476686491d161af435d861313ba27bc76983d707d20b241658ecb08da3b7c6e08ed717de1eac310852508c6350a4fad28b13e9036606c8ec71d9a37c46b9c31704c132de164924497df184c32886470a9e15442c593ba81b3192474583e91dbe036432483e71d1503663248e8b1c820b0c9228ed301b2) (q (ReplayFast.packedGroup 6 0x134451e8c15214a0c4c7df4a3da12e56f47da48cb9f86232a515c2f329a62826065823493eb1b7431a49e980aa4f724efc7b32405232e46589df06422cca4efcfc706123f7a4e0c029003603ca4dec9e325b5266eac6920905d526460ff8ccd27611b2627085e30d9126061c38151028a3e7a4bfc7f9109a415a016c02d25cd25b60dc86731489189e3138db704750e7e1cf954a8e3f1c7c96049678d7e22942e949619cd24f9a4aec68b258524f62e585cd0fba03fc4de88a292771b4c49b49398346483498948ed8d821acc07885f10242166c028818491d703744b948e7910211ba467c39518cd232e7e1913922fa0c1c7fc489981be1b4c83848359322395a415cd95185e121461c476185ee3cdc17a82090d891c1e3b08706893f20d4574849f09321294619449f893e30aa40dc81b1056448c1878fca90570c841848fe29037403c8a78307231d032632980c89033074425b8128901f373495289188fa3483c75847ab8cee26949699380826b031c09a479b860e0c2c74a47858e2655fa39ec56f1ae91c3e40f880e8c3f00dca65461d8c16340a119c66300eb01d411946158e960b1c3cd460b99ee22e468345b18dbe166a2d7c6890a9515ae44b86df01e9158e013880128c21ff201cc0630506149c01c83c08a372e5428d86670cda2e6208dc87d10fe3dc408d437d84b609741be4533a7ba005ca31450188522c6a13fc27f1eb513b6155909a89973eec69544c9860e32d224dc67f093620ac434449b8e921d1c92d447b803602b2229c6cd145511163a883a288870e7c264443780ce1d7c198878484ff09fc8b443fd838a090411b43fba68e091a1e1c33d068a45b21d1c63704c10e863a89464873b286c13042f192ea2612176c1d104790a2e7b682a5234109fe155911684cf074408f823c84af17bc2ad938724f1069e27d8ac109f1043e1b494d2816b07b4058403f84c203ac769803f04ce1eac06c825d01a21aec35c86170c2a184c32986ad06263edc76a8e3d1d4e1ee405a8745034e3a7408787930fb61204446859b115215f475592cf018e18842fe8e1302822cf20d3c32f0ede3a1c30994d91b72052c5e980631282251c92888e1012a145c02f83d500320f94749857d1d5a3aaa087c613111a44bc75540b58f5603640758fb704ce0c4c71e8ed5007e02d40878e9d1d42184c3298647111a3aac4348c8c821f1ee4753825d0d7a1aec35c86170c2a184c32886530caa1d3c396877b1e56174c7098339021e0a341b388b11d3208f40d385ad1d3e162494c8019090215f20d3cc691912129c607410f9e56384c30989e918ca570c2d685891d3d02d618980eb1d421eac06c8fb70f7238f476a8ed3007e099c12e86170c2a1944329810f1d26107c1f28eab1d9a02d43a7872d0ef60a2c240926c816b064412b8e9d0c42069c4b58c29086a02d493641a79336233caee84ec816b3a7426a8ea70afa02d40638e13034e3a1ca8080672941069e74e86131d421af435d86510ca6195432382bd06ce36e42a788b11d3208f42928c311a72312a087c6170c32114c20f83d281d70f8435d86ad2a8900fe01f826080d3218c44a403f862e0c6c01f8fb707c23bfa01fc317007e0a8414d82990f56036430980691da638f44768db91daa0f541f28e931d56536474e82f12c5501a6a528d42807f01a401f8261062e0f8475a403f80d238fc01f82671d860a643d580d90c263a1c18982a9054e3afc6de94d91d7a1d0c280893d24fe03ac76087b90e8a14cc7438e3f007e1d0c280893b133613a494485171d8a218c3d140eb8f4e49ea034c29904ce1eac06c861305da00fc03483a1021e0efc3b7832f1f6e069c153827f058253641fb839d13be0e8c49d8e331e2e23ac05b81410ae603aa1cecf1507aa0f943a18ef3073a3c6a1d1c61329b21cf44ef87a7127a49fc3e885731d963c4421085451ba239ca13fcddd1bb61cf44ef87a704fd069e3b7832f1f6e0a641df803f0c263a9c70981410672069c504893b12c225ac75187a707460f0c74e94d907aa0f947458eab032230a4b218435090a0fdc2b5836714450f0e178873b0fa10cbe12e86170c2a0cba0d3c141016e00fc12e86170c2a23ac4cd81a71d3a0bc494480eb1d563edc3a687b90e590bc62b385731d461ee417141a791ea23ac19c8141016e097430b86150c2653643a48db90e5a01843dc810d1f6e16b40758e9f0ace069a087c3a100d20bb414c82670f56036423d810f06263edc1cb8f2b1d4e3a8470983d507ca3a4c7558ecd0322201c178964312d625b44cd89c111960fec74e874f07850bc640386510d72174c7098dad1d4e01c414c86bd0d76194c32a83f72a920a541b3871311623a6411e82f1185225ac4b6899b1382232c1e18e9d07f7202c310878110310f0e309805109fe570c28b853b0ace044474f42f187f60ff430586130936110c222849d18ae314c30e861f0b5e16c4a1d410f80d211ec03883a105da00fc14c82670f56036412e86bd0c2e185432a84372a960a54192836906ce0fdc11e82f10e5a1cbc1e18ea71c263a6405b814107aa0f942108e931d560644b21896b12da4a9c47a898312b60e8c729824702fa3a7c2d6810f092e1c2a1e1c2a90a0224cc1ea83e5254e3bc4aad8f1885e30a6421b83a105da1eac06c82f101da132a178c06908f6185430c80710f56) (ReplayFast.packedGroup 6 0x4b4c6768989091a292a536c7cf00d52926090929089df3144277842314922d54535cf350906210c33681a300d62b34611943d25a62624525c1bb04c1292612486d11e6a4f0c24188530eb2199c5c5806b0dbe478c0e08929148a252c2ea9331097e2dcc1b183792af611623accf350906214c9e188750492210c3688a4b14922e245b486df23c624a44a588292662327444a84bf16e21f641b1836f08b209847b880d10e1e0f7447d46418da219b45368a6b14de29c46278c3718462a1c0fe84751236247c4b18975138e204464e82610c820724438887323ce1d646534e158bfa49826d1c1b903ee068c3688fbb042513be2778b5509de1e44628ce1d0bfe26d23c8cf3527862e5c333879118a2108c25f4c51890612e43fd806b171e07042ec8a448f23199c5278a4d2786210c99c8dd700d62d944eb85d90bc620a42408e15171e2e1c44993ed0d125352277d3c30fba3cd424181a310a6109c70e85ff0bee31342778c50884f3cd42418853108631645668c230f2212fc61b8427150e11d4608894b071e41aa3c8c1a30d9231343448a7114da4f0c43a8843267201ac0de89f1247a20442ec886918a21e444a887970fe22082566c44b09722b32580cbb712512b3e98a842d16b12b3661b8a518e2201aa4ddc4b91e6926d636c93c310ea20a435a8891085a3e224c7c0df20e11a463718679288a177c2828911136251ec7684277837a124458041bf84ee35ac6d186911c9e26d40df898e936b340462a8d6b03ee1a1c06d86d90baa4bfc59e8dc11f151a466d18d6b131e09dc7278691037e3152348ce4f1b4635ac13b8691131f22d46d246919ad62b3c56686d9202e4bfc0358b3d0d223ef46a5469188ea13cc1cc82608b73041c278412b838a04aa22cc1fd08ea0852220c4b50b7109de6b58e4f159a2b3c6d18277116a369443a84591b4621d4009806b10722e4c0de937b1a9607f423a84850d2234042208b3d0726134c4c3898912964b4c31694451c2e361a220cd0110ea004c0358d4b090a1b6491282431d7635e44a1802d288e364c282864f0fba361c3718cc927923de44da89bb25ae24144c7840708823972348c875002601ac6a58485159e2b3477384bd1dd24bd4326865301b621d445684750db21ba4734883112963e44448898723321d4467d84d304c20e1c528463d8c7a083a22cc4b501923a2c97a42779ad62e4c6d18e4f0db231540fb81b9116a369443a8e9300d620e4348848f12563ddc96992d7130a1164203808104ee0fec6bc8cab011e322c74e83871136134a1fdc3fb27353a7616b8e9987c25512749cda3116a369499c9301202e352c2418d0108ea02cc7bb898509a60e3c20f8c8a9d1720c474340c9840a21ec36c86e9096a3cc406491f30c9a194c4268e4326a13a1e102887b096233a436c8d2d01923d9c3ec88909cd321d436c883111221f641308e1b1b0d3986097946f23f9393e6b58da311723672726c12f2401392e225864d24c1391e2ec8d9c9833037c36985572ba6306271fc04b0a9d38d63918729100138ce8af86049c5b1afc36084689c531abc710c6bf1129386e0fe95c69c2f47dc6bc493d83fe21bc251893c9263041428285df1261384e107933502b1377eb0b93c085e30bc43204ddd8b8608f26e7c399106935d66ba842f1b9d376e35886bf0b352ba616d8ae89ba3012c05547ef83fa1fba6bacddb1aea07f436686f11b0e37745c98d951b9e01ac36f936510ea3cd49e1824909060de41b187fb105222542388c55276225b449485d5129608540688dd103122cf26edcddb1bbb108c6e74ddb9aea373c680806b1b2a098479a848327861f7416d8d6b03760e2c4c28957069e09e46ecc42d191537462f08d929b9f373c6b548cf8716233a6e7c8b91b45372e2e980269b8303741304d959b2a36926bacd751b0d36f60dc849327c918ee077863a9b730b5c1f095509b6753ac5094dad81ba083a6cac8b71ad535d636f8d6b117235ce6d193311a951cae39591e09a9b2204064c2050dde12d49c680c923e52576051895c9a87350c6a6914706463f426a6c31f064240126a1d01f22a60c748e8462fa4ba18ba69cd48f101d07ce3438241038a07ca666c58b263d331e4a6889298af04742ad8c9e98a7314c62b83110626402a62bd4c5234d314e8a6913d062e3f5a533ca6718ae0c146294c5798ae4512383c70704c132b619892b31c35327e00b802101f5326e031875f269d10de399885b086d32368c6833920a132268bd8ff706164682636d19d1fe60c2c8bb4c6986020c5c8c44c6580c615bca724c5794ce0bfc89a4c53a30e0bf48cf4c4b9862312c1828311217d312e84b82ff212930c684d90c305fa435260bc4db09ba172c0134a2784c2286e50d8a27182e0bfc18c9128982f44e4186911c944f286c513831f20252e8e16584a894072e8c13043cf879e280a60ac0c308121f0444b4c0fa7624f9c5bb4b1d81862c725f7c6cf1f451006015840097871b8c2ab81fd10de273a5ddcd4d17be07ec5ba4bb988ee30d25dbc6e31df1184623b861097473f145d18bb706023f325dbcba323160c5c7f54ba386320c6c1818fe0973300a400d80fa972b0cc48ac4b818c2640f2551cac104c12a7e41d8a9e952f2a8c54b4b33a4fa547a560c00515d22b0486e4b1d809603ea574c00521992b0617e90a4947b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x748f347d3824e0464089824f14b2355423a85c7097a3aa4539861c8e4f171c25e8113049e046452c8aa3147a09822e3c113049e046411b42ed849e08de4578661046e1b0c45641198226093c3188113023204941768a8f0b8e1fec12786ed04322a8c3938231104a4db413087d301b120960938d5508ea435486190b1064e1872393c1270ed2044c1278119024a0bb45478aa329ce1d142e185c9104a1c9c1f283d529224adc26c8add27d920961278aa30c361c9ca4889ef07451c9e326864f1049172e83990f10c4243ea176c11302321da40938727024a1fec127917115450496127872a82331da4089824f05da4f4408c85cb1001046625e87f3024e1da408c874515ba158a08cc113049e0bb409287f30e560462176c7690226093c1768801110a172e3d98aa285db044c12784bd047308e411d86c327d1046617c8aa28227049c08987a30b96048434086c1023212ec1764119822604622e5c113024e172c08f865f0edb2cc4219465f8ed2520494945cb824e044c2e58c2708650f761ee92a88b971da4093811325261c54400845798d6046609384328227049c08c8add0226048422b865f0eda1ca44b3895088af049c56e811302320484a4f845729ce21343b688af12ce22a222bc12715ba044c08c8121293e26ec0938261263232ac56088cb0cba1abc0bb85ca8227009c22b88b105960464089811f0e8a049c37681e3166248fc130847914d6223c43a9319115a194c978823124dd29ae31b861d02ba29ca458c02708ae1d1408c8a6b0f724bc4954887505ea12f44584a6b82321d1409386ed07de1ca4130847914d64c64447865325e249bc1158ea908261872535c61d0716282682a92b122e5115e22b8a6b141129b625a91f294d753ac5644a0988ae0b2c4ddc11907da1ca425e8c27024e585c13082f309a225440108297152e187222bc2cb0232289c4dd811f2696120c25a84569377046451383ed07de1ca4241845788e2049c13088cb01a2115c4a589870f7b06ec30e4729915e22b4330963687df12f41c04119824e2b7408c81210ed2049c1f78727a9ce1c5e3a2920115010fbe09387690232048432f87f10ff60fbc1f682f48cbf09cc13882cd0f3217d4900811701f6061a22bc6d114d50fbe08c8121144e11c43f887fb0ed2049c36888750026098456088cb01a205dc62b829707c60f541f2870d256e447c64e8f550d5e1acc40394ab0b9a1cb432f872f047a205c30e848314320e2c95389bb20e207f461443eda71a0f7625a8661270504663b4811904b609743948801097a047c1bd41198ed204643a287b30ac612f44004119804e1da4093871708ae2004442871510fe1ef43cc80a50e4e0fb41ee83ef056a09c49a9811904c232749b9861d071626ec0d18b9c9377409c842833d210511be25a820508dd1c9e38b84570ed22214400887f024e1c543cc80a50e4e11c430d851b04c22b0446580d102ee05744dd8483141129ae107845903462dd2504c0d1024e004c13086d10c3a0e2c83881fd1a2629c45ba49bb8da222ac32686610cba08f42a586b303ea137c44882151022546c48f4727896a08141ea88e688af12f43f9811f0e4e12f422b847f0cc23b9a393c2bf06f51c5e3b4861b0e2e22141658a268e2f1da425e87f3023e158c8f687170e961d1c7448c6b07a60afc1fa837b156606ca08cc11924261c9a2edc5db1831263e0fb893092ef3de45478a0891f30e54269482591561b0c11b47cf85ea0e720f2ccd110861a343e786d91c3a259445486ed204a3dc435a88910c2e10c40f285411f111f3ea6a86d9104a22423c8c7fb004e3dc23acd2bd278119061c98c2289df12142468cec89c74ce403544438d6608d2093c42f024d10e60bf859c824f13bc093864115d61d64abc8b650872091c5aa921d26b207dc08184930dae1754a8c80df171510e632087592af22bac73887cf16e601ac24284e308862e2c36b921d045e08b421c44438f9e01ac7388b73090a11d40fe86d1131d10e6abc806b16e612142718b6515d61a1442186ed1c8647dc5c78b87020e10e43ee88a90d76110c2168b6507662d6413c90488873041c24284750871138e0358b650d0a10b41d98b5909c645723acc64115d6375c4dd8b7300d607f423a848526ca091c5aa921d26121b5c49488f9171513c636c93c310ea20a44da889123ee481454a4439887213c2320c6850c82091c4a14641834619b473893650f9e01ac0de943d150a2664969881119da2c844c4848d2bd6134c2388f90824f13bc09386410f22108c3ac866716ca2d540358aeb1e6a1b2c25f8d3517151e46320812709de26ec3ac8b5500d62bac9e1848f0ff64f6c5c7475996a61e443ac4641824e25da213c7ef04c1049e2778acd024e4ce4213855910a6124c676442789de29b40939339159a30dc6118875084e121c320412794da29bc093848310a629aa566ca6d1bae26ec537c06b0b6a06f44cc8c3694db068c336824f10864e349b2863114de01aa277c4ef078e13bc5368977959a21d4009806b26ca2d94421938d16e611d4567894b12ee20a45b28f35090611d443a8a4f149a210c13095bb1c360b6c5c58449193a0edc3ec870f1f26479c5c7895110d21a2426b85dd170d2b3e4c38ace96d31a244344acd972e29b6421938d26ca29b4538c1a30cda29be0de943d1332) (ReplayFast.packedGroup 6 0x28f49df8d268ab325c436c92ff116225c40c984570bca0bb62ac899905da2e722acc193022635645d0855918c1115e0c984569163064c535887b12e21b642408e1f112e20443e381cb173a1a1c1e692ff01b631745a285d5116236342ed80df1b2e4d9c2f98d7e9163226c45841cb832613340e58c5d095a01aa535c193022636aa51ec6e3279d27f635992d89377125424b8c249333122c24b8c3892f707dc0fe8c3883971c440e549718226064c96744cd834613323e8c0df08091eb63d68d15090e339a3d6c48d090a33c23b3c4910916343a288c3211f7110163e8820e83971b94336860d13e206f4923883f0922072c488891325a6273426a873f12de28d490a9619080a1d9c201427b90c6224a0c9c42f032609ec4938e1d12ca1a14211897100d509ee089819304f60f1c9938423124e1eb4035427ba64e2e7c211892700d61c446ab4193822614444bd88b7085e2e5c5688ad5022614444bd86a9092a20fc92389f1037a1c44488891325a6072c4b78a35242a1cfcb0c840304f6064a412c4d3130e252c412497b92f6317c249842f18be214c5cf497b885e36a45cf86a9248e06f438892d3247a355c4f293310d5e1b7c6c7963108fe17645a38d810d023662288c5110226342445b8d0292ef1b7c9ea49678fa60982288c5111c3a25943428423124e01ac4b3842f12e3044c4b4824712e238542fb81fd10de1c445c58b8f16aa2c0460749678a22108c035892702264c9c1e389670f5b1eb44b8847504c207f424886d11b9d25c6248883f0dca18345b98aa7155219b492389f1037a244448992d3039625bc51a89cd242a1cfc20196190ecf1d9c0c947ad95d61c445904511822610bc28887ad0d5125a65cf8c5f0ab2355a3d6c7ad116e124462c8853172d1eb65cf85b518bd1446368851112ce22dc5cb8d4f03461eb24b3c6d1173e068c6ab87ada45e1eb448f451190521204093820509624cc4449864f0cc21b7ca6a8510926f068c9238915a3e2234a266c853099a07dc3688213123e4b4c91848fb8922122c58c486d8dbe498a3d6d2d3248e1aa6211806a83b7076c0a680d284af1b5c12b43c58bde4d720c9c8070cda1b94368860d194e205c4368a1911464a9c3d683c503261aa2469c89b104b36b413044c7896e131a305c83f0dca4f9c0e0813888ff06f49404127840a12c423f41138226108403581270c16044c605824111361a1c41288b118ba2a0c6c648b181b617547218c5d1057365c3828cd8904b044c6058245024e2d123e9c1f723c6234c72b47cd81ba1f3407c83b11fdd1f3643a86d9112e036c721859104c2009c06e8fef076212ccad48f668e4f478c247892e8c6309044fe460b80d6049c089860b04c211e43938c5d1056478c7bb898511f218c23dec8310fb232723b6c6df10ea52f444b88950fae52dc381472780d6098423c8727024e182c3b691e3091e1e0e7bb89850f791db60938c5c89af176426b47279102182c09386d109662afc0358c5d15ba47cc97a8937091e1204a5b8f591e191a6e4408f67090252f232fc5e701be31ba318c42b1929182e3188113024e1b44130869b0b8e104c3058cbd0cbe07f423c86d1106a2d1232fc1271aa9182e08981271aaa0984305838b0cbd1a6e13084791a5e34142e3848d071635440fe865f106a2d0232fc26105b6171c0e2823f145642fc21583ac8c63049c6d38113122a089c093826108f2171c6cb8b451aaa03742f081fd18dd171e2408db28827104c689848d19dd08e66e782608227049c5ce8239024e171c32f93010906044c3d48c5c8227044c11c9017024e186c23884751f2230e4408863112d22eea32fd339047118c62ac8dbd19dd171e66e82388a37090c31843dd8b8e032211cc127173a044c28d8239024e50d441587270f520f7211cc51b0226049c34d8c2f0cbe339411c8dbd08e224a490a8f91102207ea32fc12702261a6c54d8a991f79146e093851b0cbd1c9e093847108ea344c3e689f08cbf01ac3888d548a37146c08946278dae17bc93c45c794da0d941f6451b896a22041028ce9019239547de43dd933230e2175c9e305d508e624987a88227044c0938b9d0472120c176c85318b908e69808113024e01ac5ce85b518b9044e66e812708ae08e408941cb8da24c4c4bd809882274ce40894125ac7e0bda089c4b5040a220409381131d12374c2198db9024a0bb452c816307b9049608984b5040a22040938e891ba610cc6dc811919d2049404f81cb110a21349c541cb82424e0ca2f817d15c2072a08cc4b5040a22043c14113824e044c08c8b3108ae29641ee8169049d046608c8113024e08e422b84bb03a20b443d183b30cbe0484a37868088af355403587111739104e243848519c908e6395824f046f05a41f6411988ae12f408983a9049e08dc25e81130752093c1b282388227049c08c876d08260464089824f024e39b4949874b024a10cc42784bb03a2189c20e897707aa289a209c127023231ac21941198596044c12781270c36146c08c8b3114b2171c3938d550fa6437c30e841301fe48fc856833f14f9104e86f902f08260d143b790bf052e4f4c924915e8fa755e40d18a87123e4b4ca1e806a8e4f12f44b8812f0cc208ea2e3c113049e046452c80270b8e12f439387d324da093c3768875263225441308653109223ec40992b501e6)) (q (ReplayFast.packedGroup 6 0x3944a592d313ce363491781e125c21ef43eb9269033a3d949788cab13ea432c455822b0b05111e08980bb037e12f455f8add1db90ffe3778613040a220474486dd09021b1479b8a12873702ec6d3421d8926243a0a9c6d31a6502ee0a9821d205602ea10fc48f0a7d02ee10e8153017620b448c81b11b9a1b543429363263e0fec1238e1502ee060431793eb07c637ca10ec42302a61b6405d8113043a3f0459e8c5500d6087c23a8d72843f38742ea86851506361c7218d930e0a333a10ec1531c3a175436c89650d0a02ec089821d048e0fec09e8e150bee361c62a806b172635e46c9848f0382478c33b8505125224ac4968f7712964b4c4db898503c24c344da8d73011e369423a886f08b2134c9338990843b1b1c36986ff0df632ec6c341538176044c0a941cf925e32e20a9c423039e054c10e86dd035e22dc9988558843b054c9d781ce82a721d40a9842f1e6a120c9e181cf085a315410e80ed88f203b210ecd7500d6322c5c991e312da3ddc72389851b264c543fd8d00839f108c0e78d9d0dba2d740d7824918b2533499884c307c6479487741cf90ea054c6ce41298bae4dd205dc1130176073c1cd842301064c9c1ff812909e2126c31f821d29b6137c5ae819d1c3a17543d68aad08ea18f42698447158d04a6041932707fe13c4094849b0c7d08765ae94db00b6209c10f8e1d0d0a17149958869108a08741f189588c7f226c5ae94db00b6137c0ce8827043e38742ea86850c7a4cac4348845108208741f188791eb21cb431f84d3130e212c561463f8922122c546463d8b8a3872094d32707fe020c278849b1136020c99383ff1c3a04a45bb8b6d03fa12142e2889917191716a6d8b5d104e15a62c483e3112504a60948b5d033a2092094cb5d035a536c02d83ff104e087c70e8685090615a42428a9d02522d740ce8e1d0baa57fc692826101160374709456996ba06b404194db00b60ffc413821f1c3a1a14556856902534cac4348661043a1b0c0944569a9b6137c5ae819d1c3a1754aff8d4711a6022c3d5891e89e32d1c24d84f108ea2c82278caeb11f62d740ce8b2100d6134c4c3898912964b4c917943d0da619dc59c95ff1669126e2168a2e8737108c493849b264e25941cd8f35045e13c224dc92726ca4c9c211839b9b4a2cf470e8b931a9601ac0de81fd08ea122c1cd84d3130e26244a592d30c5a4bac6c385f91af10e6e59e839b1bb1111e425898687ff4d9436a86130dde210c90e88751e6a22a4115822d0f761714362438fabce198a0e7c0bb0226073c1c788b70d522cfc2488d9d16ba06746a78475085a098463180dd0c7a134a1c7c1cf0226111a0e7c0bb0226073c1c781af07fe115c2ac43ff88ae2d740ce8d5316862e6c1ff95ff1afa022c33b849b084634c224dc47503fa1214a1e891d1222244c969869512ea252c4c4844f041e134c1808cd6871f10bc59e8d9d0d9a35d406f8d4b08b2252c4f196311725073e08980831ce2369205dc3c70175033e1219362817702ec089838f019e22dc0d78b96819f044c05d8569019e22dc8f240cf916e0e3c5ae867f0c26227437784230ece10b406784c127ee0bb41f19162819f19fc6e1842d16ba067441386dd1a9e2b4c64781fd019e2114420826111f2261c4a582171b1230ec9ea40cf885a323c569811f16ba06b4a6d805b104e1b740eb867f0c261bbc24d886907c6117444986bf0d8632bca20878b039e4d8496a8d7b297618ec0678589011e3dec1aa81868ad3044c05d844781060e3e45b8d9c81770f1c05d8113071e111c9d78083035e15665ae819d0d9a108c6ab922f123e4b4c0358b9f0ce650f2223cda10106354c0d783ff9b161b4c5ae819d245e252c4c3891f25a6246c4b784751736108c698943d090a4c8426981d9054210b46494083904e1b7430986ef040a21ec041888911210e3e05d811308ae361c79a84bb1ce24d94369806b27861f7479a8483085e36743708d011a962e4c0fe8475037a10b46458279262a0e3c4c2898d20e2255c4b789e7069e0ffc20392e1088e18fc2b489d088af21d40a9c6dd02a50bb60358d0304f2323a0c9c5cd004d02ee0898e070ace02ec0c995ff01062d740ce95ff035e108c6d486cd1aae36045cf806b245e19bc3ae40838dde081443d8082817702ec7038567036f35d46ce40bb96ba209c36f88750175064e6ba8da0822725c40898193036e326409d85d505da32f453589bb1a0e31745a2810303ee3704a8c41b7832606dc5ce41cb900650c470d41b78226064c2668c5c822725c40c98113264e072c6d5845707ee064c0db41cb92e2044c0c993271b56072c5ce40cd840a090ca238ebb0dd21b6443d92e70e02191c32785eb1bee33249db80cd02c205b4937870685db22c40c98a6b1aaa11d42ac8b4512e20bb49938c5d12f61ec46c68961102f108403547b19162064c6aa84750ab22d144b882ed264e317434380db0baa17bc41542ed9162064c17688b108ae0fdc0c98999036f355456d8adf173a41fc245886f03fa11d4543891b12ea113c3d88963089a201c48f89c7146a1b4433686250e7e1b9440b8ca7143220f495388a32c861d8c0db8906933322c422b81d1096e1564089819312e21b443068d5917422d240fe8475150e258c48d8811133241e46c149998db21a0c73091f701b6366c6c785d50aae) (q (ReplayFast.packedGroup 6 0x108411c8113039e03340fb8a43147e2d1c0358fbd10722c5c9a2842b161108e60e78421043b03340a980bb037e01ac3688966839f073c0a980bb037e03345758b470b6a138a0e7c0cd0436091c0a980bb037e21ec0fb86d9099a0fec70f883110464b9c3268a4d149e2e7c01693ed171e24c45c340cd839e1b6410e92ff04721b6410e9347017603340a981bf189a2d5466187111822107c0354239819a08e40a980bb037e30dc5aa93391c3e1914035423998be033636c821d244a3aec066823910ea004c1219447005a1f7438085d502a602ec0df86d10db2044c0358711170e2e3c5c5850509c227249de8e0484731b649128153017606fc6cf8d8f173e360427083f0819b087412180cd10ea004c65f86d9244a090ca238153017606fc5b9806b1a8a11fc6a440cd9aae033410ec6d9079a0f7c1f6821d07be0f341f6842102a602ec277847503fa08e2277c3df079a0fb49938c3687db0fb42778cdd15fd13be27783ed02a602ec0df8a5115d513be59083ed87da13bc80b81fd08ea054c05d8239837e1b440358485047113be1f6847502a602ec0df84ef2602337424186410ac22d52277c153017606fc52881fd08ea054c05d81bf0da2488c03584ef106a09821f6c3ed19ba30da1f6c153017606fc3828b7287bf1c1c5a38153017606fc1e68d57173e1c44654806b0112107c64b43cd90f61a541e684b3115a1fec01384812b523ef21eec81123d50f3634a83dd079a317a1eec69510f61b643748559096625fcad7844b115a091c326865310921fec6968e87040a0f746a683ed01b61b149e88ce911ce479c130858107be232a2acc55918be2d1c2568b9f0e0b24dc03546958d2a1b6438286870e0e08742408e1f1062098444d87cc8e0f4c9c62f47058e0e156438780c90e0a01ac49b8afe8e1f1564382806b126e2d1a383d339095a317a382cb5501922e7a34ac26107160e6458b467f848612f408f8b908cdf13cc035455d8aba4f1a221c44325ed15660a980bb037d12566708931109e01aa111c48326023bba094c223021204a4496421da5ee2bfa0a9c1af039e19bcad8819d043a156424a889b02a5156633d85590cfe1c145a3467f8cde56c40ce821d0ab2363c3698e191aae48bc49089af03fa11d448e86d50cf620cc92d84df011620dc33f94e91b31087633d8e15043a20cc9348d810cde56c40ce8695168d19be08987070cde125610e84948e0f044c3378559843a15620a9c1130cf2317c6c781f702a51c1612192e68d2b022c48a81d88cff073c6c0466f916a2e7a31fc05719c518f665e8d6e89e3011c278462f982e3832275c73509d50fc636883f08c4b1954737446f910211ba2eec8410e1d17160ad8e2284cf12dc13340998da20262022c03d008916e603b960a8127015c04945699172044a05dc855017502f615280bc89e31cfc94f449b8cf23b4223ec73715210ffe4ff889287e319b4312428988fa0fc49344115840e22fc08a828907050e6e2d6834b0fd50b76104855d25c904a64db8128839f22d408941ad8cf63852089c113017606fc0d784f1035a38641cd931f0baa1b5405d81cf106656c46e6819d09be36344258913093653a46cb83ff05b9126e05d849a8ab34d8c29fc6d50cf6184c3748875129e3dbc3ed8a8124de08ac45644f187364d8c05d84f10a7e090c5a2453f9c3202ec1ff81ad073602ecad8819d1b1a24ec62e44f187364c7c05d85fd1689126e5ce88c31afd124e25e811a835b06b4035421da63e20cc4a785891b9906b608980bb037e06b40e7c39b0daa19ec37d88332b6215a46e641b18c76061a0d6c21d095a02ec1cd81cf043a36342f281ad092606c416e8d96892702ec1ffc4751aa90b7606f839b0cf61b5437d85d510664e420d6c67b1b8612dc0e88e61035906c605d8b44835b1b5433d88332b624b540d881ad0e363dbc3618818843b08741cd936307fe091a10ec39b0daa4bfc44d81cf0176405c24d8daa839f02ec08981bf035e0e6c33d82dd039e0e6c70a8492839f226c16e81cf035e0e6c05d95b1033a12546308d910da62e8410e8d0a892b20cc6e695b103621b644a783fb27d5124e1cd86d9048e1bfa16ec0bb039e33746d541cf835e0b74249889b073619ec05d89bb073602ec62e8b9d03ee073c70a8cbc892702ec683889b01760e6c33d82dd0ef232f424a839b01762d14269898523ee390c4d8849285bb06bc16e889b09370e6c05d8d8d18ba2e7436981572c690b761cd95b105ba0e6c33d86d901762d1412186fe85bb06bc05d813d197a341c1cd86d90cf6067444d839b017636345ce80df05ba365c37d94e90baa35fc0458e12892735fc6cb84598fce16e2223c6eb10a2573a094c55702510bc60fe82f10375104e1c3959a87ff044c05d81af037d0fde26d84dd1b950e6e08980bb037e06bc1cd411b82364bd21cdc0bb259e0e6c05d83f707fe104c62e861d1aaa121c6de8f77130a292a209c0bb17390e6e1ff83f7022602ec0df839b0d9a317455f8d550dba20cc23a8489173a2b74487896d1dba06742ea84b904c2164c938806b0fa635fc3258b450bba3b246cb43ff822602ec70c81be87ef02ec9678b5b07361b343778113017606fc30983f707fe111c20986dd106621d455f861d1aaa253c5ce8add03fa11d49368673037a09841c581bb05b641c44c38989131a) (ReplayFast.packedGroup 6 0x22e445a8c0109c63022412c2ad054245a240ccb3f168a22cc5a3481582a243ca401c64b10d11fae117824c8fd33c0c77d86211c891f9e0a28f4089e71dbc43384f2865b3234196832b20c91f4e8c4832d23a51f3618a91d08f7705bc84d415580e2012c0b981548f631ec47a782ad228d1ec615482a71f011eb666d82a705363d6a3c1c16f21a91de66f78f828ecf0ccca87475d83da43da395c3671d511c9e4548777052d1c6e3ea916a8ac314942b0413186d204c2048c5170a4602448e3471182a2051482f455384ba154c3e047078e0e445a387caf717960e4c5f5470982ee43da383d15b062a45aa382c017052d1be6025817100dd1a7e3d983590d3349b443d87608d2b0d643df81248c8300dc09f864088db11b44a940498e86012414e80630a464a14a87464580c2051c08640bd8a4e02f2140c2d30ede0d4caa5400193f227ec93e8995050200042744641aa0254dc074463586f208bc79d462b806e02dca3f88dd01d116ee1ba85628b6b07b412745818bc62fc22b4c7370ebe33044fc89fb24fa24d414080011ea1158601e87350abb3fc44af862a8ab3105c331415580de02b429a854302a914a602581732ad1147ea3f895f0f0d14763a889c48a3302dc0a185210ade1cd492545118e9e4e82279c85f220113be57b8bf101162d3224cc76f161d1246025937c891b12345eb8be109222f3a246cbd917da12745e84487891a121c5e38485178912365ec8bc909322f42243c487091a2f3a271c6d9244d110e0e28442820f074459884bb1bb9040e0838cf302060424593410795fa31040838c208947405c03542fb8f724f4c95682fa891f155c247448b8916128c6888d708917311462f848b186d128e24b84a31a79133605d8d6e898f30f461f448f8dce267c49489b32ba111ae00290f688270c4c84d440da1ee144484d43ed8be2156cad1930487bf1edc9eb43ab9abe13846b142f1817603740728b24846f452c8048307231906ee6408637291e4952089d04d1f7103b66b387e719ed03360d187d08177226c2b480ed037606e406680bb022608dc43a884f04c222ac24184b90f064f92089c06b01da075c05d81bb099a06fc08980cd043609244198237129e1b7413081b903ee19e48f1848f0e4e24a449587090732252c969819d2b4a103431a8d89167e162420941bb8376044c06688b918b106ee07681d7019a044c0dd82f1098e1b0c009961c85e306ec08988b901da075c06680bb046e12f42778abf00d62b4c6a78edd09c506ee08980cd08d6044c45c80cd07da340c1308113117203b433c80cd017608dc1d581bb130a261c4c483df00d6353c4a592d3248e50f446882f11c3606fc0ce86990d3e362436e894f1066164c4fa849b0b1249b46bd8cab0a3a147c8c943ab8756121c68744ef889619840938c5889c71c440df42f1890e0bc223cd0f9067e430a235ccdd2c3906c6154909a82a7093c85840ed8ad203b2095c55b0be204740d840ed82a604ac21580ec825704ac21081528257054c095842b00d603343938c8f072a09821edc6750b7504ae0668c59022622d409542ed9eda04fc82a412b8ad20bb40a983db0256089c0668b3e8257054c176826107b6108405d81af037e1b44095839901ba11e40668d4f03fa41c4242806a82570e6406e822708f204aa1edc0cd1b5104ae3778205025612c443d848108d611a41ab8ee11fde0f6c07c8597261d0bb62b482ec88ff1ebc0318765067e11d614095b70fd10f7e30e82db1a9d0eae242848d19d50bb61308153046e0bb421580bb022603340e28479047e251451594b9075a435471c83e307ca223c58690e11956216c86d42ed846e09840a983ed0856054c21083ab019a0f7c377815301762cfc06e82ed09a2187441d8d4f191e0fc656c806a85db03346fa8fb503de4fdc1768fd887db171c11b43df87160e6458a43cda9d611aa1a8c0190ab9095e4e48529279108de06680bb259d073e11b872a82a7033408988b9172d033608988b502a602ec06681bf099a095c0a980bb0226033436c81cf25fe06fc0fb934704c22dcc5cf8a4d149e2e1c244887519560f3403581c9202e544c5b295bb14761f7416d835102122e3c2fb93ed0e0220c43de8891145a2e2c3a7817501ca138464843cd8226033436c81cf25fe095c5b9889b04c2054c05d81bf0cd618340fb86e71072478c0e084f3125224ac48295bb12961414ac68b8f2bf22e2a12bc113116a1b640e792ff04c2226c12b93471c3e20441ef83cd04ae054c05d8113019a1b640e792ff037e1b44335860d03ee1b9c41c91e3038224a4495894b242a276c482958d0c46217428c8b8287bf120444d8257019a1b640e792ff173e293452783cd0eda56ec39343cd80d64ce45cf425782a602ec0668da3037d073e08988b5039d08e640a89d484471b443698d86843b3ecc12b41cf839e03340a9821d167a08e41118853079a108457543cd819a086c09d8153167a044c335860d03ee1b9c590806b08ea20e48f181c1125224ac482894b079a2ce4ac68260879b47dc2f78b350a0a2cea11ccb47043b087411c80cd043604ec2ea88752a26405c0fb83cd04c228ec07c83b10732037472888131f1637d412386f919fe16fc0e343cd8baa03340fb85ef04c203747288f8b19fd08e606681cf043a086c0a980bb037e10844b441cf839e)))) (q (q (ReplayFast.packedGroup 6 0x52cc801445588aa195c398c3570761195e32b83b08e53133441546578cae2a5c416845506b20984394900701ba20ac44d8bea8e531c1c22a835506b20c9432b8add0532286439882cf105a1c1c14c8a6b00c62b544f5824b0e5229ea50cd06100ce286232bc45515ba1c1c14c8fab018637f41d8941f00960c941ab835514d6018c32b91d11433474c1a491ba88ab1c1c22a8ae088db0cf47f0445595ba115405f941f08da098222acadd0e0e11548318299231647443af922d1282265450c82c51f0603e42b38953238e00548e58147105928668c591d1067a019c32bca4b14322a4222ac70705862b74383829908aa018c32b87310762286614c832513d603e44288a7a8caf28648c490610cae451a22ac29915ca1d7c16783091ec611547974ae5859e3e02571c34b13d52b861618a6495bf05d48584add85a21c1a56dc16921ed2b660c090f695af05d487b4aab962602ec57746578cae24cc5554ad59f7204fc8194ad395a6400c09f905e95a705340a38f9c9533417c19e918695232f2c05d8cf691ef051c47b832506960ec40ba90f891ef039c1d4882d95ee02ec59547bb9e9e0c8479247078f761c1a195c32b11ed1c1e54c892e874f456c8b58707074e445a1a4c7a711420d2423a43a780760e9a3ddc82d0f76456c5488ad48f7720b43dd8ad315ab528c47d4ad3a342528ca564ad182de43da3ddd4a315a220b46f98eb700962b4c14d8e9515aa1eec0394ad58f761e8c2a38e95009601bcac14ad39be60e740618ad280e7217c433806f198a01ca569c04b0f0603ca568c82d15a2456c7ad8a9110492b4641694a312890a2e14582a305423e02567c6b3194925163d68945226121060318840955b2ab485846b18d62225a1a3c349068e3d246028a28959b08b41244aa986c622aa358c6b1272d20b64498829105928966c78d63116e3622416ca2515524b3c41a8875112e1abc36e86df27762b34567817f105602ec6b1882d18f92b3e1d986050ff6457c1b0934a959b0f0c5644ac783022a0a512ca25158e2a9c4498863157d2b265608bf2958f2894561c835157e2462560c0bb1ac52afe13f8a4382f6290a556d0f5054a3d02554c3b5075a05d40b88a9d12762a0a553cc7d01762ec2551c46b07692a5e6b680bb1801289654b83b3153a289441a8a9b1126218c9674a9787662a5c54ec92d1536246654c891895374f0c1b18f34925b24b454cc0bb18f92a5e13f8a9184f620d2236c0f90ace17149ee827f0612015c2364a8f84fe28962da8a4280f701ec5124a8d8eea3924149802126723de2543c74b252929ce5398f7e950742c47a0829d213527b65698ab7116e2b8a4f3d16d22960a747c2413580ee04d24c6ca4d13cd25c67b189ed1f0911b650c8971131a292c3af852508d929f6822829d209529ce8a2829d22cd29c67bf8f2502863cba537c97b22cd29ae7ad8f831f0a3cbc7bd8a518f4e22840338474931b26348e34a4f949a47144f3c5271ef90d061a089e6949b14842918f8094971cc439b9148943328648e84a43a13642c414f90f488d705d423543418682412c19d905086830d1c1a0915886133d3c7c183091ec5279e82d9163067a460a4e2d121222e0cf4822497f92fe472a483d0091fb60cfc7f0482d93b620b4483916a93770d1423cc9c51f4a11e21e1c3c3239626ec803482d93b620b415291d10ae640121a6d14b208a0d348a0427f93ce09fa514d0631f3a0c8482249b7a28246f41908ffe851f0a3c1488021145126664cc89b70642475c1a59062947b22a4b079616945f47ccb0b88ac945b57f46ef497192e245aa50cd147061246224ffc65d2c49279e4f3829f054a3d3a4fcd045061241424f6c33f1eb5279e8a38f81053a45a24edd1c51efa0a948b2447988f242c24e2c9db138a45b419d918c93b7460c8df833f22c5274632693f6938b0d241a19158937715bc8e349b7a2960d2c82249b39fb60c8488b4999a0120d2c7ce4991a39615c68a2832120050f0ea9685710ada40021a2c3c322da45641a2904a878726441e1833f20c926468c6834b20a126368a18309230925fe8c38309228925ee8e6834b20bd25c688b830922b125a61b7811a92c70c941b5915b295a258a4b3c24921a9258e03389ea92bf0b2c4f949598c9a112a4a2c29d1ed90bb61768fee92774ddc4494937828e4152497c893105220aa496cbb51759247612c825d073924665d98bad11722eba48ad0f721e215b4879490f84ba1efc66348fd8ff6009c12e836f11f9063e3b4818e815f008400c80ae920f15cc7ed400d9186003247dc8fb05360a8c8a348fba22e0aa48b448f9a2ce15b48b243cb899e0f2c62248e78d120b24b1448dd86e24bf2235c46b04c1168e51d85a291a704dc9c68a8e86570cac828832720950cae1958b94918705440a59002902b20547a047118e223dfc0a48f2e8fcf1f9c81948b1a22e41148a384372299226e45b93c31811226655d8ae5116e2b5a444c04f13d9190605b864088eb1d9423a485d96162eaa1e2c3c50c96390a428c6df244d21168f987c11159210601b8094907b12e49574131818e04c2221c241088500fe01f8df890572fac4158c06906f4c64967483593e64b3a416cf251f0615cc7be400d9e4a053c00640b181623c940a08f2e816305140a58f9c815b052c7c24073815a02c434680729057) (q (ReplayFast.packedGroup 6 0x3dc11b879b0e0a22840f38dbf0ae215fc2ec82d104961b7c96786ef025e08a401386c5110e27b440145718c0a04bc2ec84310499079e40f8da903ce17a42f08d810bda2d8a07bc107259e190c05380bf0ae2164430286092c4e03dc2e0879700ae38fa2b8c1070f5a15c496747ad820e0c9405387ad01f2159c2ca82cf1e8242c48788ca121e91eb660b92cf07fe20640534643820e1eb42b8864290071f5c3ec91e725a2200c3bd479b81b21e6c6fc47e7859e1f9a40fd503167d190e13086430bb103f671988370d5e03f2321c0a70df2190a07ec6bf01f9190e32181070ae21eb240cc78d0ea9190e083829921f242c4861864321e50ffe40f83fe8f5b0e1413092cf097a1eb440c48378fb61edc7194819849617623e7cb2b168a22e459f47ada59e0fdc0539319109221343aad4c723ce03e2394ce951dc20bf406c4711a28e401418391888e0b45048c183071ffd1be62c88e108c871ebc1cd90328bb3240c7dc456bac8e426a2a3c0f90745041e083892d27862462083c107074614dc147815b0832132441a453786560dfc07344c9851e012c60f807388320a3c75b8ee100e511e68ad9173067e469220cc8fb22b652b48d0428f928a1eb48ad4107820e0a3c207c47901cd0a3e54e8107051e0ed21e1c94d26f10a3e0b481651505079e2f38a24820f0d140738345014e0e1454e81071c4e412c712905120ca411453e87af053e3cbc830840f0e8a14dc14787a3087a4b3c2a39441107a079c219428f9c4a389c43388630cc6419c37c87411f3a0c1c05c80410c85041e1478107157d0a3e5478107820e2a5c05d88b7074e3022083c10704fe290c5474107876a041c4f3914b231a05c42649008820f029c1da823504c2041c1478e9b158d0e9e54d89f2873b358c0728bea851f29cc0b88dbe846b1d14af1949f2b01041e2d68d6680f701ec71740a79bc6041c05382b1020e224c40c8875112e1ab405386ed074e4ddc50183c3068e20dca89836713a1041e40c83a7125e02ec55d80a7073a041c11a8775121d08d6421828f0739041e1d38df3073a206449780bb1ada041c053872911261fb443a86711022225c35786df0dba4cb40df843f0176358c43a841b01a235b41a388372a260d9c326865d0eee01ac67b829700ee01c42e98d670bb24f8c4eb83ab188a152c0bb8234851f10649e0960f06ce21fc3e74107874e0a3c6f980a70562041a089c11321a9041e1d38819020e210c1478a03014e0f0c49b960f06ce104451143c386d62a32083c3a7125e206443a88970dba06fc1478df30dbe4eec44987550fda02ec053825b157635b45958d6301be0f0c32f8fb90c0a07f412581071a7a124c25a8dd2851f029c14782b10ad60e9c053843f07390cb61968a088ad70a3c05382b1074e206438880a7073a28b40619611106e21d43bb87050ad520666f192ce8e23029c14783a7126e0d9c388428f814e0a3c3ba881902a60a4a40cc0a7051e0e9c1b5893b07390e46441961b10320e44504428f92760a3a3d8c7b122623db415591a0851f0e9c1ce80a7126e0d9c208828e926f378c1a348f9845e04c2388c2b10739118638884611ed920ee56a8f408fcf2b4c53843a7874e0adc053407b8ede551c03e807a8f8b1dbca4e43a7814e0e9c1a983ac8f77281ca0b4707849243da27dd4f119bd0e9e1d394a314c913b6427883a85db0bb47a044e586be0adc1d943a7814e0adc5514347a6964b3a176c4ed21e9054e00b8a36814f1f9c1a3870705da029c1648df2814f0bb4272916b125e02ec38392cf10ea224c44b86df0dba358c0df932d22ca23e41d58173014e054a176c3470e0e24dc1a3870709f613947ad8347125e02ec3838299259e21d4a0d88970dba25443e286df037e0e9c09e87ba816302c4176497ba0c60c0c8284937a9460b5a48ec33325662f4a48ac0c3283d20ae3628db101963de2272c4e5105523de072826090570d1ca518df289cb13943f3c42d0e0d139649780bb259e21d444988970dbe1b7499687e709ca05cc0b789151ac513961a388930e0e13941f482d689cb1f9c1a3892f259e21d444b86dd037e1b7c449932d0d5e1c1c14c8951283647a427287c590ea225c36f8e311126015449786af0176247455d954f10464dcc3e2879109cf0cac54844e5902224bc09e80d101762a5c6b18667105617540bb85f51ace4f8c27284e721ee426c86a8315250520ae0688f0b1056057448a482b8cce145c09e8ee31ace176465993e31efe451403183152a0d1f9e9678875112e1b7c49786dd037e1c1c3ddc0bb152e358c416934d034610ac5bf4587828240ca2b8c431049d13ee1658df288d7018c23a4461926e467a22ac7e721a90d1e1a3916b0e0e118422a826088c30d1c56f83472162093c215870688ab0b0c4d9434788d61c1c22a826110560d1c0b482c308190d1e383845508d620ac1d4813d15ba0b0c54882610532350c4cc83470f7e38dca4989b70032032c23082cf149609842558f370ae23bfc8038f830ec200dc64d85170a4e14948e584fb238d15c6525826109563cdc3dd8587064200dc74a8c9b0ec2145c29385250ae213ec8a14587949609842558f371bf23f243b0803b1936145c29385250ae2400427dc587170213ea415c3a9152205c40af817902ea3eac4bd8f4111ee40ca235c70708aa11ac5704657a30e) (ReplayFast.packedGroup 6 0xb5c0c1832f10ce10c45668662903302a443a80a7003e3b1c381c6df265d0dc6054801f014e1fec3fc881906e21f3c41286050e0601a41bc8642904b1fe43fd87b30fb22094321856304ba0e8a412c7fb004e0dbc1d182590ed90dc600f80a90ff61fe405387b3104a20dc32183a304ba0dc42b1941b0e9a136c1304837897a0de40c49589030d209600f80a90ff21fec05387b3104a0e8c12e836f0ac61f646f583a0904b007c05487fb004e029c12c87510eda2a0240cc01f0152029c79a836f074609643a883ff0f212056124818890072a648b345af8f661da47c488010b9216ba3f4c9c104151eb6195819b03111e4e97788948f17029c91b801e8ef71bb4452882a8e7b029c763801e8e2f210c5b4470387460dc403446438f6609643a885628a6f02ec45b8c0881534b3c21680a889930b5ca0c846088db2a04752937e82c3098416185d8825b3f6c6fc8f9d0d3e11b205cd1c91efe14948e140a98c8614dc967801f014e24b42648751015255640b040a9814e27743d989df0ed21ff4091812d0b86207c05c804f085e02a2264c92d0f6610644ef876906e21ff41d181230991190e49686430a6e1a661d380a68c87029c00f87b30ed21ff438b8f888b973d8c1838f4e8a6f14dc967801f014e24b41da85cb0ea214744ee8a81248a20a41e981811559172e1da8abf1259161e8c48307228d14de053801f0f661d144ef87691f121ff4afb8a80874f1064a52816080d301a41d3869889b7530431b841909b6314c189885b0e66258c82a44dda3120c0480244db8832161ca60419389b613740c940698b963e7200fc0691bce1bb400f80a70a6e4d2ca6886df10ea079c2598e5a8a6f01a4053801f269614dc063836d03c514de0348537014e007c381829907ee1ee412e931910922134978826123ce0e84a0d874d163a190ca6047038a6e01a49e1883508322462321c64310b6314a34cd0550286467a29bc0a7003e09743dc8069101a0fdc29b8de70dda4d2c50a83551102583c1d680e703c61d84326865d25e21b7c4dc874f059e153c3008a6f0c9335dc54b45378e8a1c0a0f3c7b90d3101a603481e7259e10b429b4643a9821cbc3a68c53081e0c4c8ad91a520aa019c5714313862622c22e5cfef0292400a2c3c40f18a5151e0a490328a6f24b420c8161009e4a8a0f3c537003e029c03492cf07fe151c55f81e68a8f097440683f729a20fa44014537876a13ee21692ce89af0084a13446b8b0e4352207cfef1fb610dc7ce434591620c4c7dc4069814e007c034840f0dbe1d143dc92cf068a1e3413a93311565103e00f80a729a201a21d3c14f0282417a145cdb1070501a696780a7003e1d141a2878d0f161ee43ed86df051610bc05380af00d215f21cece951dc20c4c6fc406990f601a2145c01f014e1d1414592cf051e24b43c683458f7209743ed83ff1132479a145c01f04ba029c3dc92cf07fe20341fb8793076a0eb4496823513ce0a2c2288ac714e50a2e53e8f2e817302e4145919f11863dfa145c14d029e3db205ccfef11863c92012c04f09f5007e0538025003e02b616494a4803f007c05693c3017205840f3c42d12590586145846b22b502e601282cb04c2007c29b80ad014e00944ee83a701ce10bc05c811f12ce09244028fb88173093c60f90d4803f190c0f380a7004a02b405c816127860ffc130851d0ea2096413a892d003e20a46698803152e28941ce80e51135058621689dc8173029c01280ad2786190c3a882c704ea4914414805929b605840b480b882c302b405380250ea24f0c32183ff058e0eb4414827500b2316c433842f248a536c00f8009070e08d41c2848302c20924116834487a71b7c71085b0868b09840538259152e2d8c6ca84330fd251048f38a2509ae0e720b0c0a7004a02b49e182c70ea220a413a8059248a536c05cca970b963652056c025015a013c0538751059209d201fc03f1dc102b60568649068a4b3c44e873d08d6009405385372632212442680b907a6151c98c889d014e00943a8825901ce048c01392f1081e098205cc75104b201540b083e9182e25dc9b940ad8c920d14967889d0e7a11ac012853713d21f3c1e980ad029625c47b180b91f011cf68ad9173234a3db4145847e88d70a2c2354649804a257c9674547874e0982056c0ad201111e61808f6288d720947ad40b981720c0432444339f524004310900a801b00347b68fef029a467a207c3010f4a45648c6846b1ec50f4e8048fdb1fc211fc79243a788f2241c1808546868b190c1a2816d182e029c012875104b24b3ca458361081d0d160128643068a0fdc053851d0ea2096496780e7107a3d9c98c83a90c9a197434b884913ba09d49228a9d074e1f5cb12801b00b2153c4ed83d30c020fa421981d719a61cf4278d1cf211613c48d9473d949a1cf2321c02501ef0b0c1da402581ee0e8c01285710a6d1706017820a8ae3057403c4547a2b20ccc8c6407998620982012c0791bce1bb407b83a3014e14dc05f934b10ea4c6432e85470fae1f642cb95d9004a08c4099450f8c9a58ea083c7eb102a435203cc547259e03dc29b83a3020e029c2c887d70fb20ffc60b89ed25a21cb43c9877b05ae143c03c84311ba1151e2a380f7820e03dc0f3c3a903cd03de07b81e79376039a07bc64306c24d2c3218361020e098405392cf07fe))) (q (ReplayFast.packedGroup 6 0x38c4e285cb0e6e0c1c2938c9b22b107566b780bb180d062e2a6898d1abe35fc45c8d7a830700a403a80a1013e02a443a86ed003e029c42181830dbe2254413818b0d3e38dc79b86470ca200642a893c6831702a443a80a7003e01d404f80291086060c36f88951e6a061413086ed0f660b0c21888650f360924115822d260a0e3a0c1ca81152a1d34a6a8e292b7100a6054801f014e027c0148075152a1b7c0c086ed030639ac34f4183814201d40bf8181003e029c04f8029152a159c2c48107a06643d486190b11e8243c4052c33d194100a603a818102fe028404f80a910ea0a6400f80a70be216fc2fa8a810e9e1d3444a86b3085a18740148341292611a41ec8106805302a404f8261014e01d400f8a810ea210b443a874d112a1b7435686ed114e176471b9493147600840148db308560292083d0f521623d0487890fb20e61d7c3c440a58d1e0752050c2d100e9027e03a80a910ea007c05387fb15360ea41b283630f9e22ac326865d05a21f9c30286070b120b3c2a74075815221d4053801f0f66027c03a87690fee1fe40cd8a910656028416b8313299d02860ad962e80eb027c0548875014e007c3d981830316066c03a82d70b8a139a03ac0a50dbe027c05486ed10ea029c130801f0f66060c0c5819b0e5247742cb80a11002225419385c90ae208cca73861d0f9e28048ad91730676466c4538075046233545ab868b020d08ce37688431e6a21841194327814e007c3d98801015221d436f88952402218ca73418b814e007c3d980a910ea027c0c1818b05ae171404f80a7003e1ecc05488750306062c16b80a1014a1f640f787fb004e1b7c1bd8079068a1f3c51f83c28317027c05280a7015221d400f85950142062c1bc8f351156539c326865d2921062e05286df013e02a43768875014e098400f87b303061f640f7872923ba165c1bd84b3097a1fa4052809f015221d4053801f0f66060c3ec81ef0142062c19794e683df1fec013825d12d1062e05387d90152007c9b288fd031601e60b78078814b029c00f87b3015221d404f818306e2066c05282d71b0a139a052c0a7003e1ecc1b88801013e029405488750142103c2e4846d29ce1874053819b0b920c9c0f7850f115507be2e480bf114e01d43f5921f03de27bca484327a162435419390c288db02fc05488750dda210c79a82e780ea218c43382e71129103e0538371014a007c3d980a910ea060c16a809f014e066c195861d09922c5a1b8c0a5014e007c3d980a910ea027c0c1878b05ae361404f82d728a60284054801f06e20dec3e78345897a0d14746824c86e3029c218846c868b43cc2a390d4814b029c00f87b3015221d404f8183014202943c582d702de056c3d68a90814b029c00f87b3015221d404f818301421fec3c582d7014a05bc32490f2865f0dec9aa84bd2a71062e207818a83070964a6786df112a553c4148ac48143027c05480a7003e1ecc2c894cf01421da43fb8e0305ad0286053809f0b2202a400f87b301421814a2a86090ff6066c195861d1516210cb13879729aa2a2466540a1814e007c3d9809f0b22533c0b9923705ad027e054801f06e2027c050818307460cbc3fb877111a60d12197c1830746007c60280a7003e1ecc1b8880103060e8c12e80a90dda21d419780a1013e064c03487cf1086253471485cd0c961366a6a8a808307028404f8371015221d4053801f0f6609643a88183004e4bc4455834514f22a444168a0121a90d16034882c8307029c12c80a1015221d400f87b30fee1cf436f855b112a060c2d840a1813e0dc405488750dda029c00f87b301420e8c197860528aa18243fb85bd068a1f3c0588a750f261f3c058888b0b6a11ac7f7948d0c790d1612e8f350f2e1c5c4458e410ef5028604f8371015221d437680a7003e1ecc12c875115021b7c2bf8589068a009c400860725e21da445580a111ce18743e7832b140204dc77082310d890d160548875003e029c54086df112a1bb43d987f70b8639043b0832b0c3a2a2c1ff8f92813f029c00f87b301521bb443a8371068a0cbc1d1809f150230148b883a1031236ccac4434586e202a443a80a7003e1ecc1a288010ed22a5436f82c91d390d160538259015221d400f87b30fee1cf436f886d112a060e26c954e813f0dc405488750dda029c00f87b3013e20043b48183065e37ac16b4183815221d400f80a70f660dc404f88010ee222ac3b481830c3a02841958167152a0c4e36f8e9c84d306fc5fe40a190ea534436f857f112a1dec1f9803e813f0dc40c1861d015221d414c80a7003e1fdc2f885c30bea0caca7394d105ae05f4050809f04d222ac330823b04c22a043a6834512cd09a6053861d065653440548875003e1ecc540917105ee1d3422d802904d20fd20c1c371015221d437680a7003e1ecc189818310021e14197c3a30dbe09841ce876083070c4c1d1825d030602a4053801f0f661fdc60288430326061c4a68e290b9a192ca6a82d519950c4e0c180a906263cd4164832f0319103e2188248865f10c44aa43138592061a0c1c0a91e6a0dc443a86ed014e007c3d988190746060c400876905ae029430086df0afe20ac1ce8260830720641d18371053202a4053801f0fee17c42e185bf030602841308a81246e45c43a694c11b66314c4b38313081d060e79a88430dda) (q (ReplayFast.packedGroup 6 0x4b443128cd4815f164407e40a1857e007a034c0a1015e0eb403480af02ea05c405380a113ba2a7417680a700d202bc00f835f06b64d2c0bc8175014208d487990f908a240ca057c0a1003e05840f4818903d2058405380a100d2277400f87b30eea2004aa580af0f6224642858f3483d301a405381610336007c6e28073065a039a0b0c0a7014201a44ee816103631bb400f8875083606c46f3883d27864c6448c88350c9a1ec40389470836321d400f80a70f660dd40718f351156506c48c884f2ade1ec20b0c01f014201a40d880a713ba05820d8c0a704b61dbc3a287c507fe06c41fb872d23ce1ee41c08411193e558a0d8c76f0f6602bc3fe4161925a1ec43c1816f02bf06c487a40af8dd61dd412d862502bd01a605780a1003e01a40b0934b06b606220b0c06901420eb49678069015e028400f835b06a609840b082370e0a22840c5cd71017630220b0c0a707d24a8c1f392451c52108c1eb8017052a1e142b385b1030243c483990fb0ed6438a034c0af0142007c0348161031313b498c4161814e028403480af01ce0cb409287b907ee007c12d92cf125a01e43b787451c5e31c4657840b0bb901a605780a1003e01a49a5883d06ce0e8c9519319002e1ddc14a4069815e0fdc050801f04b6029c967892d0312062c3dc81e90f620ffc118828d108e253439691e729aa38a403486890ba618040b0423180e20a543bb87850dbe20a499888690afa0064a78422d80e21a345c241e9a9a21b7c41492a3112a4cc400c87c08317029c00f80a1015e0fdc967818907460e04208818b00e20a543bb802483174b3c05080a707460f9c5ae80af003e0fdc0c4892d04c249144148a971b2a3c3c21984dd055a11e20c4c25b0ede1d143ce885f10c632bc44a86ab0d5a1acc31284f30a82099c214881482c305842e88648824b1ee43a8812480f31ec4aa48411069a01e482a82a920c105868cf914505524722057c01f0eea029c3d980a1015e0d7c3ff835f2aaa213c2858f30815f007c05081610eea029c3d9825b07461d44057818901c64b3c44c86df078506263ba88012a9657d2057c0af02c31dd41b587ba82bf10f47c48acb10be219c66a40a1803e0adc050412da0a20c1c822412b8b963c92083c03d09d5028627d80a1003e029c9e1887526324d2ca89877704c204ac1b383ef056210ac083412b8c3a0a5c196802103c5041e1248c3081c71dd412d87fb0b75028600f84fb0142168c00f82bd0562029c3d9877509f60284400887504b60e8c2168ac501c622ac4278849052e479c64f40e3803e096c56283a30822397c011812b193d02a61d58d6a814321d400f8775014e1ecc12d87fb06d60dd42b186431e6a22ac3a7941b0fb2193432e826129860af42a786010316299a03cc079234a554c8cd407986720cd48df407384b61ecc3ba8fb30e3e1cb2034c64b0cba5352014c0690a8a02c200fc029014e02844ee801f106a246420c88c904fd007e0af8079014e02a401480a1020e3cd442188750dda007c3d987691f12038c400850d00e602fc173407383362774096832b051e588c025807281c7029c00f80a900520284083807901c627749b28aa71f2a15aa071c9dd0b2251543028a750ff60a3c0964079814e02a401480a1020e277403c80e282bf00a405380a113ba02a408380e2825b066c1958c6680f3029c05480290142041c79a8875003e1d14096807902b60de42d789ef00ae057a03cc01f014e00a43b48745014227743d9812d03260ffc396825d14ee01e4147412d9f12277406887c70b2205cc04985f5051e536c5d880bb18ea31ec63b8cb318f1028601480a1076a029c00f80a9005221d40508161025a2b0a0b0c7b3075a1a5c554415fa99232c2096c029014202a4083ca9b0759028601480a7025a02a400f80a7020e0584053801f0152041c79a88430142057c38987510e9a53541d18e290c96589c1b7941c83072ec405d8b02814300a405088350d322462050c0a9003e029c08380a102c33014057c44515010286053801f015200a408380a10f66061c0c4923702be1d443a68ea50746098426d81ed015e0bda0afc0a7003e02a40838a80814300a405380a1025b20d41d38918814302a4050810790ea1c0a050c0a7003e00a40508a810ea2038e20c8aa681431d147c485fb150101d630b887d0ef622aa014c01f00ea00a4050815f18590286053801f015201d401480e310ea064c0508171020d0286053801f015201d401480e3032621d4050810787621fe41b188ab10921d52050c0a7003e01d40148fab075205d409685670b2a0284083412d814e007c05480e31f562a0454a92370e9e1d3471494af0c961974a6a861d1d0a062c40140e382f21644302809f8ff60ec2014c075013e0ec403a80a7005220340b481608053027c03a83b100ea0b3c014819300ea028404f80a910ea1bb4053801f0f66038c12e8e3729263cdc00c80cb170204b436f87d905ba4f1c2f587730aa104b60548875013e01d40718f370dda007c71b80cb1702524c6d98019030600a40c2813d01420a640538a81152a570c3a685cd0cba092445581d703d2116c096818b09e2470a096d1c922d240148468f81238a31948ea40e3813e060c30e802900ea028405486ed003e029c742880303161d3c54086df025a098409e8299152e075445c8beb0586) (ReplayFast.packedGroup 6 0x4bdc5d541e590ea079479a4297825e1a1c72186d70df6175497f91f7052e02ec15c832703ee21d44168d5f1ace0ca40829339058201aa09cc6e7038220e409c93b0865320b46af8d67092a34f2193c297062702ec09786d725ee311215cc29723ee1b5c09792ff25ee1a1c72182b903ee02ec37d85d5105a35c46af8d670cea2d8403581d913424c6c176c42518f90a5e14b8bea85cf07fc5ec42c18a0a19d437381c110721a846ea42978dae04bc3438e4325ee4bfc8fb80a710ea20b45d58bf117ee0a5c035884f267224c40ff8bdc852f19d40828a7e825f0a5c097821c852f2d34097c12f052e385434281d483bf1b8c0ef4297825e385434285fd263e0a5c16081be85bb1ea462242c1a88e090c2388da3057302ec6224297825e1204130847117d63854342864d0dae47dc14b80a710ea4c64798848317ba32ac5f88a392b6a02cc0408bb11eee2614269838707163a741ba8a90852f511c14ac24317550a3625c811a84ef0f9435a41d9a4162284af8412f825e07648fb89b4846b19dc434877d16bd08be1178bbe83b30764119cb4d043b02ec5bf41d9825e098421191f708e208bc3428e4323ee20b40ec821c845f20b45f58bf1181213bc03583990cee09da10ec0bb03d635aa0ecc1a30cda183405d8d711abe359c372808b0a0a108c03581bd107e4b22097c6d723ee1ba40ec83c50bde156c7218701263e3e54323864b0c9a47fc1178229025e3cc49b6821c83b308cc05d8b7f105a47dc119823501760a3401280bb0116120469e81fd017611c4ad88cb5033a03740ec91f102490a360d186d1011602ec2388481285634f211ac0bb1abd08ce5f58b4d046647dc57b8bf110ba2fda119cb4d15ee08cc0ea91f7263e2fc42ea867b015e337443a8f6f004e29745fb806b092606f438785ab152108ce5a68af7046608d40ea4267837a12143514235811602bc66e8bf717fa01ac37185050c1a126c48888d0846747dc5f84231837a20e42db4219837a06c20f9c86f089d07a61b083b0839317f42ce41b18cda068c50f820e831b2ac405d8a548313310c05d8ba882f32c7c05d8af082d72bf405d8aec82cb2c8c05d8af4824b085410786d10249058e0fb8c3282c31c54a34415f8226547469041139e4e044a0abcc0528bd04960ab81be81fb06f407e41139d2230aa07ec1a3292a4c4a073c1010c6502e61d88812815f02ec053c8b5181102860a4814f1e3901a60a68f9a80570f8c0f94025837e2f9a00fc02b0b81001e00f8007004a01a40b2835d05720eba034c0a1003e001c012835d245201a46db83b3031205a4176892c8143007c0038025055e0d741d64025803e01a40038db7015e062405380a1004a01dcaa39517259e24b405c8429074647e407381630b69039e505815f12cd0096915877700ee551c6db802503124b3a057c0a1003e001c0348db706d20dcc05783a3068e02e60ad84910852056c248825b1fba36bc11640af80d2029ca5280a1803e01a40038db7015e062403b954701421ec449640a1803e01a40038db7015e062403b9547014e348c2dc892d01ce0ca4050917323360d0c8d240af803e001c0348db706e60d1c05c8847003e001c0348db7107a0a3405380af13ba24b43d88bc10e8a1e7434480fd082a3e9c0e4875481fb029c03480af13ba007c00383690ae102e60538069015e277400f800706e601dc12d959f2ac61c4c39087b1023624b2057c01f000e01a46db80af107a108c96740af814e001c00f836907461d4412d837300d2567c390811b015e4b3c40f8113085e093a057c007023e007c1b483a300d2029c3a8959f0e42096c1b9811b259e02bca82818c815f007c003806900d6029c1b483a30ea2096c1b9959f0e42046c967811f02d610bc1eb896708ca0f2c87740a1855a1f4a034c42d259e01a400f800700ee21d405082190e4d028642795a680f3293c05c407381762fc2034c01f000e0dcc1bb842d068d001e00f807300f20ae40038069075d01e600f807300e2001c03480a7015e0284aa595470eea0624b0d83911106049403c40af803e01cc038800700d2029c05095490852058492794b503c60e8a050c01f057a01ce003806901420ebc053806900e6028400f87c50f9e02bc48c40a1803e0adc05380a100e601a43e7845519f61182050c01f056e01cc03480b10f9d01ce0038069003e029c21683b301423714548881f00e602c40cd832c81433cd42858188800f007c003806900530adc1da40078052029c050817913ba001c48c80fd0f6105e603480070f9e02c405080fd814e4b3ca5281b081c710542ac40a1803e0af40038069014e4b3c3e784610162164430287fb01f9001e00f8069005210b405080e300e2029c0bc804b249e45fca788429000e0a543bb8869104e27bc2a48e090b22055435c8e3282f3007c034842d0142038c9e1881f0b6a11ac7dc4161885e2222071c07106d655b4214924f11120e8a050c0a1085a00a403480a72786207c49680af816227743d840a1803e029c3d980a10e32038c44c40a1814e10b401480a113ba1ec40d8892c8143007c1b58775014e1ecc12d83a30ea20ffc3964029814201a41da80a70142007c3b7843d0e8a1e74034825b02c20fdc3ac881f005202bc2308071058210a492741618ede10f43a2879d0d12096c3d98acb2a22038c1ba85631132))))) (q (q (q (ReplayFast.packedGroup 6 0x215404f802b011307ac0df402b810e03348188105013e02ec066802b187e186c2388b510db212041fd8c3304c2131c057402b81fa00ac044819881fb512c043867f0a36090c75d809f020a11c436c8875128600b4130864f152a33244488565102217ac0fa80fd02b302ec5bf83ab03c903f605d8b791a3235846ad81a3107206f40ef40cd813e02ec6229327013e02ec043810508e2337413082f1019a2b9c07e8b1a819b021c66e8167013e02ec5bf8105013e09841788481010e21d436c86d108e2068c0668159041e1a0c408892101b622444d785d50f8e4fd4ac6820b923e4b4c0d3d24700d5059e04f80bb010e04142388b7919ba098468c82f101f9033605d80cd1a6e345c0fe81bd12710396244893e81731384334850504ad027e10b8087020a1ba405c80e526c61b644b2887525ce1204605802d27361c04323866504c21f748cc809f0bee059a0b2c4e10d9e05920b3c6e7180e2ff45f88bf7169a183428289c9279206e442b9466813f180c04f881281cb2fac04386d902ce4d1c4da810501721204122887501ca069c10585f7048104062708100848307545ee8bfd17e22fdc0358e2b0c1a141409c420b8db221d410d86e901b6191c325864d26323cc425f837906c63b241208b9923ba082c2b285ea8483061c04081d5169a28e45ee41a782ce098404380b90902091480b9301090611c40d3421987162a420d3c41f119e134c4c28f77169a562c5ee416797d602e410d824704c205e4210848108e2059a0bcc39915ed059e3378bdc825f45c451740e7896651e205ccbab010e039c36c8701017217dc9738647090221d4374802d233209840828ee9152a2f745748a908173039c97386470902021c43a86e90db200b48cc81051756098477480b881cf0a5404381050db221d4073811384ee4f0c41492371121039e5d58beb010e0904082853f105a2d341308399010e3374240847101ce01ac5ee826717e1039e1308217010e337424086d908e21a0ca7480db0baa01ac0de839901c207545ee8a5b14be2ff45fb8839090a183436786e30aae134c4c289871312262c4b7849b13564b4c47f84030a0e15ec46882b907720eec3e587c901cd039633d8833025d02260b38442810f021c04480a7817635c2044c0a71c3a259414b81770db24bfc10c8179010e02ec0828471124e108c0f584c3022632d404481a701ca403426381f72b1a246c7bb93e719722d9a0d3c0bb16f2069c6c34297814e05e4117c965085e091a10cc179010e029c36c9347105a11c40828e1d01760a5c5604179814e021c0bc80bb020a11c40f58cb5264e0f1c21182f1043202ec6b580bb043a068c2028d5e843302ec5928b791b0e356c68c808b0431087e1f18b5c82f3021c05386d929d20f1c99380bb020a11c4493842303d632d411182f1158235ac37280bb0c1a087c59381790aae07f443794251c35087e30680bb043e068c107891b045e03f468d422f81762f0c69e421f8dca02ec5bd8b6f0aae07f443794250fdd069e05d8d19187e129c3d4415983f6272c49281a3017611c410782f11969021e6048beb014e021c70e85f7078e3f0436c9347020a249c211848d17e62eac5f88bf717ba21bc5a681ff0cee02cc4948629176e06745ae8bfc8203155c28285d7139a26a42ba4089aaae4eec0d3881a810f30245f5882d010e2d349938bab092e085c053902b17fa1b3c9938bab1c3a1754238826101c20e6416085f317e2138435b89731762109403584d3043e261c35291c0810f029c70e808717ee17cc0eb80a708e2108c117408794be296c0538e1d0baa085c238892708462f74246806b04c221bc41f81bd01c20e642698985131625bc51a88ff080e100c45182b902b2018c1dc81010112021c46082ed9282540215cc0e12bd1085e0828bf2815f07f40f240a7814e02ec08280af042e06fc98f85f71ac602ec15c8d66842f02bc053810515821b649a392ff01762dfc6af80bb08e2120410b8d3c815f02bc41642b9a63e1754238883304c203949c8421784c207f427081e5834602649078216814f029c60341658a0a3812053c0a717d502be0ea80af1ae202bc0b2868708e24c9c06d8beb03ca0a5c62281f70c5a258449088ff0d0e036c2ea8cb51abe01ac47582ec83cb02bc0f242978be631143d08d6682cb05945bf829702ca120423881eb196a0384012860d0d9e2fac0d187d1041e246c48f92d3248e50b415c8d17083e31ca15cc6d929d235c469e8bc31acd0a5e0b281e5820a358a0b2c0af03a904be7b7880e820b1b5c09792ff105a05940828297025e1a1c72186d725ee47dc43a80bb1ade31146af8d671086263a0b2c10501760a5c36b812f0d0e390c97f91f703ca0ae40b28b27165e2cb4282902b167a1834334860b0a010ae608280bb025e1a1c7218d6703ca04140fb80bb052e04bc8fb8d6f1ae2357c214806b16c219a48158d6a83cb0c4c082c12f0dae4bfc4168105064e0a5c09786871c86009c36b92f705722fe452b81e485730ae40828327052e47dc0ea8bf117ba210c0ff88751261041636b812f25fe20b409786871c862fdc19382b9052e1b5c09786870df617548fb810511024ce40ea8bf100d6210c0e089310d4a4e22193cbeb05721b5c09786870df6175472192ff08e2098441682c1873230245fb84972be22c4215cc12f0dae) (ReplayFast.packedGroup 6 0x4fc3154155857a05520bcc29f0ad1059605d817882bf175c0b2415b855a15820acc2a3086d054e62b8152826b0da409a413985662222097c15b092104860098f52823f196c31241158026117207ec0131cf5035600983f4819b165428840cb80563e42004c013001102be1be81148147004c5de409f854a326a044c2a50c3d00e6152803880cb18dc2be8c80804f1b7c91d926d004d004e009802b152d009e17a82f309a2032c2d0871500322e0427f4013802602ec01388b9085e301a013c0130176120423880271172098429b8b4d17ba301c9b28bab02b2027a013c01301761204238802700ca022424388b904c22f745e5806b180e0b6c9e184d30fba26144ab834f04f2027e2168bb08113004c05d88b90846301a032c5370025009e05d8219177d004e5f584811a7a009c3668cb508e207f400982f1042a252c4f18d63105a58c432f8233035e35aa009c1fd004e004c3668cb508e2159c622882d01ba1fbc48d894b1eee278c9ff93b108a62a440358d5f051235d463785e11ace535c032809f0465009e2408d3d002632d40448027188a358c70d891b1eee4ec440b4027811206bc0fe80130d9a32d43708481005611c42b386df1aea183433380af156e4b3c37688750fc21ef46228ab9156a35bc06695f9004e046c6b3806b090604e49d881c10a0618e428485070b4e24a411085d52b8a267c4a59215034a068434580a30a9621c4439821509be035411c8622819b004c057802b259e022465a84810c3a0b6c06684bf00d604bc21581e4819b108404440af885e02260098cb50056022406692cf10ea358c70d891b1eee08cc057884f188a4ba445540cd996a11c40668f35090603f448d8f77023e08ca07ece1b042e2de2066c233042e246c7bb809f988a4e8c6b84089802600ac124809f156e4b3c43a87bd04660334afc8089090603f448d8f77023f512462240fd80564b3c36f856703fa004c3668471042603f40ce88330512253c4fa8cab2b8a16244b6910d2212216c62340cd802632d4015861d05b6033448d8f7723723112066c02b259e21d437686df0ace120423880fd0c2620cc144894f1cb6047a04fc013090220a404f88751e6a4f0c3de8423097e0f5495b8ab70f21027e2b38013005609243668cb5090211c404f8233042e246c48f894b1eee4b4c4f192db0baa0334ae295ff084635d40af82dc819b19cc41480130902048c2ad85cd023a192c32e842310d2130c0af8d1f085a0f8446390b3213a51240de81e1053a303204fca910466085c0e5891b2b2e3122009c4811a7a07f400981c5035e1bbc65a802b08e2027c0328875085e2adc0df87cf01ba197c6378d630baa1784af287bd1a52359c34585ed0fe214349f692f10e71027e0098cb5090200ac066823f00ca10bc113861d013e0b6c574888f111a047e65590d12196216c6b74065805610bc9674013890234f411986cd196a00ac03292cf10ea004c0578d63023e1f3c3f78a692c12247c14492d3034e06fa08fcab700564b3c43a8013015e358c3de811f097a0222057c1fd0d9a32d470d894b137a1b3423885e300d635bc6af81bd015e132c0ce85931ad5047e65a802b0c3a0b6c967887503fa1bbc36684710ace1b7c08f92db13c6252c10980fd033a184c419894f13ea49c40f385890b061934864822b1155047e36f856700564b3c43a801308e2047c14481bf041603f208fc5d50dde57140908a490ab6064c32e86510a2a1b144558203040208ac4768ab70065019603282330ce61b3465a8481005611c441482171236252c4ba89e325b6047c12795e5032a20a465a84810762083c04f871710261e5c1f185672bfe307483781a31ae9047e0fe8cb5023e266c2f18d711ace357c43a93651e6a4f0c9b48013152245c463e83ad11be0fc208fc11f032b4d946b8411f9ac6175465a8d7110ea3cd49e18c9d09061f5c54882db08920edc95b811f02421fdc0c98ab723cd047eae288010ed21c5a032c233113a19cc3668cb5005611c496781cb1522085c4a589e325b60194af2881f277217845128e4d16c501963668471196a00ac44e92cf042e252c4f192db0baa072c54888290ce607f408f8065144a266c2f18b631abe37fc34087f50d5e1afc4488ea50fb50196015889d259e019410f8d6a80cb1b342388cb50056227496782171296278c96d85d5123e271c48d8a3512ea2ad455c886f0ce607f4370860d034630d404c89cf0e7e137c2aa85b101a2108c68f849d107e06f40ca81f3089a228c46c81b105be0b841dd80650ec657ca10bc1fd0d9a386c10b41cb90de07f436684a10aee072c4bc8923042f084c65180fc841f32d42408d4119f20b6c21184c11a422abc86241eb898a4d2a0f2c3ad153e24620efc55b0be2414c08e863a832b0ee40ca416781762eaa0acc489072a24fa092c3951761044e84491a90c4246c2082c25f04ba11bc55040fd81fa35d2013c28d29ae009a07ec1fd1a5503361f18b0c815f486c79f409fa2e228ac3308a3c811357e4013811a810f1b6c27b402b8056021c43a86d9020a044a015c02b099a027a015c09f10aa022404f802b03ee215405d8087020a11c405786870db2120406d92ff04c217541788125123624847bb88ff105a34f48db93b1094633da057c09f005607dc10d810508e21b641fd826102b202ec6d18b788057)) (q (ReplayFast.packedGroup 6 0x175436c818b01722fac0fb821d00561b4c067881101da1a1c08083910c1a037c3e388970d7621ac43c887b091e122c6b385f31abe2fbc4e183451eee4f9c9f2806b036a111a06fc0df0baa176c9b395671acd040610d8beb03ee20440d780ed827a08cc12381f901d9033e09e821b02762fac015828d112621ec3e38d3d0bb6359c2f98d5f019e08cc1238a3301db4d8c1c840cf827a08bc0ea802b11261f1c09d85d51abe2fac06f85671cca0e441d58579085626b42978aa68173086c09e88b5045e075202dc18b017202ec45a81d5071a03b406791f704822fcc5fb805b07221b3c30682330cda1b6405d818b0056108c9988829085a01ac2468bdd11262a9c41f81bd10de1f1c6dd933a819f03b40c580b9116a075402d83911c3a175405d838d046604f40158bf109de033c5f984e11052224c3d587c7135a15e2067c0bb027a13bc5f888b503aa08cc0158829051a033c44940ed831602e445a81d501760e3436c802b265e04f408091f701d9040611980bb027a00ac5f884ef1bc6033c076c29504c1033e44380bb10f62f7443b8879043a016c1c88e1d0baa1a1401585ef0fb216241938bf7068e098411a886902ca11cc0ce878d076a3c3a05ccbeb188a02e46e0802b17d61b64993823301da068c3688211019e247a076c1fd1a7a21ec44a881103f6272c46b84ad034d033e5f581a325a6069ca16841f154d02e61c880b900b74c7c36a802b16ba209ca6d828d1126016c43c858909ea4faa05cc6d525ee08cc98f861317d6062c0ea80b91ac617e42f78d5f1ace022c06786930aaa380469e8427123e269496981d0819f1b5497b931f0baa08cc2fc8d5f0bde359c067808b01da07444d089b108b240d467b80ff096e04020e8c5050cf24c7c2ea852b09be2352080c1d1047a1b0c08a40ed83a214145f58911122e25d44d889a708b240d42d9931b19ee03fc3ee88a1113e2a9c25b9307050e08f469e838503ea118c16c40cf8a0a022c33c8ab9156a01aca228691037a08c448889170d3a183c4b789b1134e16cc98d852d11421f8c3ef877f2c32274c17640b981721b5497b823303aa4c7c2ea867b0c262fac10e86e9019e357c2c98833022a06746e6832d09be03b4425806b12263cfa076c1d125bd033e2b380b90a2e20cc40740b980563d644178dcc81332a5c080882d03160e9c04c8c45019e0e4204cc60d0dca0e9c5f58c4504863aeca2594471ace357c1d58d630a0a0f1c0ea9327017208cc07680990bca270c24d806a874f02ec45a8bab078e0752080c18b105a0ebc3428e15074e0e4410d8fc10db2387411983fb0bee19b40dc860d0dce086c0158927084620a4245806b112620fc3e3885317e62fc45fb86cf02010ebe1d3839103aa1b6445a92ff17d62dfca1481b91a7a52c470f43a7843600ac36a931f25fe0fec33d85fd106634e4449439197fa02ec6b5438f88e62f721c6d32717550e263f683dd13f90bf606c838905fe0bf474a43899dc20c14747437d9f6a0c647df437786ee0c5c17f8f2086ef0ddc791437b8f4647dc7af437786163d82089c37702260c5c18c9015204618847d6411382260c8c5834379a3ee1f6a1bbcf0f08660c6c84791c70c4247621bad1cb228a0c548cf4373ab0a09b2107c20f21ee426c18a90d484771efc18941f3847607ca0efc23b03bd0dc611d875486cf08ec2a9436584760fb21b1c23b0d350d7e11d8492815f08ec057435b84761db21a7c23b0c750d3611d8cc6868f08ec968411b8476046a1a2c23b2a9d0d0e11d8f66868308ec410409b8476026a19ec23b296d027611d809c867708ec7b54335847622fa197c23b27d90cb611d8cae865308ec97843278476479a189c23b0e5900ce11d80328573264415c831f06463f3a17ac17108710b8617091470f9a4682170c2e106220c7c8d642e1a2a60c6489b42df84c2299471b8c8085bb57146b642db855e0b92160d12b063a3fb215cd151063a406a109c213081902262928088852f0aec03d4295954a268a146c02b1f190a26427825b04be12ec0e8841c84f3097412c83a284ef1c4ca40425790f6585a122c31d224d090636c94e8847f098450183e1119508ee53080bb157508e62c89260844f21bc41f81c103fe54ec49e4221849e08ea10fcd3f01762f7a10ecab70176297210cc5df1abd06ee1da81ba842f0c348204215842a3e5c1919046842b0c7c18e8fa08427084c18f831d1f7d084e7d783232149083e1078311063e4372107d09706324292105cfb51f720c447d74203990237f450d42019206526c2ec41e59c5a079423241f3a5e24e2a0f2c5990336166a011c02308f5076e0fb8667037232e44b681a3125224ac4a592d303b507862ea89d68397004c1e741b19cce485c5f740a78362171c041c0a7116602ec6b7842f010506961c68cf6824f004c23180068107004c3788083034a06c2041c42d0de206c40418127259e21ec102801309620f32093c205002612c437881270cc2193c414933110d2224c36f941b2a45020e0d880130de2020c0d2cdb3259d020e10e83ad036212b405d8cb500261bc404188291ce206945488d951a3e24b49988893071209e40d186df0f0a0a4484183e716d6445418e8fd8838b21d408a41b1817632d40d884771a7906c600981a58de2001a0abca5902ae284a05cc5d7017106561b7877a8327) (q (ReplayFast.packedGroup 6 0x54e1a1805a8137004c07785910b2a196417e8a670b2e065c21392ff00a610bc1178ab70066026c0a982dc884f0454ace43138026185c17e825d0f720c4a210c009170110661258418883b004c4bd90548837004c87a40018ebe00043c344198026312a107c0130496083a109c0130425104e0098892882301c440e440f814e2faa0f9c7bf03e5103616183ac881719349ec44078b16015ca4244059c02091a18fc107076d00ae01586d9063d0d1e01586d9068d0ede37880b8864717fc2fe84fc861b195c1db8323061a3f9a201c0bb15ed0ffe13194931be50e1630986dd05e50df617f904f0616415218dc38518d2322218bc31b06fa0c5c18590be86fb201486a431b8fca3ed2173cde91cc60c5c73541fd83fa43dc86e83171f7d07f60fe832306f907f686a831b1f71058e17381fd02c50b9e1738ba480eb4c640f7823b27a601d2092c0bb02490fee3a6811a83df07bc454433b8676078a1fbc74d02360ca454941fb83f6483c06943cb81f21be40ba870086eb0f2c382431984b209745134311817627c49818c2a83170dd40c583190622454210cc2191acd0fd68f988ab079f1ecc194428787da0fd41438af3020e2cb499383ce87eb028c59782871066032a1e7cb3d10aa1f3c11980cb102207ec4e18f7713e22c6c80b933919ba2c4c58f91b915f90f3642a87ce85e30f3c1e642ef85e20bba1dcc05527390c7e44b830990f61f02182c30907720c7c1828f6887e3093410042ef95e603845f141d984ba0bbc0ec42e585ca556479243ed81462cba1f1c02b07c61b5c1f68591244d0fbe8e88ca1238d0fb61f186d724c21c04326864f0d0e05d412383e5876212f445788ab185a58da1f1ce1101f205d49ad42ff9f363e7417f8f98873b46747b691a11942456a160c2c1073a0c5c18e8e8e87c302ec1e243dd8056138a1e2cc450466214c1c843bd8f7e1ecc51341079052032a023c4d5008e041c1de89928757194432385fb29050926123944d04910c0615a84a8807f004c01f42db85925562052c0d9014a37e417f8df4814b0c2c1808ee080932df405d8b4a800b184c07c85670092015448a800527ba03644f787511c1e39cc0098e6b05fe398c62d851d05b639e46da80a51cb101260098e53078a0eac73580d90622012473143ab875639aa1e2c3c5000b24540028e7c809303e42c8861313de159c35e86bb0d721ab40cd80c306b20c941a98afb1b6a39d47398e531d02012472c43d5860a37b21e5c3d522460c741e542c185820e721ecc3af063a41021eac70506160f2a1e7cc6d06020c5c8c243cd98da0bfc7f243859fd20e1480243cb8e0a3f8c1828fca858337d41888dec846f08dc160830b060a3f521e3c38b16550f1673e8e53063e39aa1e1d0c921e60c1485040698caa194430c806880ff192c327807e842f3ff44fc831f042d0eee4bf83bb061a0c7c89243bba32a0c148a843b99e960c347ab4217842e3ff21dbd01b06164652096c12d075d0eae1828e52848b1c44122830b07550ebe7cc8f97060a3e721d5c3051fa10e9e3db92ed1c510dfe01586d906fd0bce79b8db105e50e3e3c08f72871b1b642f580da870b0bfc7fb42f39e6e585c95682f2870325949d587a2848b09147f44215842a28a21bfc257112d0b6609e80f8845b0a8c6564227885208b2067c25d044d00f601e80ce85130a248fa425b84b60b6211dc25d047501d64248074845b0af411640af875202ba1adc01306b50d1e196889685db35740458b7a81ab06cc06a4231a3ee4e3a006c055009e0032050ca03283e289a034c07f0065008e6ff80230c5d000e034800304620284796418b85da46aa034c18b00d10bae1a3837f05d63d321bfc31506323d3a1a3cf751eae0c447c142ed863e44d2175c31f1ed9082e175820b062e104a175c20b21aa0c7484b42d9817e01dc019429580c60f045e942278f8648ec1138f3681432604050423b8ed208ea0abc4b502ad0a1e59480a715e508f629080430e6a15bc23342358652583a118c14902863c8a0c5c147031501a67cf815100d108be54b88b903a9089e194844a83f3163493241bb83760e020f1c84f0839076e54b85e716550766194905683a32a5c8cb8d62837710441bf41b581762f720d3c667176e0baa0c5c9811f3e04fc7fa4165871e2faa080c85100b503b65ed8d3b17d1037e12c8033069e01742cd40cf8e6a149404f40a3913a016a04cc013000d016e067818b00b635bc45980b88107396c1c2405b819e020c6228beb0316016c595809901be35ac30686670d521b346228829002627f44498e290382129c3058a4501da34f443d93310dbe358c2f191971abe045c77281e3014503b62ea850303ee477c49486e510de089c71d85a91acd037e0d78e1908462d745bf8d3d258e01aa02dc013019e2fac0418c4503ee062c09e805b152e108c03591df094e3ddc4f084531abe1a2406f8d6b29b61b74aff842d04c2491407c81ba81bf076c2178b7e8107033c5f580830171033e0c580cf116e0262067c18b116e016c54b40b9952e026402dc05b031602e45f5821b027a00ac09d85d5019e358c2f78d6703b2246c06f828d112621ec2c48d3d04c237343f786d10721037e09e821b027617bc6b391f71abe037c1c89363035e091a06fc81117d614143068a0f0cd2182c40b8b7e819f04f402d821b0276) (ReplayFast.packedGroup 6 0x40e009805d229202440818f8300760a646f9803923ae468c102906323a21cdc2ae85270e12472a081c01302050246009805d1be6452401c91d723460814831809123a20aa409291cb0b5a321ca4f85d10b9e5784641864b0d5e321429385e31f062a5c0b786fc824b004c0d24091802601746f98039024a058c7c187090026475c1029063239616b4643949f2bc202446414125802601746f9914923460a9c0a9405d8026468c02e916b024a0a841518f83059a4742092c013040a418c01c91d72a02251c47a806723460ce409e81250416401c05b810d0b5a472c165820f036e3e0a107c01323460814831803923ae540493e895b027a0ce41d280bb0c82159c09b420b802625244c1820520c6468c01c91d7067243dc0bb91cb00b616b444e870a824b004c8d1820520c600e48eb950124fa256c09e8339074a1d9409283ea80bb082c02e8aa682e749148e3405d802605cc1029063234600e48eb82b5056647447c1818702b6471c02e87570646001a105c0130532468c77f8f01041612648e882ad1f063ce41f4822723b2216c0ea420b802600e4102949f041617fc003420b802600e48eb820520c6472c2d6817d9ace02ec5fb41738026468c0be91d102e60ab40a94173802600e40be91d1040a418c8d191d7041605cc7c1815b238e0ac49224173802605cc15991cb1906491429091c68417004c01c817d23a2475c8d1820520c6527c1589245190e471c2d6815b239605cc7c1417d80260c643a5876f041d00e60098319007245ac3ba817d04161d2c107c013068e001a105c01323a2468c01c916b02fa06241058f83055a0ac4553420b80261dd40b78df106d6280a0bec013007245ac513843f1be500e600990f7002600e43b4820520c6468c1988067027a082c0bb817d200e37cc5018f83016e1efc150820f11b649f4477827d021a1694400836f237a0fe4108c3d72369083e0098039041605dc6f9900702fa3e0c01b91a3054208148318ff10a2e0b2c543420b802600e4102820b030e0b346f9409180260242105c013234605bc7c182a1239600e410290630662082c51383bd07fe50441b791bd041e1d1c11d88090896016a107c013229205bc7c1820520c6019c8ec820f236a0fe413e8a1d1609083e009914923b21d040b78f83002600ec09e837307a2148c11d8749238d082e5d18038807f004c8e8803d238e162c09b92448073004c87b801323a200e47c191a3040a418c09e817d02de472c8038df3045a02ec28c8cb7238d00e600991a3040a418c474894711ea2384151833100ce04f404090f70072401c0c38df3016e51fc0448f430216145c8e381d7043649742fe803e8073004c102906311d225244ec82a30ebe0cc409e8177239600e4293908f08fa1e1c8a4873307e64762102c013040a468c0c4815d1be6280c602801300b6031c8eb884506da2a442dc833322d508160098ada83fb004c15682a723a212a48a441b9a4ba4eec2058a20836f05f487b41a58e1237ca0cbc013263e001a0c4c01321ed05ae15e916a82c7004c568415395a23e0a09bc01323a20a643af803d0506471c4a4925d13b2145c1f487870e66476208dc17b21ed040e5688df280a7004c15082ad22d60efc8e8403f80261c1a002c013070e1b64913805301b652a413c894310ea0a343a680050176307c0818247007e109408d8483165602ec0b180dd1a7a31140358477035e0d6c98482232865040e05d828706be0692029c107017619ec343802500a621d41468811017634f45dc823280a7004c32686ed1102001402989591152040c37a815d02de0a34913874d150201fe325864701e247fc2cb8e35203a0cd43ba807e8207220432688a9000a029600994470db20a34977922680a7004c1c38005110209e436c828d244e4bfc6d9874d07ea120c0e283e0800b014c0a988810dda029407c86df0206092c0028a11292e507c57d93cb08960ec420c819b041d040e07c86df298e2204102844102d64c141b18532814b004c6d9805302a602ec12580a505de10ac60f83b51f690296029824b014a1bb436f836300260ec4173801307620c5c0f381fc814b004c12c825d0401014e009815311021a1c31886d9051a036c913874d02ae52a401fc013051a1b6491383b100a61d3406d80bb04f204dc30b80a51bce00fc46e832f0206382c1068de0826f004c06d85d50db2489c08380bb0dda04dc1208e43038a0bbc1d381bf0d8a357c1c48d6282af004c25995a9068504de00980bb0762040c09b81e705fe0df406e83c71555054e00988810dda054c0ab821b048e1b64146813b2b5e4b9c01695ad244e1d3432382f315020ec42c8831682d7004c25a86550ca639dc9c141578026054c05d888126720a346d98811048e2d446159363037a2a140c44153802602ec1278157188a08cc54b81b903ee054c06e86cd0ce605ac108936b1462247c0a3941282d7068c33981530176220499c8115004a06dc68e8dd70d9633d20a9c013049e055c119815302d602ec1e68b2d1e6a071424188531679054e2018af280a7004c1f9805307460b0478282790e9a221c44581e702a6396a04dc0130496082a029c01307e61d3402988871116026c3c287db06261ee432c95c88137221c1f9809b04de004c06180c10cb20bf42cb409b8fae222c44383f30e9a026c12e82630336)))) (q (q (ReplayFast.packedGroup 6 0x560099149002a008c01d829900663e0c03680471be629941ab8058808f004c14c8eff1e0214a48e8829f008d00ce00982ab054e0a74019403b8026008c0268a271be61de4009807b22d600540268df32346008c8a4803900762f4c4a08f33126a471c3a1826c80f7004c02691a3002a00e4513818911f246f419b83691521013602680390761016601c83b2809b004c19280411f0600541ae916b2a3e008c1ab8a651292260c8c587af06c246f44fb91d105a240ea011c0130072008c7c19577002600540118f831be601340b58013002a008c7c191a31be601648a491d1009600e4199805f271e145c101817880bf004c3ae404d8026013202cc01305aa01363ae812e8067468c8e8922922d5008e0098023234600cc01c890c8067004c01191a32292472c00a803923a21cdc1da8033231602f402c403380721cc2011c0130102472c00a91490fba00e41c38151054e289c01191d116123d1c16b8369026a3cdc9eb4023802600541c38a270072008c8b58131021e285c144805a8047004c1c38df322920a9c8e5815100760a5428b8523238e1d2402b819709fd00560098023002a00cc7c1804d00bb004c8d191cb20c616b40a287dd00722cecaf080f8809b004c8318015234600cc7c19149054e00ec0118a270072101c8e387430e36004c00a91a320c600cc7c180230072289c20391c702b647440a29149054e0afc58440338026008c00a8a270186468c83187dd007200cc8e581490b5a2cecaf092f8806700cc15e801300660a64011804b002a468c8319149007245ac0338767128224d41018013234609ac8e380930b1614ec3a991d102b24762019c0130046012c00a8a270186468c8319149007200cc8b5806705361d9c4a08935009a09ac31f91c6809b004c00a8039040500ce00980230096005451380c3063200e477f8f0100e245fc92780330a8614d40e19471038e016a023c15522d50056009801500823e0a00ac0130046418c01c83b501f20a642b3804705a200548e891c712a6264c93e950100b1011e00990630fba00e48e595e1028e55ca014c5ad0c89008e00990632292401c6f98a65004600a40238f83002604fc01c804d2bf645ac1a58aaa809b004c030813f016e00e4192835322d60a74a80894711c223d47a1810b03ae086c12390f6808f004c6f9802905a6500c009827a8053004c5328df3229200e48e8802905320a7c026916a8053004c01491c723a2401c5328df30072011c7c1852528fe236c93e950122d60d4c1d8404d86a60eca023c0131be6010601c95768053004c8e88df3007200a47c1853b059e02d487b4029802600e4803914905561cdc6f98041005245aa020c0410fa9008e009825d20c6401c3ee91cb028616b40238f83009a474411e91c700a200e416780231675013600980471f0600e483190072396050c52085ad04ba010405b82510fba0b4c140916b00ce0d2c08688f311e2265c46288e500ba471c2ce856f166e3c7c074802303420134847405d832e5362023c01320c6472c2d69007028602dc3ee804723a201740099063200e472c0a18039238e16744be856f1bfe2cda02ec01323963bfc780874900ba0a6414e916b06a61dbc7179547023e105c00b81970a62017a02ec01320c63bfc780811b22d60aec1a9807a808f1cdc3ad82ab0a4e147a01cc01302063e0c0b18039075a011c02cc2b722d5011e009805923a2011c8a481031f0604f401c81890302472c02e90070a4e1cdc020809e80b3004c01c8eff1e0201640a98713012245ac15d8291052601f407188670f461a0c0034091802600e4102906300ba401c0239149008201640a9872f0e92471c0b98f83053a02440bdc5230ade5384a3f4173802605ec0b991d682f7004c102803900b205fc0a982d302f609dc003920526b21e8a0b9c01300b2054c3a491c700ba401c01c817f239615bc208916b05ea0814831834b19f90166009803900b2058e009820520c601740238a6500720d4c8b5835923ae452480380b7027a0a740b94153802601740238a6500723bfc780829722d6058c14c819123ae063c3b482df110a045c0a987988323004c102906300ba401c05b8039027a05ca0b1c01300720164009820520c63c0477f8039052e45ac023914900ba401c05b813d053a058c8eb8173823602420b1c013008e0174532818f2526054e0838006824b0b0c13a411b80ce0d2c7e94047802600e4048801302063e0c01c840d00261754023805d200e00e41029063075249148e3859d0ade148c63a80bb0325040e009811b0071011e0098039008e016608d8f82808f004c14c820520c6017480380b70072018401b804723a21d2c081918b249a1a54922827522d6475c8e3801900b2094c3b284d5211e0fa41eb91d9236a1cfc0c8880713aa23343d2896b1d5a0be2081c01305320f9c847810307d2476431081728207004c14c83e7211e095402e9007006e08148318061016e49141f491c707ae476426a91b5032222f448489930352023c405404780260a64102906300720a948b5924d008e462a048cad92395011e009924507d20f9c8e391d9211e18840238191042101760098ad70073004c02e820520c6468c01c91d706722a4202ec09102060afc009805d012204948e582991be6289c01c91d7040a418c8b5838307361e9413184b300b5) (q (ReplayFast.packedGroup 6 0x4c195420b8026240a102c0131be5080e00989f28403004c10b41fd80263c120fdc013095507e60098dbe83e3004ca0d41cf80260e8a0e6c0131fb5070e00991168377004c74b41b7802637ea0d5c0131bf106a60099004834b004c77e41a1802622520cbc0131ffd064e00990008323004c82e418f80263df20c4c0132309060e009919c82ff004c8784179802647120b9c01322c905c60098efa82df004c8d2416b80263e120b1c0132011056e009906482b3004c8b641558026452a0a9c0131f91052600991428287004c53241418026426a09dc0131e9d04e60098a26826f004c767413180263b82097c0132335049e0098dc6823f004c6e4411b802611a2089c0131ef5043e00991c88217004c7c0410380264682080c01323a903d60098f8681db004c8ad40e38026467a06cc01322cd03460099002817b004c79240b580263dfa052c0132119028e009904a813f004c7ad409380263d02048c0131fdd021e0098f6c8103004c830407f8026411203ec0131f3901ee009905080ef004c8ac407180264622037c0131ec501b60098f2e80bf004c819405980261b7c196805310462252029c013065a0c9c988404f8026007c41486df112a013643a805a808302ec0538d64807b004c1d7812d0616010200fc01300b21b7c02d8875112a208c00f8951043a0c9a00fc0130012098400f82fd00b20e8c02d88750b2e07d436f88951046204408a8595009e299c00387d90fae08741c8832906b60d1445488ab065e1dd4241803d045e2a5c5f582dd014e55c41e2403d80262a4406894df288e3854119815d02de01fc0fd81650655007e10e801300b21f5c36f801f10f622541a28823000e1f64130805b06524c644a8832f007a16442ca817102ea0f8c2a6822f05ba0f0a01ec013003e001c02d81cf00b21f5c36f887b112a0d144a88261007a004c1308007030201643eb86df003e21ec44a834502d2014c02688111c321f64004824500b607541c8832906b64c6499c8859075a2a443ee877300d622ec1248233062206f45f58bab17e22fdc1ed8d0c803f001c130805d0de2367ca23817501720d6c1d6841f003d01761178beb024e34f2020c01307b1007e0098040800f004c00f80590fae098436f805d000e017c43a889508320ec4a6383f680bf007c9674007803e4b3c009801f04c2284c00380ed045e103a02ec013003e09841d183b507624b3c43a842b07e23b9c25e8661115a30b4110401f802601643ec800904c21bc402e805f074601341d8806d017221d40ab835b003e07e2036c05d0275017e02e80590b2204ea02ec6df0de2017438080db0c8e193432780b900260164004887511560f9411585970745017637880590fb2013c1d880b9043a0d7a02cc0130201014e2ad8512809f004c1d18591144d013600980d90f360c2c1ea404780264c42020c4bf093e0dd201fc875007500f60098200807702940164039957a02ec53140238f4e008a01bc013051d00ce0098fdb061e4562011c33308e9000601c882d002600040034015802601546028a268003004c00090f70dee0036009922700b500060098099001a468c8e5814f200e052483181511f0643dc0098d85017e00048eb803900b6005479d87fb29f10056009800123ae18d4025803904520ff4118400f80262b82006c013001a00048eb8039076a003c7c182c514ca0d641d8400f80260034803800123ae00e409f8c2d20c5003601c890d007203e400980411f0600348b5800123ae00e42b383b1185a0c9483183ef028e162c8e5400d802600048eb803909c9000601c80150002003c00682af0769003e0008023002a00e41588b088003004c011916b0076468c00680011f06247401b8013001e45ac01d91a3001a008c0008f83066600e4019918b014611fa019c36d162d003e00980011f0645ac01d800d001e472c0119063023602dc02e90068003004c8b5800105920052006c0132346003c8e580150072053c0a4800d200e4f748314001802600ec8d18333001e472c0118015007249148e38047029e05240a8900720c63e0c17283b91e1212a439785670a2e00048e8400f802600cc7c1803b2346003c0a59007028a418c00a805500724f7201bc4cf2379003e00980331f0600ec8d18023002a011c16582b123a245ac01e833317a624748e38941128e02ec472890b11c200fc09b90070ace0f9c01b884101d2423c28b800f24b2186c0d54047804600e40c14033802a0b24019403b802a0b0c019caa7004700ec0098299234600cc01181fd1f05008e00980150066468c14c8039004604e48b582a309524742011c015006600e448a801303e20a6401c80150066015403791a300461f7477f8f01008e4744151916b00e20e7c0dd9470808f0a6400a84a90067004c00a80331f06008c83191a3200e0504130801307d2401c8d18299007255641f39245072a044c59e808705dd00ce009802320c6468c803814114060a6400a87dd00720ab415091d122d61d2c3b7872b2c7e098413a839506ce005cab1961307d9008e0098299002a008c7c180330076468c0298a0280770a6401c83b48067004c14c803900660ed48d140338026015405f829900723bfc78082ad054247448b5874b00ee558c12d876f07ce105c20a81cd08461e7c2a08531159e03d2011c015053200e4027805f26f9) (ReplayFast.packedGroup 6 0x20440288ac901762f740ff80b3025224a40be92150bee2fbc98f83908093016c10e808f09061b649a3807325fe08cc06480530196204443a8051159201ac05d804900f22f740598929242a04545f78390811f0f74065874d1e620f3c9a5406b97d620cc1e240499522016c36c80c900a64bfc119934700e6032c408810703aa014456480491222270caef8bef033a56c41c8404980d6016c36c80c900a6129497f823307ba032c3a68875043a3ddc65c822503ea05f402487f10fee0d12028c05b005e1b5c0648051011e08740658e150c9a3cc498c833d097d023e028805b005e1b5c064805329be08cc04783910196405c13088111522035405d838b17ba059407240d597d6184469e408f835a00ba029c167188901460178051035a0e42028c0d300b6220401786d7020e17f4376821d01aa01acaaf84af01fa0f2409081cb0d7a1b0410480530a7a078c19d81d301e2107c06f859b0b3e2a9c3d180510d3e2832029d55f095e048407e82090d821af444081cb07921b5c08385fd0dda57e408e87f700a6077c0f2834f01be539c34f8051083e061c0478aa681ab034c039805b005e1b5c06494df046617f410e80d502fa156c2fe811d11021b5c37687011c2a191c325864d0bd64cf41b291ff1156117c10380f102d2037c0e740d580b6041c0ea8839037a183433c86e30a0a4bcc48289111256392c5489313044a2eaa069d1f7005d03269128006814f2fec05d8d68811f0a649158a0c80a7088408d950d0669011e06080f280771abc35f870c8073001c02d4027a3ee01ca012c02f00b6007e06583fb07b9001e003802e802321d40f8954c800f21d400382430075001e01c8107264e071401280cb07ba1d3443a8047086a1bb40398287003e0d7c0478011004e0fa4003401184320f743e381070db232ac99380cb10ea10d4376807327be180c06d87010c8e193417d8f31263208ac3ee86c500a6159426b80111f1e02d421d8e82803f291c529801f14660632047c0cb07ba1d3436c887510460cbc016934b0456012201cc1c5020e09a406583dd0e9a01cc4088039043a0d7c05d932719ba011c21a823300d606f441c808f0e1e2bdc0538266811f3aec6cf8bf70cfa2fca023c5c7036a04140238d3c808301045f24047805e01e40644039817601cc02380d50072300c66e80cb07ba4c9c5ea874d0f8e2d3c069835f179a023c57c8243288e3aec016936317ea2fe43ee815f17fd023e10f8393011e099a039c0731abd0356083802e80f312cc1ee80cb0e9a01e2067c0e3010e148c0c1408b8ae614940d44075840a098c09c405381160bb40af8b78808f1bc4017c0d5005e011c03a804e808f014c06a92cf005e21d43de80470fae007c19493191e621b7c13086ed0132033c0f78195070a066c17b86190032039c13d83ad07620eac2158351030208bc5f581b3052a08346f440e781aa00bc03ad2cf10ea1b7c74c405381aa4b3c01788750f7a011c3eb801f06523cc436f86ed12a2014c30b80e7019e36c403a40e781aa4b3c01782030596013a00fc25904ba007a06ac02f0dbe016c43a80a990520682053c16504c1023e2398260805f016c047802f0d12210c9e1882909b2104a017c22f005d01762398d5480931bb46f388a924de0ca2017ca9700ba35bc02d80a900ba00bc024808f0d12210c3fc87f309b2085a017c87504be00740178259007210bc414811501a901265f580a900b6029c07380ff03a2012462240ff811e1a244218f350fe21fdc2118281105210b425f94d506821c5a024c05b01ce3cd4241845712da03fc217804881ff3cd424181f712da306c0e08423085e2d9a073c05d1add02a602e805b10ea4f046b7405d80b621d4047885517d602a454b8ab70ce21b340538d63188a07dc08a8823106206fc02e861d01fe0cbca8981eb00d6078407340ffa32e359c37981a702121a9c4f0405d9062215402d815700b9039e4118831065e4f5c2af823481a729b425a81f3023102a654b8beb10aa016c43a81a10dba06fc11d8413011e029c6b18c4503ee02a42ea919703b64f5c77180ff01a608cc0d1945726dd034e286868b12ba548421592928153215443a81a10dba06fc33586c70d5a104c3e386f313c2278c7bb894b11ee029c62281f701a632cc1198d670d1614340e3806b13ae4ec454880e71a79023e04c808f052e2a5c14d8beb037e02a46af8d631cce1b240d885e313c6083440889ab1eba104a14dc1c500b50a5e54b808f1ac6357c02d84571ad62fac364842f034608ca047c05b01762a5c117808f0b022fca047c45701762fcc1c88bf1281213844f2842f04661eac047842d154d0a566f2831d1c790a4e02780f885233334609428f8dae390c2f7855b0cf64f1a03cc88107e9004e00980788513004c358412d802604b211bc013046d0a060098de284ff004c18d427d802609fa13dc013058109e6009830c84ef004c1ce426f80260bc2122c013048909ae0098304842b004c10a425b80261182095c0130255095600982ea84a7004c1dd425180260e9a050c0130141092e0098c148317004c0c5424980260b82120c013057108f6009827880cb004c03241e58026079211dc0131c5108c6009879a845b004c2c340b1802602c2113c0131075088e00983d28443004c716421b8026350a10bc013069908460098c52841f))) (q (ReplayFast.packedGroup 6 0x14a033c0050ea20b1c06e80872b01015e16380991c3a0dea015c02b013100ce1d88357064a014c02b813f033e028a015c0150056004c01980010086002c002806700e617fc02983b507620a64192835700d2015c09f80e1032232840514067805600cc002800b002a019c0c9806d00e3014c1d8813f06ae0642036c015002600140c080e280cf00540158c130066000400580050a4a022c0d480570392361c1f383e90149015e02983b1027e0d5c040402b8e9600141638275003200ac0194051858e1e8c30a85ff0d060ba2019c099000a00cc16383b500a206041c04051802a002c000806704f2148c07380728067000402180330016001402882a500ad019e0c9830f0311015e0078aa680a301c418781a88053148ca2d802880870014157806e80170124005812b008303dc002400b800a002c486800500ae2034036800b0f7202441a9809f00ce049c08f80d10d3e05ac3b2835502260c9417185670e8a02f405b8015031e010c09e95e300ee376c05a81851cb616b40ec810d11e623c493b88e5050a03a405d80a7094e0144121804080ef01dc002400b800a0054009807d00ae001400a801300160ea40c080368123047c09380d103cd00de04c9447281e095c146400b853200540c7810b0e6a015c00280bd101a01b43dc825d0086014c1d880e1064a0d4c1aa8359013e044c0b5875f006e25044a4899513b2260c27485171142002c01c870b01ea16941fb8c7e80fb0ed403bc1810125015e002805700df01241da4057800201bc0024037864a0d5ca85806c802b001400a800100920ed401b805700df02f419082c30275015e01b800500920ed400a800f00ae026401b800500920ed414c801500020dfc034c32506a60d541ac8357039a065c0b18a5100f9015e01b800500920ed40298015027e015c16187310429015e0248015006e001400783b4807b051c0a6807c806f00dc02480350b16015c00a8dfd00a609ac129814727ba080201bc035013247dc1489258806b012407c40278302084a00bc1630642055200ac049000a016c43a802700b6014c00b8015044e06bc41980cb049d009e61681e91159005e3a78005002e496427f84f90032013c3dc82f706b20be40ec805a804701dc18381cc802f00543a780050a2e039c2c485390f0a4ff43ed92552b864eec12280d1065a1edc118812b002e006401a80230d8a009c0a9803700a60ed41d8813f05320c9401e814106ba08a40e181330506018c2f98947049a23840eb8096806f00140c08140804f145c92a8a81048a04ac1558737046e1d6c3c389fb126a58f2011c1b7026e0c1c0dd40158b2a03343c2872501a202441b840058046005400280570b2a1d3c4f7840101f603040628785065a1082002c0990142004c03786e9000a005401180d1004e1c8c3c287690ede03c40778585009e00dc0cd840906122a9c034815d06da4aac05785ea80d301a41454027804e02863788005004605dc01f80b880df1ba400280150046096402a875100de05dc2c885ff12ca1e143ed80fb00e60344196816101624772037c023002a27743788013004e1e3c3c68011802202e2013c013002a036c341868529cd001604c802300de03e400280cf004d0016029839917d6001402d406f802a52a4011401580de005401180bf01da0c0406f80a100e5005600a804903ba008a037c023017e03b418080150092014c0378f330b16101c20e8145020103b601180bf00aa012407c891527ba008c00a858b00a602fc2b3820f1746008c0378276817f008c00a80490272030c07c858f02720c2438640a18046005402480f90bf2026200ac04900a60004011825b017e040c08280f9283e4f74050825500ae00540a8818302de17b402281350a66264c01b80ed064a2cca082c0230092014c12d80bf0209040e011804900a6096c05f807302060416a0f818a8207012408180530046096c05f8151283e0952081c05304b6008c9c280ce81cf4d2404c40238092008a06ec5ff0131034636c80988163049c0b88525034902469a38098810f17f404c402380a602c401180990de2021c3dc80c7180a500417c95a10171021e0e783e90132021637880cb0171008e02980b1047e301400080dd010e039c04880990dd217e431386d700e604d4046808501a2008c1b682f28047040c0a58163032e2284011410382de0d2409740dd80a602c406e823f018e00ae015809881bb014c05880dd039e1ee46918037154e0e843ed40e78262052c0d540dd8ea21f6c3da809907d20a32043c087017a0e6406e8bea80df04f400980e701f2164400082550606245403741018002095418195ed00dd039e09e80130132040405f82d90b2247dc0008073062a507c07341018132051409e81910102149403991f701f103fe04c86f107c602e2071c093083614940bf40df810e037c08140d1813e03b40a581cc812303fc06880e3029a0242068c1510296034207fc087016a053c05e40fd810214940c840e784aa09242928148814b02940bc86210201039603680a3053a01fa06fc5250305004e2a6801300e5035621582468193149403940b3839e07f413d81e680d72a041ef82e280a701244164051988202ec5d34049805e016c10e80cb0db2032497f808f090601ac02d821d011e012425c8a91095e1b649a3807325fe08cc06480530196) (q (ReplayFast.packedGroup 6 0x1ee417c80190042001c05583790e9a0212003c0130092000400280030f720be400381ed0dfd001e341868709ad000e001800b039e1d4416d8000800b000405680130006002c059823d003600ba001c0010092035c000804b009200d4027800901d603cc0268a1080030004002800b0026000c386813901860c22001c001000a0124009800304960a4a001c02f0002012400980f90b22161411c8701006206643238404800300bc0058005040a073c3dc80030fb61d3410880010e8a52fc00981a110b621ec18f800e8007002c0028205039e07f413d80130006013472d40038016001410280030afe004c059827b047a0124700801b0135000e01786f10016001400982050166073c02980030fb2031c0328c0503b202e2002c049000e24540038013000a53440064005805e47dc0398007005e014c0058013002249141448751000a249c1bd8016802309c4147825904e6016438e80070016004c04280330512221c02d895106523a7429e88a8800f00bc008831f000d0046005801d047e1d4400987db10f23a62003c00b003a00bc378800106ee08fc3eb91f700e6001c00a826f0a4a004413f4007805e47dc024801300b6001c018401d805e01540248013009a1c3407c85910b0a011c1c64017954e07541cb808d071d00563a785890fb5003e02e8d6e8017008c00b800b001e00dc0278e1104a5003e037800b002e003a005c01501a600740058015288e00ba005c017002a013c28e8013003a06040ba800b058e49143d18ddb0151002e03980231202002a00ec015076200ac1ad805a803701e402d4015802a006c138806e803700543a88124802b005c0118013005e0f2c0fc8015076e0ec40c0803e802b4ff400d80150769006e1d4806e802b005c00a802300260ea407c81f90c0a180c9cd805b011e12f406a4017802e0d5412e8024802b005400bc0490761002e000801700160c2c74140178052043a00ac049005e00b41da80150036007400c80230de20c7c00b801f06aa010200fc0f9076a006c00e8019003e02742f9879500d609e200fc0f9076a007c163816105c6050a00fc0f9076a0b0c12240178dd6004c3be809d002e016c01c88750ff601e46f394a6802b00b40118027002a012407c801f04f218241ee805a803f00b40138015009203e4011803703f218249fe805b0ff6007c065931903d227fc1fb4037809203da014d0190616464a00ac027005a008c00a81230bea045c01480fb04f10056013802d004603e400a803703f100560168015006f17cc0174027805a005c1ab835506a60d6412e86eb0026174c3288515004e013401b86c4804f00b401d8e1104ba0d5c1ac8355007a009c016915f0de2010604780b8807b00ec01785f701ed00de19a8082805b00b42f7802e805b00bc378802c8047175401180730092014c2f485df006e0ec40be802d81721fec06d9219005900ee1ac83570b9d00de011807300a617a454b403390664962015c25904ba013a014c50d002637fc2e68a810d7e1d340d040158a1a1bac1da8015058a0b1c0dc864f1409008e01785d52691005e128803a802b0ed416282c70a99004e36c802e8017404479490190a9a0322002d63f0af9000600080ff0009000600b800b004600ac000806d00fd00060198023002e002c00a80050002014c1da83b100e204fc07082d1056e0c940518ca1010100060148001006600140098181154e0ea401b401380520054002801305a22a9a014c00100661ee40118017001600540158e7f000a0a6414e8265076a0eb4192835306b209f4072817302b20b8c05b8567010e00a406c4033802e002c011802b00da04b2011c0170002002c00a802b000a2034019832506ba00f40b68053076a03840218307004601040c4404381c205240e1804199420b44116403d80560004002880d002e002c0fc814d00a500ce0008005101a005c01583b102d2082a00bc00500a604f41da82d1000a002c00a802b1cfe064c0a98053027a0ed41d8832503520a643a1826d126649f414182b7039900060058015005639fc002800102860104019801304820114291899d11c6005c02b803d042a018402880430129015e1ab9229075a0ec40e68299027a018c04a4017800201144ce88e30a46050c190814d002e08541ab9229075a070c14c8840802f05340228997137e148c2b6873b022205ec00b829906b20eb2019c02b0016001401980270286014c1d8813f06ae0852019c033013101460a9814300020c941a98359039a005c14e83c12a3d00ce0d58033005607ec0a1800500a206042ff80570db2095c4b281610ec1015e1d4831f0f4501460158143000200141da83b1053201a2019c0150056000402081430016001410d852500e600cc0a982ab013217fc03483b0806700ac10d800b002a0004020852500e6050c00280dd0065010e14c83ac80670ec41a980328083064c1908148805700ac00a80050082010c02b8012808700ac021800b002a064c03381a90a4a037403940438056010c005800500ee01ec16383b500ce001400a800b008600ac03b807b00be0b1c1da80510d12036c04c405180a2026202fc2c7076a1d443d195811052088c0b6818100bd01ee00a8005002601ec020816d01f901ee3a8807301ee04f40b685fb0322020405192551502022403d833f02b501de005806d827e) (ReplayFast.packedGroup 0 0x984000800b0826004c386887910f60fa403a4001805e012400080050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39132 : (runProg 6 (evenMask 217) (s39132,get4 s39132 0) p39132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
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
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h86 h90 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39132 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2836 u120 120),Z7002,(R u1 Z3 1)⟩,⟨(R u109 Z657 109),Z3800,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1382 u28 28),(R (R (R Z5183 u56 56) u78 78) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2096 u120 120),Z6076,(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨Z141,(R u109 Z3147 109),Z7195,Z141⟩,⟨Z959,(R (R (R Z4355 u56 56) u86 86) u120 120),Z959,Z959⟩,⟨(R u126 (R u90 Z1552 90) 126),Z5384,(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,⟨(R u107 Z2272 107),(R Z6282 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z304,Z3397,(R Z7377 u16 16),Z304⟩,⟨Z1098,(R Z4784 u86 86),Z1098,Z1098⟩,⟨Z1782,(R (R Z5573 u56 56) u120 120),Z1782,Z1782⟩,⟨(R Z2485 u128 128),Z6588,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z399,Z3603,Z7584,Z399⟩,⟨Z1198,(R Z5020 u96 96),Z1198,Z1198⟩,⟨Z1973,(R (R Z5813 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2648,Z6851,Z2648,Z2648⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u90 Z2976 90),Z7031,(R u65 Z24 65)⟩,⟨(R Z747 u16 16),Z3849,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 (R u90 Z1442 90) 92),(R Z5225 u96 96),(R u92 (R u90 Z1442 90) 92),(R u92 (R u90 Z1442 90) 92)⟩,⟨Z2175,Z6126,Z2175,Z2175⟩⟩,⟨⟨Z184,(R u64 Z3220 64),(R Z7301 u16 16),Z184⟩,⟨Z995,(R Z4514 u96 96),Z995,Z995⟩,⟨Z1587,(R Z5428 u86 86),Z1587,Z1587⟩,⟨(R u45 Z2308 45),Z6330,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z335,Z3455,Z7414,Z335⟩,⟨Z1114,(R (R Z4855 u56 56) u120 120),Z1114,Z1114⟩,⟨Z1849,(R Z5671 u96 96),Z1849,Z1849⟩,⟨(R u113 Z2513 113),Z6718,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z466,Z3652,Z7655,Z466⟩,⟨(R Z1224 u56 56),Z5055,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1994,Z5856,Z1994,Z1994⟩,⟨(R Z2679 u120 120),Z6897,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u107 Z3028 107),Z7069,(R u1 Z41 1)⟩,⟨Z810,(R (R Z4035 u56 56) u120 120),Z810,Z810⟩,⟨Z1477,(R Z5270 u96 96),Z1477,Z1477⟩,⟨(R u43 Z2223 43),Z6182,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3319,(R Z7321 u16 16),(R u65 Z225 65)⟩,⟨Z1025,Z4632,Z1025,Z1025⟩,⟨(R Z1620 u96 96),(R Z5482 u86 86),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u109 Z2326 109),Z6386,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z356,Z3500,Z7453,Z356⟩,⟨Z1162,Z4895,Z1162,Z1162⟩,⟨Z1880,(R Z5716 u96 96),Z1880,Z1880⟩,⟨(R u49 Z2531 49),(R Z6770 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3694,Z7774,(R u43 Z531 43)⟩,⟨(R Z1276 u26 26),(R (R Z5099 u78 78) u86 86),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2029,Z5978,Z2029,Z2029⟩,⟨(R u113 Z2725 113),(R Z6930 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3092,Z7140,(R u1 Z89 1)⟩,⟨Z883,(R (R (R Z4176 u56 56) u78 78) u120 120),Z883,Z883⟩,⟨Z1507,Z5311,Z1507,Z1507⟩,⟨(R u107 Z2240 107),(R Z6244 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z263,Z3357,(R Z7341 u16 16),Z263⟩,⟨Z1051,(R (R Z4712 u56 56) u120 120),Z1051,Z1051⟩,⟨Z1742,(R Z5522 u96 96),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6458,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z383,Z3550,Z7508,Z383⟩,⟨Z1182,(R (R (R Z4962 u56 56) u86 86) u120 120),Z1182,Z1182⟩,⟨(R u109 Z1931 109),(R Z5761 u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2586 49),Z6806,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3758,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1344 90) 92),(R Z5147 u78 78),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨Z2058,Z6030,Z2058,Z2058⟩,⟨Z2803,Z6962,Z2803,Z2803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u113 Z2921 113),Z7006,(R u1 Z8 1)⟩,⟨(R u109 Z664 109),Z3816,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u92 Z1387 92),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R Z2101 u120 120),Z6096,(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z158,(R u126 Z3193 126),Z7234,Z158⟩,⟨Z968,(R (R Z4406 u56 56) u120 120),Z968,Z968⟩,⟨Z1575,Z5402,Z1575,Z1575⟩,⟨(R u107 Z2276 107),Z6296,(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z320,Z3412,(R Z7383 u16 16),Z320⟩,⟨Z1102,(R (R Z4795 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u43 Z1802 43),(R (R Z5583 u56 56) u120 120),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2492 49),Z6612,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z403,Z3616,Z7600,Z403⟩,⟨Z1202,Z5031,Z1202,Z1202⟩,⟨Z1981,(R (R Z5828 u56 56) u120 120),Z1981,Z1981⟩,⟨Z2652,Z6857,Z2652,Z2652⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 (R u90 Z2985 90) 126),(R Z7053 u16 16),(R u65 Z28 65)⟩,⟨Z752,Z3860,Z752,Z752⟩,⟨(R u92 Z1449 92),Z5247,(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨Z2179,Z6138,Z2179,Z2179⟩⟩,⟨⟨Z188,(R Z3258 u128 128),(R Z7305 u16 16),Z188⟩,⟨Z1002,(R (R Z4539 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1592,(R Z5451 u86 86),Z1592,Z1592⟩,⟨(R u45 Z2312 45),Z6340,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z343,Z3462,Z7419,Z343⟩,⟨Z1150,(R Z4863 u96 96),Z1150,Z1150⟩,⟨Z1858,(R (R Z5689 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2517 113),Z6725,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3671,Z7669,(R Z483 u26 26)⟩,⟨Z1233,(R Z5067 u78 78),Z1233,Z1233⟩,⟨Z2002,(R (R Z5865 u56 56) u120 120),Z2002,Z2002⟩,⟨(R u49 Z2688 49),Z6908,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u107 Z3037 107),Z7083,(R u1 Z45 1)⟩,⟨(R (R Z826 u78 78) u96 96),Z4102,(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1487,(R Z5276 u96 96),Z1487,Z1487⟩,⟨(R u107 Z2227 107),Z6204,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3323,(R Z7326 u16 16),(R u65 Z233 65)⟩,⟨(R u92 Z1029 92),(R (R Z4660 u56 56) u120 120),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1624,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1624,Z1624⟩,⟨(R u45 Z2330 45),Z6404,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z363,Z3506,Z7457,Z363⟩,⟨Z1166,Z4902,Z1166,Z1166⟩,⟨Z1884,(R (R Z5728 u56 56) u120 120),Z1884,Z1884⟩,⟨(R u113 Z2551 113),Z6779,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3712,Z7782,(R u107 Z548 107)⟩,⟨(R u90 Z1281 90),(R (R Z5105 u78 78) u96 96),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2041,Z5996,Z2041,Z2041⟩,⟨Z2744,Z6937,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3099 u128 128),(R Z7173 u16 16),(R u1 Z102 1)⟩,⟨(R Z905 u26 26),Z4236,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1515,Z5356,Z1515,Z1515⟩,⟨(R u43 Z2244 43),(R Z6252 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z269,Z3376,(R Z7348 u16 16),Z269⟩,⟨Z1067,Z4745,Z1067,Z1067⟩,⟨Z1754,(R Z5532 u96 96),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6480,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z387,Z3559,Z7534,Z387⟩,⟨Z1186,Z4997,Z1186,Z1186⟩,⟨Z1947,(R Z5773 u96 96),Z1947,Z1947⟩,⟨(R u113 Z2602 113),Z6814,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u92 Z603 92),Z3763,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R (R Z5152 u78 78) u96 96),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨Z2067,(R Z6038 u16 16),Z2067,Z2067⟩,⟨(R Z2809 u56 56),Z6966,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2946,Z7016,(R u1 Z14 1)⟩,⟨(R Z693 u16 16),Z3821,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1391 92),(R (R Z5204 u56 56) u120 120),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6108 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩⟩,⟨⟨Z162,(R (R u126 Z3205 126) u128 128),Z7278,Z162⟩,⟨Z984,(R (R Z4497 u56 56) u120 120),Z984,Z984⟩,⟨Z1579,Z5409,Z1579,Z1579⟩,⟨(R u45 Z2297 45),Z6304,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z326,Z3432,(R Z7392 u16 16),Z326⟩,⟨Z1106,(R Z4810 u86 86),Z1106,Z1106⟩,⟨(R u107 Z1819 107),(R (R Z5659 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2505 49),Z6630,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3620,Z7612,(R u1 Z414 1)⟩,⟨Z1207,Z5042,Z1207,Z1207⟩,⟨Z1985,Z5836,Z1985,Z1985⟩,⟨Z2668,Z6870,Z2668,Z2668⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R u90 Z2990 90) 126),(R Z7057 u16 16),(R u65 Z32 65)⟩,⟨Z764,Z3868,Z764,Z764⟩,⟨(R u92 Z1459 92),Z5257,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨Z2204,Z6156,Z2204,Z2204⟩⟩,⟨⟨Z192,Z3263,(R Z7311 u16 16),Z192⟩,⟨(R u92 Z1017 92),(R Z4558 u96 96),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1612,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1612,Z1612⟩,⟨(R u109 Z2316 109),Z6356,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z347,Z3467,Z7425,Z347⟩,⟨Z1154,Z4868,Z1154,Z1154⟩,⟨Z1866,Z5701,Z1866,Z1866⟩,⟨(R u49 Z2523 49),Z6742,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3680,Z7683,(R u90 Z505 90)⟩,⟨(R (R (R Z1251 u86 86) u96 96) u120 120),(R (R (R Z5084 u56 56) u78 78) u120 120),(R (R (R Z1251 u86 86) u96 96) u120 120),(R (R (R Z1251 u86 86) u96 96) u120 120)⟩,⟨Z2015,Z5960,Z2015,Z2015⟩,⟨(R u49 Z2700 49),(R Z6918 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u107 Z3045 107),Z7098,(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4124 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1494,(R (R Z5294 u56 56) u120 120),Z1494,Z1494⟩,⟨(R u107 Z2232 107),(R Z6233 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z247,Z3327,(R Z7330 u16 16),Z247⟩,⟨(R u92 Z1033 92),(R (R Z4693 u56 56) u120 120),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u64 Z1640 64),(R Z5496 u86 86),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u45 Z2336 45),Z6420,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z372,Z3522,Z7475,Z372⟩,⟨Z1172,(R Z4927 u96 96),Z1172,Z1172⟩,⟨Z1888,Z5744,Z1888,Z1888⟩,⟨(R u113 Z2555 113),Z6786,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3719,Z7787,(R u107 Z557 107)⟩,⟨(R u90 Z1287 90),(R (R Z5128 u78 78) u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2047,Z6005,Z2047,Z2047⟩,⟨(R Z2757 u56 56),Z6941,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u45 Z3124 45),(R Z7177 u16 16),(R u65 Z117 65)⟩,⟨(R u90 Z923 90),(R (R Z4240 u56 56) u120 120),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1519,Z5372,Z1519,Z1519⟩,⟨(R u43 Z2248 43),(R Z6264 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z286,Z3384,(R Z7363 u16 16),Z286⟩,⟨Z1084,(R Z4757 u78 78),Z1084,Z1084⟩,⟨Z1769,Z5541,Z1769,Z1769⟩,⟨Z2435,Z6514,Z2435,Z2435⟩⟩,⟨⟨Z391,Z3574,Z7567,Z391⟩,⟨Z1190,Z5007,Z1190,Z1190⟩,⟨Z1959,(R (R (R Z5785 u56 56) u96 96) u120 120),Z1959,Z1959⟩,⟨(R u113 Z2612 113),Z6823,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u92 Z611 92),Z3769,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u90 Z1352 90),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2079,Z6050,Z2079,Z2079⟩,⟨Z2827,Z6974,Z2827,Z2827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z2970 u26 26),Z7022,(R u65 Z20 65)⟩,⟨(R Z697 u16 16),Z3842,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1397,(R (R (R Z5218 u56 56) u86 86) u120 120),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6116,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z174,(R u126 Z3209 126),(R Z7296 u16 16),Z174⟩,⟨Z989,Z4502,Z989,Z989⟩,⟨Z1583,Z5416,Z1583,Z1583⟩,⟨(R u45 Z2304 45),Z6318,(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨Z331,Z3439,Z7406,Z331⟩,⟨Z1110,Z4838,Z1110,Z1110⟩,⟨Z1840,(R Z5664 u96 96),Z1840,Z1840⟩,⟨(R u113 Z2509 113),Z6682,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3637,Z7639,(R u65 Z446 65)⟩,⟨Z1215,Z5048,Z1215,Z1215⟩,⟨Z1990,(R (R Z5849 u56 56) u120 120),Z1990,Z1990⟩,⟨(R Z2675 u120 120),Z6888,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u43 Z3009 43),(R Z7064 u16 16),(R u1 Z37 1)⟩,⟨Z774,Z3885,Z774,Z774⟩,⟨Z1468,Z5265,Z1468,Z1468⟩,⟨(R u43 Z2212 43),(R Z6170 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨(R u1 Z200 1),(R u64 Z3283 64),(R Z7316 u16 16),(R u1 Z200 1)⟩,⟨Z1021,(R (R (R Z4575 u56 56) u96 96) u120 120),Z1021,Z1021⟩,⟨Z1616,(R Z5476 u86 86),Z1616,Z1616⟩,⟨(R u109 Z2322 109),Z6370,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z351,Z3493,Z7430,Z351⟩,⟨Z1158,(R (R Z4879 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1875,(R Z5711 u96 96),Z1875,Z1875⟩,⟨(R u49 Z2527 49),(R Z6765 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3686,Z7769,(R u43 Z519 43)⟩,⟨Z1266,(R (R Z5090 u78 78) u86 86),Z1266,Z1266⟩,⟨Z2021,Z5970,Z2021,Z2021⟩,⟨(R u113 Z2714 113),(R Z6923 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3057 64),Z7114,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4172 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1501,(R (R Z5303 u56 56) u120 120),Z1501,Z1501⟩,⟨(R u107 Z2236 107),(R Z6238 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z257,Z3345,(R Z7337 u16 16),Z257⟩,⟨Z1042,Z4708,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5503 u56 56) u86 86) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6434,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z379 u16 16),Z3540,Z7492,(R Z379 u16 16)⟩,⟨Z1178,(R (R Z4948 u56 56) u120 120),Z1178,Z1178⟩,⟨(R u45 Z1905 45),Z5751,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2575,Z6794,Z2575,Z2575⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3735,Z7792,(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1336 90) 92),(R (R Z5138 u78 78) u96 96),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨Z2051,Z6010,Z2051,Z2051⟩,⟨(R u126 Z2777 126),Z6947,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u126 (R u109 Z3139 109) 126),(R Z7182 u16 16),(R u65 Z127 65)⟩,⟨Z941,Z4304,Z941,Z941⟩,⟨Z1533,(R Z5376 u96 96),Z1533,Z1533⟩,⟨(R u43 Z2252 43),(R Z6274 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3392,(R Z7367 u16 16),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1093 u86 86),(R Z4765 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1778,(R Z5550 u96 96),Z1778,Z1778⟩,⟨Z2479,Z6572,Z2479,Z2479⟩⟩,⟨⟨Z395,Z3595,Z7572,Z395⟩,⟨Z1194,(R Z5013 u96 96),Z1194,Z1194⟩,⟨Z1966,(R (R Z5803 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u113 Z2617 113),Z6833,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u45 Z625 45),Z3793,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1371,(R Z5175 u78 78),Z1371,Z1371⟩,⟨Z2086,Z6066,Z2086,Z2086⟩,⟨Z2831,Z6978,Z2831,Z2831⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2893,Z7003,(R u1 Z4 1)⟩,⟨(R u109 Z659 109),Z3810,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1383 u28 28),(R Z5184 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2098 u120 120),Z6084,(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨Z146,(R u109 Z3150 109),Z7203,Z146⟩,⟨Z960,(R (R (R Z4356 u56 56) u86 86) u120 120),Z960,Z960⟩,⟨Z1572,(R (R Z5386 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u107 Z2273 107),(R Z6286 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z308,Z3399,(R Z7379 u16 16),Z308⟩,⟨Z1099,(R Z4789 u96 96),Z1099,Z1099⟩,⟨Z1784,(R (R Z5577 u56 56) u120 120),Z1784,Z1784⟩,⟨(R Z2486 u128 128),Z6594,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z400,Z3613,Z7597,Z400⟩,⟨Z1199,Z5021,Z1199,Z1199⟩,⟨Z1975,Z5815,Z1975,Z1975⟩,⟨(R Z2649 u56 56),Z6852,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 (R u90 Z2979 90) 126),Z7032,(R u65 Z25 65)⟩,⟨(R Z748 u16 16),Z3854,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 (R u90 Z1443 90) 92),(R (R Z5231 u56 56) u120 120),(R u92 (R u90 Z1443 90) 92),(R u92 (R u90 Z1443 90) 92)⟩,⟨Z2176,Z6128,Z2176,Z2176⟩⟩,⟨⟨Z185,Z3237,(R Z7302 u16 16),Z185⟩,⟨Z996,(R Z4516 u96 96),Z996,Z996⟩,⟨Z1588,(R Z5445 u86 86),Z1588,Z1588⟩,⟨(R u45 Z2309 45),Z6334,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z336,Z3456,Z7415,Z336⟩,⟨Z1115,(R Z4859 u96 96),Z1115,Z1115⟩,⟨Z1850,(R (R Z5676 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2514 113),Z6719,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z472,Z3653,Z7656,Z472⟩,⟨(R Z1225 u56 56),(R (R Z5058 u78 78) u86 86),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1995,(R (R Z5857 u56 56) u120 120),Z1995,Z1995⟩,⟨(R Z2680 u120 120),(R Z6901 u16 16),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u107 Z3031 107),Z7070,(R u1 Z42 1)⟩,⟨Z812,(R (R Z4036 u56 56) u120 120),Z812,Z812⟩,⟨Z1478,(R Z5271 u96 96),Z1478,Z1478⟩,⟨(R u43 Z2224 43),Z6188,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨(R u65 Z226 65),Z3320,(R Z7323 u16 16),(R u65 Z226 65)⟩,⟨(R u92 Z1026 92),(R (R Z4634 u56 56) u120 120),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R Z1621 u96 96),(R Z5483 u86 86),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 Z2327 109),Z6390,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z357,Z3501,Z7454,Z357⟩,⟨Z1163,Z4897,Z1163,Z1163⟩,⟨Z1881,Z5719,Z1881,Z1881⟩,⟨(R u49 Z2532 49),(R Z6773 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3707,Z7776,(R u107 Z542 107)⟩,⟨(R Z1278 u26 26),(R (R Z5101 u78 78) u86 86),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2032,Z5980,Z2032,Z2032⟩,⟨(R u113 Z2726 113),Z6932,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u92 Z3093 92),Z7141,(R u1 Z91 1)⟩,⟨Z895,(R Z4178 u78 78),Z895,Z895⟩,⟨Z1509,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1509,Z1509⟩,⟨(R u107 Z2241 107),(R Z6246 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z264,Z3359,(R Z7344 u16 16),Z264⟩,⟨Z1063,(R (R Z4718 u56 56) u120 120),Z1063,Z1063⟩,⟨Z1746,(R (R Z5528 u56 56) u120 120),Z1746,Z1746⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6460,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z384,Z3553,Z7531,Z384⟩,⟨Z1183,(R Z4965 u86 86),Z1183,Z1183⟩,⟨(R u109 Z1936 109),(R (R (R Z5764 u56 56) u96 96) u120 120),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2587 49),Z6809,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3759,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 (R u90 Z1345 90) 92),(R (R Z5149 u78 78) u96 96),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨Z2060,Z6032,Z2060,Z2060⟩,⟨Z2804,Z6963,Z2804,Z2804⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u113 Z2928 113),Z7007,(R u1 Z9 1)⟩,⟨(R Z665 u78 78),Z3817,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1388 92),Z5197,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2102,Z6102,Z2102,Z2102⟩⟩,⟨⟨Z159,(R u126 Z3201 126),Z7259,Z159⟩,⟨Z969,(R (R Z4408 u56 56) u120 120),Z969,Z969⟩,⟨Z1576,(R (R Z5404 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u107 Z2277 107),Z6298,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z321,Z3413,(R Z7384 u16 16),Z321⟩,⟨Z1103,(R (R Z4803 u86 86) u96 96),Z1103,Z1103⟩,⟨Z1807,Z5585,Z1807,Z1807⟩,⟨(R u49 Z2495 49),Z6616,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z404,Z3617,Z7601,Z404⟩,⟨Z1203,(R (R Z5032 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1982,Z5831,Z1982,Z1982⟩,⟨Z2662,Z6860,Z2662,Z2662⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2986,(R Z7054 u16 16),(R u65 Z29 65)⟩,⟨Z753,Z3861,Z753,Z753⟩,⟨(R u92 (R u90 Z1453 90) 92),(R Z5248 u96 96),(R u92 (R u90 Z1453 90) 92),(R u92 (R u90 Z1453 90) 92)⟩,⟨Z2201,Z6140,Z2201,Z2201⟩⟩,⟨⟨Z189,(R Z3260 u128 128),(R Z7307 u16 16),Z189⟩,⟨Z1005,(R (R Z4540 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1609,(R Z5453 u86 86),Z1609,Z1609⟩,⟨(R u109 Z2313 109),Z6342,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z344,Z3463,Z7420,Z344⟩,⟨Z1151,(R (R (R Z4864 u56 56) u96 96) u120 120),Z1151,Z1151⟩,⟨Z1859,(R (R Z5694 u56 56) u120 120),Z1859,Z1859⟩,⟨(R u113 Z2518 113),(R Z6732 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3672,Z7674,(R Z484 u26 26)⟩,⟨(R (R Z1248 u86 86) u96 96),(R (R (R Z5069 u56 56) u78 78) u120 120),(R (R Z1248 u86 86) u96 96),(R (R Z1248 u86 86) u96 96)⟩,⟨Z2003,(R (R Z5870 u56 56) u120 120),Z2003,Z2003⟩,⟨(R u49 Z2692 49),Z6910,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u107 Z3041 107),Z7086,(R u65 Z62 65)⟩,⟨(R (R Z827 u78 78) u96 96),Z4104,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1488,Z5279,Z1488,Z1488⟩,⟨(R u107 Z2228 107),Z6206,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3324,(R Z7327 u16 16),(R u65 Z237 65)⟩,⟨(R u92 Z1030 92),Z4676,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1627,(R Z5491 u86 86),Z1627,Z1627⟩,⟨(R u45 Z2331 45),Z6406,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z365,Z3517,Z7458,Z365⟩,⟨Z1167,(R Z4915 u78 78),Z1167,Z1167⟩,⟨Z1885,(R (R Z5739 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2552 113),Z6780,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3715,Z7783,(R u107 Z551 107)⟩,⟨(R u90 Z1283 90),(R (R (R Z5111 u56 56) u78 78) u120 120),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2043,Z5998,Z2043,Z2043⟩,⟨Z2753,Z6938,Z2753,Z2753⟩⟩⟩,⟨⟨⟨Z113,Z3105,(R Z7174 u16 16),Z113⟩,⟨Z906,(R (R Z4237 u56 56) u120 120),Z906,Z906⟩,⟨Z1516,(R (R Z5359 u56 56) u120 120),Z1516,Z1516⟩,⟨(R u43 Z2245 43),(R Z6258 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z270,Z3378,(R Z7349 u16 16),Z270⟩,⟨Z1068,(R (R Z4747 u56 56) u120 120),Z1068,Z1068⟩,⟨Z1755,Z5537,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6484,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z388,Z3560,Z7535,Z388⟩,⟨Z1187,(R (R Z4998 u56 56) u120 120),Z1187,Z1187⟩,⟨Z1949,(R (R (R Z5775 u56 56) u96 96) u120 120),Z1949,Z1949⟩,⟨(R u113 Z2603 113),Z6815,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u92 Z605 92),Z3764,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R Z2072 u56 56),(R Z6040 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2810 u56 56),Z6967,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2949,Z7017,(R u1 Z16 1)⟩,⟨(R Z694 u16 16),Z3823,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1393 92),Z5207,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6110,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z163,(R (R u126 Z3206 126) u128 128),(R Z7293 u16 16),Z163⟩,⟨Z985,(R (R Z4498 u56 56) u120 120),Z985,Z985⟩,⟨Z1580,Z5411,Z1580,Z1580⟩,⟨(R u45 Z2299 45),Z6306,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z328,Z3433,(R Z7393 u16 16),Z328⟩,⟨Z1107,(R Z4816 u96 96),Z1107,Z1107⟩,⟨(R u107 Z1827 107),Z5660,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2506 113),Z6634,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3632,Z7618,(R u1 Z423 1)⟩,⟨Z1209,(R (R Z5043 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1986,(R (R Z5839 u56 56) u120 120),Z1986,Z1986⟩,⟨Z2669,Z6871,Z2669,Z2669⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 (R u90 Z2991 90) 126),(R Z7059 u16 16),(R u65 Z34 65)⟩,⟨Z767,Z3875,Z767,Z767⟩,⟨(R (R u92 Z1464 92) u96 96),(R Z5258 u96 96),(R (R u92 Z1464 92) u96 96),(R (R u92 Z1464 92) u96 96)⟩,⟨Z2205,Z6158,Z2205,Z2205⟩⟩,⟨⟨Z193,(R u64 Z3270 64),(R Z7312 u16 16),Z193⟩,⟨Z1018,(R Z4572 u96 96),Z1018,Z1018⟩,⟨Z1613,(R Z5463 u86 86),Z1613,Z1613⟩,⟨(R u109 Z2317 109),Z6358,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z348,Z3488,Z7426,Z348⟩,⟨Z1155,Z4870,Z1155,Z1155⟩,⟨Z1869,(R (R Z5702 u56 56) u120 120),Z1869,Z1869⟩,⟨(R u49 Z2524 49),(R Z6748 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3682,Z7699,(R Z507 u78 78)⟩,⟨(R (R Z1252 u96 96) u120 120),(R Z5085 u78 78),(R (R Z1252 u96 96) u120 120),(R (R Z1252 u96 96) u120 120)⟩,⟨Z2017,Z5962,Z2017,Z2017⟩,⟨(R u113 Z2708 113),(R Z6919 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3047,Z7103,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4150 u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1497,Z5297,Z1497,Z1497⟩,⟨(R u107 Z2233 107),(R Z6234 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z249,Z3328,(R Z7332 u16 16),Z249⟩,⟨Z1034,(R (R Z4694 u56 56) u120 120),Z1034,Z1034⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5498 u86 86),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u45 Z2338 45),Z6422,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R Z375 u16 16),Z3524,Z7479,(R Z375 u16 16)⟩,⟨Z1175,Z4932,Z1175,Z1175⟩,⟨Z1889,Z5746,Z1889,Z1889⟩,⟨(R u113 Z2556 113),Z6787,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3721,Z7788,(R u107 Z558 107)⟩,⟨Z1306,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1306,Z1306⟩,⟨Z2048,Z6006,Z2048,Z2048⟩,⟨(R Z2759 u62 62),Z6942,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u45 Z3125 45),(R Z7179 u16 16),(R u65 Z118 65)⟩,⟨(R u90 Z924 90),Z4252,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1521,(R Z5373 u96 96),Z1521,Z1521⟩,⟨(R u43 Z2249 43),(R Z6266 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3385,(R Z7364 u16 16),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1089 u86 86),(R (R Z4758 u78 78) u96 96),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1770,(R Z5544 u96 96),Z1770,Z1770⟩,⟨(R Z2457 u16 16),Z6518,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z392,Z3575,Z7569,Z392⟩,⟨Z1191,(R (R Z5008 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1962,Z5790,Z1962,Z1962⟩,⟨(R u113 Z2613 113),Z6824,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z613,Z3771,Z613,Z613⟩,⟨(R u90 Z1353 90),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2080,Z6052,Z2080,Z2080⟩,⟨Z2828,Z6975,Z2828,Z2828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2971 u26 26) u62 62),Z7023,(R u65 Z21 65)⟩,⟨Z724,Z3845,Z724,Z724⟩,⟨Z1403,(R Z5221 u86 86),Z1403,Z1403⟩,⟨Z2155,Z6118,Z2155,Z2155⟩⟩,⟨⟨Z176,(R (R u126 Z3210 126) u128 128),(R Z7298 u16 16),Z176⟩,⟨Z990,Z4504,Z990,Z990⟩,⟨Z1584,(R Z5420 u86 86),Z1584,Z1584⟩,⟨(R u45 Z2305 45),Z6320,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z332,Z3451,Z7407,Z332⟩,⟨Z1111,(R Z4839 u96 96),Z1111,Z1111⟩,⟨Z1841,(R Z5665 u96 96),Z1841,Z1841⟩,⟨(R u113 Z2510 113),Z6694,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z455,Z3639,Z7652,Z455⟩,⟨Z1218,Z5050,Z1218,Z1218⟩,⟨Z1991,Z5851,Z1991,Z1991⟩,⟨(R Z2676 u120 120),Z6889,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u43 Z3015 43),(R Z7065 u16 16),(R u1 Z38 1)⟩,⟨Z775,Z3889,Z775,Z775⟩,⟨Z1471,Z5267,Z1471,Z1471⟩,⟨(R u43 Z2213 43),(R Z6172 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨(R u1 Z205 1),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R Z7317 u16 16),(R u1 Z205 1)⟩,⟨Z1022,(R (R (R Z4576 u56 56) u96 96) u120 120),Z1022,Z1022⟩,⟨Z1617,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1617,Z1617⟩,⟨(R u109 Z2323 109),Z6372,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z352,Z3495,Z7431,Z352⟩,⟨Z1159,(R (R Z4885 u56 56) u120 120),Z1159,Z1159⟩,⟨Z1876,(R Z5712 u96 96),Z1876,Z1876⟩,⟨(R u49 Z2528 49),(R Z6766 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3688,Z7771,(R u43 Z521 43)⟩,⟨Z1267,(R (R Z5096 u78 78) u86 86),Z1267,Z1267⟩,⟨Z2022,Z5972,Z2022,Z2022⟩,⟨(R u113 Z2718 113),(R Z6924 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3063 64),Z7137,(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4173 u56 56) u78 78) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1503,Z5306,Z1503,Z1503⟩,⟨(R u107 Z2237 107),(R Z6240 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z258,Z3351,(R Z7338 u16 16),Z258⟩,⟨Z1044,(R (R Z4709 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5505 u56 56) u86 86) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2360 109),Z6438,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z380,Z3545,Z7503,Z380⟩,⟨Z1179,(R Z4954 u86 86),Z1179,Z1179⟩,⟨(R u109 Z1918 109),(R Z5753 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2576 49),Z6797,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3737,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z5143 u78 78),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨Z2053,Z6014,Z2053,Z2053⟩,⟨(R (R Z2783 u86 86) u120 120),Z6950,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u126 (R u109 Z3141 109) 126),(R Z7184 u16 16),(R u65 Z128 65)⟩,⟨Z954,Z4312,Z954,Z954⟩,⟨(R Z1540 u26 26),(R Z5377 u96 96),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u107 Z2269 107),(R Z6276 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3393,(R Z7368 u16 16),(R (R Z298 u78 78) u86 86)⟩,⟨Z1094,(R Z4769 u86 86),Z1094,Z1094⟩,⟨Z1779,Z5551,Z1779,Z1779⟩,⟨(R Z2482 u128 128),Z6574,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z396,Z3598,Z7573,Z396⟩,⟨Z1195,(R Z5014 u96 96),Z1195,Z1195⟩,⟨Z1967,(R (R Z5807 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2626,Z6848,Z2626,Z2626⟩⟩,⟨⟨(R u45 Z627 45),Z3794,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1372,(R Z5177 u78 78),Z1372,Z1372⟩,⟨Z2088,Z6068,Z2088,Z2088⟩,⟨Z2833,Z6979,Z2833,Z2833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u49 Z2898 49),Z7004,(R u1 Z5 1)⟩,⟨(R u109 Z660 109),Z3811,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1384 u28 28),(R Z5186 u78 78),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2099 u120 120),Z6088,(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨Z148,(R u109 Z3151 109),Z7215,Z148⟩,⟨Z962,(R Z4358 u86 86),Z962,Z962⟩,⟨Z1573,(R (R Z5393 u56 56) u120 120),Z1573,Z1573⟩,⟨(R u107 Z2274 107),(R Z6288 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩⟩,⟨⟨Z309,Z3401,(R Z7380 u16 16),Z309⟩,⟨Z1100,Z4791,Z1100,Z1100⟩,⟨(R u43 Z1789 43),Z5578,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2490 49),Z6608,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z401,Z3614,Z7598,Z401⟩,⟨Z1200,Z5023,Z1200,Z1200⟩,⟨Z1979,(R (R Z5819 u56 56) u120 120),Z1979,Z1979⟩,⟨(R Z2650 u56 56),Z6853,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u126 Z2983 126),(R Z7037 u16 16),(R u65 Z26 65)⟩,⟨(R Z749 u16 16),Z3858,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 Z1447 92),Z5232,(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨Z2177,Z6134,Z2177,Z2177⟩⟩,⟨⟨Z186,Z3252,(R Z7303 u16 16),Z186⟩,⟨Z999,Z4536,Z999,Z999⟩,⟨Z1589,(R Z5449 u86 86),Z1589,Z1589⟩,⟨(R u45 Z2310 45),Z6336,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z340,Z3458,Z7417,Z340⟩,⟨Z1148,(R Z4860 u96 96),Z1148,Z1148⟩,⟨Z1853,Z5679,Z1853,Z1853⟩,⟨(R u113 Z2515 113),Z6722,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z477,Z3654,Z7657,Z477⟩,⟨(R Z1226 u56 56),(R (R Z5063 u78 78) u96 96),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1996,(R (R Z5859 u56 56) u120 120),Z1996,Z1996⟩,⟨Z2681,Z6902,Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u107 Z3033 107),Z7073,(R u1 Z43 1)⟩,⟨Z821,Z4076,Z821,Z821⟩,⟨Z1479,(R (R (R Z5273 u56 56) u96 96) u120 120),Z1479,Z1479⟩,⟨(R u43 Z2225 43),Z6198,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3321,(R Z7324 u16 16),(R u65 Z227 65)⟩,⟨Z1027,(R (R Z4636 u56 56) u120 120),Z1027,Z1027⟩,⟨(R Z1622 u96 96),(R (R (R Z5484 u56 56) u86 86) u120 120),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u109 Z2328 109),Z6394,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z359,Z3503,Z7455,Z359⟩,⟨Z1164,(R (R Z4898 u56 56) u120 120),Z1164,Z1164⟩,⟨Z1882,(R (R Z5721 u56 56) u120 120),Z1882,Z1882⟩,⟨(R u113 Z2549 113),(R Z6775 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3708,Z7777,(R u107 Z545 107)⟩,⟨(R Z1279 u26 26),(R Z5103 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2034,Z5984,Z2034,Z2034⟩,⟨Z2731,Z6933,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u92 Z3094 92),Z7142,(R u1 Z92 1)⟩,⟨Z896,Z4224,Z896,Z896⟩,⟨Z1513,Z5333,Z1513,Z1513⟩,⟨Z2242,(R Z6248 u16 16),Z2242,Z2242⟩⟩,⟨⟨Z267,Z3373,(R Z7346 u16 16),Z267⟩,⟨Z1064,(R (R Z4720 u56 56) u120 120),Z1064,Z1064⟩,⟨Z1748,Z5529,Z1748,Z1748⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6464,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z385,Z3555,Z7532,Z385⟩,⟨Z1184,(R (R Z4975 u56 56) u120 120),Z1184,Z1184⟩,⟨Z1939,(R Z5769 u96 96),Z1939,Z1939⟩,⟨(R u49 Z2588 49),Z6810,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u92 Z597 92),Z3760,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 (R u90 Z1346 90) 92),(R (R Z5150 u78 78) u96 96),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨Z2062,Z6034,Z2062,Z2062⟩,⟨Z2806,Z6964,Z2806,Z2806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u113 Z2934 113),Z7009,(R u1 Z11 1)⟩,⟨Z688,Z3818,Z688,Z688⟩,⟨(R u92 Z1389 92),(R Z5198 u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6104,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z160,(R u126 Z3202 126),Z7260,Z160⟩,⟨Z980,Z4470,Z980,Z980⟩,⟨Z1577,Z5405,Z1577,Z1577⟩,⟨(R u107 Z2278 107),Z6300,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z323,Z3417,(R Z7386 u16 16),Z323⟩,⟨Z1104,(R Z4808 u86 86),Z1104,Z1104⟩,⟨(R u107 Z1815 107),(R Z5653 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2496 49),Z6620,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z405,Z3618,Z7602,Z405⟩,⟨Z1204,Z5035,Z1204,Z1204⟩,⟨Z1983,(R (R Z5832 u56 56) u120 120),Z1983,Z1983⟩,⟨Z2663,Z6863,Z2663,Z2663⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u90 Z2988 90),(R Z7055 u16 16),(R u65 Z30 65)⟩,⟨Z756,Z3864,Z756,Z756⟩,⟨(R u92 (R u90 Z1454 90) 92),(R (R Z5254 u56 56) u120 120),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨Z2202,Z6150,Z2202,Z2202⟩⟩,⟨⟨Z190,(R Z3261 u128 128),(R Z7308 u16 16),Z190⟩,⟨Z1008,Z4550,Z1008,Z1008⟩,⟨Z1610,(R Z5456 u86 86),Z1610,Z1610⟩,⟨(R u109 Z2314 109),Z6350,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z345,Z3464,Z7421,Z345⟩,⟨Z1152,(R Z4865 u96 96),Z1152,Z1152⟩,⟨Z1862,(R (R Z5698 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2521 113),Z6736,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u90 Z495 90),Z3674,Z7678,(R u90 Z495 90)⟩,⟨(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R Z5078 u78 78) u96 96),(R (R (R Z1249 u86 86) u96 96) u120 120),(R (R (R Z1249 u86 86) u96 96) u120 120)⟩,⟨Z2006,Z5895,Z2006,Z2006⟩,⟨(R u49 Z2693 49),Z6913,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u107 Z3042 107),Z7092,(R u65 Z63 65)⟩,⟨(R Z828 u96 96),(R (R Z4106 u56 56) u120 120),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1489,(R (R Z5281 u56 56) u120 120),Z1489,Z1489⟩,⟨(R u107 Z2229 107),Z6214,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3325,(R Z7328 u16 16),(R u65 Z239 65)⟩,⟨Z1031,(R (R Z4678 u56 56) u120 120),Z1031,Z1031⟩,⟨(R u64 Z1629 64),(R Z5494 u86 86),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u45 Z2333 45),Z6414,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z366,Z3519,Z7459,Z366⟩,⟨Z1168,(R (R (R Z4917 u56 56) u78 78) u120 120),Z1168,Z1168⟩,⟨Z1886,Z5740,Z1886,Z1886⟩,⟨(R u113 Z2553 113),Z6781,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3716,Z7784,(R u107 Z554 107)⟩,⟨(R u90 Z1284 90),(R Z5112 u78 78),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2044,Z6000,Z2044,Z2044⟩,⟨(R (R Z2755 u56 56) u62 62),Z6939,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u45 Z3119 45),(R Z7175 u16 16),(R u65 Z115 65)⟩,⟨(R Z907 u26 26),(R (R Z4238 u56 56) u120 120),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1517,(R Z5363 u96 96),Z1517,Z1517⟩,⟨(R u43 Z2246 43),(R Z6260 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z272,Z3380,(R Z7350 u16 16),Z272⟩,⟨Z1082,(R Z4751 u78 78),Z1082,Z1082⟩,⟨Z1756,(R (R Z5538 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6498,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z389,Z3561,Z7536,Z389⟩,⟨Z1188,Z5001,Z1188,Z1188⟩,⟨Z1955,(R (R (R Z5779 u56 56) u96 96) u120 120),Z1955,Z1955⟩,⟨(R u113 Z2604 113),Z6820,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u92 Z608 92),Z3765,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u90 Z1350 90),(R (R Z5156 u78 78) u96 96),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2076,Z6042,Z2076,Z2076⟩,⟨(R Z2811 u56 56),Z6968,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2960,Z7018,(R u1 Z18 1)⟩,⟨(R Z695 u16 16),Z3825,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1394 92),(R Z5211 u86 86),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6112,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩⟩,⟨⟨Z164,(R (R u126 Z3207 126) u128 128),(R Z7294 u16 16),Z164⟩,⟨Z986,(R (R Z4499 u56 56) u120 120),Z986,Z986⟩,⟨Z1581,(R (R Z5412 u56 56) u120 120),Z1581,Z1581⟩,⟨(R u45 Z2300 45),Z6314,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z329,Z3434,Z7399,Z329⟩,⟨Z1108,Z4821,Z1108,Z1108⟩,⟨(R u107 Z1828 107),Z5662,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2507 113),Z6638,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z429,Z3633,Z7619,Z429⟩,⟨Z1212,Z5044,Z1212,Z1212⟩,⟨Z1988,(R (R Z5843 u56 56) u120 120),Z1988,Z1988⟩,⟨Z2670,Z6872,Z2670,Z2670⟩⟩⟩,⟨⟨⟨Z35,(R u90 Z2992 90),(R Z7060 u16 16),Z35⟩,⟨Z772,Z3880,Z772,Z772⟩,⟨Z1466,Z5263,Z1466,Z1466⟩,⟨Z2206,Z6162,Z2206,Z2206⟩⟩,⟨⟨Z194,(R u64 Z3271 64),(R Z7313 u16 16),Z194⟩,⟨Z1019,(R (R (R Z4573 u56 56) u96 96) u120 120),Z1019,Z1019⟩,⟨Z1614,(R (R (R (R Z5469 u56 56) u86 86) u96 96) u120 120),Z1614,Z1614⟩,⟨(R u109 Z2320 109),Z6366,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z349,Z3489,Z7428,Z349⟩,⟨Z1156,(R (R Z4872 u56 56) u120 120),Z1156,Z1156⟩,⟨Z1870,(R (R Z5704 u56 56) u120 120),Z1870,Z1870⟩,⟨(R u49 Z2525 49),Z6758,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z512,Z3683,Z7701,Z512⟩,⟨(R (R (R Z1253 u86 86) u96 96) u120 120),(R Z5087 u78 78),(R (R (R Z1253 u86 86) u96 96) u120 120),(R (R (R Z1253 u86 86) u96 96) u120 120)⟩,⟨Z2018,(R Z5966 u16 16),Z2018,Z2018⟩,⟨(R u113 Z2712 113),(R Z6920 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3052,Z7109,(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4158 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1498,(R (R Z5299 u56 56) u120 120),Z1498,Z1498⟩,⟨(R u107 Z2234 107),(R Z6235 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z255,Z3337,(R Z7334 u16 16),Z255⟩,⟨(R u92 Z1035 92),(R (R Z4695 u56 56) u120 120),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5499 u56 56) u86 86) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2356 109),Z6426,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z377 u16 16),Z3525,Z7484,(R Z377 u16 16)⟩,⟨Z1176,(R (R Z4933 u56 56) u120 120),Z1176,Z1176⟩,⟨Z1890,(R (R Z5747 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2557 113),Z6788,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z559,Z3724,Z7789,Z559⟩,⟨(R u92 (R u90 Z1334 90) 92),(R Z5135 u78 78),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨Z2049,Z6007,Z2049,Z2049⟩,⟨(R (R Z2760 u56 56) u62 62),Z6943,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 (R u109 Z3134 109) 126),(R Z7180 u16 16),(R u65 Z125 65)⟩,⟨(R Z932 u86 86),Z4296,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1522,(R Z5374 u96 96),Z1522,Z1522⟩,⟨(R u43 Z2250 43),(R Z6270 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨(R Z295 u78 78),Z3388,(R Z7365 u16 16),(R Z295 u78 78)⟩,⟨(R Z1090 u86 86),(R Z4759 u78 78),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1771,(R Z5545 u96 96),Z1771,Z1771⟩,⟨Z2474,Z6526,Z2474,Z2474⟩⟩,⟨⟨Z393,Z3589,Z7570,Z393⟩,⟨Z1192,Z5009,Z1192,Z1192⟩,⟨Z1964,(R (R Z5792 u56 56) u120 120),Z1964,Z1964⟩,⟨(R u113 Z2614 113),Z6825,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z618,Z3773,Z618,Z618⟩,⟨(R u90 Z1358 90),(R Z5169 u78 78),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2082,Z6054,Z2082,Z2082⟩,⟨Z2829,Z6976,Z2829,Z2829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2972 u26 26) u62 62),Z7025,(R u65 Z22 65)⟩,⟨Z741,Z3847,Z741,Z741⟩,⟨Z1412,Z5223,Z1412,Z1412⟩,⟨Z2171,Z6120,Z2171,Z2171⟩⟩,⟨⟨Z177,Z3211,(R Z7299 u16 16),Z177⟩,⟨Z992,Z4510,Z992,Z992⟩,⟨Z1585,(R Z5426 u86 86),Z1585,Z1585⟩,⟨(R u45 Z2306 45),Z6322,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z333,Z3452,Z7411,Z333⟩,⟨Z1112,(R (R Z4845 u56 56) u120 120),Z1112,Z1112⟩,⟨Z1844,(R Z5666 u96 96),Z1844,Z1844⟩,⟨(R u113 Z2511 113),Z6713,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z459,Z3641,Z7653,Z459⟩,⟨Z1222,(R (R Z5051 u56 56) u120 120),Z1222,Z1222⟩,⟨Z1992,(R (R Z5853 u56 56) u120 120),Z1992,Z1992⟩,⟨(R Z2677 u120 120),Z6892,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u43 Z3016 43),(R Z7066 u16 16),(R u1 Z39 1)⟩,⟨Z776,(R Z3991 u86 86),Z776,Z776⟩,⟨Z1474,(R Z5268 u96 96),Z1474,Z1474⟩,⟨(R u43 Z2214 43),Z6174,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3317,(R Z7318 u16 16),(R u1 Z206 1)⟩,⟨(R u92 Z1023 92),(R Z4578 u96 96),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1618,(R Z5478 u86 86),Z1618,Z1618⟩,⟨(R u109 Z2324 109),Z6374,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z353,Z3496,Z7432,Z353⟩,⟨Z1160,(R (R Z4890 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1877,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1877,Z1877⟩,⟨(R u49 Z2529 49),(R Z6767 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3690,Z7772,(R u43 Z522 43)⟩,⟨Z1270,(R (R Z5097 u78 78) u86 86),Z1270,Z1270⟩,⟨Z2025,Z5974,Z2025,Z2025⟩,⟨(R u113 Z2719 113),(R Z6925 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3076 u28 28),Z7138,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1504,(R (R Z5307 u56 56) u120 120),Z1504,Z1504⟩,⟨(R u107 Z2238 107),(R Z6241 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z261,Z3352,(R Z7339 u16 16),Z261⟩,⟨Z1045,(R (R Z4710 u56 56) u120 120),Z1045,Z1045⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5507 u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6440,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z381,Z3546,Z7504,Z381⟩,⟨Z1180,(R Z4960 u86 86),Z1180,Z1180⟩,⟨(R u109 Z1925 109),(R Z5754 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2577 49),Z6800,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3739,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u90 Z1338 90),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2054,Z6018,Z2054,Z2054⟩,⟨Z2787,Z6955,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u109 Z3143 109),(R Z7185 u16 16),(R u65 Z130 65)⟩,⟨Z957,(R Z4352 u86 86),Z957,Z957⟩,⟨(R (R Z1541 u26 26) u62 62),(R (R (R Z5378 u56 56) u96 96) u120 120),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u107 Z2270 107),(R Z6278 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3394,(R Z7373 u16 16),(R (R Z299 u78 78) u86 86)⟩,⟨Z1096,(R Z4774 u96 96),Z1096,Z1096⟩,⟨Z1780,(R (R Z5562 u56 56) u120 120),Z1780,Z1780⟩,⟨Z2483,Z6582,Z2483,Z2483⟩⟩,⟨⟨Z397,Z3601,Z7574,Z397⟩,⟨Z1196,(R Z5015 u96 96),Z1196,Z1196⟩,⟨Z1969,Z5810,Z1969,Z1969⟩,⟨Z2628,Z6849,Z2628,Z2628⟩⟩,⟨⟨(R u45 Z628 45),Z3795,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1373,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1373,Z1373⟩,⟨Z2090,Z6070,Z2090,Z2090⟩,⟨(R Z2834 u120 120),Z6980,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u49 Z2902 49),Z7005,(R u1 Z7 1)⟩,⟨(R u109 Z663 109),Z3813,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1385 u28 28),(R (R (R Z5187 u56 56) u78 78) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2100 u120 120),Z6092,(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨Z152,(R u126 Z3189 126),Z7229,Z152⟩,⟨Z967,(R Z4360 u86 86),Z967,Z967⟩,⟨Z1574,(R (R Z5399 u56 56) u120 120),Z1574,Z1574⟩,⟨(R u107 Z2275 107),Z6294,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z310,Z3405,(R Z7381 u16 16),Z310⟩,⟨Z1101,Z4793,Z1101,Z1101⟩,⟨(R u43 Z1801 43),(R (R Z5581 u56 56) u120 120),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2491 49),Z6610,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z402,Z3615,Z7599,Z402⟩,⟨Z1201,(R (R Z5025 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1980,(R (R Z5824 u56 56) u120 120),Z1980,Z1980⟩,⟨(R Z2651 u56 56),Z6854,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z2984 126),Z7041,(R u65 Z27 65)⟩,⟨Z750,Z3859,Z750,Z750⟩,⟨(R u92 Z1448 92),Z5234,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨Z2178,Z6136,Z2178,Z2178⟩⟩,⟨⟨Z187,Z3255,(R Z7304 u16 16),Z187⟩,⟨Z1001,(R (R Z4537 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1591,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1591,Z1591⟩,⟨(R u45 Z2311 45),Z6338,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z341,Z3460,Z7418,Z341⟩,⟨Z1149,(R Z4861 u96 96),Z1149,Z1149⟩,⟨Z1856,(R (R Z5683 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2516 113),Z6724,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3656,Z7658,(R Z480 u26 26)⟩,⟨(R Z1227 u56 56),(R Z5066 u78 78),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1997,(R (R Z5863 u56 56) u120 120),Z1997,Z1997⟩,⟨(R u49 Z2682 49),Z6905,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u107 Z3035 107),Z7078,(R u1 Z44 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4082 u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1484,(R Z5274 u96 96),Z1484,Z1484⟩,⟨(R u107 Z2226 107),Z6202,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨(R u65 Z232 65),Z3322,(R Z7325 u16 16),(R u65 Z232 65)⟩,⟨Z1028,Z4646,Z1028,Z1028⟩,⟨(R Z1623 u96 96),(R Z5487 u86 86),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨Z2329,Z6402,Z2329,Z2329⟩⟩,⟨⟨Z360,Z3505,Z7456,Z360⟩,⟨Z1165,(R (R Z4900 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1883,Z5724,Z1883,Z1883⟩,⟨(R u113 Z2550 113),(R Z6777 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3710,Z7778,(R u107 Z547 107)⟩,⟨Z1280,(R Z5104 u78 78),Z1280,Z1280⟩,⟨Z2038,Z5994,Z2038,Z2038⟩,⟨Z2734,Z6934,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u92 Z3098 92),Z7143,(R u1 Z100 1)⟩,⟨(R Z904 u26 26),Z4232,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1514,(R (R Z5336 u56 56) u120 120),Z1514,Z1514⟩,⟨(R u43 Z2243 43),(R Z6250 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z268,Z3375,(R Z7347 u16 16),Z268⟩,⟨Z1065,(R Z4741 u96 96),Z1065,Z1065⟩,⟨Z1749,Z5531,Z1749,Z1749⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6476,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z386,Z3557,Z7533,Z386⟩,⟨Z1185,(R Z4992 u96 96),Z1185,Z1185⟩,⟨Z1943,(R (R (R Z5770 u56 56) u96 96) u120 120),Z1943,Z1943⟩,⟨(R u49 Z2591 49),Z6812,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u92 Z599 92),Z3762,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 (R u90 Z1347 90) 92),(R (R Z5151 u78 78) u96 96),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨Z2064,Z6036,Z2064,Z2064⟩,⟨Z2807,Z6965,Z2807,Z2807⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2942,Z7012,(R u1 Z12 1)⟩,⟨(R Z692 u16 16),Z3820,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u92 Z1390 92),Z5201,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6106 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩⟩,⟨⟨Z161,(R u126 Z3204 126),Z7261,Z161⟩,⟨Z983,Z4496,Z983,Z983⟩,⟨Z1578,(R (R Z5408 u56 56) u120 120),Z1578,Z1578⟩,⟨Z2294,Z6302,Z2294,Z2294⟩⟩,⟨⟨Z324,Z3418,(R Z7388 u16 16),Z324⟩,⟨Z1105,(R (R (R Z4809 u56 56) u86 86) u120 120),Z1105,Z1105⟩,⟨(R u107 Z1818 107),Z5658,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2499 49),Z6624,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z406,Z3619,Z7608,Z406⟩,⟨Z1206,(R (R Z5038 u56 56) u120 120),Z1206,Z1206⟩,⟨Z1984,(R (R Z5834 u56 56) u120 120),Z1984,Z1984⟩,⟨Z2664,Z6869,Z2664,Z2664⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z2989 126),(R Z7056 u16 16),(R u65 Z31 65)⟩,⟨Z758,Z3866,Z758,Z758⟩,⟨(R u92 (R u90 Z1455 90) 92),Z5255,(R u92 (R u90 Z1455 90) 92),(R u92 (R u90 Z1455 90) 92)⟩,⟨Z2203,Z6152,Z2203,Z2203⟩⟩,⟨⟨Z191,(R Z3262 u128 128),(R Z7309 u16 16),Z191⟩,⟨Z1016,Z4552,Z1016,Z1016⟩,⟨Z1611,(R Z5459 u86 86),Z1611,Z1611⟩,⟨(R u109 Z2315 109),Z6352,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z346,Z3465,Z7423,Z346⟩,⟨Z1153,(R Z4867 u96 96),Z1153,Z1153⟩,⟨Z1863,Z5699,Z1863,Z1863⟩,⟨Z2522,Z6739,Z2522,Z2522⟩⟩,⟨⟨(R u90 Z501 90),Z3675,Z7682,(R u90 Z501 90)⟩,⟨(R (R Z1250 u86 86) u120 120),(R Z5083 u78 78),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2012,Z5956,Z2012,Z2012⟩,⟨(R u49 Z2694 49),(R Z6917 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u107 Z3044 107),Z7095,(R u65 Z64 65)⟩,⟨(R (R Z829 u78 78) u96 96),(R (R Z4108 u56 56) u120 120),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1490,(R (R Z5288 u56 56) u120 120),Z1490,Z1490⟩,⟨(R u107 Z2230 107),Z6218,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z244,Z3326,(R Z7329 u16 16),Z244⟩,⟨(R u92 Z1032 92),(R (R Z4680 u56 56) u120 120),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u64 Z1634 64),(R (R (R Z5495 u56 56) u86 86) u120 120),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 Z2334 45),Z6416,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z369,Z3521,Z7464,Z369⟩,⟨Z1170,(R Z4918 u78 78),Z1170,Z1170⟩,⟨Z1887,(R (R Z5743 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u113 Z2554 113),Z6784,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3718,Z7785,(R u107 Z556 107)⟩,⟨(R u90 Z1286 90),(R Z5127 u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2046,Z6002,Z2046,Z2046⟩,⟨(R (R Z2756 u56 56) u62 62),Z6940,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u45 Z3121 45),(R Z7176 u16 16),(R u65 Z116 65)⟩,⟨(R Z908 u26 26),(R (R Z4239 u56 56) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1518,Z5368,Z1518,Z1518⟩,⟨(R u43 Z2247 43),(R Z6262 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨Z277,Z3382,(R Z7362 u16 16),Z277⟩,⟨Z1083,(R Z4754 u78 78),Z1083,Z1083⟩,⟨Z1768,Z5539,Z1768,Z1768⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6504,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z390,Z3572,Z7549,Z390⟩,⟨Z1189,(R Z5002 u96 96),Z1189,Z1189⟩,⟨Z1956,(R (R (R Z5783 u56 56) u96 96) u120 120),Z1956,Z1956⟩,⟨(R u113 Z2605 113),Z6821,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u92 Z610 92),Z3767,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u90 Z1351 90),(R Z5159 u78 78),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2077,Z6044,Z2077,Z2077⟩,⟨(R Z2812 u56 56),Z6973,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2968 u26 26) u62 62),Z7020,(R u65 Z19 65)⟩,⟨Z696,Z3830,Z696,Z696⟩,⟨(R u92 Z1395 92),(R Z5214 u86 86),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6114,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩⟩,⟨⟨Z165,(R (R u126 Z3208 126) u128 128),(R Z7295 u16 16),Z165⟩,⟨Z988,(R (R Z4500 u56 56) u120 120),Z988,Z988⟩,⟨Z1582,(R (R Z5414 u56 56) u120 120),Z1582,Z1582⟩,⟨(R u45 Z2301 45),Z6316,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z330,Z3436,Z7402,Z330⟩,⟨Z1109,(R (R Z4822 u56 56) u120 120),Z1109,Z1109⟩,⟨Z1837,(R Z5663 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2508 113),Z6642,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3635,Z7628,(R u65 Z437 65)⟩,⟨Z1213,(R (R Z5047 u56 56) u120 120),Z1213,Z1213⟩,⟨Z1989,(R (R Z5847 u56 56) u120 120),Z1989,Z1989⟩,⟨Z2674,Z6886,Z2674,Z2674⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2999,(R Z7061 u16 16),(R u1 Z36 1)⟩,⟨Z773,Z3881,Z773,Z773⟩,⟨Z1467,(R (R Z5264 u56 56) u120 120),Z1467,Z1467⟩,⟨(R u43 Z2211 43),Z6164,(R u43 Z2211 43),(R u43 Z2211 43)⟩⟩,⟨⟨(R u1 Z195 1),(R u64 Z3274 64),(R Z7314 u16 16),(R u1 Z195 1)⟩,⟨(R u92 Z1020 92),(R (R (R Z4574 u56 56) u96 96) u120 120),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1615,(R Z5475 u86 86),Z1615,Z1615⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z350,Z3491,Z7429,Z350⟩,⟨Z1157,Z4876,Z1157,Z1157⟩,⟨Z1873,(R Z5708 u96 96),Z1873,Z1873⟩,⟨(R u49 Z2526 49),(R Z6764 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u43 Z516 43),Z3684,Z7708,(R u43 Z516 43)⟩,⟨Z1254,(R (R Z5088 u78 78) u86 86),Z1254,Z1254⟩,⟨Z2020,(R Z5968 u16 16),Z2020,Z2020⟩,⟨(R u113 Z2713 113),(R Z6921 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3053 64),Z7112,(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4162 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,Z5302,Z1500,Z1500⟩,⟨(R u107 Z2235 107),(R Z6236 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z256,Z3339,(R Z7336 u16 16),Z256⟩,⟨Z1038,(R (R Z4696 u56 56) u120 120),Z1038,Z1038⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5502 u86 86),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2357 109),Z6430,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z378 u16 16),Z3536,Z7489,(R Z378 u16 16)⟩,⟨Z1177,Z4946,Z1177,Z1177⟩,⟨(R u45 Z1892 45),(R (R Z5749 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2558 113),Z6789,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z565,Z3733,Z7791,Z565⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z5137 u78 78),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨Z2050,Z6008,Z2050,Z2050⟩,⟨(R u126 Z2768 126),Z6944,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u126 (R u109 Z3137 109) 126),(R Z7181 u16 16),(R u65 Z126 65)⟩,⟨Z936,(R (R Z4298 u56 56) u120 120),Z936,Z936⟩,⟨Z1527,(R Z5375 u96 96),Z1527,Z1527⟩,⟨(R u43 Z2251 43),(R Z6272 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R Z296 u86 86),Z3390,(R Z7366 u16 16),(R Z296 u86 86)⟩,⟨(R Z1091 u86 86),(R (R (R Z4764 u56 56) u78 78) u120 120),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1774,(R (R (R Z5547 u56 56) u96 96) u120 120),Z1774,Z1774⟩,⟨Z2476,Z6570,Z2476,Z2476⟩⟩,⟨⟨Z394,Z3591,Z7571,Z394⟩,⟨Z1193,Z5011,Z1193,Z1193⟩,⟨Z1965,(R (R Z5798 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u113 Z2616 113),Z6826,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u45 Z622 45),Z3774,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1360,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1360,Z1360⟩,⟨Z2084,Z6056,Z2084,Z2084⟩,⟨Z2830,Z6977,Z2830,Z2830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z2973 126),Z7027,(R u65 Z23 65)⟩,⟨(R Z746 u16 16),Z3848,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 (R u90 Z1441 90) 92),Z5224,(R u92 (R u90 Z1441 90) 92),(R u92 (R u90 Z1441 90) 92)⟩,⟨Z2174,Z6124,Z2174,Z2174⟩⟩,⟨⟨Z179,(R u64 Z3213 64),(R Z7300 u16 16),Z179⟩,⟨Z993,Z4512,Z993,Z993⟩,⟨Z1586,(R (R (R Z5427 u56 56) u86 86) u120 120),Z1586,Z1586⟩,⟨(R u45 Z2307 45),Z6326,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z334,Z3454,Z7412,Z334⟩,⟨Z1113,(R Z4849 u96 96),Z1113,Z1113⟩,⟨Z1847,(R (R (R Z5668 u56 56) u96 96) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2512 113),(R Z6715 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z463,Z3649,Z7654,Z463⟩,⟨(R Z1223 u56 56),(R (R Z5053 u56 56) u120 120),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1993,Z5854,Z1993,Z1993⟩,⟨Z2678,Z6895,Z2678,Z2678⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u43 Z3018 43),Z7068,(R u1 Z40 1)⟩,⟨Z808,(R (R Z4034 u56 56) u120 120),Z808,Z808⟩,⟨Z1475,(R Z5269 u96 96),Z1475,Z1475⟩,⟨(R u43 Z2217 43),Z6178,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3318,(R Z7320 u16 16),(R u65 Z221 65)⟩,⟨(R u92 Z1024 92),(R (R Z4608 u56 56) u120 120),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1619 u96 96),(R Z5480 u86 86),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u109 Z2325 109),Z6382,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z354,Z3498,Z7440,Z354⟩,⟨Z1161,(R (R Z4894 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1879,(R Z5714 u96 96),Z1879,Z1879⟩,⟨(R u49 Z2530 49),(R Z6768 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u43 Z530 43),Z3691,Z7773,(R u43 Z530 43)⟩,⟨(R Z1275 u26 26),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2028,Z5976,Z2028,Z2028⟩,⟨(R u113 Z2720 113),(R Z6928 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨Z88,(R u92 Z3087 92),Z7139,Z88⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4175 u56 56) u78 78) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1506,(R (R Z5309 u56 56) u120 120),Z1506,Z1506⟩,⟨(R u107 Z2239 107),(R Z6242 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z262,Z3353,(R Z7340 u16 16),Z262⟩,⟨Z1050,(R (R Z4711 u56 56) u120 120),Z1050,Z1050⟩,⟨Z1731,Z5521,Z1731,Z1731⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6442,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z382,Z3547,Z7507,Z382⟩,⟨Z1181,(R Z4961 u86 86),Z1181,Z1181⟩,⟨(R u109 Z1930 109),(R (R (R Z5757 u56 56) u96 96) u120 120),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z589 u28 28),Z3756,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u90 Z1342 90),(R Z5145 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2056,Z6022,Z2056,Z2056⟩,⟨Z2801,Z6959,Z2801,Z2801⟩⟩⟩,⟨⟨⟨Z139,(R u109 Z3145 109),(R Z7186 u16 16),Z139⟩,⟨Z958,(R (R (R Z4354 u56 56) u86 86) u120 120),Z958,Z958⟩,⟨(R (R Z1544 u26 26) u62 62),(R Z5381 u96 96),(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨(R u107 Z2271 107),(R Z6280 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩⟩,⟨⟨Z300,Z3395,(R Z7375 u16 16),Z300⟩,⟨Z1097,(R (R Z4780 u56 56) u120 120),Z1097,Z1097⟩,⟨Z1781,(R (R Z5568 u56 56) u120 120),Z1781,Z1781⟩,⟨(R Z2484 u128 128),Z6586,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z398,Z3602,Z7576,Z398⟩,⟨Z1197,(R (R (R Z5017 u56 56) u96 96) u120 120),Z1197,Z1197⟩,⟨Z1972,(R (R Z5811 u56 56) u120 120),Z1972,Z1972⟩,⟨Z2642,Z6850,Z2642,Z2642⟩⟩,⟨⟨(R u45 Z634 45),Z3799,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1381 u28 28),(R Z5180 u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2093,Z6072,Z2093,Z2093⟩,⟨(R Z2835 u120 120),Z7001,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39132 ok39132)
