import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s39250 : Store4 := (N (N (N (N (N (L 3589 220463 15968466161726 3589) (L 79387 20430469144 79387 79387) (L 8809174868251802 26868748352 8809174868251802 8809174868251802) (L 113363 7331837223405580 113363 113363)) (N (L 9808650761 211313 9808650761 9808650761) (L 14438951 32526364 14438951 14438951) (L 8036632798268098 14522128550932 8036632798268098 8036632798268098) (L 62247653 8174201649253396 62247653 62247653)) (N (L 73231 51167260 73231 73231) (L 29130279 32555036 29130279 29130279) (L 14654151181 16246167885892 14654151181 14654151181) (L 122479 15967656661048 122479 122479)) (N (L 11416121877 42793024 11416121877 11416121877) (L 93751 23114842156 93751 93751) (L 28105872017 7330599735944200 28105872017 28105872017) (L 65920703 8390120394250276 65920703 65920703))) (N (N (L 75403 211265 16386957040748 75403) (L 10069194215795726 12389939439640 10069194215795726 10069194215795726) (L 13916701 32555072 13916701 13916701) (L 24422989 13490529536014 24422989 24422989)) (N (L 7047339141565572 211867 7047339141565572 7047339141565572) (L 14103628297 14042952394780 14103628297 14103628297) (L 102985 28369829950 102985 102985) (L 61198023 8600949602963476 61198023 61198023)) (N (L 14175577117830 26213933086 14175577117830 14175577117830) (L 25146780339 13765120655390 25146780339 25146780339) (L 29717011085 7328125834763272 29717011085 29717011085) (L 124531 16386415975528 124531 124531)) (N (L 14588969297028 12388846811152 14588969297028 14588969297028) (L 25683650199 14042952400948 25683650199 25683650199) (L 6128983214411523140 8177086256685064 6128983214411523140 6128983214411523140) (L 200969 7331016079339558 200969 200969))) (N (N (L 18106885 212301 8388200543854660 18106885) (L 13078217176206 20430487576 13078217176206 13078217176206) (L 8471211551 28356689420 8471211551 8471211551) (L 52837 16241456109582 52837 52837)) (N (L 44899979 21917368344 44899979 44899979) (L 11818533 13768878748700 11818533 11818533) (L 31327621829 28366165034 31327621829 31327621829) (L 120427 12666705834022 120427 120427)) (N (L 21647138441 26220199990 21647138441 21647138441) (L 14969395 24175994920 14969395 14969395) (L 6020685853485730830 5851894024521736 6020685853485730830 6020685853485730830) (L 64349877 8315216164049956 64349877 64349877)) (N (L 48049811 11839094151184 48049811 48049811) (L 7664325145 13768341880886 7664325145 7664325145) (L 42567 11703822603276 42567 42567) (L 198933 12255733769258 198933 198933))) (N (N (L 10231303 213345 10231303 10231303) (L 91811 14177439071260 91811 91811) (L 100933 16795907975176 100933 100933) (L 120515 12665897381908 120515 120515)) (N (L 4830535840239196682 26221245468 4830535840239196682 4830535840239196682) (L 31856089765 14595394670620 31856089765 31856089765) (L 54368971 31193915496 54368971 54368971) (L 16806894187 16790411339818 16806894187 16806894187)) (N (L 6203464102779016 25007290426 6203464102779016 6203464102779016) (L 30698005 26876088360 30698005 30698005) (L 15187877449 8385306272746504 15187877449 15187877449) (L 128635 7331015810904100 128635 128635)) (N (L 21649239689 14038133151760 21649239689 21649239689) (L 15492635 14593515618362 15492635 15492635) (L 23374361 8596413043723276 23374361 23374361) (L 198949 8600952555753514 198949 198949)))) (N (N (N (L 9735 207155 14320004014148 9735) (L 8140299 10878095211544 8140299 8140299) (L 32801339 14595931543616 32801339 32801339) (L 108235 8317824282959884 108235 108235)) (N (L 4758337232222555140 219505 4758337232222555140 4758337232222555140) (L 30917873314 23102248988 30917873314 30917873314) (L 8036632797480068 14524544479252 8036632797480068 8036632797480068) (L 64346853 8315214016566292 64346853 64346853)) (N (L 8134155 51175452 8134155 8134155) (L 20768062198798 11840973199390 20768062198798 20768062198798) (L 5984586549879670796 16795926849616 5984586549879670796 5984586549879670796) (L 62772943 15968461967422 62772943 62772943)) (N (L 4973805503337735172 26886324296 4973805503337735172 4973805503337735172) (L 8470687271 14041891248172 8470687271 8470687271) (L 28105609360 6908799584595976 28105609360 28105609360) (L 199939 8596691411293222 199939 199939))) (N (N (L 99987 219457 8319478650687538 99987) (L 5155429569463331854 12527371054104 5155429569463331854 5155429569463331854) (L 11122667424864284 14045642004552 11122667424864284 11122667424864284) (L 24418845 12116676855822 24418845 24418845)) (N (L 13764334260868 13424494929936 13764334260868 13764334260868) (L 87595 24188577820 87595 87595) (L 14114132489 31717382227 14114132489 14114132489) (L 60657319 11704364717092 60657319 60657319)) (N (L 74257 51150888 74257 74257) (L 32664021683 21231599646 32664021683 32664021683) (L 31863442061 7328538151626760 31863442061 31863442061) (L 64349875 5992772710976548 64349875 64349875)) (N (L 14592728181380 13763241588752 14592728181380 14592728181380) (L 12668992310422 24188583988 12668992310422 12668992310422) (L 29181184661 8319473013542920 29181184661 29181184661) (L 198925 8316590822030374 198925 198925))) (N (N (L 51712645 218447 8601230923323460 51712645) (L 21650550928 14588955371544 21650550928 21650550928) (L 25684700831 28361953288 25684700831 25684700831) (L 58947 8316999917668366 58947 58947)) (N (L 7118946179815563 21918923804 7118946179815563 7118946179815563) (L 14641550861 24989692956 14641550861 14641550861) (L 31325522569 14526160865322 31325522569 31325522569) (L 29152811 15965240741926 29152811 29152811)) (N (L 28093784719 24470405174 28093784719 28093784719) (L 13919781 24452820008 13919781 13919781) (L 32132404879 6485212726839304 32132404879 32132404879) (L 64334517 13492682786852 64334517 64334517)) (N (L 6414433838244998 12388865697808 6414433838244998 6414433838244998) (L 10981929802819608 24452825142 10981929802819608 10981929802819608) (L 60951 15964430192652 60951 60951) (L 211225 14317318086698 211225 211225))) (N (N (L 43848327 220075 43848327 43848327) (L 5263725831013024772 21238922268 5263725831013024772 5263725831013024772) (L 5840188786643076100 14522663326732 5840188786643076100 5840188786643076100) (L 8530729332999330 16376749153300 8530729332999330 8530729332999330)) (N (L 27552717451 51150876 27552717451 27552717451) (L 16241464267940 14183613110300 16241464267940 16241464267940) (L 54367883 14524552343602 54367883 54367883) (L 16806894125 26352894020 16806894125 16806894125)) (N (L 7330465535301768 26894700608 7330465535301768 7330465535301768) (L 32931932851 32563240 32931932851 32931932851) (L 15187877393 7330049980126216 15187877393 15187877393) (L 128747 8597653215539236 128747 128747)) (N (L 24872563349 10878086297624 24872563349 24872563349) (L 25684698795 7191380785926202 25684698795 25684698795) (L 56994505 8315212942824460 56994505 56994505) (L 207141 15966855548978 207141 207141)))) (N (N (N (L 71301 205113 16793905195076 71301) (L 49102491 20417892376 49102491 49102491) (L 32798253 14596199980096 32798253 32798253) (L 104091 8600948529221644 104091 104091)) (N (L 20573393543 207221 20573393543 20573393543) (L 7661178405 14591636559900 7661178405 7661178405) (L 19172871 16383594257428 19172871 19172871) (L 64342693 15966579773460 64342693 64342693)) (N (L 27821153931 12528863702046 27821153931 27821153931) (L 46487696 12390741600286 46487696 46487696) (L 28105348749 12113454045192 28105348749 28105348749) (L 15195757137 15969267273796 15195757137 15195757137)) (N (L 24333593235 51181664 24333593235 24333593235) (L 5588619149531696150 12531120761908 5588619149531696150 5588619149531696150) (L 109267 8386543223336968 109267 109267) (L 205711 14317317038118 205711 205711))) (N (N (L 5509637 202053 8599305167347768 5509637) (L 21650812559 7190414149841944 21650812559 21650812559) (L 97855 14183617829964 97855 97855) (L 49759 12117482165262 49759 49759)) (N (L 11278859 14044983498768 11278859 11278859) (L 31590275755 13768341875740 31590275755 31590275755) (L 5912387943877871624 32804520052 5912387943877871624 5912387943877871624) (L 15194180137 13078754262052 15194180137 15194180137)) (N (L 10876099081 23128242220 10876099081 10876099081) (L 32662972051 14040012199966 32662972051 32662972051) (L 8317833031813260 11703821554696 8317833031813260 8317833031813260) (L 16807945813 7329778860313636 16807945813 16807945813)) (N (L 8138259 19352533008 8138259 8138259) (L 8739122741 14592713467956 8739122741 8739122741) (L 8600134121530564 8601222870259720 8600134121530564 8600134121530564) (L 206093 8317827772620838 206093 206093))) (N (N (L 43330181 210263 8601232533936208 43330181) (L 42283152 21216902172 42283152 42283152) (L 25684438174 14523736024072 25684438174 25684438174) (L 124645 8319473818849294 124645 124645)) (N (L 10342373899 23128201244 10342373899 10342373899) (L 28596749 27400372252 28596749 28596749) (L 7614145052117128 16383600024618 7614145052117128 7614145052117128) (L 62248619 23666966570 62248619 62248619)) (N (L 28089588361 26220230710 28089588361 28089588361) (L 15717393941 26862452776 15717393941 15717393941) (L 16383207117966 8385168833792008 16383207117966 16383207117966) (L 125657 16378900831268 125657 125657)) (N (L 9857674860046344 12801182561296 9857674860046344 9857674860046344) (L 48590489 14043233425462 48590489 48590489) (L 111255 12116676331532 111255 111255) (L 218393 16791219267626 218393 218393))) (N (N (L 52240007 207203 52240007 52240007) (L 30783396517 24979722268 30783396517 30783396517) (L 30789702341 14526153000972 30789702341 30789702341) (L 27576901 6485214337452052 27576901 27576901)) (N (L 27560059533 27700010012 27560059533 27560059533) (L 16241464264844 27412961308 16241464264844 16241464264844) (L 14651005515 16795918985266 14651005515 14651005515) (L 6561611424266754092 31990038638 6561611424266754092 6561611424266754092)) (N (L 40708755 27700010048 40708755 40708755) (L 24877812373 12530062748716 24877812373 24877812373) (L 13040392721 13080358583304 13040392721 13040392721) (L 32831093 8317002870458404 32831093 32831093)) (N (L 29167530633 12527360030744 29167530633 29167530633) (L 33738815147 14043770296378 33738815147 33738815147) (L 56988313 13492676495372 56988313 56988313) (L 214313 13081442810936 214313 214313)))) (N (N (N (L 71303 207165 16795515807824 71303) (L 7616021 11840167893016 7616021 7616021) (L 32801333 28479367232 32801333 32801333) (L 25475669 8313701382760462 25475669 25475669)) (N (L 27015844485 201607 27015844485 27015844485) (L 14107824679 12531118139420 14107824679 14107824679) (L 60661447 28364587050 60661447 60661447) (L 29151847 8597651068055572 29151847 29151847)) (N (L 27824823947 26213908510 27824823947 27824823947) (L 5514450355327091730 12528176360478 5514450355327091730 5514450355327091730) (L 29717011141 8313150821636104 29717011141 29717011141) (L 25303962933352 16245755795536 25303962933352 25303962933352)) (N (L 28628560517 10464720334864 28628560517 28628560517) (L 24878343831 7190417907938356 24878343831 24878343831) (L 109141 8175849306094600 109141 109141) (L 209815 16791218219046 209815 209815))) (N (N (L 9705989 213321 8177093504442430 9705989) (L 25677346447 14039194304536 25677346447 25677346447) (L 17071671 14596210468942 17071671 17071671) (L 12391577405141072 12668043292686 12391577405141072 12391577405141072)) (N (L 40704651 26212317208 40704651 40704651) (L 16103487915146 24452819996 16103487915146 16103487915146) (L 31327621831 14522670142502 31327621831 31327621831) (L 12673603213496360 16377289169956 12673603213496360 12673603213496360)) (N (L 19499129481 14044992935988 19499129481 19499129481) (L 8527149196461202 21238964254 8527149196461202 8527149196461202) (L 106063 14315161690120 106063 106063) (L 13096641922902068 8596416264948772 13096641922902068 13096641922902068)) (N (L 41759383 10877037198352 41759383 41759383) (L 8739122713 12806267106358 8739122713 8739122713) (L 8600133718083732 8172963624921100 8600133718083732 8600133718083732) (L 215313 8389845784776742 215313 215313))) (N (N (L 69127 215387 69127 69127) (L 26147 12803044293660 26147 26147) (L 38467 14527762571272 38467 38467) (L 124647 11291507836948 124647 124647)) (N (L 10346576397 24470383644 10346576397 10346576397) (L 23264578189 29392924 23264578189 23264578189) (L 8177645701662856 28369838142 8177645701662856 8177645701662856) (L 65918635 13491876431914 65918635 65918635)) (N (L 23798817417 13770116599866 23798817417 23798817417) (L 7664323093 25198632 7664323093 7664323093) (L 10892384841 6485350165793800 10892384841 10892384841) (L 119481 8175028430464036 119481 119481)) (N (L 9857679021582344 19352551440 9857679021582344 9857679021582344) (L 16545331 24460189750 16545331 16545331) (L 29046181014 12116944768012 29046181014 29046181014) (L 210207 8177090820087850 210207 210207))) (N (N (L 70153 204141 70153 70153) (L 15691169481860 27669319708 15691169481860 15691169481860) (L 30791801541 14522663851022 30791801541 30791801541) (L 28625445 8596276678510612 28625445 28625445)) (N (L 7189451020506244 28505319452 7189451020506244 7189451020506244) (L 16537103 28479367196 16537103 16537103) (L 14651005509 16795920558136 14651005509 14651005509) (L 31871060140 14317583900722 31871060140 31871060140)) (N (L 7400970914441363 51167296 7400970914441363 7400970914441363) (L 16792295924900 14041878659116 16792295924900 16792295924900) (L 15187874321 16241454536712 15187874321 15187874321) (L 13378667733375068 8599302482993188 13378667733375068 13378667733375068)) (N (L 7612490269928596 14039194286104 7612490269928596 7612490269928596) (L 17205419664554 24997060666 17205419664554 17205419664554) (L 47643 16378894539788 47643 47643) (L 204075 16379977718840 204075 204075))))) (N (N (N (N (L 5637 197939 16243344070718 5637) (L 8141339 20433614872 8141339 8141339) (L 17069621 26872942656 17069621 17069621) (L 113355 8176262159829004 113355 113355)) (N (L 9808654857 213361 9808654857 9808654857) (L 5299825683971458054 12392604915740 5299825683971458054 5299825683971458054) (L 7473132551373956 14522665423892 7473132551373956 7473132551373956) (L 64344805 8314939138657300 64344805 64344805)) (N (L 8135183 29378076 8135183 8135183) (L 29117967 32563228 29117967 29117967) (L 5984586550283113540 16795923703876 5984586550283113540 5984586550283113540) (L 29679211 16242534570040 29679211 29679211)) (N (L 11415071237 32540224 11415071237 11415071237) (L 8470687283 23117987884 8470687283 8470687283) (L 28105347729 8175024672367624 28105347729 28105347729) (L 65658046 8601226628356132 65658046 65658046))) (N (N (L 83595 213313 16799273904236 83595) (L 10069198377858070 12527362665496 10069198377858070 10069198377858070) (L 32795181 32563264 32795181 32795181) (L 32815701 14315163262990 32815701 32815701)) (N (L 13763258682500 13420736819216 13763258682500 13763258682500) (L 14107824649 14180391872540 14107824649 14107824649) (L 14114132549 28371402820 14114132549 14114132549) (L 61197991 8390118246766612 61197991 61197991)) (N (L 14177456430730 26213939230 14177456430730 14177456430730) (L 24609384083 14039999610910 24609384083 24609384083) (L 31864494733 8313288260590600 31864494733 31864494733) (L 30729779 16798732839016 30729779 30729779)) (N (L 14592728181394 12526286288912 14592728181394 14592728181394) (L 24608853655 14180391878708 24608853655 24608853655) (L 6128138514200037396 8317823746088968 6128138514200037396 6128138514200037396) (L 201993 8175441015762982 201993 201993))) (N (N (L 37032581 210255 8319481066606660 37032581) (L 13078217174158 20433633304 13078217174158 13078217174158) (L 16545311 55402591 16545311 16545311) (L 54885 16378895064078 54885 54885)) (N (L 53288587 26212335640 53288587 53288587) (L 6051088909 14043757704220 6051088909 6051088909) (L 28104297097 14523744937002 28104297097 28104297097) (L 29153899 13079022697510 29153899 29153899)) (N (L 23794622089 13770115551286 23794622089 23794622089) (L 7664330277 24191723560 7664330277 7664330277) (L 32132931271 5992631513925640 32132931271 32132931271) (L 32947153589 12255732196388 32947153589 32947153589)) (N (L 41758343 11839109879824 41758343 41758343) (L 8739115545 14043220836406 8739115545 8739115545) (L 61011 23664334860 61011 61011) (L 202005 12668050632746 202005 202005))) (N (N (L 18619911 215393 18619911 18619911) (L 84517 14589757504540 84517 84517) (L 11428729413 14519710525452 11428729413 11428729413) (L 120483 14315164835860 120483 120483)) (N (L 4830535840238408708 16795164 4830535840238408708 4830535840238408708) (L 31856089741 26868748316 31856089741 31856089741) (L 61709003 31730786412 61709003 61709003) (L 16805844557 23936974898 16805844557 16805844557)) (N (L 7329364009621640 24997037626 7329364009621640 7329364009621640) (L 15717386773 27412961320 15717386773 15717386773) (L 10892382737 12117480592392 10892382737 10892382737) (L 32831035 8175440747327524 32831035 32831035)) (N (L 24872563351 14587888969744 24872563351 24872563351) (L 32273971 24989696058 32273971 32273971) (L 25473609 12117481640972 25473609 25473609) (L 199973 8601227433662506 199973 199973)))) (N (N (N (L 9739 210231 15969271468100 9739) (L 15482395 7469964983286808 15482395 15482395) (L 15493661 27405621312 15493661 15493661) (L 128723 8388193027661836 128723 128723)) (N (L 4758337233296296964 199029 4758337233296296964 4758337233296296964) (L 30913938566 13766999693340 30913938566 30913938566) (L 101959 14526155098132 101959 101959) (L 62245573 12255728002068 62245573 62245573)) (N (L 8134151 42792988 8134151 8134151) (L 20768062196750 11840988928030 20768062196750 20768062196750) (L 5984586550283110412 16248990390376 5984586550283110412 5984586550283110412) (L 62770895 16243339876414 62770895 62770895)) (N (L 4974933052512019460 26894721096 4974933052512019460 4974933052512019460) (L 5586648824694721558 14591647066156 5586648824694721558 5586648824694721558) (L 28105085072 7331012052807688 28105085072 28105085072) (L 201987 12255732720678 201987 201987))) (N (N (L 6836920372497540 220481 8316593237949496 6836920372497540) (L 21650814615 12527378394136 21650814615 21650814615) (L 11126791400351788 14045646198856 11126791400351788 11126791400351788) (L 32815645 8174063404992526 32815645 32815645)) (N (L 71179 13424763366416 71179 71179) (L 15489579 24191723548 15489579 15489579) (L 5912387943877872708 31730778220 5912387943877872708 5912387943877872708) (L 16386434632870 23665393700 16386434632870 16386434632870)) (N (L 2285640201 28505319464 2285640201 2285640201) (L 32662447763 21235793950 32662447763 32662447763) (L 31867640461 8313700577454088 31867640461 31867640461) (L 65922739 12116951059492 65922739 65922739)) (N (L 77335 14038120544272 77335 77335) (L 13081444699286 24191729716 13081444699286 13081444699286) (L 32941386437 8389841758244872 32941386437 32941386437) (L 199949 8598065800838182 199949 199949))) (N (N (L 39131781 221519 8319482677219408 39131781) (L 21650550928 14588962711576 21650550928 21650550928) (L 50165431 14521856968712 50165431 50165431) (L 6381115388755739682 8177087061991438 6381115388755739682 6381115388755739682)) (N (L 72205 26213891100 72205 72205) (L 11815437 24993887260 11815437 11815437) (L 31327621769 14527771484202 31327621769 31327621769) (L 62773995 16240118650918 62773995 62773995)) (N (L 28097979023 24460160035 28097979023 28097979023) (L 13919765 24460160040 13919765 13919765) (L 32132402831 7329637663262728 32132402831 32132402831) (L 32943483573 14317316513828 32943483573 32943483573)) (N (L 78361 12526288923664 78361 78361) (L 10981929802289176 24457019446 10981929802289176 10981929802289176) (L 6165082517612825622 16239308101644 6165082517612825622 6165082517612825622) (L 213273 15966585540650 213273 213273))) (N (N (L 52236935 221537 52236935 52236935) (L 5263726380768838660 23097004060 5263726380768838660 5263726380768838660) (L 5840189336398889988 28366149644 5840189336398889988 5840189336398889988) (L 117349 16789066016788 117349 117349)) (N (L 27560057483 26894700572 27560057483 27560057483) (L 8315629705185420 14595931543580 8315629705185420 8315629705185420) (L 61707915 14525357653042 61707915 61707915) (L 16805829165 27963506768 16805829165 16805829165)) (N (L 75283 27423184960 75283 75283) (L 24340417173 12392608065580 24340417173 24340417173) (L 13040392777 8174474916549640 13040392777 13040392777) (L 128699 8316590553594916 128699 128699)) (N (L 24870464137 20411594776 24870464137 24870464137) (L 25684698779 13768892387386 25684698779 25684698779) (L 111317 12255725904908 111317 111317) (L 208165 16241733457970 208165 208165)))) (N (N (N (L 75397 198973 15970882080848 75397) (L 49100435 14588952203288 49100435 49100435) (L 32798237 27674057792 32798237 32798237) (L 128667 8390117173024780 128667 128667)) (N (L 27015844487 203659 27015844487 27015844487) (L 5513169417 23110637596 5513169417 5513169417) (L 54366919 16795911120916 54366919 54366919) (L 60132005 16241457682452 60132005 60132005)) (N (L 21378702983 13424767036446 21378702983 21378702983) (L 90768 12390744746014 90768 90768) (L 31863445189 6483563459385352 31863445189 31863445189) (L 15195755089 16244145182788 15195755089 15195755089)) (N (L 28628560531 10464695169040 28628560531 28628560531) (L 5588619561984085014 7471618008837172 5588619561984085014 5588619561984085014) (L 108227 8597649457442824 108227 108227) (L 206083 15966584492070 206083 206083))) (N (N (L 9703941 204101 8319479455993912 9703941) (L 25677872791 7471889128649752 25677872791 25677872791) (L 8740697655 14595942033484 8740697655 8740697655) (L 48719 7330050785432590 48719 48719)) (N (L 19667467 26210263056 19667467 19667467) (L 31586604683 14043220831260 31586604683 31586604683) (L 28104298181 14522669618212 28104298181 28104298181) (L 15194165801 14315704852516 15194165801 15194165801)) (N (L 18702439554060 26217609260 18702439554060 18702439554060) (L 32664020627 14589764872222 32664020627 32664020627) (L 8318658068976780 23664332808 8318658068976780 8318658068976780) (L 16807938645 8174203796737060 16807938645 16807938645)) (N (L 8138247 19356727312 8138247 8138247) (L 7664855593 14592720807988 7664855593 7664855593) (L 7755433910044820 12113723530252 7755433910044820 7755433910044820) (L 208141 8388196517322790 208141 208141))) (N (N (L 51718789 214359 8601369972890704 51718789) (L 18979 11840967949340 18979 18979) (L 17071673 14524541333512 17071673 17071673) (L 117443 8389842563551246 117443 117443)) (N (L 10346568203 26217568284 10346568203 10346568203) (L 23801976485 27669331996 23801976485 23801976485) (L 8177095005538440 16795916888106 8177095005538440 8177095005538440) (L 65920747 12254925841450 65920747 65920747)) (N (L 23798817421 24981304355 23798817421 23798817421) (L 14969381 27400372264 14969381 14969381) (L 16383207115918 5992768952880136 16383207115918 16383207115918) (L 125625 16791217694756 125625 125625)) (N (L 9857679021583380 13763241607184 9857679021583380 9857679021583380) (L 48589465 14180672379958 48589465 48589465) (L 108231 7329638200133644 108231 108231) (L 220441 7331841249937450 220441 220441))) (N (N (L 43855495 209257 43855495 43855495) (L 30781295237 16797724 30781295237 30781295237) (L 27567426181 14527763619852 27567426181 27567426181) (L 27576869 7329639273875476 27576869 27576869)) (N (L 27560057477 28476196380 27560057477 27560057477) (L 16537127 27674057756 16537127 16537127) (L 14649955909 14526164535352 14649955909 14649955909) (L 31871310509 32795345012 31871310509 31871310509)) (N (L 47000211 28496930880 47000211 47000211) (L 32931932837 12804924929068 32931932837 32931932837) (L 15187876369 13492675446792 15187876369 15187876369) (L 32831085 8177090014781476 32831085 32831085)) (N (L 29173826201 12802238986264 29173826201 29173826201) (L 25145726619 14593518774330 25145726619 25145726619) (L 111257 14317310222348 111257 111257) (L 216361 13493759674424 216361 216361)))) (N (N (N (L 75399 208189 16248981215336 75399) (L 7612941 11840183621656 7612941 7612941) (L 17062429 28483561536 17062429 17062429) (L 25475661 11428945218574 25475661 25475661)) (N (L 27017941637 212349 27017941637 27017941637) (L 14103629321 12805997094940 14103629321 14103629321) (L 54365831 55402656 54365831 54365831) (L 27577895 8317000722974740 27577895 27577895)) (N (L 27824823943 13770109259806 27824823943 27824823943) (L 5516420955310679586 12528183700510 5516420955310679586 5516420955310679586) (L 31864494789 11014210853896 31864494789 31864494789) (L 25303962933328 16383194750032 25303962933328 25303962933328)) (N (L 28635902613 10877012555792 28635902613 28635902613) (L 25684176551 12806007059508 25684176551 25684176551) (L 11967695381 7331836686534664 11967695381 11967695381) (L 220075 8175028698899494 220075 220075))) (N (N (L 18094597 214345 8599305972654142 18094597) (L 25677344399 14176633782296 25677344399 25677344399) (L 8740695583 28486713428 8740695583 8740695583) (L 24202299619416 13492677019662 24202299619416 24202299619416)) (N (L 44898955 13421544225816 44898955 44898955) (L 8245948021818506 24457014300 8245948021818506 8245948021818506) (L 28104298121 28366162982 28104298121 28104298121) (L 61198025 16789606033444 61198025 61198025)) (N (L 21647138445 24444431395 21647138445 21647138445) (L 8527424074368146 12804923349032 8527424074368146 8527424074368146) (L 6020685853485732934 15964429144072 6020685853485732934 6020685853485732934) (L 6705727163172169780 12117487932452 6705727163172169780 6705727163172169780)) (N (L 40185479 19344150544 40185479 40185479) (L 7664849433 7190418176373814 7664849433 7664849433) (L 45639 8313701114325004 45639 45639) (L 216337 8600952018882598 216337 216337))) (N (N (L 3936775 217435 3936775 3936775) (L 84643 21223193628 84643 84643) (L 101059 14311929716744 101059 101059) (L 118467 11703824700436 118467 118467)) (N (L 4829408839209325572 24445217820 4829408839209325572 4829408839209325572) (L 31855040165 32538652 31855040165 31855040165) (L 104011 28371411012 104011 104011) (L 61707947 14316510158890 61707947 61707947)) (N (L 28093784713 14044994508858 28093784713 28093784713) (L 15718443557 29392936 15718443557 15718443557) (L 13040393805 7329775102217224 13040393805 13040393805) (L 111289 8315765919867940 111289 111289)) (N (L 21649239701 19356745744 21649239701 21649239701) (L 16545323 13768878751802 16545323 16545323) (L 111193 7329775639088140 111193 111193) (L 215327 8317828309491754 215327 215327))) (N (N (L 9808646661 207213 9808646661 9808646661) (L 15692243223684 28476198940 15692243223684 15692243223684) (L 28642216581 28366150670 28642216581 28642216581) (L 30722629 12116946865172 30722629 30722629)) (N (L 14041896524426 25183772 14041896524426 14041896524426) (L 29130283 28483561500 29130283 29130283) (L 10891856397 14527776727102 10891856397 10891856397) (L 16317982808236 16791485081650 16317982808236 16317982808236)) (N (L 76309 42786880 76309 76309) (L 16792295924884 14179318136876 16792295924884 16792295924884) (L 15192072721 16378893491208 15192072721 15192072721) (L 128751 8319476771639332 128751 128751)) (N (L 7612489329617032 14176633763864 7612489329617032 7612489329617032) (L 17205419664538 14045636759616 17205419664538 17205419664538) (L 38427 16791211403276 38427 38427) (L 210223 16792294582328 210223 210223))))) (N (N (N (N (L 9733 202035 16380783025214 9733) (L 15481371 6344065068055576 15481371 15481371) (L 17069613 26876088384 17069613 17069613) (L 128733 8316999649232908 128733 128733)) (N (L 4757210232804084740 216433 4757210232804084740 4757210232804084740) (L 31052353159 12530044393500 31052353159 31052353159) (L 8036082504795268 28366153748 8036082504795268 8036082504795268) (L 61196997 8385307883359252 61196997 61196997)) (N (L 10611335695 42786844 10611335695 10611335695) (L 29130255 21223198750 29130255 29130255) (L 5984585725245949964 15971293122640 5984585725245949964 5984585725245949964) (L 29679207 16792290388024 29679207 29679207)) (N (L 11422413333 51181632 11422413333 11422413333) (L 7664854567 7472853885685804 7664854567 7664854567) (L 28105611464 8315762161771528 28105611464 28105611464) (L 197891 12117488456742 197891 197891))) (N (N (L 99979 215361 8597655094587442 99979) (L 10069198377858062 7049401782529048 10069198377858062 10069198377858062) (L 32795165 7262026287585352 32795165 32795165) (L 24422941 15964430716942 24422941 24422941)) (N (L 13764332424324 26210220048 13764332424324 13764332424324) (L 10421728490834980 14592710305820 10421728490834980 10421728490834980) (L 10890807817 28374548560 10890807817 10890807817) (L 62770887 8601224480872468 62770887 62770887)) (N (L 14177456430726 25007256616 14177456430726 14177456430726) (L 32662973107 14177439088670 32662973107 32662973107) (L 31867640517 11015016163336 31867640517 31867640517) (L 32302643 16799269709932 32302643 32302643)) (N (L 7471476828873860 12801165244432 7471476828873860 7471476828873860) (L 13081444705446 14592710311988 13081444705446 13081444705446) (L 6128983214411523092 8388192490790920 6128983214411523092 6128983214411523092) (L 206089 8316178505166886 206089 206089))) (N (N (L 39129733 215375 8600956045414468 39129733) (L 13078081645710 7472851201331224 13078081645710 13078081645710) (L 16543263 14518635730952 16543263 16543263) (L 58983 7331012858114062 58983 58983)) (N (L 44906123 14594741413912 44906123 44906123) (L 11818509 14181197181980 11818509 11818509) (L 31329718981 14524550246442 31329718981 31329718981) (L 28628523 13491339560998 28628523 28628523)) (N (L 28089589385 14044993460278 28089589385 28089589385) (L 7664330261 12806265531432 7664330261 7664330261) (L 28105870991 12116675282952 28105870991 28105870991) (L 64342741 12668049059876 64342741 64342741)) (N (L 48053911 6415944567515152 48053911 48053911) (L 5622748059043647512 14180660314166 5622748059043647512 5622748059043647512) (L 60999 12665895284748 60999 60999) (L 205077 13080367496234 205077 205077))) (N (N (L 37556871 217441 37556871 37556871) (L 5262036981152760836 21231582236 5262036981152760836 5262036981152760836) (L 13578310213 28361955340 13578310213 13578310213) (L 124611 15964432289812 124611 124611)) (N (L 4830535840239196676 42762268 4830535840239196676 4830535840239196676) (L 31855037069 26872942620 31855037069 31855037069) (L 53843595 31999221870 53843595 53843595) (L 16806894181 24742281272 16806894181 16806894181)) (N (L 7330463521249416 26221279290 7330463521249416 7330463521249416) (L 24877819557 28486707240 24877819557 24877819557) (L 15192072783 6485625043702792 15192072783 15192072783) (L 32302651 8316178236731428 32302651 32302651)) (N (L 24870465161 19359907856 24870465161 24870465161) (L 15488539 24993890362 15488539 15488539) (L 25473561 7330050516997132 25473561 25473561) (L 202021 12668320641074 202021 202021)))) (N (N (N (L 4650039322884967428 214327 16244149377092 4650039322884967428) (L 41760403 10878110940184 41760403 41760403) (L 32798261 27409815616 32798261 32798261) (L 108187 8319473550413836 108187 108187)) (N (L 4758337233298133510 202101 4758337233298133510 4758337233298133510) (L 15829951136902 14041878648860 15829951136902 15829951136902) (L 20746823 14527765717012 20746823 20746823) (L 62245541 12668044865556 62245541 62245541)) (N (L 20725263 51181596 20725263 20725263) (L 90796 12390729017374 90796 90796) (L 28105348805 16798746208360 28105348805 28105348805) (L 32139496654 16793095694398 32139496654 32139496654)) (N (L 4974933053048890372 27431592012 4974933053048890372 4974933053048890372) (L 5588619561984091174 23118004268 5588619561984091174 5588619561984091174) (L 108115 8175436989231112 108115 108115) (L 203659 12668049584166 203659 203659))) (N (N (L 68101 222127 8598068216757304 68101) (L 21650814607 12802240574488 21650814607 21650814607) (L 11126790593468444 14183080959048 11126790593468444 11126790593468444) (L 58043085 8314800894396430 58043085 58043085)) (N (L 3938827 13425300239376 3938827 3938827) (L 5372024290913567754 12806265531420 5372024290913567754 5372024290913567754) (L 5912387942937561096 31999213678 5912387942937561096 5912387942937561096) (L 119401 12254120535076 119401 119401)) (N (L 10876100109 42778664 10876100109 10876100109) (L 25146779283 21238939678 25146779283 25146779283) (L 8318658068976836 11291504691208 8318658068976836 8318658068976836) (L 17212682118322 6274247689784356 17212682118322 17212682118322)) (N (L 8139287 14175560022032 8139287 8139287) (L 13081309170838 14042964990004 13081309170838 13081309170838) (L 29718055573 8600947992350728 29718055573 29718055573) (L 203021 8317003138893862 203021 203021))) (N (N (L 43326085 212309 8600957656027216 43326085) (L 42286232 20433649688 42286232 42286232) (L 50165407 14522662278152 50165407 50165407) (L 118501 8317824551395342 118501 118501)) (N (L 3896777227 42749980 3896777227 3896777227) (L 28596773 24997032988 28596773 28596773) (L 31329718921 15971283161130 31329718921 31329718921) (L 65919723 16377557605414 65919723 65919723)) (N (L 21647137417 24470419510 21647137417 21647137417) (L 30698035 24981304360 30698035 30698035) (L 16383207118022 8174062599686152 16383207118022 16383207118022) (L 16868812368052 15966583967780 16868812368052 16868812368052)) (N (L 7656974857 12526304652304 7656974857 7656974857) (L 24878344857 24460165174 24878344857 24878344857) (L 111315 16789063919628 111315 111315) (L 214297 16241463449642 214297 214297))) (N (N (L 39657095 197987 39657095 39657095) (L 5263726381305709572 24172843036 5263726381305709572 5263726381305709572) (L 5840189336935760900 14523737072652 5840189336935760900 5840189336935760900) (L 28627557 12116678428692 28627557 28627557)) (N (L 23257750149 27423184924 23257750149 23257750149) (L 16241464267916 27405621276 16241464267916 16241464267916) (L 8247326714725514 14526162962482 8247326714725514 8247326714725514) (L 6561611630829422636 31184732264 6561611630829422636 6561611630829422636)) (N (L 13380115 27431573568 13380115 13380115) (L 32930883237 12392623794220 32930883237 32930883237) (L 15187876425 12255724856328 15187876425 15187876425) (L 65922747 8598065532402724 65922747 65922747)) (N (L 29165431433 11840162641944 29165431433 29165431433) (L 33738815155 7262024408537146 33738815155 33738815155) (L 56994457 12668042768396 56994457 56994457) (L 197927 16379172412466 197927 197927)))) (N (N (N (L 83589 203069 16245759989840 83589) (L 49100427 20426280984 49100427 49100427) (L 17066541 27678252096 17066541 17066541) (L 17209452237978 8601223407130636 17209452237978 17209452237978)) (N (L 27017941639 215971 27017941639 27017941639) (L 14103629349 23114831900 14103629349 14103629349) (L 60658375 28363014180 60658375 60658375) (L 8601235784829092 6486176410133524 8601235784829092 8601235784829092)) (N (L 27821153927 13425303909406 27821153927 27821153927) (L 46487696 6556821374921758 46487696 46487696) (L 27567950477 7327988395808776 27567950477 27567950477) (L 15195230801 16793901000772 15195230801 15195230801)) (N (L 28635900563 10464704606224 28635900563 28635900563) (L 25684176563 12531136490548 25684176563 25684176563) (L 124627 6909211901459464 124627 124627) (L 207763 16241462401062 207763 207763))) (N (N (L 18092549 206149 7331843934292030 18092549) (L 25677872783 12802256303128 25677872783 25677872783) (L 17071675 27412971596 17071675 17071675) (L 48671 8174475721856014 48671 48671)) (N (L 11279883 26210269200 11279883 11279883) (L 12804953031818 14180660309020 12804953031818 12804953031818) (L 31325523653 28366161956 31325523653 31325523653) (L 12674084653025320 15964972306468 12674084653025320 12674084653025320)) (N (L 18702439554056 24201953332 18702439554056 18702439554056) (L 6556824359486610 14589768017950 6556824359486610 6556824359486610) (L 8318657665534092 12665894236168 8318657665534092 8318657665534092) (L 16807930421 8314941286140964 16807930421 16807930421)) (N (L 14433815 19359873040 14433815 14433815) (L 7664855577 24191746100 7664855577 7664855577) (L 8600134121530516 8172551308057612 8600134121530516 8600134121530516) (L 211217 8599302751428646 211217 211217))) (N (N (L 51726981 210267 8601235755161704 51726981) (L 20003 12390725860380 20003 20003) (L 42966744120 14526151952392 42966744120 42966744120) (L 117411 8390117441460238 117411 117411)) (N (L 3896777221 24201947164 3896777221 3896777221) (L 23801976461 28476211228 23801976461 23801976461) (L 8177644761352328 28366692402 8177644761352328 8177644761352328) (L 62772939 12667242704938 62772939 62772939)) (N (L 28093784717 25007259706 28093784717 28093784717) (L 14969365 27669332008 14969365 14969365) (L 16383071587470 12116943719432 16383071587470 16383071587470) (L 64344761 6486178557617188 64344761 64344761)) (N (L 5047131659050690568 14175560040464 5047131659050690568 5047131659050690568) (L 24878082200 14592989243446 24878082200 24878082200) (L 108183 8174063136557068 108183 108183) (L 212253 8176266186360874 212253 212253))) (N (N (L 52252295 199021 52252295 52252295) (L 12392634598532 26862440476 12392634598532 12392634598532) (L 28641168005 16246153205772 28641168005 28641168005) (L 30726757 8174064210298900 30726757 30726757)) (N (L 11839114384516 28496930844 11839114384516 11839114384516) (L 11292175 27678252060 11292175 11292175) (L 10354461197 14527775154232 10354461197 10354461197) (L 31869737645 12668316446770 31869737645 31869737645)) (N (L 47001235 28505319488 47001235 47001235) (L 32930876053 12804940657708 32930876053 32930876053) (L 15192072777 14317309173768 15192072777 15192072777) (L 32828013 8317827504185380 32828013 32828013)) (N (L 6484940155332744 20417886232 6484940155332744 6484940155332744) (L 33737762475 14593526114362 33737762475 33737762475) (L 47691 15966577676300 47691 47691) (L 197931 14318393401400 197931 197931)))) (N (N (N (L 83591 205119 16386420169832 83591) (L 9998687764228108 12389923711000 9998687764228108 9998687764228108) (L 32801325 28486707264 32801325 32801325) (L 32817757 23664335886 32817757 32817757)) (N (L 27017945737 213919 27017945737 27017945737) (L 7661177353 24175994908 7661177353 7661177353) (L 60657287 28366684210 60657287 60657287) (L 29150759 8317825356701716 29150759 29150759)) (N (L 10877042234502 14044987168798 10877042234502 10877042234502) (L 5516420680164066322 12803045880862 5516420680164066322 5516420680164066322) (L 28105345677 12113722481672 28105345677 28105345677) (L 25303962931280 16795511613520 25303962931280 25303962931280)) (N (L 28635900549 19337852944 28635900549 28635900549) (L 24878337687 12806014399540 24878337687 24878337687) (L 12504566293 8316999112361992 12504566293 12504566293) (L 222127 8315766188303398 222127 222127))) (N (N (L 9710085 218441 8319480261300286 9710085) (L 11016497343630 14588952215576 11016497343630 11016497343630) (L 17071647 28486721620 17071647 17071647) (L 24202299619408 14317310746638 24202299619408 24202299619408)) (N (L 53287563 13424497027096 53287563 53287563) (L 16105366963338 24460160028 16105366963338 16105366963338) (L 31325523593 14526159816742 31325523593 31325523593) (L 61197001 11704633152550 61197001 61197001)) (N (L 23794622093 24470388790 23794622093 23794622093) (L 8527424342803602 23102249000 8527424342803602 8527424342803602) (L 6020121941324106766 16239307053064 6020121941324106766 6020121941324106766) (L 13097123361892404 7330053738222628 13097123361892404 13097123361892404)) (N (L 48050839 14587878461456 48050839 48050839) (L 8739121705 12806275494966 8739121705 8739121705) (L 61017 11291505739788 61017 61017) (L 218385 8601226896791590 218385 218385))) (N (N (L 10228231 207763 10228231 10228231) (L 85667 13765120637980 85667 85667) (L 102083 15971274248200 102083 102083) (L 118435 23664338964 118435 118435)) (N (L 4830534739116168196 26220194844 4830534739116168196 4830534739116168196) (L 31855040141 14045636759580 31855040141 31855040141) (L 20748875 28374556752 20748875 20748875) (L 8812479994762410 15965777612842 8812479994762410 8812479994762410)) (N (L 28097979017 26221273146 28097979017 28097979017) (L 13912597 32538664 13912597 13912597) (L 15187877453 8174200038640648 15187877453 15187877453) (L 61190841 8597240898675748 61190841 61190841)) (N (L 20574972553 19359891472 20574972553 20574972553) (L 32276027 14043757707322 32276027 32276027) (L 25473621 8174200575511564 25473621 25473621) (L 217375 8388197054193706 217375 217375))) (N (N (L 5509489161 209261 5509489161 5509489161) (L 8034429470852228 25186332 8034429470852228 8034429470852228) (L 30789700229 28361959444 30789700229 30789700229) (L 30722597 6485351776406548 30722597 30722597)) (N (L 14041895736452 42778652 14041895736452 14041895736452) (L 29120015 28486707228 29120015 29120015) (L 14651005453 16246166313022 14651005453 14651005453) (L 31871047852 13081438616632 31871047852 31871047852)) (N (L 11415071251 51175488 11415071251 11415071251) (L 16791892478100 14591636570156 16791892478100 16791892478100) (L 28105874121 16791210354696 28105874121 28105874121) (L 128703 8389845516341284 128703 128703)) (N (L 7612490269928584 14588952197144 7612490269928584 7612490269928584) (L 17205419660442 14183076237376 17205419660442 17205419660442) (L 63003 8175025209238540 63003 63003) (L 216367 13494564980798 216367 216367))))) (N (N (N (N (L 5639 205107 16793099888702 5639) (L 8140307 6555171302161432 8140307 8140307) (L 17069597 14183613110336 17069597 17069597) (L 113307 8177086793555980 113307 113307)) (N (L 4758336132710927364 218023 4758336132710927364 4758336132710927364) (L 24471487622 12804923349020 24471487622 24471487622) (L 8036632260609156 14523739169812 8036632260609156 8036632260609156) (L 61196965 12117483738132 61196965 61196965)) (N (L 20718095 29394460 20718095 20718095) (L 20768056953870 21238927390 20768056953870 20768056953870) (L 5984586550283113484 16246171031632 5984586550283113484 5984586550283113484) (L 29679183 14319194513470 29679183 29679183)) (N (L 11422415381 14595423774792 11422415381 11422415381) (L 15986880051 13767013339180 15986880051 15986880051) (L 28105611408 6697693350490120 28105611408 28105611408) (L 199555 8174478943081510 199555 199555))) (N (N (L 83603 217409 8317004749506610 83603) (L 10069198377856014 7190139271932952 10069198377856014 10069198377856014) (L 32791069 7473132521691208 32791069 32791069) (L 32815693 16239308625934 32815693 32815693)) (N (L 13764334260870 13421542128656 13764334260870 13764334260870) (L 10421728490834952 24184383516 10421728490834952 10421728490834952) (L 14112033289 31193907304 14112033289 14112033289) (L 62770855 11429486808100 62770855 62770855)) (N (L 14177456166022 42762280 14177456166022 14177456166022) (L 25146254995 14589757521950 25146254995 25146254995) (L 29715958413 12114527791112 29715958413 29715958413) (L 65923827 16799538145390 65923827 65923827)) (N (L 14592727393412 19344144400 14592727393412 14592727393412) (L 13081444705430 24184389684 13081444705430 13081444705430) (L 32940337861 8599298724896776 32940337861 32940337861) (L 208137 8386547249868838 208137 208137))) (N (N (L 43324037 216399 8390124689217604 43324037) (L 21650813585 14039206893592 21650813585 21650813585) (L 11193036841708574 14519709476872 11193036841708574 11193036841708574) (L 58987 7331837491841038 58987 58987)) (N (L 53302923 26212360216 53302923 53302923) (L 28596779 14593515615260 28596779 28596779) (L 29178038921 14525355555882 29178038921 29178038921) (L 29152843 14315973287974 29152843 29152843)) (N (L 23798817423 14594749278262 23798817423 23798817423) (L 15718443571 24444431400 15718443571 15718443571) (L 32132931215 6274106492733448 32132931215 32132931215) (L 64342709 13080365923364 64342709 64342709)) (N (L 48049799 12388849969168 48049799 48049799) (L 10981929802819624 14592978747446 10981929802819624 10981929802819624) (L 36375 14315162738700 36375 36375) (L 206101 13492684359722 206101 206101))) (N (N (L 39654023 218465 39654023 39654023) (L 5263726381306497570 21235776540 5263726381306497570 5263726381306497570) (L 11427678725 14522126453772 11427678725 11427678725) (L 124579 16239310198804 124579 124579)) (N (L 23257750155 17596444 23257750155 23257750155) (L 12117892221068 26876088348 12117892221068 12117892221068) (L 61710027 32804528244 61710027 61710027) (L 16806894157 25547587646 16806894157 16806894157)) (N (L 7330465535302796 26886312000 7330465535302796 7330465535302796) (L 24877819541 32555048 24877819541 24877819541) (L 13040393745 6907837511914504 13040393745 13040393745) (L 128755 8386546981433380 128755 128755)) (N (L 21649238665 19359916048 21649238665 21649238665) (L 32273963 24997036090 32273963 32273963) (L 23368217 8174475453420556 23368217 23368217) (L 204069 14317588095026 204069 204069)))) (N (N (N (L 69253 201017 16381588331588 69253) (L 41760395 12802238992408 41760395 41760395) (L 15489565 27412961344 15489565 15489565) (L 128715 8389842295115788 128715 128715)) (N (L 4758337233298133508 205173 4758337233298133508 4758337233298133508) (L 15829951136902 14179318126620 15829951136902 15829951136902) (L 27038279 16246155302932 27038279 27038279) (L 64342725 14317312319508 64342725 64342725)) (N (L 21378702987 26213896222 21378702987 21378702987) (L 46487696 12390737405982 46487696 46487696) (L 31864494795 16799283079276 31864494795 31864494795) (L 15195757161 14319999819844 15195757161 15195757161)) (N (L 4974933053049678340 27700033614 4974933053049678340 4974933053049678340) (L 5588619561984091158 23118012460 5588619561984091158 5588619561984091158) (L 43603 8316174478635016 43603 43603) (L 204035 13080366447654 204035 204035))) (N (N (L 3412485 198981 8177092699136056 3412485) (L 25677872795 7049676660438040 25677872795 25677872795) (L 11126791398774812 26876100680 11126791398774812 11126791398774812) (L 58042572 12116945292302 58042572 58042572)) (N (L 7084555 26210238480 7084555 7084555) (L 25144153739 24444431388 25144153739 25144153739) (L 5912387943877872648 32791128147 5912387943877872648 5912387943877872648) (L 15194181161 12666437398564 15194181161 15194181161)) (N (L 10876100105 23128211500 10876100105 10876100105) (L 32664022707 7191377027829790 32664022707 32664022707) (L 7754883078391948 11428943645704 7754883078391948 7754883078391948) (L 125557 6485353923890212 125557 125557)) (N (L 14430743 14587878455312 14430743 14430743) (L 94777 14180403944500 94777 94777) (L 32939281045 8390116636153864 32939281045 32939281045) (L 204045 8177090283216934 204045 204045))) (N (N (L 51714693 214357 8390126299830352 51714693) (L 42286224 20433657880 42286224 42286224) (L 50163359 28366147592 50163359 50163359) (L 120549 8388193296097294 120549 120549)) (N (L 6047406603 51138588 6047406603 6047406603) (L 14641547789 26862452764 14641547789 14641547789) (L 8177645701663940 16246161070122 8177645701663940 8177645701663940) (L 62248651 16789874468902 62248651 62248651)) (N (L 23794621065 24460166710 23794621065 23794621065) (L 15717393957 24997033000 15717393957 15717393957) (L 14321487285390 8314800089090056 14321487285390 14321487285390) (L 125673 16241461876772 125673 125673)) (N (L 9855475836790792 12801166832656 9855475836790792 9855475836790792) (L 48590517 13768355516470 48590517 48590517) (L 111303 5992632050796556 111303 111303) (L 217369 16378902404138 217369 217369))) (N (N (L 43851399 204131 43851399 43851399) (L 24338844293 24441802780 24338844293 24338844293) (L 28642218693 14524542382092 28642218693 28642218693) (L 30724709 6274108103346196 30724709 30724709)) (N (L 27552717445 27431573532 27552717445 27552717445) (L 16241060825228 27409815580 16241060825228 16241060825228) (L 105037 16246163167282 105037 105037) (L 6561189211801688108 31721603180 6561189211801688108 6561189211801688108)) (N (L 39660179 27691621440 39660179 39660179) (L 32930883221 12530047020076 32930883221 32930883221) (L 15192072781 12668041719816 15192072781 15192072781) (L 65918651 8176265381054500 65918651 65918651)) (N (L 24872563337 12389920552984 24872563337 24872563337) (L 25684694683 14043767150650 25684694683 25684694683) (L 111305 13080359631884 111305 111305) (L 200999 16791489275954 200999 200999)))) (N (N (N (L 99973 205117 16383198944336 99973) (L 12803069781130 20433621016 12803069781130 12803069781130) (L 17066525 27681397824 17066525 17066525) (L 113245 11015017736206 113245 113245)) (N (L 20573393541 199555 20573393541 20573393541) (L 7661178377 23117977628 7661178377 7661178377) (L 52792967 28363538470 52792967 52792967) (L 118375 8597238751192084 118375 118375)) (N (L 27824824975 21918941214 27824824975 27824824975) (L 91699 12528167971870 91699 91699) (L 31863445133 8172413332232200 31863445133 31863445133) (L 12955629021876304 15970877886544 12955629021876304 12955629021876304)) (N (L 24333593221 7469551592681488 24333593221 24333593221) (L 24878343847 12805998670900 24878343847 24878343847) (L 108179 7331424369671176 108179 108179) (L 208131 16378901355558 208131 208131))) (N (N (L 5511685 209221 8176268870715454 5511685) (L 25677346455 13764315349016 25677346455 25677346455) (L 8740697631 27412979788 8740697631 8740697631) (L 12391577405141072 8385581955961870 12391577405141072 12391577405141072)) (N (L 37558923 21917349912 37558923 37558923) (L 16105367230114 14592978742300 16105367230114 16105367230114) (L 27030030985 14523743364132 27030030985 27030030985) (L 6489131342348980264 16239850215460 6489131342348980264 6489131342348980264)) (N (L 18702439553032 26219675700 18702439553032 18702439553032) (L 8527424343074466 21238956062 8527424343074466 8527424343074466) (L 8318658068973708 13490527963144 8318658068973708 8318658068973708) (L 13097123365570612 8385310030842916 13097123365570612 13097123365570612)) (N (L 40185491 10877021469712 40185491 40185491) (L 8739122729 24191754292 8739122729 8739122729) (L 8599858840176788 12114528839692 8599858840176788 8599858840176788) (L 213265 8319477040074790 213265 213265))) (N (N (L 6907426824589445 212315 8601373730987116 6907426824589445) (L 22051 12528165338140 22051 22051) (L 35395 14311926571016 35395 35395) (L 120551 8601223675566094 120551 120551)) (N (L 10342375949 26219669532 10342375949 10342375949) (L 31856089771 25198620 31856089771 31856089771) (L 8177645701663880 28368265272 8177645701663880 8177645701663880) (L 62772907 13079559568426 62772907 62772907)) (N (L 28097979021 26221248570 28097979021 28097979021) (L 30700085 28476211240 30700085 30700085) (L 107089 6274243931687944 107089 107089) (L 119513 7330603494040612 119513 119513)) (N (L 9857679021583368 14587878473744 9857679021583368 9857679021583368) (L 95803 24460181558 95803 95803) (L 102039 8314800625960972 102039 102039) (L 215325 8317003675764778 215325 215325))) (N (N (L 6977933276680327 203117 6977933276680327 6977933276680327) (L 15692245060258 27400359964 15692245060258 15692245060258) (L 30788651653 16795909023756 30788651653 30788651653) (L 28625477 8314801699702804 28625477 28625477)) (N (L 14038137640068 28476212764 14038137640068 14038137640068) (L 29120039 27681397788 29120039 29120039) (L 14649955853 16246164740152 14649955853 14649955853) (L 31871060172 13080633310258 31871060172 31871060172)) (N (L 47003283 42778688 47003283 47003283) (L 12668723873940 13766999703596 12668723873940 12668723873940) (L 13040390673 15966576627720 13040390673 13040390673) (L 32827997 8388196248887332 32827997 32827997)) (N (L 7610840062175368 13764315330584 7610840062175368 7610840062175368) (L 13081846043802 24997052474 13081846043802 13081846043802) (L 63069 16241455585292 63069 63069) (L 203051 15967660855352 203051 203051)))) (N (N (N (L 99975 209815 16798737033320 99975) (L 81439 7471476811786264 81439 81439) (L 32801309 29409344 32801309 32801309) (L 25475613 13078212672526 25475613 25475613)) (N (L 10464723799172 219517 10464723799172 10464723799172) (L 14107824677 13768073439260 14107824677 14107824677) (L 8106588688450694 28368257080 8106588688450694 8106588688450694) (L 62771943 8319474624155668 62771943 62771943)) (N (L 7258857692533894 14594742986782 7258857692533894 7258857692533894) (L 5516420955041973266 12803061609502 5516420955041973266 5516420955041973266) (L 31867642573 6483700898339848 31867642573 31867642573) (L 25303962406992 16248977021032 25303962406992 25303962406992)) (N (L 12389946041476 11839088900112 12389946041476 12389946041476) (L 25683650215 13768073445428 25683650215 25683650215) (L 15725791765 8598474091169800 15725791765 15725791765) (L 211867 6697697377021990 211867 211867))) (N (N (L 18098693 197963 8317831799152708 18098693) (L 13078217176214 20426293272 13078217176214 13078217176214) (L 16545335 32563296 16545335 16545335) (L 24202299617360 15966578200590 24202299617360 24202299617360)) (N (L 40705675 13424765463576 40705675 40705675) (L 88621 24981304348 88621 88621) (L 29180138181 16246160021542 29180138181 29180138181) (L 31333140680 23665917990 31333140680 31333140680)) (N (L 28089589389 24445222966 28089589389 28089589389) (L 92725 23117977640 92725 92725) (L 6020685853485732878 16789062871048 6020685853485732878 6020685853485732878) (L 64349909 8174478674646052 64349909 64349909)) (N (L 41758355 19359879184 41758355 41758355) (L 8739121689 12806282834998 8739121689 8739121689) (L 45591 11428944694284 45591 45591) (L 220433 8601364335746086 220433 220433))) (N (N (L 6036999 211297 6036999 6036999) (L 87715 14039999593500 87715 87715) (L 104131 16246152157192 104131 104131) (L 124651 12253580518420 124651 124651)) (N (L 4830535838627795972 25007256604 4830535838627795972 4830535838627795972) (L 23801973389 14183076237340 23801973389 23801973389) (L 5948486421909898250 31184703571 5948486421909898250 5948486421909898250) (L 121453 16240655521834 121453 121453)) (N (L 28097987217 24997032995 28097987217 28097987217) (L 30698021 14595394670632 30698021 30698021) (L 13040393801 8314937528044552 13040393801 13040393801) (L 32810053816 6697697108586532 32810053816 32810053816)) (N (L 24870465173 7472850127589392 24870465173 24870465173) (L 15492651 14181197185082 15492651 15492651) (L 23374409 8314938064915468 23374409 23374409) (L 220447 8599303288299562 220447 220447))) (N (N (L 9804456457 205711 9804456457 9804456457) (L 85543 29380636 85543 85543) (L 30791797381 14521860114452 30791797381 30791797381) (L 26511909 7329776712829972 26511909 26511909)) (N (L 14041896524420 25200156 14041896524420 14041896524420) (L 16535055 29409308 16535055 16535055) (L 14649952781 14527778299972 14649952781 14649952781) (L 31869474988 14318389207096 31869474988 31869474988)) (N (L 7121154581 32538659 7121154581 7121154581) (L 16792295917716 23110647852 16792295917716 16792295917716) (L 28105874065 6486174799520776 28105874065 28105874065) (L 122559 8600951750447140 122559 122559)) (N (L 7612490269927560 20426274840 7612490269927560 7612490269927560) (L 17205014647962 14595394670656 17205014647962 17205014647962) (L 6237280849675981850 8175849842965516 6237280849675981850 6237280849675981850) (L 219439 14319198707774 219439 219439))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (packedGroup 6 0x12986d26d38cfa19f86ce694807a1368fce43f8f8a13098b268a84368a09ab688b852a6d0879e19e802601482d60ba831a2cc8b3e6cd8d0a849890d8a0c4c21cb867a00d850d88bda2a1b39a5210da27e1f29a9612986d26d38cfa19f807a1368fca4498f5a6ba84c288ba28215e80421e786798a0da2a6b4816289d622f68a86ce694843689f87ca6a584a61b49b4e33e867e01e84da3f390fe3e28fca4498f5a43b8fc244b8fda6baa22e277a2763308c9e1f29a9601e84c2129800e00581620c69ad22cc8b3e36b9b366d2891234e8026141870219e622f36087ca6a58cfa07181626b48da288b457716a8575893ce1e893627f6ba867e1b39a521b4a26e6d3627b24b805589dc1b689cc252189626f3908cbe32887ca6a584a633e807a1368fce43f911e3f291263d68e6e39c8eea2cf9b466cd8dee37c89de29485ae68a9ad210da26b05881c5899c8ae2cf88d5898c4c232b8cbe147803619e625f6d285f66cb625b1308032010851e32c8679880cd121f29a96016808201e80726cd9a5268a88b62d7a201895c4a633e86be13362530608579893cd86376624b2f48bb1891c0a62d7834d146c0ea14662433548bb136ac0a636a623f19f84ba1f29a9684e86921af9b026d3872e394a0b588ecd9637c623710a84260156233037851d3d5d1323d5622f6d18eea3784f0b3c2801988ae19e6d1527368a9b4622d9b3629889fe49c622710987f5888c4aa1c286353c4cf12006621f3949b4d886cd1a37c621711a9a71884db4605da19d883cdb230a620b44990ed881c8b6880ca5224461ff22b8cf62cf88d9401ca4a2898c291f2c7ca6ba4fa744b90053cec3ae3ce8fa587ecc1e29961f739d831a87ccf2a44861e7277a1e587bceb26d061c7871900587ac3d21ea61e72cc8b3e878c9126cd61df0388bb1876c8b624461d703a8bb1446d11a39b61d33b38e59873d066872d0fe44761c744b90253c8d0663c8911e39c50fb143851200c8cae15e4f333cc90f9870d12e3f661bf12d80aa34984f586ece9e6d061b70f49a7186cc8ba0388a96352893d86bcdee86acd9a3678c29142ccd2015850a015838e1d561a7010855e19d4f1b12da1a613c8c9a3278f19869c01e008851632b8571868db466b4a19f3688571866c2da18c6147179a1466b4500f3c8900d851c60217fa145865e18240961938608f51863c8b602a8d26242618b22d80aa349890d855cbd62db47cb1f28619187e1561874f2b3ca8f8d860d12e3fa61770a386213cfc4b214c870a3cf44eb12d84e985bc2a669c4f3f26c801218e4f1b1458a6f00c8571298ca6e3018a611f2c4b617085be1699b4668a9ad285b8f1a6cd8d261f284f53c3c03624b834a2f889ad1f3c46a12447cb3c69b3634985c26d185be68a85a66b4a16e0588d8a15f867e85d9a5285e9b021b69b4e33a9b4e3ba9a5201b84360588d8a12b857e62d98ae8608f0e3fa855a1f387ca3cf8de2071a18743d8f6342e8f613cfc43628089ee2ff90aa3cf90be31e9601860c06e10d88b63d4911607189de244a17f2cc8e7985ec06e10d88b605884ae1ef82da1568fea3c38f523e081c60c689de2cc891185dc67e36284ae1b586ea6c09b4e1ef8cea3ba8e461568fea3c3911639b4f1b16f9a2a1699ad205885c26d18d8a12b857e33b89fe01d8f1a85d9b021ef855a3fa8f0e3d490ea0718de210d8eea69486ea6d3617701d88ae1b586da6949b4e10d8b3e07188da85ccf5a853d1264184f1b16f9a2a01d85c26d189fe33b88ae1699ad285b816236284ae15f84b613d8ca23489b4e3ba8de243a90ee3c38f1a3fa906215688da1eb87be2cf9b028539a5185bc16236284ae15f84b6009805a02a84de0289b3669488ae33b89fe10d81c63d48f5a3c38f1a3fa906215688da1eb87be2cf9b026d3a16b3948675859c4b602a8d2613c616305a9a4209e8621857d1263f2615b0378515855c28e69c615333c807a136614f0b98675852c5ea69061476909b4a850c18237fcdae15c4dfb37e8c9e37f613f3da824b4508fb1091c24600c824984eda961ae9a5173ac6be1b09ce96cfc8ae02088da2349b3e2518b3e6945b3f6d389466cf61370638c2984cc18630a612f0608da215e612b05d85aa07a6127262896a2ec612336b8e19847d9b62ec611b1f4867a32f8579845c7fe844cede3b68cd1843e0da122a10b107805526ccd3614149a726c8b9e2694dab22d8b5e3478911369cdaa3698c29841cbe20fd61032f883f983fd0c283ed13a426509f10781913ebd09e44a8fad83dcc3e10e8c7283ccfaa424d13a4304f373cd909183bc9262708afa2a760eb2498aa5839daaa6b785326bb60e336b8579837cfb24508f911fcc7a20ffcbe60fe43eb0ff8ba20fa47ef1fc8c261fb60db0df841a12260d72b981ae09960d331a840683160cf108847d832c8ae2ba8ade23460c721da0bd830cc622ee8c3231d60bf0da844582ecc622bd8bca31f417b2f28c6d05cc17205e8c2982dc2e619c60b312984d1) (packedGroup 6 0x6d286026cb478f1c085aa68a9a5210d80c26c587ca6a584a615f85ae6d18cf201c86a61368fc244b8fda3f291263d68fc644c901e130857a8388c9e3308d826d2906a3ba9b4e34e9b2e229878e14fa1b91e3c0c21e39b1584ac0ea1454d3b1c087ca6a580720309b16129873e6ad852234e850618180b20039a4206d8252885506b1f29a961298cf201c80c26c586a61368fce43f911e3f2912640a90ee62c885e378a24e22989de27f9b426cb9b361d0a1262408b323a78e7a6d34f8f0309b161f29a96129857e16b9b4633c85aa68a80721a984da3c38fca44990ee1308f8e1b79b4e3ba906a84a613b130873e19ea11a32c8032147612b3ba82e61f29a961298cf201c80c26c586a61368fce43f911e85f834141ac7ca6a58cf200880a66cd89fe3788d8215e4f8f0b9857e16b9b4616a9a2a3c387ca6a584a633c80720309b161a984da3f390fe44784c219da16a32f8e426d38eea39d8b320d2802215e4f0f1f29a961298cf201c80c26c586a61368fd242e906a3f2912640a87ae1f49b2e22988562148eea10d9b4e69486de0b9833e0d180a684a49b30608571030c9b21cb9ab61ca9b2e030865a19786421c09aea13087ca6a58f0e1799ad23e3857e8a6859a8849a293e3c5e66b487ca84e9a521eba1a23f08fca44b91263f6902a3e39b4e851927316b85aa6d19a2a3ba84362164f8f69487ca6a584a63aa9b4214a8d36141a14602c801216b85aa1579a2a49c805610d80ae3478f8d868c7ca6a59a5201ea13a12984da8688cfa86d4f0f26c872e6ad872a6cb9aea3c3a23e16ba28d446c5e66cb4f0f26c872e6ad872a6cb84c285187ca6a584c203089b219087321ca865a1cb9ab66d1a1ee4469a2a01c9b2e1799ad23f490ba41a8cf262c855e17f9a423c38b326cf9b3622d80a62d4a1de0154f0f1f29a9626c859a87b872e6ad872a6cb85e66b480c215784c26ba8642196911a68a8fca4498f5a89da29627789fe6cd88b6029891224180563428f0d8a5c7ca6a5807289c81c9887c0a60d361ef1f29a9626c80c2196864287b80724469a2987bc7ca6a5859a33c84a6136a1a21afa1b76d08eaa6d3612b6cd8b326cfc8ae27f88d9446c09686d833d26cc7ca6a59b3e6d1859a1f29a9626c9a2a01c9b3e6d1a12a87a9b4e33e80c21eb84c2129a21e3ba84da3f28fce44990fe40a911e216843689d9a522cc86ce82d8e4239d49b36cf9b461f29a9684aa1ea6d38cfa03087ae6ba84c2129a1ee16a9ad28878eea362911a1368fc23f2912e4498fea43b855a37889b2055816a2779b2e690827a07ba293007a2178858239446db3e6d19aea87b85aa6b48d8a84aa1ea6d38eea88787ca6a58cfa03087ae13084a6001807a1569a523fb86ce82d9126390911987bdaea69c82a618a5b3f03084c26cfa1ee1f987d66b489b26cb61eb13086d2394867126cc5f217989b269080de6ad5b3f84a80c26ba84c21f29a961298d9a39587ea19c9ad219f86ce1b485826949b4e01e8cfa1368fca3f4912642e8f5a41a9b3e1719a2a8a4a1e96cfc7ca6a59b4e33e8df237e8d1634089de6cd9b3e6d061ef84a9aea13087ca6a598b287b89de401a2526cd9a2a33f80828a4a29a8a5a29a1f29a960208cfe22ba12a129a21e89d84da2cc8fd2236a29f42e90698a6c7ca1659a958a5c7ca6a584a60718f5a4498fca88784d98a4c1560589ad216ba19d89dc4366949a721b383d20d161ef03087ae6ba87ca6a584a637e857e16b85c66b49a2a01c816287b855a360a2866d0a1a23f291263d6a1e9887c4c21f29a9619f86be887867187ac7ca6a580726baa1ea89d62873408ded87bc7ca6a580723fb91263f2a1a287b61eb10d9a5269c86ce87a623f1869ae9868c7ca6a58ce612984da134a23e88b612b010a12a15f84c21f29a96160859a868625328b8a5630a612b1f282e669480c2199864e0b580260109aea84ea12a6d1a2528a19b4e3448f8f1f29a9601e84a63a68eaa2cc9b420c68ce63e384da42e8fd18a1c7ca6a5807a1298cfa1368fce43f8f8a0c483961ea626f24a89ad894c43669c9a2a0a985c607a612b0b987ca84e9a52009804203087ae6ba9a961298cf28548fca44990ee40a8ea66d38eea216843669c9a2a0a9a12a07b9ad2277a28188bc52a6ad49b3179850e6ad40c36ba87ca6a5a22e13080c219b8e526d3866a0b99a521b1a28689b40c31cb9ab61ca9b2e88b84c20309b4e26ca169030e1ee1f29a961cb9ab61ca9b2e1c0a28688b84c214aa256030867626cc04217986026b4a0e26d240c332f87ca6a584a63f0912e3f68eb26d0852a26c80c21799a428949ad18a3c5e66b462871f29a96130a27e6ba622f6ba84c21f29a9688ba27f16585821669a2a6b49b4605d8da215d622f1b49b4e1b39a526ba84c289fa22e8a1867a1ca872e6cb9ab61799ad216aa28b05d85698a1c7ca6a584a633e867e01e84da3f2912643b80420099a720a9a12a07a81ee6b485c62779b463baa2833628de188be27e1f29a96)) (q (packedGroup 6 0x1879ad10b5c1fe0b584c215a856e010818236ba13a6909b4a1819ab5187c1fe0b5862269c828e69085fa85244cf0628c2907cc4c21ad879213082d61ada28a6b481f209e82d618841f307c9b4637086b61ac84ce3f0912e3fa81fe0b584c2690816a17a9ab61cf891217e9b4a353851e386803603a867a2a78ca228b8df507cc1fe13081f200c816e29b41f30b5861e07f81f207f85ea6ad873e40b461f36287ca6a58cf237086b61ac84ce3f2912643b8fc244b8fea0b584a62778de21879a4205a855a204882654446b737081fe0b580c26c587ca6a584a61eb87d26b486a616084ce3f0912e3fa86b66d18d8a858855907cc1f26904dc307f80c26c587ca6a5852214f9ab61809b411add8b207f87da1f5a2520b586b529bda4217e85ea6d29ab6353873e14741f309ea29207c46b785b81f507fc6b61f29a961609ad21ada29a68a82d613087ca6a58176166a22907dc1f600881fd1f3d03a43f8ff11e5cbde2ec46b71ad9ad26cb82d669c85f285d9a411adc6b66cb82d60309b1613087ca6a587ea1a988a65b586425b787126ad8f063538dae29b851d1addb2e1e580c26c587ca6a5853e1ad9b411e5db2e0b584c21e59ad21e487b659d47976cb82d6130856a15ba14600c8cae1459ab51e4c7ca89f9a951e3cbe63af46b71f29a960b580c26c584c21489ab6351906a69086b617c9ad11adc56a00c85151acc0c26c587ca6a586b21ad9a522809b4d180c4c21cf8d4614442d71e3857e0309b161f29a9612998b21a987ce6b485ae16a9b4668a8cf201c84da3f2912643b902a1e49b4a36182d66d38eea8938de26d089de27f9b3618087ae370885e10d9a7269483b61e54dc30309b1662c88a66cb87960dc8742228479734288b684989022428bda02983f5180c7ca6a587ce6b485ae6d18cf21e49b4a129857e0309b161a985aa68a80721368fca44990ee0b59b4e3baa24e6d08d8637889fe6cd8d0a22d89de40a878e62c927269480a669c890a0eda1250b5c2d61eb87950b5ce521f29a96129857e0309b161a987ce6b485ae6d18cf216a9a2a01c84da3f390fe3e2878e0e584c22809a5218084360b5479737087ca6a584a615f80c26c586a61f39ad216b9b4633c85aa68a80721368fca449902a1e5885a22984366cb9a521f48a01370ce521f29a96129857e0309b161a987ce6b485ae6d18cf216a9a2a01c84da3f390fe3e2878e0e584c23c38796229883e6cb87d23704f0f39487ca6a584a615f80c26c586a61f39ad216b9b4633c85aa68a80721368fce43f8f8a1e3839613087ae2098dc32809a5218082d70c482d619e4a031308f0d1e5ce521e49b4a0309b161f39ad21f29a96129857e1a985ae6d18cf216a9a2a01c84da3f2912640a8fc644c901e1e38396130885210d9a520b986de19c972e1c087d21e29b2e148853e1829ab66d0906a69047930309b161f39ad21f29a96129857e1a985ae6d18cf216a9a2a01c84da3f2912640a8fc644c901e1e383961308dae37087966d38e5285f87ae1f49b2e229885210d9a520b986de19c87021e447971f29a9612980c26c586a633c80721368fca449902a43b8fc644c901e3ba8dda3788a0227b8e020309b161f29a961a998b662b8efe6cb88a6217885610287ba2ff90ae44e910638e853e1e54dc31f39ad236b80c26c587ca6a584a615f86a616b9b4633c85aa68a80721368fce43f911e3238efe6cb88a63709b4e3ba8e6d370c57e1f39ad216b9b4616a9a2a0309b161f29a9612986a633c80721368fca449902a4468dc285f87ae214843669486de5d4617f39487ce6b484c215e8042869867a1b78601446ce520309b161f29a961a9857e130885e21584361eb9a5215e86de86947cf1f39ab644685ee852cefe6d247cf0309b161f29a9613087ce14f9b42351906a34e9a4217c9b2d1f3c0c26c587ca6a586a61e3839615f84ce3f1913240787ce40bc4c285285120378d4e6d285fa69047cf0309b161f29a961a987021cf878a2299b2d1e3c7ce6ad902e037878e6b4a14b13085161438d4e1cfa25d41acd46856502f1f39ab61e39ad269085f217e9b2e6d28d4e34e44cf1f29a9612984cd1f3c78e6b4911a1f3a149133c4ce89584ca33c9b4e8809b451f3c7ce69c4fdb0368bb13e3d0fe40b4f0f0b986de85a4d3b130873e144491336087ca6a584a615687b66cb873e89847cf0a387cd1e3c57e0309b1613087ca6a584a616b85aa6d19a2a1a98cf201c84da3f28fce44990fe43b8f8a3c38f8e69484361e3860219e866e010802601482d61bf857a838831a3278d826d28b322448dde387a1b9244c9de27fa1e11e3c4361f29a961298cf201c80c26c586a61368fce43f911e3f291263d684c23288cbe3328e42394857a6d380220558eea39da1e6071460316a9a2a69484361f29a96129857e16b9b4633c80720309b161a984da3f291263d684c262c878e008804a055856686981c61bf89de27f9b3634789122428cd22d3892a26b8bb23518d3e1d09ab6) (packedGroup 6 0x5b78642225874e8b58749416cc621dda3113ecc3022ee8c622f78b1e3159136430913a4268b4a3978e6a5b58ebe3dfcc621d7879e893835e5b74c773e696fe31897065be8bba3158bde31d90be4508fb241d82f60c396d61e990ce5c090d64168f7e6ad9612127840604ea1060d5837a111888a5b75ab70bd848e4e08af610da3cd433cbde0fc83ea0d5837204e96124e0862a101844208282028d0a3b941dd7025bf8bba5c18c563188c7643390d244490c244e909a42f91423ec8b1e2d288263978e6a5b996d61e9a30a3af96de3569076584a3ae123a1ee4e08e022bd8e3941dc8265b98ed631884060daa0be11088623ba82023c1a3468f7506388290613e6d6fa2c7970631594d65bb8bbe41d8ba22f994325bf83020418c6244d90c2431913a44a909a3e68b4a0e783a239a875e1dd835a5b596de58488265b988926ad507741d96f98a4c84a5b550775bb8bbe5c18c5653596fe41d83020419702359a3aa2baa29141dd7068f297065bb96fe50c97023158bbe8ea90d64168f7e431912a41d90ce434911242f91423ec94d68f68e6a5b5a30a5b7a3d28dea3a58f7ce0238b63db5c196ee5bf94325c08c562efa3aa430913a435905a3df909a42f91423ec8aea2c78b4a0c396d68c296de8f6a3d18dec372123a37a4e063db1e982f610d84328f3a2aa58463d73438d7d8f4e3ae8e963cf0dc848e0fd938203c826d8f2c8265b963c70de83f5897cc6289763c318aa3b98efc21e08980558eed3825c097065bc8dfa07d8dce06b9bed8edcdce77763b34508fb28aa63af0dca2a58eacc6231d63a7584a3a3101a2a98b7c79a0cda2dd8e7cc6a0d684458e6cabe8d5627f12da27d8e5c5027c6639344a90758e3e2320e7638b2f383ad8e1c372123813a0fb500b44990098e0c7825b56293431912a41d8f9a8a4637f2f281062ba895e2458b8e2ec83a22c883025be637b2bd8bc60408d66257826a38e891624682023808bb25bda3773048aa98dcc1ae6e3636f2cb8bb1879c9262c0a1e58dac22e5bd63671409d7d8d8c196283635f07780552d1cb1e2d163033599aed8b3cc6a8b3501b3ed912a406a3018d6d07644a8f718d5c91a25763534218f698bacc528ba634f1db88a98d2c4b61bc63472b78aea2b296f25bba34383b96f58cbc6f28cb86f53c9c01a42e8f258c2c8968c2633f30f8406895cc6a895633b1fb842a37fc4be37f63370d683a58cccb1e0bd8b498cbc0a213c62ab31aa2a98cacbae0fb63274168f7d8c8e22a3dc631f6d59aa214a9ac1421d142421619f02181e90ecc4be867439f0ec8b7e0e7631b40590418c5cb7e2de87252d8cb222d84a6f2c88a6d442d10e44263130d7a24d8c3df0a71785fa7cb630b190a2fd850e14287b62af2f0a2ad8c1c372123847a0fe83f2087a305839df26151a0e58c1c3228af500341690018c0c5021c94ffb4438ff98bfc79a3e84b6b2c88b69850ced62258422850a2f58bec33a0ca80558bdc38a8bcc42212262ef2eb874d8bac1ae10e62e72708c298b8cc2229a62df0dea2db2f683f18b5c38e14562d33028c0e1fd62cf1118fcb3f288a98b2ca8e09162c72259ab58b0c13a84062bf04b812201550174509015428d1424288b958aedb3622a62b71a49d5d415d05a415508f443908d8acc0fe0eb62af0c083a58aac88a82f614385087f98a9c89a8334b6b0cd8b6931bcbc62ba8c6d8a8c22e83b629b2ca8c298a5c1720156293257a28f2e383a18a2c0fe0e8627f34384ed89dcbc62bb8c71897cc3e44d567b410905245090d23ec90ce59e8445895d1360d690d61118fbf4168fbd893cc3e2f291360e9a233431a22b44a8f99885d04241491424348fb243384462fc8c7584acc621058c7242f91420d6888684a613b84e8fb1884ca8e38662033b48ece33461d32caa1d1855cb2285561ef3b5889a3c161e708b8a9d878cb223168b69877cb222da4b632378b6186ecd0237c61b72c88b61869d0d243361a30b98669837e0de0e9617f0d69119054c38624b8bb1053c14e007815185dc77222a616f31a8206113567f3808e3959ecb7e31d54d7535967a20f967d858ce823a38cd1852c6421fb61472f983f184ed14242f612b3ec84456d2cbe64075b47107821e11e503b2f08b1e40e5b3743390d24145ab7190874d62dc38a62bc6421e7874d59dc42283387f60df838a19c5273224838a83351372f28c75447d13a44d511b31a886e105844541cc962426913a41c50932c78bba2d2a0fe830503b2d283a63e5d09a44e8f9540bd09244d501f0de83f13facb223a28da63344fab44e8fa93f2cfb245090413e8c37a1d34f0f10a89d630a4dc3107847d134c0821344a6f31688de2d9491305d8dfd146c4ba35485191e4c4ba2ec8d5284a46b712ea24214446b302581f9187d0d23e842d705d81e907fc27a07a40c30309ae907ccd4688c40c30309b161f29a961a987ca6a581f268a807237081fe12982d61eb87d28a69ad213281623f0912e3fa855a364a1490b5c2d6))) (q (q (packedGroup 6 0x3cd91118dfc94e38b636b0df80558d1cdce38d63132f28c7d8a4cd5a3af627719182f1893c9c22a6623f2468a81885ce0e2a0620b26e8a79866cbf629e617b339a0b1854cc7283f8b4984ac37e0bc5b3f353851d5c1e18e1bf57031f1907d5bfcf2642a56f303087ca1bc56ef34289095b7cdce38b56d73c28f8150cc0aa34984f94e0c9ba29d513b190874931dc9c22a74a1f2878c29283ca0e4e08c765bf8af65c05133249899d31dd13a5359432283938203e95125c18c5631d862a8f09a66053a12a44c513b28384a144bce9e2674a0f28396fd44ace9e86d4a0f544912a50c94d631d97063158a0e5bb810644e8bce5c08d665b588c244b8dfa5bc8dce78f9a7a2ab8b222f591425b79b3e3a7814a0228b6d44ed6fe28396ee44e8aea5c05ab703280d62a7513b44a951231d96fe535943228396ee04197063158b222f59a7245096de6cf814a022809244e9cc5450c7766ad512b44a8a0e45096ed44bcaae316912e84ad6fe88a90c68f356d72ab89628e490c631c96fd450d4d65c08d662ab94322f3810654497063158c762f596fe126a3ce431a39288a895e8df8b8e0e2817a1dd96dd44bcbd686d912e2d9513b0bf8b6e3a496d544aca0e5bb970244a951228394d650c96ee041913a31d8bd64508e9e84a814a02280922db612b2c88bd6846c0ce5bd51435358a0e5bb97023599432041913a0a69c0e0a091425bf60f702280922d95b3f0e396f70358bb1450d43253595125c19142126513b5bb970288f912b2ba96fd23cc8f286d4a0f544970631594322838aae2c08b065c096f65bc96fe373a3ce432910a3838e35283ca0e544912a50c51332f58a6e2d8912f0bd8e928e0839d44acc765bf9706315970289790c24329082442912a44b97022b7a3465bc827244e512f5c0970644b96f237e8dce78c512f44e829e775512b5bf8bd644a8ade2b296f25bd88de24989a144acbd65359a7244aa36a44b4a0f544970631594d650c91322ab82922c08b065c096f65bc96fe12689ba373a3ce43090824508a0d5b9c2f62db514310d882641696e68bd96dd44cd51231d97065c091320a682b244e96f237e8dce450567b0e08055450d7025bf849a8a4a02944ecc5a2378b622988a5e34489c637c51335c095125c18c5631d8bd650c96fe126a29289790c24329082442912a356912f3a78b625bc8dce38f512b269a2d623088de8824feb39f8fe9449c69685e510f319a31140ecbda40e50ff318a24d43ecc6288550e73189679438cc6283d50df2f2a129424cc3242450db130a119434cc6289d44d333f84d142ec4be43e457712f857542dccee6cf44b312ca19942cc4a6854444b31a844931fcc6231f463b12c863918dc4b218d463f12c863d18cc4b218c455b12b8559234c8ae23448d722b88d5236c8ae23644db12984d929ecc6629e4b4b2c78b492d0cb1e2d04c7b3188c79114cc6a114444331a8441113cc6a1134a833198a8129dcc6629d4a7f3198a7d135c4a613544cb12984c93ded0d23de507b43490793c5d1263c54f874498f853d1d1263d14f1344c8f113f1d1323f14f774438f753f9d10e3f94b9744a8b953f8d12a3f84f2f44e8f2d420d13a420507f450907d3fdd1423fd503f40f90e541bd03e41b4f4b42e8f49408d0fe4084f8b43f8f8942bd12e42b49bf44b89bd3c2d12e3c24c974378c9542bd0da32550ab4388c952ffd0b62ff50a742c8bfd41fd0aa2ff4f2f42b8bfd2e5d0a62e549bf41f89bd006cf2e0064f1f3c780193c5cf1600663db34d850712a850531bcc6231b63d30da844731a84458f3cbca31ccc6231c63cb1b48e520ba873219c4b632f48c5a2d863bb0dc847d831cc6a83163872f8a3856d2c7a26d261a3130a1a187fc07e87f41f312e81f126cc4be26c615b12ea159244c4be244612f12fa12d85ac4c285a63a7353a121838c4be83844fb12d84f913dc4b613d490322d8901243c8b62434e5b2ca8e590bccb2e0bc44ef12d84ed13cc4b613c451f12e851d15ac4be15a451712e8515144c4ba144450f12e850d2dccb222dc4b672c88b652dbcb222db49db22f89d9241c8b6241490b22d890924fc8ba24f457b12f857915bc4be15b457312f85716a5c7ca6a55b030309b0119dc4c219d467b130867919cc4c219c466b130866919bc4c219b60b7130a0b51fcc37a1fc62f7224a2f541ac4ba41a4f1b1698f198dec36e0fb636b3568542269a166759634324a8bb18c4c4422fd8a798b5c9262c089ad8a4caca8daa345882d6f25bd8dce82fc9ba2815ab70d7817b2f28c620eba23205e4f3b2f28f3a83056fb2708a653cecf3a43556136d18055497c08604f51372498bb1433ce5e3af507731d8bd62c8907643396d63a483362dba1661bf50cf2129705426caea359895d41dd7061e9a29140ec3f20fe83268af4fb325e8bb13e6c7760d790393dfcb3e6734c773e696fa2c79706315925e53596fe3188bba31d94320c08fb235d9136430913a42688262d296e639a96d63df905a) (packedGroup 6 0x54057032508b091f0c7c25c067032f197fd9bfe57606d66fb145803e33466f732785799bcc0d29bbcd4e14566eb3918635091c25209166e7060a6e3032824d07bc25207b66df3798cd19b6c18283866d71018c3e10e66d331e8c7e2fa8b7629e62eb1e78e928ba64ff2eea4fd9b3d6ba20996992e4cd4e856471b06080de09347171c68b921c566cb1509add9b1cbde2f981499b0c3ba95a41bb01d88d285c81b99afc06682c66bb03a80de2a766b736885ae26c62133658d4e88466b3261a18d3d3d06e3d35d2b9ac9d2a1ae9ea99acc6961a49ce19abc2fe1e090fd9aace0e2b28a7d9a9ce5219c660b0218272982584b2b798499a8caba2b09851612caca2ba98499a7cd9637b669b03383ba998667f2648d0a024890d8bacbe60cda1e299f8b6d3ebcbde3af4b4b2d28fae8ba66972f1a5f19a4cbc631f668f037a5f99a2cb762e38c7284e84459a1cbda04b83320fb668315b857a05d85e1888ce46888667f0dea67b3af83f699dc092342899224266733688d1a16d8df599bc5b202681f999ac29a0ad8a5d799c3024165abb15e85cd6a6daba7b19e6614b9a996aee66a148853a6ae666b6c685267d1666744290c997de5f643266330f5833d6aae632150852a6aa663398c9a897cdde9a1609f956c1dbea1659e9969dda76764852675a5aaf6c1854214a9aad6c1df361499b05998c08a052665f0f583456e9c58a1609ba57a0dbca1659e796f4dbd216285967a05bd36f485826eb665b09e82ae2a7665700880420d0665300780360d0664f0f3813d992cd1a13c61532eea151991e32643543532ee8351990c1ae09b663f34884ed98ec09a13a663736b856d98cc536795662f010834d98acd1a13b6627025834d41dcd4e41d662329fa61f2fa8c71983cbae0df83869838a9d986cc3631c661730d8ade31c661308da60f08c8055982c16e07b660702880aa2d9660332d8cc238665ff3278e1997ec51e3538f0597dd10a38d65f330e8c7197be1b687780a60cf65eb3028c0e1fe65e72498a8e26b65e3890851d977e0da976848a8438c2224d8a9d976cbae0e18a9e975c9d201565d3308848929bcbd229b65cf36789d9972c0960278b658efe5a28efa10b968848612083868426553026a551971c16e090417b2bb8179970cbca8ea466f328866d96fe3b283065bb77187be76865b73078a5996cc42212065af092a3a196acba22eb89a993ee4fa8f465a724d822a2a76583969869696065a772f86ba75665a3106837e11f659f39a90918f3cc328f364bb92e88d184ac41a84a65330d6a531966c41a30a65972a38b0d964c35e43f658f2ada58b26e8a7d961c42619c636b0e1a369837c3022f08406837651b086a51a11465831a49cb1837c36a837a3d195fced23c1657b15aa56d95de15e3d66573173a12e178656f95b85821659bc595bdba21629e7595ac2de0e465676fd858a7e8656302884fb34884f9957c0a6876417b03f8179956cd422ec655730c8b49951cada41c6543951869a950655334685ca13e43a70d783a5951e54677d654f2318b45952c02215c65471a49d75950c6be756653f16e83b194ec56233465372bd8c7994cc2fe43f65170bfa51593bc36a93b435384ea4fd0d1c352009834594bc30243f652b9178a81949c09a07a50ab0608055363cd8e38290a9948ca8e2c463b38ec90bd886cda2886651f101a2aa09290be897651b90b8a81945c76a0e9651305d8571497c0d2497616f0d6a16d943c8be30a650b0868441941c10209a6503435a32609a64ff30c8c7193ee13a83064f7081826993ccd5a38e64ef222a16d93acdb60638571939c416938c88611264df02684f9936cd9633464d7190a4d33b587f5912c20a9128a7d933c20a11064cb10588868e764c713c801e14564c303e914192fc4da92ed06e3f564b73858e1233464b3345890992bc41e08c847992ac40611164a7081844983ce0f28ea64a305b81e9927ced63c1649b0de83f9925c9262a6649326e907d923c09e241648b3088a65921c91a4e0648364a992e14a994d91fcc322ee8ad6231a38191ec22a01563cf8f38b49544c90e3458a6541dc0de1474a0f2839076544647784e8c7191cc65e396646f2e78bae0fd646b2708aa9885c91a8856467349a1d9918de2e763852a759645f42390c9916c3720fe64572ad9381914cd5a8b5644f27f8e3d912cbf61106447227847d910cd3e38650732318c4241c8b458a3c9622578b3e8a3643f311830a39a8b4990ecc1e29a64372278f0590cc0360cf642f4238fb98ccce5e8cc642b024808629864272718cd1908c64a396641f23a89a1906c422190a2f61fd87ee3b789b1905c7ea30a62770e0a275904c18237f640f36f8e35902c8c229864073698a9227664032498a9d8ffce0e0839c9d8fec9ca29763f72468a798fccd123af63ef3448df18fac9c630a567b0e3967983fe0fe2d063e730fa3aa101a3e342f824a11063df2d1a3cf83e90c28ea63c30808a7d8e0cb4683e90c231c4f37)) (q (packedGroup 6 0xa6cc8865dc69af221a33da6ac4362824c4327a8c41a69e1de2dc8bd28635003184900243569a3270a5a5a67caea2b797f5a66cabe60a6997345a1d9a64c2e6a63c0a20d3698b2708efe2a86783029a781a61d052869a691a5ec24a2baa979a60c8c6559697f2ba8c7da5ed0be9a450f33e390f1a5dcb2e30a6973246a69242f9463421a455429d0a651842f30c882f1a5bc36a21d844da5acbe20cca0f5a59c4c212e87591c7c7c21c769639998e39a57c4de173695b3bf9e0da55c4c212f87eda3bcb06a3b695321e88a9a33c35aa33694f969a235a52c896927875a8e98801a51e37a01569433458d1286d501b0da888a406a2a9a4fcac2246821a3cd509702583413efd0963ef8441a3dc896a3d693b421a8998cec89693586428cea49d31dcafe31d4883220a255a4dccae37c69333318df1a4be1be29a692b2c188de2974fdb0388fd9a49ce86908625730ea255a32e8ca2d169230328055a47c35a0da9455a46d5fa57388c657868a75f5a8a65f842f310982f1544d512297648f28ea48da45c8760daa2cda27c202113675f026817616ca75d861e89e1124ddf8618ddda44c87a8cf690f3b98f2da42c9b690169072708afe299690333984d9407c79a4074f373838f35a3fccfe13668fb0378239972c21a57a60f723aa0f6972a60602b64872aca485a3dc64293587ee12fa235a3cc8de2f48f5604989a1a3bc1e20b468eb30ea3a9a39c82e5664f3738e8f362a068e321ea2cda37ca862ec68db0d68441a35c87a11268d386c8bb1a33c40621e8445a32c8c226968c737395fd882cab6882686b0dda869a2be8ae30a68c32ca8bb1a2fc89692768bb3458901a2de49e24487f9a2cc9262c092258d8c5d21738dbe8d868af3b5a7f61fe89db36d89d9a2ace0292747331cc8bb13f2c35a3f2627b13885d13d5c8ba89e4f433d58f41a29c8c65fa68a341288a9a27e13e09960eb2c0a0e9a26caba086a589a25caba086845290ba589a24c1060eb688f026a821a22c6ba7b46857326a855919c16e91968870de8755a20c5ae37e646703282394cbd426040932d519c0aa91950a723194652e5cb96429687f1b8a87b02884f5a1dc2e619d68731438512039a241a1bc18e15e686b24ba249285c4b612f85cd282ca0a2fa8a157f2c6967f256ef26096eda19c2e61b38671a18cd163678deda17cd1a13d685b3688deda15ccae37b68532e8874da13c20a29e684b032813da10e8427816847348a06716fa7557b2e0667b285426c76843733839a69e61c78718851a0fc5c237e47431d08bb1a0ec5c637e68373288cbe37b6833380a345a0bce5e854682b2ada61991ec22291e682715787f9a08cd2213d681f36f85e1a06c24a93b681724d8aa9a04c926892680f30da3a9a02c4de17868072ad98299e1c9269e16803034814583fcad6231a0fe31c67ff344a7fb9a7a57e37b67f73b5a1361fe67f312d86ed9fbcc3697067eb88ca5c1962ce0e9624fcb081887a3f2844d81fe0a274e8b3e81f5dfb77e87b676a67e77a785827e667e322e8b262ec67df07381da015637b2f683268de42f319382f19f6dbf62cf9b6d0bcc36e0bc67d77a4859a80667d32e68baa0fc67cf0dd80ed9bec4c212e87518cacb9e8ca522726b89a247ccd0a8764c432c78c423cb51eb47a91f2015411f46e91b2015411b04680020475223488922601564032c0a401953cc4295366cb12ea6f9945c35e94565472efa54541ccbbe41c4df73688df59a8caca9a8664f022a64d888c53e9b2468f1a3a221854cc3285464d7225a4d526fc8b226f6783347a7819b0c0ce9b0666f05da66d9f2c08e13a67c70608569911c38a911643f2f0a43d134c4a613450b701d90b59f0ccbe32c8e1a3958f058e0cbba30ca381958c6ea95867bf194a1d1975caa62a8893697567bb31b8aea432910a38f624b2c8a249901cabe2468a75061cc2a061a4059edc42211e67b303f82699ebc48e0dc83fa6d1a2bd9eacb2622ea7a72f98bb18c7ddce2299dc97a0de828c785361509e6d9e8cb069e660870ee8bb17dcc8c68215e836d59f721499ef96e9dba67a0679f131859a6f447df1f78c299e6c8b622e813a2f889a16aadaaa6bb9e9a1499f259e5cbd62d967932f98b2622ea78f0de8bb10d4c352111678b0e2875537dc5ae37d457705d85759e1c2222748a9d8d1cae68d167832d7890d9dfcdd238d677b31ea13a1124bef2fb8bfa89562070278d168816777007802209364c73518d0e931675f9d785719dcc6d61fd676f15a856e008a75d9dac4c212f87fd94fc17694f4dbb36e8cd19d9c29e497676343e88a9992c09a992675f32784f19d6cd0e9d5c09a13c67530a6849d9d3cd46144674b391863d9d1c0729c967433518736144673f343a73b02384f19cdc1129cccf4a3f4672f26581459cac072056a7279bf84d99c8c776837671f034851d40ccd4e144485f21781b63d890319c6c0de143671703485159c4c0d2143670f034a70b3518515042c25602d81099c1c436) (packedGroup 6 0x22862970dba29562dc89262d6b53956a126ad3cbd624347971e58d7da22c41e11e64bf020a4be2345ce373886c2a225eab1af9ea9ad2c69a7b46b4704a8136a09c05688da825ad0c48e8eb6b3f334a1123a083e71948e590f1c3e60f18bb1ac1eb06a1c53af4d793adacecade31e6b376d287f2022834dacccc9a3518e9a3af651b246a519a75c416a7563eb0d383f54f1e3ea334535f4d793c5acbd0d64158fbdacac50241090161c56b271e9a1454d7c83e4d76b232f18aea38f9112869a97daa6c37604aa101a6dcefe66c686307581e6015661b2ada61aaa690bd873c80ea6d4dbb2c98b2a3048c1636e548b5229cc21ab9cd5522c6aa1b09e094efccf6873537ba188f054cbd32e4de810603e93bd4cbd32e5226b1f2608901873cb3e899a1ce39e4f232cf8f228996b1b0ab81f5ac5d9422ec6b071ce87917aeccae35f50b316690b176bc7b21ef9dad74bc1626f4cd8a1565b9f146851e3c7c0e62ec46c700c802205144a712986ba1af869274b44a712986961b09eb9129dcde1a69cf1069c25a6e141a3203883e5ba419f6f485a21639b9d006c6c62cf84a633d88ae06884da067801a3c7906e3e2a1fe06c8319067c19e069ab060c641a32cf88ae3f08fce3f48f0a3e2a29e0c681a287f463b39186399ccc06a9cc8111135cce61356b1314884d5ac3c38a3c18c2612243a71dc83a5a5ac21a0da844d8accbce8ac65c7032a5c58fec41a11e61f30dd848e089847939dc13a2f88c5a2378a6e2c1a96a26883263d581d28fe43170b68b3e391831687c8e75ac2c316ac1e9fa23643130b68311ac0c6de82d6aff2f78b15abec0360108241a98c022a98442f0b8842dabdcc3230d8c3e57563e3101a3e231e6a63060aa61abcc40693e67339cc84d1abbcc523159869abae8729f3677b101a779ab9eaa2aaae6460994f4faaa9d55046cce2253811a3d388d1ab8e85e17684e9ab7c08eab6cd0e13d6ad72cb8b220d3687b1baa879ab4c0b601782560444cdb3368d362548e2a35b6acf0f7813dab2c18215e6ab30088241aabeab2aab68af22684223b5a8adab1cb7e2e3895d9a3c4223b5a1ee90487f997ee5fa9a383861224b6b2f68b6983dcbd283d604b10d83197b4ded27ae86a68125ed31a086927b46ac31408615aafc06e10d81b5aaec6e6a086ab705681bdaacc59a1659bedaabde9e1689ba1aaaddda14f9dc9aa9cdb215b51332be9131903e0ee080a40daa8cc362b88c79aa7d10244490868698c7a31f8bea2dd8a75aa6cc6630da491aa5c2e20cf6a932c88b2a3a667b32bca7b1976caee9ec4fbf21c88a929fcace97690be3ef8a7d74cc252a8298022bc983d738dd321af9ce19ebc7a68c1e306106a7adaa3cda226c6a8b30fa3a9a79c38e1d369c3105886e112686f0dea86d8c0c1028c0686f1e8a6f9a18cd7a35da201988c44e1128b7ea7065db421824aa79658b3eea6224238b762a04a7f31e8c7e2fa8a7d90bcc3a31e619b86690be90b48f33a28bd623c65572aea589953cbba9556263289a861896cbbe9534db736da86d1cfc73e1f4a25a89885798a3cbce8a34b4b3128b49449c58a4494d8f0dfa5d922cc8b23635677a559675aa1cfea2d86a8330e90d1a9cceea6be6a4f1b68e523a6684f30e8bca431a22a430911e3bcaa4e1b0a335903c266065a40d90bc20a2b3aa7231f8bf22fa8b76112a42ea136a7f060a8f929fcb7e29f4fbf2fc8c7929fc20a3ef8a7d912c20a2b3aa7231e886242f8f060929086380a449a9ecace8666a772bba691a9ccace31ea19a42f661f35d892a267510f2b3820a2f190d224690be98790864436a6f3488e99a9ac75e3af6a67359a7b9a98c5daa1785cda97e4ee5afe13a31e537b4de80fe5af6a5b88c83a1a95cd123a66a53196874da93c6ae3bc6a4b2cb8b2a19c6a472eeaa3da87c21aa876a3739790913e4cf9288a824a431aa3529ee45e29e6a4324c8a9da05c9c2a056a3f2b2821a383a62211356ab08696a9a6fe9bea669805a6fcaeaa6f6a2b03eaa29a8ecaf69306a379708bf28e76a332f5a1e1a8bc1064506a2b1dd83ad866d086092820a113844a2e3a199a89c35a1136a232f2a8e99e1cb029e16a1f21e844da86c0f209a6a172728191a84cdbe2b28e35943cb269436a0f2bd8c7da82ea0a4e98af66016a0b2bb8aea4ed67f3130a7f1a81c12a8416a032bfa9ff2708aa1a7ecf8a41969f72cb8b2a19e69f3383a02da7bc8f62d969eb0808e02245a469a78ce0238d644ba788ace91269e7082a9e5903c9c22bea9ce2998e0290369e7912a9e32e38a81a77c2069ec69db1ed9f91a75c88689564e3105a4e1a74c10225769cf2708afa92569cb2708e168a6661f3ee824a42390be9878a79a06e81a42f69c711286123fe8fb98a6ccd2844a299a70cbf231c66233ee824a42390be98864e3081a4e18ece3b231c699b2baa9996d0db427b985267d760f330fa0f29b569bf2b297f98a5cbaa0dda295a6ec0a626868072b7a805a4ee93a42f69b72078a0d)))) (q (q (q (packedGroup 6 0x839c2d443d1c246391e2b07a79e4438bdeb029dbd48fce02218a49d443cbca2b38c7242f824a00b80520d0849600f814248f835a933910e10191d548fd236465923e03f9a49456ec16478915a2b389422c4ac164ae915a478804a00f8242980a3fd692c302692518f46391c3b0591c24ab883e4b26357359a355463d2e24639196491883e48c679f22d802e0148bd6316a1b69f893159e5c8a694b5317316a795463ec1e478a602927a8be218821ab138aca9e78abe8cf93169e8918db13c02e014804a00fa77a31e91d204790be092a96db12c77294b6c472138a0d942c35a101a509b10c0fa09a6c3f090a2f5b0ecace2b291658b0c48e0dca2c1b0dcbe29e36c33086a4e5946ce0e9466b0f227ab0db0bc38a1288485b0ac20e09a60ff2eea0fdb09ce922d85def76b9ded9e7caca4845ed342fa829067e79e0675eab7b49eaa1ab9ed1b05ec16b09647791da4a9b07ec1e4808c564c86c1f30eac1db09d30a20991d1b08d0be90b6c1f30f9219b06e79a4756c17204880e48667e33a4833d4c7cbd69f851e3478931d5b6cbd65b652e3980a1ed478d2e220f91e1b04c3729ea6c0f3a49265b02e602a2f52672f69265b00ccb600f8515ac6c38a9f86b0b3058bb18e6cbc68e66647991a5d907dc2aa07d4cdf337894e8996a4f348aa4daacc5a69ce6a2b02884f1a28c34e966c01eaac62db0cda2d919bc66e13d5dc39f086715c7c7723ef571b11e8c2287957174128fbd5bac35e5ba57132b99dc15bac0fe2f387725b8e8a20eb561726b89a62398f5554bc5227fb41a3068971950dcc2229641a354b81a250d96e2585a33e21e8a0d5b8d7165ba971296696e15c5d52e2038a0d5c4d71a0689436283877254b970facba25d5b6ce922db41a30688a0d4e1c65e1d341a35c681a254b938620396e9499c3362db41a328381a254b5263081a3e5068ea2a5c6952e30f81a242fa0c28ea8c7a5c58bc60cd970e29b97122b7971d068d266498aba258581a254b824a834a30a5b8538754b9386ac6a3ae5858206101887a112824a20b90beac296d9ac6c49e0dc889a9a3a2f1ac2e0c2aa897165c4ab030cdabb5a8ac82e5b641a3068952d981c32e91b659b498a1418ecd52e8e2c812543628b061a49d84fcbce8a244530d6820684f845113ee60613e5dc3101820677063532cba5998adce52ac061c3764853e75361878ad9de984fe13e9ec5f1730f84068ec5dc306ba18576fc03e01483929f84ac703f891a0838ac609aa3522a05dbb222a96976ccb7e31c5d7b2c18a65754c1068e25b837c287be7c556c32f2a515448cbca445c35ea8a4f972b8a4c13cfcf960ea4e6f88c83a5375ca3a5bb43172cf8cee0b68316375ab0918ec7ae19e400b1639dbe36f857e75496c2250ac0a76c800a76a9b820269da2b0084ea1b89cb5002cdbe76f9d525b08942b029db233bac0e770857e6e0809a9d686ae3ba84f213a9dba7688c9ab009cb61b59da63918e6e44591228708fa68a78f3e75eab1a234800a01a863a69887029c76b1b36fac0a76c857e6e09da227789f2ac69db5b00c07eb006c0f15f8d2213c809a6e0626701fa265b02ddbe754abfb15fa1655b0ddbe7548dbe15f96c276ea75a6e056c3afe9a6276f9d5215fa16676c894eb0280a295884ea77086e276a8eea15196c1b02ebfa6989dbe754857e8599db2253806a7688dbe72dac026e06c0702e8d3614d8505b00e16676c8cee026a84613a9dc219f8b3e89990668728eea39e6bfb7689dbe754857e0238dbe6e0829eafe69fb87f807e2cfa9f976fcdbe76f6bfb1b181e99d2c2da9d241ff05b81fd6e0ebfa6e0858e6e55e272cf9e2576fc59a1609dbdaffc57e37e6bfb168858a76f6bf715f81f5a7ee9fa0c761f72cf807e0b68e461a8a1f5929c4069296bf38598b6dafbdd7e75585266996beb0378241af9e7c219d6be39118c2690d6bdf128849e0dca2f1837c8761dca0ddaf6e36a2ec6bd72468ac62a06987a6188a9af4d9ae66a870a65d6bcf671abcb3ba99cdaf1c3022d16bc32498b02aefcbde26864171f9a4152d2c3022f08b49aeecbd686d6bb73a4aa31aeccc4a0c084399bac69a9ba6baf8bea1ddaeac2f6ae9cbe61e983f5ae8cbe69eb6b9f3a48b69aaae55a35f57b32af9dd55e5eaaa31e55775ec979620f9575929c87a92968a388aa8a1ae6cb7ea3a6b97105a255ae4cbde44d6a970dba145a3ceb8e3088c0e2c18a6ea4a8e760b8aa96074a8f28be6b8f3088c0e2c188e60778a5dae2cbde26b687b348a879ae1c6d68686b8313084ba1d25f671088ed622687f9322cc8a1415c977ee85ea7d95c8f7239e6214d9b41723c4c61509b41690dc96690894e7235fa77e9894e6b46b7f40c8f05adecc5a2378a59addce0e1856b730db8322ac9638f8e3a3a9a45c406a456b6f2728241adae5760716b6713084be2006b632ca86753cdc20e3cd6b5f6e18256699562b21e887221a9629ad6e17207156f70dd96f59c9c59e33ca725a4dcc9aa4d6b570de8372) (packedGroup 6 0x1e2cd963864013000997213599a29bc989a14e806635386a61318c1a3058b2a2cb8e1a3bf8d9666387fa9a388a61328fce408a48e283867a17787021e283960e680119afc29618944d71a9800265c84d66668d469c58516189861a626801e02c825215f806614e84ca3f48f4a64c81120af82a6250999601e894a66444d764c862634c853e0ac82be1358e26665664b0af9931135c6a662680661358fd640f8ce635a648f66388a61d78baa661874e1ec87065dc63db250894e25499929239995544d99e3878d693f1cb9a3af4c83025aad51a1c62666040030009932660a4d263c86061a1407b3048b2230080791a1cefe668450709598f264ca4d2660407b5448905004e64a64140030008cfa33999a63a79999000c0023f78fc61d78baa13f87561a1ab12016806601e989a641a6be64c40031d78baa13f87561a1998e1c485222c880123e98fc2000a3da141999a320ab120208066664a67e62640031488b2200080baac484d66268cfe322d99a99f99911a1c67e1a1aa4a661401366387121d78baa13f87561488c1a3058b2a2cb86a61fe867a66187b218c86360048c899d2e2b63af67270218b262cb816ea4866bf2c88b2e0f383419a3c59a160999d992cb222cb9095980d90a0e6989d976cc5a2995bc797685a21639bc5976dbee1629f99934c28e11a849d67fc9fe67f64cf27e9a017aad80a231983973ceb4a7aa5ce373886aa1a986ae73c64bb3cc8de192ccc8615647e3250a4b11f7c7e21f764a3017826204464870b9834191de7da6f86473108a4d1919c20297663ff25388d58f8c16e09f8a8eafa53bf01f93bd006c07a00663cf01ca7258acc89a9a3604b01ba049046c06a04662af05baa61899cc3e8f844d302084d1042c05e04251632ee916187dccf687d4f9730d8f95886cbc2af1619b0acaacd83fcc3683f613f16da2191a8c6a29d260e7365a1b97b4c27291950b31ae90b17b1ccf68995e5f30faaed76fc08eaae5c9f16fa75970bc5ca99249db06389d923ccc5a23c5b378568cae26c5a533b5a8b5692ce12a72450bae0850954bced6a52535f10aa7f54c8cbc6a5f531f2f2a3354c6cc5aa4a530f38ea66693f52e330fa4754aecae2ab952b73da8f7609290ca98852b3021a4a14a3ceda91c528b02181760a881e94a1cd8a058905e8a7906e86090f63d9855a378882607144d333fa4ba134525702886e213a52477b18536797524323a88e6317523f316a9ed48edf227a5852a8094f2333d8f2148dd2368399f1a48dd2366b785367fb523714c852e6bb522b48d922a7a285327a652377959f1a14f9f2548ac52a54b522330a8baa11f521f12f8022012818284251e378c89fe78751c333ca6bd463dde27778e1e776518b2f881360fb517f6ec9bf21819b6545edf2a810860672051773ba9e4d24fc94224f516b30fa779459c21aa354b6786d86ea2d94b731b586da2dc51630c0a3cd456ebde96c51570869c9d112c406112420b082910f44392f1453c00a777510f4c8883e480420b443820932dcbca5c79b3698544972ad8c362de8b8a31ca45e4e0420b082849632d914e478931a2b2ac164ad8e0e980821aa2fa49e4a28862456514f125820a4539155456e58aa5a51574788ab630d8cb6b0592ba4be8c7a42f824a980a8be086a96e55d515304ea105453d1e22ad8c3632da93a31e4cb749091e23838cb6478923a49091522ad88b622ea972aa7923638b8bde3569dbe04e89a932dccc232dac1648a8e1aa2f50a314f9a8908fcbc692190867b4420b125914e2c3803e012823e47890a22b3ac163308ca637b820a3b5820e7269156490931a30da449455cace454a19a48f8a7d454d23a3739245082cca63308dee4ad92ca48a92ba0828dce726514f125ac1622d802e22e803e2c392e245692b22f789a2b04813d451cbde26a50a345991e24588ab63308ca62c3916a37b8dce78c849eb0484a1125c496463916a46390a245391e230e915e086887a452ac3a9de50a3470918e457ac124518bca45a88b6a3a90c2431a0fa88a90a2455835e0e987720bd93164eba2ae45250a30e2931e4d798b690f9151125d18e125ac12127803e463804ab04823e478802e0148cb6083a7921479c369ea83564289222140921d428d1e20838ace428802e014804a00fac1e8f8811d428cace222a199125d0a2125910f4b891c1125d1e22b3a79e462a4fe42f824a00b80520d09172470918e012803e08f9176125820aa9e840670b8862933830e0d5836a45e98ae45f50a3495918e00f91c2443804ab0f8bca4788aceb078c72435a326431a22a42f802e014a79e0d0918e00f81423198b124a1835e4c38b1e4a391d624680fe8ac90a21c39b014c3d30e03fac294a3c35e431a22a0c0a13e0e992d14a1c02e014804a00f9286047928e03f83026945257495918e12852574438bdeac68bca4788ace463802e014804a00fac1e9e78c720d090c688a9a4a495811e448919d495c3024a391224955a4b012803e09091e2)) (q (packedGroup 6 0x641cb2ead858f31ab86aa4244f5f3d799fe68358d31e683f5626c46a0a4849d613c7ae84b575b342ab1d5ccd91e6878b3e680570b3ba9a19544cc122c88c02519a18a2608a65509c72e40c532f3d8901146dc07201b98fd408cb222e98b9aa65a8ba02489ad3d7c9f69334f4b6838eea6844d6f1b28b2535accfa1364d3711a849934bcf860c44c8b00099811c1c7061eca1c612c4b271b68ebd217cb222cb83411a1c4360e693d518ac282a12450758184eb2049595131cb222e98b9a26a89ae28e94650c5cb222cba98d000c0026598c1a3058b2a2cb84c60c586ca19d86720d2c72a1fe431713180026598316170999e16f98d20d2989a3068c163048b2230099861ff84ea1b886e664199a610d8eea566a1f61ec9992663946686285062998b064da44eb00099660c5998613a8c1630687fe170999e16f98d23048c0286f999229a89fe5cc97423008c1286f8a6a203954113ac00265986961a69906a1e99a5131c0026598316170999e16f98d20d2989a3068c163048c0266284c666986ae3ba84ea5a1862a1b599861ff969e1ec998e141937e64c82be6658a6627e96c518ac4ea00099660c585c266784c66698eea16f98d29c1990513ac0026598316170999e13199a63ba998a1ab834a62685be634805e15f84b62ea852e1519972666906a3518d0e63c8dba095815a9d3851600784f63bf998e1d388a61b5885e10d9905131d98a0d2989a00099660c585be634805e15f8baa2e6a87a64183f61aa84360e693de4f586da14b85466619972666831241a8f8a63c8f5e09584c50c5c34a62680026598baa2e683169589906a11a63e63486e610d998a0fd839a1a193d50c5d9a60c5800265980a22e6925613c8d0e3af431700099663068c162c899062c9998a85999922cf8316666a75a89f98d21b299861ff843687d958e20895210c5d90600099662c9998a85999922cf834a62680622c88ba62ea8b9a356894e26a970a32283960fb862a634809a70b84ea667867e1b28316661462b2c8970a3048c020658d2e6138a5e0af862934bc1b25704c8b2e98b9a0d28d5a26a989a664894e3048b22300932e64c82a60af98d26658a5e27d984d2c9c34a6418baa2e6875e0fd834a626839a00099662c8a1666648b3e509868714b854665ca4c6666434b00099662e6834a34b86860d280ca0009966023828604f8b269f4a4d2663990612da726634998a3068c162ea87fa10d8c8aa0886da661874e1c187b25564c8b1a1834a0328002659808e0a1813e2c9a7d2934998e66288a664184b69c998d210d85c266799a63ba95b52c9c686032828699399311a1c34a00099662e68c8aa1e86869cf8ebd1a1c0026598c8aa1e99a60d2998a02384b63068c122c98b222cb8c0216f85c2064999e01586ae3ba80d21a1997266798d266280026598c122ea8c026648a6a27f975a1b58752661870a5e84c8b63c834a6628002659808e12d8c1a3048b262c88b2e2ea990634d857e16f85c26348192667815a01b843601580b2034997212a8c8aa0886da1d499861c282da53791b63c585323d6999a071a67e27f9991322d99e2c899a63ba950257e85322cf8c8934dc34a00099662e68d2f9cea73e336cd223af434b00099660238c1a3058b22aae99a60d29906336a73a9f2a16634686ca664999e66187fe2cf8eea87d97ea20781a1336c002659834a641808eaae99a63048b2230085be17098d26678eea10d95fa2cf99921a1d4668628986299434b0238b222cb86e20f58349045c092a65400366086860458001131c15aaaf41170ac9931042c9420534003000998a3ac989a019999a33985429368fd23f58f4a40f9512094811625089528f680fe66598d2042a68e63c999e1318d6a34b8d368569971131ce1e2c48a8e6684117666989a01985429368fd640f8ce6131999604599a234c8d71131d5126268066150a4da3f5903e3399982408826209798d263c85c66678e2a3368d6e65c8d2e85641176669512094989a01985429368fd23d284c663c80b604599320e584a1131d99a5448252626854240884c62e98b9a2a3a5962c4a76626a8a3617755136268066150a4da3f5903e3f48f4a3d88ce6660902215fa77a6659512668a64a04480b602e98f22e49971992d89a250a3da634a64a27781be05698f2948c296948664b250a64a2c5551362680666608ce6150a4da3f48f4a3f5903e9de999634ca7a29a395119e8e77a665811202da6be63c677b254811202d80ba63c99728568b9234b99a23898d6d9d9d02215f89de28e84d2664668f2c88942253999228da8b9936d02215f8002662a0b233e8ce66698eaa666401334f80118f6cb228f6648f2c98b2e12e80d20158c1a304a76604f828606463f31cda711408c61a66040030009981004cb2a2c98d0293640030048c122e980022299932663a4d22a784d70af8625000c00265c84d66688d4e12e875e2ca8b262e690223658cd2340a3f1408cba63048012131a68e28385de9968625) (packedGroup 6 0x81a9b26086a0750fa25e42f824aa72a9efa33a9e720f9669a72d83a2129749a6ccc764eb543f51e883e52551e750f9726479a96b5fa958e20f97c1479d5d6479a35f5ea956e20f978d479d1e657e95aa8cdcbcaa3a970f43590565c756d7074a35d479d6d620f91e622684223b5a5fa60d8ed64ba92e689790c688a90be3fd84220d78bca5ab877644885020eb93ae03c81065ffa1ee2c18e025c3861a07887fa154855e16b860e2988202239a36a8bc570f2f79f1a7c88eb22b2a2d660856d760e91ef1dc970d479c35e2f2867ea5a91e647b95fa56a94c6a3a877221d8f9242fa3360eba25609280621038412a5b831a02d96d5a5ae25e42f824aa5aa3a220f964da5fcbae8bc697328e85e1a5ae3a259a572752593fa20f947950fd43e55295fa20c95a950fd43ea5a97aa2129725a5ae25e431a22a5b098675d9883e5d2581396b90bd50fd3fa525884a50f55d75759866604694b2b282fe747628b2268ed61088bae2e9a28a8bc586720f9865a4ec13a91c692fa94ab35a4ac52a6ac63572f381068d552c3a4891bf46f92c220f92a9a48e922485880e4c0692320488264725a1364ca921663c09aab6596720c996564cd9326639555510d44220f93dd0c2da120c293e9a48d72e5d5882654e66932b5a691a39c83e06868d72f2a38da2ecc0e1ff68b77e485827a568a31609f8d6dbdb6e688839a6f667f73018c0e06467e77e5858a6fa67e36f8858a7e367db755858276867d322e88be2a6820979de7d27a7858e79d67d3166a7e59e8d4ca08695e5889c64e889654b95284f1429d0a65175f0b1609f097f2c02a01383429fc5d1b0bf9761745dfca7459d197f2dfca745c6aa1a09d15821ccce015866239643db0f6aad6821677b00d801e0d367672b688c62826707062847913ec4fa86d668f0d6a6ad98bc02298b663f022833d870cbaa1d35e031b9a63d697da5e8709d81697da5e780852275a5a5f14a85327575a5b696852a69752e30d68bca4b865032bda4f582ecaf6940a0b9734dcce7348e1e7326197215a1966f461872f9a87177dc5521845daf76b874977ad13aa2f864276bcd4e76b5d5baf88b921215cc32bd8e3d72fe2429c5548b72f948a9928a02993548b5229cbf730868272f86a61ab9d5aa1e9df5730ddea86186961a69cc2a1e9e0972fddea1aa9cbd993e64e75786ba730664f1a986aa72c664b99286be1ab9d5d992de0a1a99d7577bcc2230385bea4b5daf144a9e6145548b76b948a85a80266255daf028a87632884f5769ddee76b87b676966470ddaa05936cc5aaee64cf7fb853a7a664c7ae9829a85164a3209883e5a641133038c0a1cd811191ccbe28b56433abea8a18fbcc2230381de2bf822e29780920b156df2b796dd76cc3ea0dc849d3dacf6a3dd824a4329db2110506333b988e4188de1662ce22777595b0d1a4861bc594358a994221f888a58e5943a6c962d15bc56e4d785715c5c7720e9a22a5c558bb226a471625c6daa08588f33b8076234565f0608241217da660979c39044c72e20040032eca3ee597828e2ec829609e82860448002029807a26b885e46dceb20fe40030a5827a3048c0229980023d0c5c285940030a38c0209e82963048a669ad8c8a2778286094800241a8f4246d8162653992a161998a489cce6150a0b13d0d1b6058989662398ba16181be3d6a15e1aea901000c28e0a1989246d828e300827a0a58c12299a6b632281622778252650922601e894264b80ba0a38296094994a64a80021498f41489d1b69ad8c8a05889de00a801264b80ba652992a000994e14989523d0c1be3d0a4a1044d65e0a38bb20a5827a0a1922600a811265289fa655a6b64088c8a41a8012650d92e17b9959615d3fe2b794014fdd91e27e9919167d40238393f5044c28e2ec965e2c89466044800364a858616780029ad9955044c28e09e82960a19226029805a09481123d681ca10d98f9044c28e09e82960a192260168b2251982528578f4662498562408c9a8568111615cb2251989ae41a811364b811264a52272c8922601e411302e8526044a0b22508cd62405853007a1d9597c28e0a58bb26528bb28fb827a0a58c123008a5e0a189a20a38c12624994625289f661597f6614984a2a6822e597887a3bf99418fbc27a0a398c9195c65639663db316a2e587dcbd62ec61f331696f9478d1e26e361c7007a431668cafe2a6598b95d81bd65cd9a2662882665c5a1b373983d684c30e0bf9479584e1f2584597365c8ed65cb998a21299a366299723b599a2206957d67fcaeaa8b59a7ad48d7d3cec1063ce59a365c95390c2c30a56a4883105888140bd02e3bc599f08395ed662d98a65c95b5666cbc62ba9f15662d98a65c8ed6665c8165f3531b4c6ab7a2d881e28fb599355d8af64e650d399190d1662d9725d550d330f90d165cd97266295563b5998f2039739662ced664c997320c9971661c0a2ab6598321e886a58f59733b599653e8c7a23e85967201a8e564cc83e2049535))) (q (q (packedGroup 6 0xc084a22cc8ed6226a1ee49ca0ce96c973a0d5ab7a2a391320f98346731abba43f938a1dc95754e2d0fe2bd87721df938944cc30220f985e43f8772229999278343e787b8a8e2eb8ba20f9802e22da84a26843e71088ed62eaa2e6270a1ee3848e162e8889aad9a60e85892420f9ab1244c585f5eb93ca61788725ba6b7b226a0ce0e1a5b25979f6593cd7eeb0f977d5c5ccbe386540b35d8e19152d40a152971693c8bba312a3aaa84d0d6415883e5158872a33e34e50b650f08baa0193cd40a5c5abe95cec42283384822ea81855c5c54a2f083025ce97168e3e25e431a22a20383a65dec83e5df57170c08bc220397165de573b0c08bc21528c4a2cca1ee380973a897916243090c64328e5e83ea22a442a21a0e988c255d883e93c8c5e5e8a28a91f979e2f7ab7a35689aa3af80f21d7a38d93cc83e312a25e430a0fa88688c20c08bc2431a22a0e990ca442a1ee380889a93ca2f2833822e09d82925e9aa1229864f389790ca44291623978ba20d58bae94b8c761d797a63af8aca93c4c7708b8c755cec3022f0854a20f97165eb52cb3598e39152d2ca152ac394b2c54a62d9441152cb320c092ca175ab1e203883e152882e5ce454b20f9162312a25e430a0fa8868cf620390c688a8fe23978302227838a19f879e1d584fe5a787860e7883601a810623497d68a78fae3f48d5a13685498d5ce1a3658a615fccac28d5567f203883e5f845d7227838aa5998b61088ed68bca0ce87ba1420d1827608b828e089821e0a4820a54b865a015990a06193f6386a12236585d602a8a614fdcd4a3538bb23ad8755061cc5e06152cb0c08b322778c5e4fd92ca503c80e20f97f14b2c9de0c0889e0e2a9662ccab1e89791622b790ca397a382442880e20f92caa29882e5ce879e3eb8d5a59f93794fdc9de227838aa5998b61088ed68bca0ce87ba1420d1a50e09d82260a0821e0a481862cb98c64fd80569fe8d968a1902213980ad502eb8e502aaeeafa8bbaaa290be092a0d220f9455502eb8ea33941a212940aaf7940d527c83e52768cfa33ac3b20f946b2039469a33ebea2eeaa8a42f824aa336beb20f9499ae3eb8eafaac39b0fc35eb126c3b0c08bc258ca25eb05d0c688a83a620f9635b02ce0e90156330c08bc25c59631afaeb8eafa9625588d6722129621589c82e20f9625587d66e212961dafaeb8e203aae6af7c79eae06b8f9e5abbaae3a0ddaf5c83e61f60df837abc720f97adaeec82e20f9769ae3c79eac7ab832259de99e5c35a9e5a33dadecade38e6b632b78e35503c80e5036b4b20f880e58f6b1f203883e5fb6b1335ea4b5a33e8ce21ea0d292a835620f945622598ae510c82e5106aef20f9419ab9c83e58f690f315a90dab3e4ae08d8055a9ece0e083abd55fac80e5fa6a630809159a97c22603b6a532269159a83e95a78d6a07ae3a235a2ccbe204ea8b1a7bcd5aa4e5f571409f554aec2024ae57132229711a79ccba3318e19a72c1ae4ae69b33078c221fd694b2b78dcea3bc60a38d4f372468f35a02caf6a9751e704ea8ed185d1e618565372278372a59848e94d848608b8209479c80e479674b2f987a23af83f69c3875594dc89e123a3be04b87f1942cc3e94d613b213983977dcc0a3078a5d61ccafe29856cb04e8d7d479c82660e461747986165b2586710f887a081849e4ad826a03c87f15b2d58e5b295aa57ea30aa5256cb55b95aa21c95f65b293ae2bd9866531837257ea42e42f8ff6226a2f292782023809df67d958672bda4ee09290be90b95f95b2d56e56a8872ad094c60da94f6140876e8d3904243e90168c552e793ba13aa8346171859871223c21a885461747996ca18547cf079a809185d2e618598668bb46171e8a86e0de870230f964e60d983a49ca2f6224848e08087564eb84fe2bda8be850a42e5e58e0215f90be432819a3fd910a185860e38d888e1f39bd1619d8b6a7952e761992e694293ae30f883e5ea966a61e8872226a1ee7d9a5364568e0215490be0808ff6184650bad0a9e54b9c7a62f992e64ba964e60d983aae8837222693ae927915a2bd8e02080a42e43590ca8c9910a09a8e3a03c8d5a62ea74aae9647321c85021dba34e4109052405a1a68c5a3a95b2d1e65b295d5336cd0e33656cb619a30a5b25823a1e8ebd5b2d866608887a20f840630f90e65eaa34e5b2582330f92e64ba978e8e8983609290be31e8c6e2bd8aca5ff93ae608813a91ca9ce34f8d7a384ab3d8fac5169c5801e8fa62ef20ba509619e2ee619695f038824d8bbc82e212983989eccd237aa27950fc1e6a5751e7479943e56395aa57ea2ee62da94b20c95498bbd3fa56395aa57e94c6a2f88968bb954a76bc6421e79dad8bbcbcaa3a90d6415877ea54543f50f98735f097eb20f97e950fd43e479a2ee49ca2f662d84a20a3822e0a48346a7298b620f976661ea94a61c650b20f97658bbd1e650f95d6a81879e8bba25e42f824aa7b62ef89790be09286422f2964e225835a8f9a2ee080a50a) (packedGroup 6 0x4a8cbd6aed82f67468b220e287924a85d1bac78bca8e3549303d861620397e5369e1aa37c45d710889de03d889a3b5a1eead9a0de08285d65248b222f58c5a8328da68708e1a3528bb20e1a36a48fa2fa51054931859491175c9de03d88361758bd620f8fe9175e1c2226a0de08284223b5ab6687b89de175883e7d998ba848a7c23528fea2c88bb20e1837e8da86728be923d3fac61661d45d7226a0de08284223b5ab6687b89de935838a54b865a1758b22316a5ee4fd8fe9175c61674685d5870c1e208789ca157909d837c22ea5f8c75832ced61088b223168c2a93a9f65319cc66924560f58386f17d1c642852874aa14a1c2158a2429b25f3f0cb84de1bb5deb1e4875559bc83e59b598366c8bb14c4c37292baace4c48055619cc1a122585f1db85027cf483720da8e55f5d16294b8e5ea9a57a7181a30d5dbc37a9d2573b1899dcd5c5c5521f4aa6218456d31e487515b2c32e13786fd58fc38a11f53134c496f558ad3722988a66238a425588cae62ef810235988c6990a35a258560f8cc86ed514e29238f542b1e8837a62ba92d4e4d61e5b4537f415960d4dccdea9b752c7a7b8e3d4a8c38a22790fe1b38759223cac2223529f21e9dcd4a6c2b20a1a5b1456c22e974a1e543fc89e9e24803226842220050d375f9dda14d9a65433e0e29b6a705381ca222908c2932ec5d266385d9152c912aab417b0d781790f9d4521db9429084ccb25c540f70f980f6084854a32e940e381849e2cc929a434957532ec0f60f982121528e0632e940d381d29e5038bba312889a87b915a62d8e0208095768ea90be3fd90fe7d9454b08480f60f990ce127854a2cc8e066d2ab360b98fa222592494a6eb36225865a3e8454b4a8854a2bd880e20f929a619963d4a8cbba312a3aa42f824a8c292a24b1883e92996354b1cbba312a3aa42f824a435905620f960d4a8d622834883e4dc50cf08480f60f992a24928bba312a3aa432910a2f9889a87b915a38082024df8af638e979635692c620b883e10d972a42487a243352c70dc92c54dfc82e20f93914a5d2963af52c787b889a1c092c662e52a30f9821203d8be61e9937e58a880e20f977e22783724a8562b312880e20fa4725a752a34a887554dfc7a60dc8bba312a3aa432910a435a3264158be6226a1ee4568e02080937e2bd8e3a09a8d5a03c8ebe4a5aba54dfd8b64df962320f93994dfc83e4df961f1db8fbd084c212aee504f1848ffa41352c7a928bb22a5aafa770421303d83e64b182121e9abc61278626772876e20f96cd084c2124b1e30aac752a34a8a436ac38c164afe24285652a322783723538b92145848a03a8c1a9e34213084ab1d3c2c0f2ae94213af1889a456820287b8e0220f9f6615488721848ff6410a34e5b340f703d82123c2929f20b925b20f976d434d62221eaaf13c2c3e6503ab4232ee30a55d8bba312a3aa42f824a83490d1084ebd603dc3e649680f632e924a2ee8c4a8ea90be09282522f987a6203929a0de883620f99824af963e4b18406112844608482160d88f0a0bd84366d283f693191520ad82b25f58aea6f94f0b2ee8c4a8ea90ca44290c283e8faa4248b469b58e5e33d80763af8f0a3568f5241781be832a44d4a6d62a20f961d32ec0f6b048cba49252970bdaa35492c82e6844cbb1238be61e9a3069168caa32e84ba12d96ca697880e49240f7ad08be62cc80f638187a20de88963e88756196865eacca3e9381cbba312a3aa42f824a381883e20b9729381e0d258940f7ad08bba312a3aa4359056431a39242f824a2f987a68c280f63978e8e3a090920bd883e10ca7f2583969658d92a2459887a5e9844a111a4b6080835683a83f65e780f22ba8d66ab140f78c287a6ad08bba312a3aa432910a4359056431a39242f824a2f98ebe9ef8d5a20d883e583969658d92964a78406459887a5e9844a111820208482162e383624a6a0ea5e78aea9eeaac62558e3a03d88ca2318e063c590ee378529b4a8929a3568e0292d8e3a35e8aea5e7560f21ca0d28d3960d4c4cc1a11e525baee83e6496880e20f97ee59ba30a5eba9164a4c76e5b3525b1e98be6b04a5368c1a2c232a8cba12e9292496931235f876e1408d667d156331e98be6123ac128c1a2c232a8cba12e84b64968d7e697561f58faaf25df53a30c3a59d152c80e20f93a10f9c54a0f9961eafa8bba312a3aa42f824a58ca4a6abb563320f9331587c3e615284a25879272b0e561fafa84a2b0e8bba312a3aa42f8ff6226a1ee96c8e02080883e7d9945643fc55221c86110f9c54a0f950d320f96710f9d0d20f9961e9e5880eab9a79622590fe589561fac78896a2f8e02587840620fabba85293ca154887a081a9c5587c89658790ff1e79de9434c3e60c08bc2434a25e9e5ac15434e0de58c43e712883e643f838a227abe29118486370a5a230682024fd938a2a58bb22f7880e20f97ee5f590d24e8538b0908e1a0378cbe1d687561e7867544cc20e9aa50ff203883e93c43e7)) (q (packedGroup 5 0x4a8d3928d38ade5b152938baab0230f883e58d96725988ade31e90be435824a4df51ef1758fea47b929220fa91251a5293af7840630f883ea44945621d90e6a3351efad2abde20f941a47b96353fac0f63fa92a28ba92ba0d5840621e883e8b392925eb52a3ac7abde101883e52697aea478772a384feb175966d03dc0f68bb80f65fa80f61758fea4a8a8be8c28e024f0883ea4494954f0c61659a96665058ade373a5f68974feb20f966a61d8fea5ea987a30f8ade5afa0d14e2eafa8364fff17b9de13efcbd63a4abad203c0fa1e183ad175cfbe3ff85d6ac7880e0dc92ba492480f4e293c220397794f0d1eeb0e52bb2f58e920cdac0e1e992b94e6e6763af538b2f58b220e28bb222784a2af884869688dc24fd8a964e252bbac0a6793ffcfbe03d97e93efc0f617592ba20f8bd62c8aa5287b9f660808fbe30f93322ec83860dc838a118965e3ff939a66496322a397965e881968dc53330388a965974fffa94820287b84a258ca5963ffa9ca4cc8cb64f34fff4f0986e2bd8872a564fbf20fa1ee380aa5208098ba7d9abba4f2987e62d97ae21c97163ff8ff63de90428358fbe61a8772ac094995d8cb2223c8c5a4f1e1124f148372ad883696356cf3528bb15b0c8ea2db5633226a0ce0e184223b5ab6687ba79e58c56972b2a52a31e567f316aa8558cc8f23169222692ab6d4aed3ae20f98763faaa5206b92b9527c79e3af540f8c6a315496cad6a8b503ba1ba7921e8903920de45e31e45d7175963220d924a2f58b22496838a1e7879243f525b503925ab0e540f0dc848e0cdab25496eb1e59f883e5038cb6203977d20dd632175ab4220d949e4969441527c89a87b8b220e2a2f64fd822e523e1227d9525baee9762523a25e431a22a55d96c2496548f20f882e32d9729490ca9e0824837ad09e5e62d96ce20d9242527ab422b7aa1231e5243ad0883e52348373b5889a62d84223a4a7be87b8e02ad9a25e43590565d8883e20d9f6662e855e19392424e49575490c83e89790ca4428e922f58b222b78e3a3568ebea19a1de2db88b632d9696359979e054924201556e723096e55d8e25e435905620f971e5e856cf62dab4220f98ba5eb949a18b88721dc88aaaca96cd5a4c7721e1969158cc5d603d97ea8bbab4257598b64a8883e61e97aa32d9495524cdcead852a320f9875175c0f617589dead092a2ac092494a8eb4218597e658c88165d845d7175ac3a27794924a892496aecde66ae5d1b2c1a61d) (packedGroup 2 0x3fa91ee4a8882e4a4924920bd6261018c3e20b883e5ca887a439961e5a153930cc923d4dfc7ee96187f94a8cfeaaee52931e88bd62c8837a2259de947bcfea175abba589a9125104feb03d85d63fa91ee8baab024ae83564a4883e1018c3e21e90e6111824a42f8c7a4a895762b797a1))))) (packedGroup 0 0x20bcbc68ea45d72aca3f50f9d6920f940f717580f6))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,7613454623515279),(2,22859012653),(4,16455825729186),(6,2110114892727458310),(30,7438223057164420),(48,14317711826952),(61,33309),(66,20438913609),(68,7788621652120743),(69,16315023723145),(70,1894190602793263113),(71,3283766948358286364),(83,26883465353),(84,14871645470343),(92,17209452206731),(94,1750638641704350225),(97,4512023289068074127),(103,16240656586797),(104,45152300),(105,6203463415636495),(110,923708835992394799626),(123,14037734197265),(124,31320526479),(125,14389796225677),(127,12186470390404),(130,105667),(132,63823566),(143,7572182309449),(145,27690343953),(146,211743),(181,11842739051140),(188,25146241683),(194,14588946967061),(196,4973807084423358980),(197,28367211157),(209,28501422229),(210,4510191842663158938),(212,1750392832935080982),(231,19248976242696),(233,9857680237408788),(236,31854777994),(241,14457713803929),(246,6978895753843332),(249,12527371059769),(250,12665898739848),(255,12665898740872),(267,12803069782666),(272,19657937923086),(273,19662099985430),(274,19662099986958),(275,19662099983374),(276,2038199755509084689),(293,8192407150157),(297,16791486146613),(300,10770410850248213),(305,8177301155289736),(306,10277415978813956),(307,8811239545853579),(308,2678969353654309),(309,54878881),(310,10280715588487684),(314,12798629282332),(315,30648916133),(316,30646815364),(317,30648912516),(318,3970782160059717797),(321,24993890844),(322,586227236880787430946968708),(323,47795846),(324,60386471),(325,60378758),(326,52260007),(327,30917873286),(338,4313756873337423917),(342,10492234943190538),(346,25009673866),(347,8248289589287083),(348,31452124810),(349,16105368540813),(350,31455794826),(359,14176642414616),(373,11757019470533134),(384,31322891943),(389,14581570246685),(391,219929),(394,11084274406020),(396,10770410850248210),(397,10774259678341171),(398,16654587995195),(399,10774259677816338),(405,17212682103443),(410,12806297577106),(411,6556824359488132),(412,16654588274322),(413,16655125145234),(414,16655125669522),(417,5351946941897225),(419,10774465837557287),(424,21043878585877),(428,14041897835146),(429,14871640493718),(433,26881365641),(449,591432726554281523221),(453,10911423485731878),(454,14179207298191),(455,262153896110553747752500313746966),(460,7614282085002931),(463,25682597543),(464,7614282086575795),(482,32140283086),(483,32810037401),(484,29046165142),(485,8213794833140886),(496,7443260248609551923),(498,14315832778760),(499,8317623645330053),(503,7755020111804075),(504,16313948112969),(507,25550480554),(508,24603865736),(512,17205014647967),(515,5047132279674252305),(523,47270115401),(525,3876959087794702),(535,6203463698522641),(544,4404720233627161),(547,22967492579871),(556,7281835796474140194),(564,11406618723912196),(565,11406619797654020),(566,11406619798702596),(572,60140237),(576,15696548434117),(577,14595962014340),(578,15695473642116),(579,15696547383940),(580,32123213453),(591,15833180736585),(617,15970888681608),(620,31452124815),(623,13694015496033802),(630,27702433451),(640,32932193941),(642,11688643994617868),(643,45121580),(645,23667754636),(647,4511953470081047194),(664,16245767637132),(667,28642218644),(669,11759150178276422),(670,12425591528131598),(671,7572182285841),(672,11759150178274318),(689,7569764790801),(713,8177642475185829),(720,11970670340647492),(721,11969020535539732),(722,2092666194026312209),(728,32805067465),(729,7755433906367141),(730,16797136153241),(731,16796599290004),(732,7755225462302373),(740,62738063),(741,295536007888346133676176406),(763,8465531026969),(767,7642403933415576602),(784,3848347209169083053069),(793,7444245411029359130),(795,24204447889481),(796,24202299093072),(797,14252498304657),(798,47270115408),(799,47270113360),(800,28367202957),(802,55399466),(805,7173748923172946978),(813,3982510187114009),(814,8319547656460970),(822,30792577189),(823,11407790846519817),(843,7153549304070679044),(845,25677869199),(846,30920238759),(858,10281883819592196),(859,15971957171877),(867,1922197201079376878724),(873,8354393808787610),(874,32936921749),(877,53310635),(878,4295746193206367394),(880,13078217174155),(885,16039741299332),(887,4849821353400899628),(893,16317171196587),(894,62232748),(895,32123213450),(897,8810552217646221),(918,33618519730),(923,12426139399893524),(925,7508385767961233),(962,12458799998985),(963,8812271682287243),(964,7081983121665035268),(965,7154040715702963204),(966,23801450149),(967,14871644688007),(968,2111700601104509444),(969,7298155903778819076),(970,207637),(971,7516303143849202714),(972,208749),(973,3982991629783569),(974,1750392351096058390),(975,6146009968129091592),(976,31861334693),(977,203529),(978,8601232960715344),(979,8175442373722153),(981,7085755747341444),(983,8318039591262733),(984,207629),(986,4921350010118616078),(989,217873),(990,219921),(991,8599510243904021),(993,203541),(994,204565),(995,204605),(996,19323208351257),(997,3418182885061137),(998,2092913037880341012),(1000,25549431961),(1001,199475),(1002,213789),(1003,32810046136),(1004,8212830342163593),(1007,3970675299255391366),(1009,32810051256),(1010,4474290319889),(1014,29046152839),(1016,215849),(1017,217897),(1021,211759),(1022,217903),(1023,16378899748391),(1024,24272755512334),(1025,8812407777757850),(1026,203571),(1027,204595),(1029,211767),(1030,4155611589918234),(1031,7612424370860692),(1032,8354667478227141),(1035,12428689686976604),(1036,62745767),(1038,3843516638302904970),(1039,208745),(1043,22073732256782),(1045,222017),(1046,3416669174379028),(1048,1145665436783329171469),(1050,61165199),(1051,208709),(1052,1876493624525727752),(1053,32125832847),(1054,219977),(1055,7444245549811274778),(1056,213837),(1057,211791),(1059,217935),(1060,15594727956),(1061,14588969297037),(1062,3027305074061160763912),(1063,7118946850904203),(1064,3176313734648058376),(1065,1959036858785806447640),(1066,3500820990655270020),(1067,7011619336587609122),(1068,39220169237),(1069,22279762250253),(1070,25012295335),(1075,8421869745159830),(1076,8174891274670121),(1078,6732746083607690),(1079,3419217037377049),(1080,1750498381620848652),(1084,187197),(1086,11300861057187350),(1087,24744119455),(1090,217969),(1091,99936),(1093,9857678891561489),(1094,19662509981206),(1095,213885),(1096,9858297366852113),(1097,2106482312537493481997),(1098,16041222712004),(1099,8635042538818756),(1100,11759358618407953),(1101,14871647064726),(1102,6697905983154854),(1104,1750639122602799624),(1105,15969948371080),(1107,16241463476269),(1108,7084723748284561),(1109,4294754967601847839),(1110,7297003180338321),(1112,7984500718105),(1113,19664390602266),(1114,3418389980396046),(1117,8601363532799085),(1118,8390122019560556),(1119,8385997502486540),(1122,7083074480842885),(1123,8390129538383985),(1133,8212823618694280),(1135,48842298),(1136,10281332988987913),(1144,4258729888161243213),(1145,3700035871123255953),(1146,3824198903642761244),(1148,16040145816196),(1159,13079693835915),(1160,4511354096107732634),(1161,10281058110280196),(1162,8175442374248489),(1165,8175442374234153),(1166,4186670920545378345),(1167,14872049166469),(1168,14320815146638),(1169,2143142813759340562441),(1173,24875453077),(1174,1750638918863966745),(1175,11496591530633),(1176,3418935574932497),(1177,16796192172697),(1180,25146769567),(1185,2999563005081141647876),(1186,14385500985993),(1187,32812922551),(1188,28637490841),(1189,8177642466755157),(1190,6697905037320841),(1191,13080364876319),(1196,11839114910345),(1197,9612010123181582),(1198,28635902614),(1199,14871636552847),(1200,95395),(1201,3397936972646381312080),(1202,12955629014520361),(1208,3418389980396057),(1209,3982511660875281),(1219,3983407172594256),(1220,523235276193621974899561092),(1221,28642216084),(1222,4222877843692556945),(1223,9858297498448404),(1224,47274312265),(1227,157453),(1228,16450709168271),(1239,15146520508043),(1244,4367838968524921506),(1246,8389919223938210),(1247,4512127327263090858),(1248,11759150178277958),(1249,8562884265209494),(1250,14181755332240),(1252,14872049169029),(1254,8599857628803209),(1256,8602976021021),(1259,28491950096),(1263,4370911999584277),(1265,586208347883935445650588826),(1277,8424967363980950),(1282,16455423073481),(1283,11300307810151974),(1289,32126625447),(1290,7472168730181785),(1292,26488166565),(1293,8318658068973723),(1295,7225258171257989),(1300,6637898506411759696),(1304,14538717854997062),(1305,28507736741),(1314,12806566002741),(1315,16454879114911),(1316,12956454058771021),(1319,16798747553461),(1333,45111336),(1348,8319551822711436),(1355,7260855801033878),(1373,47767606),(1397,28507678796),(1411,3139267522481819267157),(1412,469829719989945189635007108),(1413,1097585026607238968054920),(1415,42966740521),(1416,2038623004407380497),(1418,586208273880610171956577420),(1423,13081304448666),(1431,14179201261190),(1437,4512127327262556319),(1438,6838365632402564),(1439,2208536736851248628890),(1445,2039503990659255310),(1450,14164812643855),(1456,8599858837792901),(1458,8597655512232581),(1459,16455015965846),(1460,7614280205427862),(1461,3699788614818142854),(1462,28639849108),(1463,6633704478092608077),(1464,1587558321150503944),(1465,16796599224853),(1466,2572934264402449),(1467,16039743163012),(1468,4402844254420901896),(1469,14871632876167),(1470,8318658069502604),(1471,276136600307031751799606276),(1472,28105611337),(1473,4402704618604292756),(1474,8600958061042280),(1475,47395925529),(1476,3981132835863057),(1478,3736063566748918414),(1479,42966740505),(1481,28494047256),(1484,4403831274281687125),(1486,25543385150),(1494,16040147130565),(1496,2236206852960871597210),(1499,16793101742740),(1509,3419217026358284),(1513,4293630999372815887),(1516,7330465522687561),(1525,4186946955776373270),(1532,11548249968366105),(1540,47393291805),(1544,15971957951125),(1554,7262026296771153),(1555,31854501435),(1556,15696548432519),(1557,10456252299288),(1559,3429221057439493673),(1561,14525352717454),(1564,8317764310737548),(1571,11407237199202829),(1573,32930351748),(1574,28101657231),(1579,13081847360150),(1581,25146780319),(1582,49112223),(1588,3897561276940363912),(1596,13041431093),(1601,28368791731),(1612,25011716660),(1616,25012288575),(1622,4402984989631785604),(1625,48792117),(1628,128692),(1632,7613456375163966),(1633,31320001173),(1634,8315627945385553),(1635,31320001165),(1637,12798482475549),(1638,3982509647609373),(1639,14172862554639),(1640,8388133056515217),(1641,4205391347530935428),(1663,2039046247668273689),(1668,48850996),(1670,8604589529664),(1680,2143576213353649967630),(1684,13081844462733),(1686,2996171402994012680),(1687,8175441031544873),(1693,4185192351471292457),(1701,14311925762056),(1702,4185825808144715817),(1706,8174891275718697),(1707,4185614698131509797),(1709,14321487254151),(1710,2189638680840124831882),(1728,14311925769224),(1729,8174891000975405),(1741,23130361487),(1743,32125832838),(1744,2143575159334322085929),(1745,11016496292491),(1746,24603865748),(1755,3320851964541022732),(1760,6274935720277542),(1767,15834525822119),(1769,7330053753970733),(1777,16241463466029),(1780,10492441101620746),(1803,62212749),(1827,2143575159334315774473),(1829,4294756899271254031),(1831,31319214733),(1839,14871636552841),(1840,12955628752388625),(1844,4295746321501970964),(1848,16792291452981),(1850,8174064213741621),(1852,16792295131189),(1861,12668320688181),(1862,8142460926920849),(1866,6486178581737525),(1867,10492441101620749),(1868,26864812049),(1876,9856648233628182),(1878,6697628817505942),(1886,4259152724754768524),(1897,13080635981883),(1899,16449505423029),(1900,6484458850033800),(1902,38407007775),(1903,32931924617),(1904,7261061825783442),(1914,7614281010998934),(1915,4258623237823744667),(1917,17276559788172),(1918,6697697939584568),(1920,32931928229),(1929,4258305196015266325),(1945,3418732640877081),(1949,16241463478317),(1952,4295601049061874729),(1962,7472847441398336),(1966,31602362568),(1969,22280832846357),(1970,2180901626364667392041),(1972,21243959945),(1986,6204154090638373),(1989,3418942158421533),(1997,8174891812573229),(1999,6486386625819269),(2001,1144919047006720405887638),(2005,4402209690029157929),(2009,49108127),(2012,2180902044724540774985),(2025,1921998196476869644842),(2034,14593272661656),(2066,9716666117399565),(2073,30648126093),(2079,2254761506879107541584),(2081,2310247085608601717892),(2092,10280714513697284),(2093,16654588274325),(2094,3982503195188232),(2095,5984586550283639364),(2096,92324437),(2097,19662508932634),(2099,13081841319574),(2102,25543124622),(2103,7297278065589905),(2104,32126883466),(2105,32140284588),(2106,16383071298190),(2107,27836912270),(2108,3418935574931468),(2109,15146926024837),(2110,213845),(2111,7984500742729),(2112,7084724688596104),(2113,7084723748284552),(2114,3501489495608204420),(2115,1792762621681473227908),(2116,8847113526539938),(2117,2125489689979423114394),(2118,29046149767),(2119,7613457180470340),(2120,32138435755),(2121,16039876594326),(2122,23932512403),(2123,31858448015),(2124,8811239533256331),(2125,8811239537718411),(2126,14579820157469),(2127,62215845),(2128,12875149165727),(2129,12665898740884),(2130,13081847360170),(2131,203589),(2132,7984500744212),(2133,32805062804),(2134,60378767),(2135,203557),(2136,8636282440346274),(2137,51730597),(2138,16861283575442),(2139,19662099984913),(2140,166669),(2141,21998972988953),(2142,10281058111080964),(2143,19662509981209),(2144,199467),(2145,28233518745),(2146,28506688165),(2147,27432946341),(2148,153357),(2149,1145663957800059950602),(2150,6521293828852868),(2151,11839114384521),(2152,12806297577109),(2153,220001),(2154,16318114931866),(2155,8354393808803994),(2156,32130567823),(2157,16797136956100),(2158,31871062700),(2159,51734693),(2160,7225670081782411),(2161,24199113351),(2162,204661),(2163,45119005),(2164,64087730),(2165,14871636552839),(2166,15696548432516),(2167,16797136956052),(2168,16796599294612),(2169,14252096437905),(2170,16861149882002),(2171,62486175),(2172,8318177033165452),(2173,28643527830),(2174,8847524773337740),(2175,22280833894933),(2176,17279518606498),(2177,31865277069),(2178,11758256690334734),(2179,8283473964521114),(2180,16455819415183),(2181,11759356336706062),(2182,11969020128410137),(2183,14595017222802),(2184,6486037373407781),(2185,17205419666067),(2186,215833),(2187,1921456566119264700936),(2188,181017),(2189,6838640511356036),(2190,32140282028),(2191,11759150178275854),(2192,15903245291158),(2193,16862759955090),(2194,28641168534),(2195,16383207119558),(2196,8812407777735821),(2197,4404720629986329),(2198,23376050819604),(2199,47270083097),(2200,62232261),(2201,3418385819118606),(2202,4830535842255608324),(2203,8178677569393288),(2204,90641),(2205,12599998097555),(2206,586227255525830418658317474),(2207,31320004773),(2208,6561611423455139883),(2209,31871062732),(2210,15145717560991),(2211,1551520861901215186039304),(2213,2309813013807095421572),(2214,1107159247597303021520026),(2215,207685),(2216,14252499091089),(2217,25140739734),(2218,38400704026),(2219,12393173556875),(2220,25143885455),(2221,32931145365),(2222,47395929144),(2223,3500503712831706249),(2224,13837352645265),(2225,12875286276758),(2226,16452047937679),(2227,2291252317664278),(2228,29712021170),(2229,8177645567419016),(2230,7506939974070934),(2231,14661857919129),(2232,8318657663940236),(2233,8811239547181722),(2234,28636441241),(2236,13081841052814),(2237,25146769038),(2238,3843905110712587398),(2239,13081309963417),(2240,4185542264722051601),(2242,25146780313),(2243,8385998045649958),(2244,47270109209),(2247,13081442861121),(2248,144145),(2249,221969),(2250,13696690890888),(2251,4403547941873735842),(2253,8602970779161),(2254,25146780332),(2255,6674118883865),(2256,15903245308566),(2257,12956454058760721),(2258,16792295924899),(2259,21998972988969),(2260,17209450118803),(2261,4313547970700478604),(2263,28501911606),(2264,1569452108274776410200650),(2265,12116950019625),(2266,6836922120737924),(2267,29043010707),(2269,16383609769102),(2270,14658763564680),(2271,3396240414307518810633),(2272,6677218756628),(2273,13833995626641),(2274,6556129752799260),(2276,215881),(2277,6486041387101737),(2278,11547633910583816),(2279,19662099985433),(2280,38400704029),(2281,32132126375),(2282,47270115416),(2283,25140739737),(2284,12804925184028),(2285,8315627948532301),(2286,13078217176217),(2287,3501489495608205956),(2288,11761421947805258),(2289,7612493356935304),(2290,32931931799),(2291,1965401571265092106),(2292,19662106279450),(2293,31333126309),(2294,8810758510844570),(2295,3419218117953556),(2296,16452050296461),(2297,3418935574932494),(2299,3736204304238584453),(2300,25684168329),(2302,11016496293518),(2303,5840366359381545476),(2304,14252096430734),(2305,11759152459977801),(2306,16245767608389),(2307,1740343593355005546242065),(2308,32123213455),(2309,7755020110751403),(2310,6697905848408223),(2311,3898618669983928453),(2312,17212682104501),(2314,16245767606917),(2315,47277458000),(2316,7473267293364367),(2317,33616916127),(2318,8847524772546700),(2319,23381421615641),(2320,32139498190),(2321,24603868826),(2322,8802771180207633),(2324,7614076318716009),(2325,11759152459979334),(2327,181071),(2328,4186670233081126953),(2329,9579989131604497),(2330,16383072373902),(2331,13699912116360),(2332,6678154341929),(2333,4402421487771888140),(2334,3735817411837107844),(2335,6677217972756),(2336,8177296457416745),(2337,14592593963652),(2338,8318658068952716),(2339,3807277424125743748),(2341,16383207118025),(2342,7612493358772872),(2343,62487739),(2344,24997285917),(2346,19662099986966),(2347,14246448278667),(2348,10491891345806858),(2349,8531072656442530),(2350,7336230560174479404),(2351,1804118820303951909),(2352,1750639122602799633),(2354,38401752601),(2355,4185826495331062281),(2356,25682068111),(2357,25146780314),(2358,32805067460),(2359,15692245060237),(2360,38401752593),(2361,38401752590),(2362,53303467),(2363,38400704017),(2365,18702443225608),(2366,3418733584072218),(2367,47270111824),(2368,9577927536288264),(2369,9575656574951950),(2370,24204447857169),(2371,16383072353937),(2372,31452124813),(2373,9857678894709273),(2374,1043684976635594683414),(2375,6673179359769),(2376,16452058964623),(2377,11841933744778),(2378,12427653247962126),(2379,3418732771947030),(2380,3416739504994841),(2381,24603603601),(2382,2236207379969595496098),(2383,62215821),(2384,16791486152757),(2385,2039292057778137096),(2386,16111004374693),(2387,23380216818196),(2388,31856872077),(2389,22967492581902),(2390,16042699105430),(2391,15696548432533),(2392,32928516757),(2393,8597104271353901),(2394,6414433838246534),(2395,12117487982637),(2396,6556411099160204),(2397,150285),(2398,3356882414049760301),(2399,62510782),(2400,12254120585269),(2402,10105486972067342),(2403,11759152459979278),(2404,3416739772903956),(2405,16452059996303),(2406,27686674053),(2408,25543392915),(2409,14321487258247),(2410,15969947823752),(2411,55446355485),(2412,13081841319566),(2413,8847524773337796),(2414,12255733825595),(2415,6677212184090),(2416,47270115353),(2417,14175577119369),(2418,14171252733967),(2419,16314218419850),(2421,2198916836179791387780),(2422,8318177032639628),(2423,1922197203003926977668),(2424,7614279932783750),(2425,4313618889333612168),(2426,29712021162),(2428,24206058500176),(2430,8809174194273946),(2431,32138447566),(2432,7436017038553625),(2433,7014358762983557),(2434,27417975433),(2436,3735817413582200452),(2437,24204447887437),(2438,2201175560589974042),(2440,6351137682297994766),(2441,14592727393421),(2442,31856875685),(2443,28501420683),(2444,6521498379031172),(2445,32126884011),(2446,24204364429),(2447,12389946041481),(2448,9575657108677128),(2449,13837351069831),(2450,16792291459125),(2451,12666437445685),(2452,28494080647),(2453,28494080651),(2454,7297072978272909),(2455,14593406610057),(2456,13764335571590),(2457,189281),(2458,3970394376047501961),(2459,27425327757),(2460,31863166629),(2461,31326309001),(2463,31328406153),(2464,8319617181243044),(2465,7505286945907333),(2466,1750639124755791386),(2467,3416531735951897),(2468,47270107721),(2469,24206058496073),(2470,26883205769),(2471,32140282060),(2472,14045646463567),(2473,16860746704530),(2474,11759358618407950),(2475,3416531735425558),(2476,14389802781321),(2477,31856088719),(2478,14321487269511),(2479,54878863),(2480,12528190827145),(2481,29161229444),(2483,24981295133),(2484,12407864320630286),(2486,32126883471),(2488,14177456166025),(2489,14179204931209),(2490,21043878587443),(2491,62738054),(2492,62738057),(2493,30784706186),(2494,24744117910),(2495,5279768801946375172),(2496,7472843820673088),(2498,61165190),(2499,61165193),(2500,47795849),(2501,60378761),(2502,47795855),(2503,30917873289),(2504,1533409089457764889),(2505,14521590422153),(2506,923275503066725490189),(2507,8212340430670980),(2508,665327331016819347974),(2509,5280754788997532676),(2510,30646815369),(2511,31317904009),(2512,31322895015),(2513,923275503066725489162),(2515,61172903),(2516,21650545289),(2517,30646815373),(2518,31317904013),(2519,44911245),(2520,1750497355265752598),(2521,5984763572326273548),(2522,33603536538),(2523,25009673893),(2524,4510297532946265237),(2525,27690344069),(2526,28501420679),(2527,12956454058762285),(2528,32935873173),(2529,27835835019),(2531,14871644696217),(2532,51211929),(2534,14320680120977),(2536,14177443788815),(2537,28237705878),(2538,51196566),(2539,3897948306243662481),(2540,9577924313489934),(2541,12872058743950),(2542,3983269733644361),(2543,32812922549),(2544,32669007027),(2545,25009673871),(2546,24204364425),(2547,6977933679333511),(2548,62496963),(2549,8317004495751213),(2550,12117487992877),(2551,3500891359399975558),(2552,6908254411065389),(2553,8174891806281773),(2554,37740656665),(2555,47270107673),(2556,24743593620),(2557,15209858668683),(2558,31869475006),(2559,32945576126),(2560,13766347526788),(2561,14169252600384),(2562,3982512197746193),(2563,47270113357),(2564,28642742934),(2565,16383072345223),(2566,47393291793),(2567,12117890635885),(2568,32930613892),(2569,1182384384219665763208324),(2570,24202298039885),(2571,16849313243156),(2572,12964289690507793),(2573,63822540),(2574,31863169677),(2575,31863169701),(2576,4257882987718301721),(2577,32929827469),(2579,3258106428751552462361),(2581,62246604),(2582,31869474987),(2583,31856872068),(2584,3699789372880132742),(2585,16654991451797),(2586,28641145479),(2587,48055961),(2588,29046172839),(2589,16655125145237),(2590,64309909),(2591,30650223253),(2592,31863169707),(2593,13081444699289),(2594,11016496290955),(2595,32930613901),(2596,5047132831447527958),(2597,2038411896695829526),(2598,22967492581919),(2599,19672979750422),(2600,6908254392179237),(2601,3826243864808688186),(2602,49903215),(2603,7755020652082847),(2604,3826349694823768708),(2605,7330466882428973),(2606,17209580414122),(2607,62486199),(2608,32671632534),(2609,8604589529628),(2610,1607748180564536662731284),(2612,8423936574434447),(2613,3419213807233032),(2614,19657937924622),(2615,8423936576822934),(2616,4474290320406),(2618,47277458008),(2619,12955628746079759),(2620,3844293517493483153),(2621,6838643336744068),(2622,11497396838026),(2623,10278585284708868),(2624,10281059185871364),(2625,8318657934729868),(2626,11765545120865865),(2627,3848401780749340523034),(2630,7473132532173340),(2632,83515),(2633,17212540022453),(2634,1700095637231528856072),(2636,31869458595),(2637,62246572),(2638,15970754441873),(2639,7779280261663),(2640,16317309628629),(2641,1007656318998974965025924),(2642,6633704476340682255),(2643,984165112195654569763460),(2644,42966741023),(2645,49903267),(2646,16451914211390),(2647,14182963027594),(2648,24273170780240),(2649,25549424278),(2650,28502960186),(2651,19662508932622),(2652,4258765695984163492),(2653,17209450116243),(2654,38550159945),(2656,3681346702626024476),(2657,3418391465720888),(2658,14321488068238),(2659,14592731589266),(2660,14592735267477),(2661,16315023723140),(2662,14169252598336),(2663,7191370993541696),(2664,14321488044679),(2665,8600133716494996),(2666,5984585725244357141),(2667,6673716230681),(2668,27296102066),(2669,32133439550),(2670,3898442266671648901),(2671,14183081222720),(2672,19662509981198),(2674,6676131619342),(2675,31998188233),(2676,3027142627265470812689),(2677,8602969194009),(2678,7330466860400187),(2679,9575656572334609),(2680,25320875153488),(2681,62758051),(2682,14252475452943),(2684,8388197860286543),(2685,28368792755),(2686,2110363386518712341),(2687,16383207119502),(2688,16383072346766),(2689,1894419000296146281094),(2690,13763248169536),(2691,14315154874430),(2693,7224499296082059),(2694,18710106481166),(2695,19664390602262),(2696,47277457945),(2697,19662099984910),(2698,30646815381),(2699,1750639125022396953),(2700,32805067412),(2702,2039046245248676369),(2703,2039045973597502998),(2704,15902170780814),(2705,2039045767439072790),(2706,28367743155),(2707,32939009701),(2708,25140469902),(2709,16868814727348),(2710,12426134022531080),(2711,3572702457211719815),(2713,3983268792799785),(2715,16868808157349),(2716,8597099704015368),(2717,47270105617),(2718,22967492579857),(2719,11773486375055),(2720,24206058492433),(2722,47270113309),(2723,31854777999),(2724,32943220404),(2725,12665898739859),(2726,13837352907399),(2727,25372276334671),(2728,47270107665),(2729,33737496747),(2730,8213655783575702),(2731,16241461893165),(2732,15691842144905),(2733,4830535838628321796),(2734,32931924612),(2735,9432438199556618),(2736,10633247849206286),(2737,11547631627283976),(2738,31455794831),(2740,9293627406424585),(2741,28367202948),(2742,31320001156),(2743,31320001161),(2744,6345304464234628),(2746,1996038362680813752455),(2748,3418733584072221),(2749,28507685469),(2751,29180139664),(2752,28642208409),(2753,29046174375),(2754,33745374358),(2755,31991873166),(2757,7613456370969662),(2758,29042241183),(2760,7779823698505),(2761,12459740310676),(2763,47395926071),(2764,4367626901156620455),(2765,7471686748287634),(2766,24204447889485),(2767,4223477350927264418),(2768,25140474513),(2769,605413898233873640502666377),(2771,15697218472580),(2772,4205498138939960452),(2773,25684423319),(2774,5857356555278881796),(2775,6203463430054415),(2778,5280895802975458308),(2780,24335430291),(2781,10633456291171342),(2783,33604332711),(2784,25147043509),(2785,12806297307797),(2786,15970888682632),(2788,28240089750),(2789,4404720637328921),(2790,47277457943),(2791,29583829657),(2792,6838228195553937),(2793,12458799999112),(2794,12458799992853),(2796,9998206727893516),(2797,28642208404),(2799,14320680929416),(2800,14251960902280),(2802,16795918465645),(2803,16799283110013),(2804,7436570831440951),(2806,1996038363506659890308),(2807,49114805),(2808,31991873695),(2809,7261062362654354),(2811,6203878974492713),(2812,8599858830199444),(2813,27418237485),(2814,51726893),(2815,62232621),(2816,100007),(2817,20217633197577),(2818,11759358618408009),(2819,28639849113),(2820,51199641),(2822,7331770265800732),(2823,99933),(2824,55330521680),(2825,28642218677),(2826,18702455808520),(2827,6697627741659278),(2828,38407009823),(2829,14458119876249),(2832,9575652275790350),(2833,23118250013)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s39250,get4 s39250 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s39250 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (packedGroup 6 0x7aa907e2f78ec21ee949e1e4a43600499f9a24e0fa30f83022f28b46230879e19280f64c2a6fa5af980a8a396b95afcb0674693725af564f8e5a25e432910a03d88265f2a41a5f091623ba964e128939eaf88af6a78564f45880f689790ca44290c688aa392a24964e5a668e7078a8e5593ce5e8a397b638f8bde593641b1e790fe0e2a7498e5c0f651680f620994856cdce922c88c5a23ca7be4f14dfb224a4191d3d84620997c915cc0f6213a911152c54a03d8a0ea3e881e22697cd152c0f62838c3e186874e6cda8fa61196baa45a41a5e6aa3a4ee8ed662e9f6615c8f061b28dfa1525b37186874e03da8fa5aea9166cda8ce5e6a6d68e55b37852a2f66cd9139a45c0f6283a91320797cda3ec0f6b11457387ba2b27d98dae8bc891215c8bae0088c768488c9aa4d84f2aab474f03d8a0e2139485192c64a1d356bf83e8faaaec96be52665df2b8a641821ccd28808f0636b8d9617447071a28705363d2423635f0b490a5dd497c29a497588f017988d395c0da3955d1b2f79d19756c89e756503b0de90390f6c08a0f6470722987054c6cb064c65287164928520dcc3620d4f372bc8f35332ccca8215e577c29e5577bc5c277b506327f9061756c38a756548b19f94895b0d6c28a468e74dc85e1a33e71a14383868bc68c72708afe969a2e6107841a8fb80554e6ce024e653fb2ee8bca4fe67072f8a705a24e8922ba97b5a24caca2b797be8a897b9a14d79203d9571a12d2aa4ababa1532d65203d94c98b8cc0e8b8682303d94cd500d402520454f3598106153679f0afa3f6122585761593f1454d1521276797749a01a2cfa0459c0cbba9c0678b2cf9dd1200c4c212f88024aa677f12f90aa843628f0418aea359a28d9d2cb222f587913efe1e69e18c063ef673793fa6669df54772ba8aca51ba2a251d64238a895a5799d7725a69e665f059ff5dc969a67f97b54c3caca383930d370e10e015821e1288dc13a0ce82908672f3748e315b9c9625b983a188cc3722f8a6461e485163058d4e90d43ab0eaa23231c56c32f496c19c1c79a0de832e04d83f59b7c776a2466d75ae87765e6618f018a18d8ffcb3203d83028ff66cb0de87a21d466bb105957d9a8d5ee03d982d9a6d84603d9605534d65a03d94d199ee4ee55d564f356949d4b5d7861dd96a5476d2d603d91d9531d64e03d94c552cc0f652c56434e780f64d253374db80f64cd54bb59080f652e53534e980f64d4661f5b58a61983c40658e65f766e989e09898d597bda66776854275556939e196918f0e8be8bd8e028f065d7239abbd8f1c7a28f165d36999dd22539dd9971c2626d952270198542254a736489659f16da165944c35a2f2a3e5496cc36496645b03d95c9616c73a2ec563301a963147ee51247e427309ca5c53c0cf02916584b6129859961c08e13d651303d92ed8fec37e8fe524322e88be49064f303d9825510c02619a407b264809235f807a9a69441931cbaa0fd64a73438795497c3de4974797351a70a03a8795924c57e15c51c347080ba9cd648b05d85b2949645b30a87de062a0e1913c5be94964432508b1590ed36603d93b5835c08ea0841eb15f81e950dcc0e50d59a7023a0d62658b1205199a6a0564272f58bde86261fb302a1f9902cc0a90e63ff0c29439500c0f650063f7303a4898fac37212254ff5ad80f653f55ff60f80f657f638f12884811e5c0e61e56373270a6b98d6c16268661f72c8a1f58cccdae910631b540850255e631727f9a198c1c3e20f08bb18bbcdae848a78615e62938da8489395c18211d824d1fac7ea3958679072d67a1d441c30708006072620f9f189b2a3e8422883490b250890908ec25208e618f0e68311161c586863626b0588592071621b36ba125863c07289a612716aa511669c0ca66960d72659991834c0669bf9225832c9828635e5f999a615723c0860a8a72d6d3cd1a170a739692c15a09681b9686c076ad688d1669c28a051599334fa3d506ec94627d8ce206e58d386481b5623c15a09581b561fd79214096b161eca8e84858772f7815161bc20e569586b61a957e21f955d61ac86a21c9559618cdb2ab2585b9a8985a2b698615facda236d84ce15e577b5de98415f9d64637396595ebcdb688357ab580a8c6576577b68698155cacb3e702571715f86215b1cafe270a94e8b9469f6a59b4e1a79b0159ae11259a56bf065a4095a4d67aa0452a32708afe96992a15a1e686a515673878a18d512d44a231944d314cc4a31495d559bd372298566b94e87f9599e40a2554f2301f8f21598e7d29755637659993158ccce28ff48033b58801489c066489562727f988d4acc2724ac549b312a2194e4cbda4e44dd70278dd5525e956ad1546b32cab31510cc9aad4541b2bca9dd505c0f272353cfad79c394f2cedaa4953c30de98d14e6c202184523f0ce923d4a8d6d60b2524b2a28bb1175c9ba17551ef0a3a2f5439e1266694feb91ea0e92acc7a62f98e920cdab02b03939a0fa483f1b38ebd) (packedGroup 6 0x361906110ec1520dc826e4ae87ae03daba603c88262a4a69a4eea0c22bd90d68c9a64209a83a2080a0eeb0a982d09bc1520dc92ba1e98be610287ae30f80f6a82a70231c90c2432910a09b82f620990e215c854a2a4a69a4ee92fe4c181ae0668b1e424a38239788ca3af8d5a3188f367308e3a3618de238290ea26f90ae3b28f2d09bcc3e03daa0a05483724aea70231c90d68c9843a1ebaba603c92d639788264ee983a424843609b443b51d81521e88be6a1b83729ea889e1eb90fe3e8864a10ea23228086d6527a1ce1898d7a35da08510ec1522f9889e1eb8fa21028c3e03daa0a31e90c243590ca3eaa326442947a0bd8a021b5882610e949e9a6a1ce0658d5a189a81e38f547b2f993c203c889e0dc87a2192a86e9ea80f65db8e8e20993ba09a8202083ab0e92d982d51dc7ae2059a114e2c4c28d252d71e98be6ae986fe1bd808e051803619e8b2a5bd52c331b8aea359a96148fceb22ec851a6ab9eb279685366a3512308b97193f8c1521eb80f64b088262058be65d5930a9eb4faf64a852264b4b87387a02d246cdb630a41532e18bca246815203d8fe12e1c0f63eb8151246c15224680f612892722e14153054891a03d923e5c8938e50ea25e431a22a448968148fc91a128927248f522303ea0b944bcb228f64ec34e29dc1370d0be3fd860d246cdc224680f63b08bca3f8e25e431a22a94592213b0c0f63eb8919370cdc28bd822e49c82760a48202108815265ca436227838aa59891a54ba1421978fe23b08b224fd948d3b0e25e430a0fa0bf820a38080f60d18ec220d8616212949a607a69a2308aca298991a4fd9371370c91a03d8b8529dcdce5d5491b03d815250ea25e432910a48fa1ee5d59752380891a5249741246c15203d891a5c8923e87b8e025d4889a108997229da0de5d14a7703d943a89790be4218aca370974a2c88bd63168c2a26da40629d973e2458b062d888de44b4dc303d943a8ff905a5a0491b48fa1ee380815203d9752226842250ea25e42f9086430926a49b838a850a2f6080822608b974654b88362b2a6aa196865e5d08a822fd8dc2245891a87d973e5d288e65af523f0549a11488c84a5e64fe303d8faf21294853b0c0f6212982d2e1c81621297cd2a4c0f660e88265f047c703da6cd152c0f65ed882660243a303d981e20997b9061c0f65dc88265e6415315281527d9855e62e86523b598b6108889a97e87ae03d88021f1a25e432910a2e184a2a94a1ee8a980da59793322a48e022e883562ea8a8e4888ec20e881863a48c5a3eb8b6e8be92fa4b694924c24faf22da36a23fa4b50e8e25e431a22a430a0fa2f280f60c0949a94b83a223080f2aefaa0aa5687127634ec34e595762bd90e52e1c1521529f66157855262e865262d842222687ae03d88021f1a25e4318fe242f8ff687b8e0248f8ec23a48b864c298469b596ba140a592183854e0bd82025b098092e1c4221eb80f6200889a62e862e7d98552157a1ee3808fae2f58e9289790ca44290c242092525ad8b865a98ade37396de3568ebe1d786ce9648b6e230a9a93ebcbd63a4835e89790ca44290c688a90be4058ff62f280f641687760bd83aeaeda1de2db810630188b614087223eb981a601849687998293ebd49218397f608096c13b0c54a05487c61eb80f620098b662e86527d9856287b8e0248fa25e432910a3b08fae60d94921854faf0d78302416a25e0c0a52e1d791623978e02432910a03d96b651d92d65b7a47e3568fae5a8547703d925289790c283e949a2308bca431a22a0c083a238081e251d97d634f8e1a4dc987151dc0f65ada25e430a0fa5269162432910a2e78bde31da9be5a88eea8df418706189de185523f89790ca44290c688aa392430a0fa03d92825e695765a394925e181e22e1978e458949a8a388c25e09d1a2c1966d1f1c1521f180f64ca84a27d9aa5287ba2a652080da5978af62a390e71899dd51f1c15203d9186460854a30f94861f18b8651ca1ee5208e022b78c7a3efd0ca44294912e1cbd63a48b22108a1c2a8c923e6cda2fa24eabd91f1c0f6521947a83090ca44280f605498b6511854a520889a7d9a1ee154855e3809422524947251d90ca44290be3fd91864608422140860e38e8202359a2f28a4946e2eb8b0604ca5d51eec282128472734290e5054e39603d87ba1c997ca5f3a25e432910a1f18bd63a48b2203d97724aa92ae30f99fe5a68b62054aa3a5ee96425248fbe38397bd1f1c0f679947278e587ba20980f65e6984630f8ec21c993baa8e96b91c9e25e10280f661190be405964e6078bd62c8979a21f835e4c293022f2a6d65ae850249687261c5980a2e187c6054a61a3ef982d593ce9203d979a30f8b626028aeaa8b96b93b0c0f65e6835e60ea6d694b47bb1e7838a8e5a25e431a22a8e490c283e8faa42f8bca1528c3e31880f659398465f3840a22790fe906983a45883022d1abb239787ba607a8921289d591eed83a2c7879e43f889e0e2a6fa27f89ea)) (q (packedGroup 6 0x68a42e4359056200950a8d394d54cfce5e3ba9451200d3da068a30a8e246239c1880110ec622542933e549843a5458aee4689d2a5438a0ea9d88725ba9dc242f93da541824a93b94a63cdcf36a945dc31d8a98574aca0e4a7c812068462318894a629fca0e46881a2850a389188c43a545933e5498a0ea9d90be092843e938849e188443b4cf8a0e74a90be092843a529849e93ba4e254286234a7950d10eca0e2f78a7e2499dc20dc8bb2304862264d9e5a542887266c846a10e5e5b2f7952674a90d68c990ca4428a7e77089260dc8bb254a933e3008af6903862266e8c1aac2a436965889e1225dc32f78a0e74a90d64158a7e24993da128971e542838a2ec862264d5d2b549933e74a8af654a529f22586224a75d5b20c9505585e42a5855d2b90b81a129fd51e4cf952674a94a629f8e0e54a5d2b2839d2aa94a3b174ac1a28aca389746d0424149086869a6d1548ca0e03d9521737c96e2638bb172dc0f69a6883255451530de91526d2464b1929b975768aba6dee4f257955db60580f6576464b2b2864a2b79b4303d95d16cdd2ee05491c94bdd2f603d920946ad26a03d91a9493c0ea616519b49380f64665aff12fa5396aece263889ef67db85266d454a358280f65285aaf2e1a02680d8e2280e4b872e18e2a389a0412e1cb8680a5a8f0af8b15698d4166d0a22e6a559ff67f859a1659b9567fdb7a1689d6d668c58a7438b3e7e3592f76a9cb60e69a61646e0167488b3e80f5873755859a77758131629f890b5eaae0b59e755fdceea82544fb50c84f95fbcbca2f193ed5f5cbce9b74f2f0788c5a3cb57af3538b929c582c15dbcbca97c4fab5658ade5614c4383e8faaaec8c42526576b041895d5cdce7e4a357232379d195afce9293656136ae85e10e0cb2e0e086465b454975af94965844feb3fa820a2c0a7d15c6c9c2668570774a86a61aa868273756f7081820e530567333ba3154addafe1a49a910c1c2062bd92b659c42fb0c182fa3c556c37d0a05e14d9b1540bcdce40ba6155afd49658056b75eb85795a5dcf28689ce14b5e9b24b587ed59ae11288d80561fd866659a56732bd826959bcbde8d0565f2bda42d593c75666c879158ae8be2e4a2f5588caf29414fb33ecaaa9510ced688d87f93f9c53275f43ab30e8bca0ea466f510866d3e7cfe63e75613564881a553552f80087b27f4549752597ee2059769525c84a2099735523cc223038a5e1728a59520c6e2a69547b28da97151dc5121438cb200d86714c7e7ea4c7540b2229f554f2c04a00c802201092fd1c8c5021c853b72b28af64d653a73138ef13a5c2f20cd8bda2da92661bf86f630288b61378e9699192fd1d2c3362f68e921bf874a1bd530769f8eea69e52ffa55a8254b7cbca0d6aa5a9704e971b596722db4e873a1a7bd1d2c6d6afc450b190874ab00a14a158855e19093ca4b786ee1bc833a0ca8e9614252df852855ea5584de138967a7d152d7296a53e29752af2b7981290b52ab8e895754a5cade5b7a66690b526304196e5438cbca0d692613cbc8de2d89d1a2c18e7e58a4ecba58a3a93b0eb0a3c14e0b023808a1bf480383ba8b109bd46a14541533b28f2e09481520dc826ea94a1ee87d93327d9426f3b28f2e094826e05480f6a9488023cd8e0a0548f2e0948ecaa94a1ee2f983722bd8ec22a58a8e4384ec303d8eca3cb8252a9482022bda50a435a326054826e2008f3622683724a5a43209a80f284187a23b098b94a5cf2e3b28af60548252a94a1ee2f9837286c8b12438cbb218999b93cde1ee0dca7aa0bc87a662e9f668ac86523cda61292d832e13790af3a386fd3cdc7a62f9a1225978d3e0328ebe1b7aba53b2c26e03d81520dc8eca5f092ba3cd4ecb09b80f65f38f2e0548be60dc97ca2bda50a4e890d6432972e8c9910a1e990ae43897be24991363b28c1283b8aaaa0c97b9438caf62f9ac2a4c380f2356929684150af3cb80f609b97ca94290be42197b642b80f609b8f2e43896993b2d2aa0dc82023b2826a0c88f09438e50a435a326431a3922bd8bba09b8c3e03d81025888d664b0826a5eea9ea25750af5ed97caa9e97bd3cbc15209b90ae3cb837230f80f6ad0aa5287ba1f64ed82023808a9624596964ea50af0548be60dc826e03d8f2e9ea889aad0aa523b5880287b90ae4eb93ba4e8938e0bc87a662e9f668ac9496158a1060cb86de984940a3af50af03da702054826e3cb8be60dc8c3e9eaab42a94880287b93ba4e9aa0a0808e0286ca3aa2128bb242f938e2cb8b2a42187a688f93aa92da612418ccda3a3832e1bf4f2f03d97ce4e7a84a3cb4fe30dc848e5844f375f38f2f212972d3b2d2ae0dc820208d8232015832ea86aba5382d8365d493a26114a0388c90fd26fc3361e98e92b03ab025c148cb20993b9192cade2b292de39d980d10ee9b62aa426f3f8947605483722f9840a1eb80f61e992ba09b894210e82f615c88262a4a69a4ee8bba83090922bd90ca39790e28e0910a3af8d5a38e8e3e) (packedGroup 6 0x15ac57e15a41fb15f81f9178c5e20684deb37a81a1139c4e606844e313881a1173c5ce0684df315f8df1073c1ce06841db07681a1157c55e0685dc30e2a34160dd5f603d9835756c0f613a41e307881a1482d20a3e4a699482dcb656c4f373cd920a5959d3305495fd3e4c84a3e4520b56c8f3703d94ce72d9d329a680f64828f3613a5d339a680f6ad084e974ae88a0155d0f0c88055733cc8a16099696f5c29e8674b671b886e62db44fb2d984f96f1c6421bc5b6f6f5858a7e05b336bf9b6e1629f860e69d0d6bfda221629ac569fda7e80d5ac37929e2673359a395999a291d56c35b0852e1519f5d69fc58e7e55a6f077945160fe1c699857ab36b8cd100bc02e6bf4f2f00b8f2d59ac02e59a4fe300b8fe15dec02ea18576300ba2795d4c02e984567f00b967d4bfc02e4bf56eb00ba77d5b6c02ea3156d700ba8e55a4c02e5a456c700b96c5072c02e072569700babd95a1c02e8a4567b00b96854a8c02e4a853c700b93c54c4c02e4c4537300b9371591c02e5d8555300baa0554ac02e5b5552700ba479548c02ea3c551f00ba369546c02eae8551700ba2954dec02e4de550f00bab3d542c02e8a6550700ba8f5535c02e9f754bf00b9679529c02e88d545300ba3bd510c02e84253db00ba4b54c6c02e858530b00ba2bd4bec02e8be52f300ba2014bac02e84452df00ba10d4b6c02e8454cd300b8cd1015c02e01552d332aa9314abccdaa8a52832e68baa0fe526f00b944149ade9a166a03546ee0361689be93b6c02e9874d7f19f9cf2738a0b647880a635f8eda0dc91ba0d152537fd86be7a251bb2e8a1b6316a8353b6dce2478801e46ea56935fdce246e8ba23af867e5a59ce24788096067802273ca0b63b687d23c19232178a7c2494801e32c8ca295a86268798d7d494c67e3019ce247880a62e8a1b646e8345490c84620a95b5478c67e7389cf20b991e20cf523337f819d486c6a61ab9ef1484d5765e68dce5e151e346e9ce1477d64603d94bd475d7aa03d9779474c94235f51c300b8baa036a23684c805546ec3b6992476b1da86ae1a99ed946ce9be60098262b0983d46be2421d451ab00b8bb2af68462427476746a94e61d9955d46ac77a1d894dd468ea0a74c93b13dfd9b63df9909467c5be8595197019852647051931689b8d461c08aa6e51730029e3142ad0aa4c0926a21291c9047c04e00a804600e916ea1b811d42ad0aa46a515f03d919142ac0f642a514b3a984a5443c0f646c50ab20c9215285c4be12d8a1695b81a1174c5d279d81a13efd5523e4c0f65d44cc3326a5fd329d042414824a869ab9a11348bf302a5b522ec02e12f90a922dc93608aa7cd0e7dac27d3853a79b420b0da88762ee93d9050cbca0d688761dc8f920eb4053797949100bc02e08280522bf924208088ba31d910e05092fa47492323efa7aa9e683564b48aea8994143443802e08280522bfa7d249088ba31d88b603d9212465887a050828e0a1a95aaef8aea4754143443a7d23bf9dce7ff8aeab068499014d10e014a792b04814244392fa4b691d24c292324ab9281050c0f648491de486919646e8ade90b887a43590568d3919d014cca63308dee443802e08288b622f88ba014839e490820208b8fbe03d814248491de9968ade4784fbf3ef910d0e7c052443ac1e00b820a2c0839e080829608b81423efd232461a512474439f443820a22f88ba2aa8e023ef80f648491d6477839e4864fbf4be92da4b4930a0e7cfbe31b41433298cc237b80f648491de8ed9219014cca63308dee443802e08288b622f88ba126a1e608b81522aa924248491d6477921a38082b60af8dce4a5804b6bc894e806402f468802e46180f645c403f2519b3100bd1a222d802e014804a00f914a0e782f645791ae47a92522f784a205091d603f9a6e3a88b3e69f5253452839e45782f648491ae014803e00b804a47a8bc247492de43190d688a905649491960d6880e4675253ac6971e46e51af47488b62f58b6e4868e9220c91ad457c2f622d80f60c082fe4ba96da49b514b45280f6457439f49491d2484919e1e180fa0e7a22a43192df443ac1e2f28af631c525303d925203e910eb0781524b792314a7dbc6176c5da068520339aa0fd469eaf631e51a39e4802e014804a00fac12b0791a203d92024529212047a80a46551a345792fa4bc9232a02928140bd7c25ed88c65ee45df03d887a52a419f177819e0684f3b3a38cda1bf4a7f1e18f39283cbba30c902d200d33e3bc476b7af86be81641a306880f6283443b1daa531068c1a2283843a21e94a510eca0e0688a7e21c9509068d526283a3b228381a22ab843a46991a23b5929e547952a2b78aea200951a54594a62708bde925a0ee96994d61868e12904aa06a6d931a1fe913654888960d58bba54293db43ea34d4a7caca54a480310e8aca2b78aea547951a8a89515068ca0e2008bca31f90d641593da542929e06895054a7d29e8ce950d4f6e17628341a320c81a1200c1a22839d5a))) (q (q (packedGroup 6 0x1475cdf01da1fe2cf906e3d981c6185c0f618598316d0e1d24dc4a1f28f8a1d69bcba62ca8d564dc599348e828a6aa57af2b78aca6d097ad4ead3aa6098ad24ec53ab2bd8aca4ea57ef46c80f688d57c739f8b615ebe8062b2980d564d5fea019819525d6525928aca59554634a593f10c9c3260155453869976d4a8cb22316912e30aa90a55151e72dd9462440491b2268efa24644cb8e593e9019c066132485b54d80f65cb485721680f621551ab71e82566f94fe35f180f65644edb3468df1120c4823bf8fe23b69e6e79d9a6e62e4fe33bf8ef612084b63b69e6e36ba49279da2f210798ba9dc8ba21b686ca3af8f3a34f950d3b6c4823bf8fe212d861a8a08eda4a7a0da84292a23304fe312d808e51482b20a684f2346929d120c1e23f885a617084821378efe12d91aa5478eda9e7945146ac21e87344833f885c2078a1be77b8a620af82963bf84813f8c1e212d8fe2108889a83791aa4798a622bf821262e949669b84de5a151e716d9f6546ac89a3b5842212d80aa86f96868899f6608988b93f8c1e246a815238084b647985da9b68dae15e8db600880421078fe286c97ae56d95b24fa8c3a4b0959e2c1a2ee75ea0ee29882ca30095a626380f22b29dc2450955d5ebc4b646a815207891e61768dae15e841e00880423f897ee86c8db65eba69a566940621a878622a905286993228ea95ce30b9d795ebd1aa05481e247985da36b857a86c80329bb84ea46a8c3a12d815207885da36b857a10780220108fe25fb8db69b68e024b0a27e2c1a2ee75e8a620b382ca34f8c02a3a898e73790d67708466415986a7c7a00214c88a9479d1aa05481e2380843e36fa202123a53647997ae664a1b23cd9f2656d8c3a8a45f277c98c3a4b0a27f20495817c9e69a573a31a3599f25880d1aa054a1b236f91aa38084b6880a27d8a4d5b2a99959d89fc1524f99596566aa2230e90ca4b0910a5608e362b2a2a2562620305497ee880a69a56d940621a878622a9052869932283095ce3cb95f95fbe27e5fb620330e8152a3a90ca204910a56c8e364b08aca908959d86cd4e654088125386177811a03238aa03d69be2f68bca0da2eb867231d821159dce2a800487f21c887e5f1552b8a3a29146acefe46a821e54a8dfe8a08edb3b682760a3929d3b6c22612d9a6e514a5a202a929e0a58ed954ad1aa86c82128809497078821e0898efe3bd84b67d9a13e8488d4a5259452015951e0a48b2e2eca426298549708984b600980aa1378eda0a4967546acefe86c821212da0da46a8c22272848a5a1838a85d84de880867262e51ab3bfa1b208484b6525801e00c838651096868bc8c0e306a0e215c838600784b6078952a8a59372352aa5e46aa42699a629707885da0af8a6554ac01e12d8d4e03a937246aa42629a54973bfa0da86c821212d952a015a176137949662ea2f619c617737f9f6615c552b12d8efe836952a3bda1b2008841ea858dae8488c9a880a0ba85d6203880a29358095ae2049591880c0f688061b32bf822e2708c769698bae3bd8efe1228c0e86c628f03d97c6209984186cc41e86c6283346a14189fcf2e4fe627b33ba28188fca622978d1a2718df188ed53e35994d988de2365798ac257162372ba8aca56f623338fa66631f622f5478479883cd1a13c620386788265f161cf074a1c3107aa1586ecd56334619f03d8152610457315ca19e55f882256d61b38d484b6015952a02a8a5d868c6e21b2a129867c83a202959985dc89a4bf61673808611858ccda3a386f16f5e14a15794bd038c0e2015457f15f9bd513ec57e13e5e0315f9e0148cc57e48c614315fa2394b4c57e4b4613315fa6394abc57e4ab41a315fa57900bc02e06851e747981a13cbcf2e068561358481a10b5c57e0b5566b59a81a1523d48e068611795c81a11d2c57e1d2577b5de81a11f3c7ce06857635d881a151ed47a06853cb4f281a14bfd2fe0684e973a581a1142c50a0684dfb15f8df95b5d6d6068611315fa935843c57e867610b15fa755839c57e8835f3f7cf81a1837e1c206853734dc81a1369c57e36956cb5b281a10ecc57e0ec60bb15fa54932eccba068543f50f81a182dc57e9495def77b81a14acc57e4ac456f15f856d821c57e86e525715f92554a2c57e4a241f715f81f5817c57eaa3605b15fa0e507fc57e07f5ff715fa73950cc57e50c5f8f15fa32d7e2e3620685f8315fa27d7dbc57e9375f5f15fa2b17d5c57eaa95f4f8ab81a17d1c57e93a5a5315f9a517bcc57e8ce54d753581a17b6c57e9cf5ebf15fa7597acc57e9db5e7715fa63579bc57e9044dff15f8dfd799c57e9f25e5f15fa629796c57e9f15e2715fa56126cc57e26c46b315f86b1244c57e2444de737981a1172c5ca06845c317081a1137c4de06845b316c81a116fc5be06845c717181a116ec5ba06841e707981a116dc5b606845a716981a116bc5ae06845ab16a81a1158c562068456715981a1075c1d606844ef15f84ed13cc57e13c461b15f8619) (packedGroup 6 0x65189de3048c0229a98ca16d8c8a10da359296cc122e98c022e68a5a29789a22679eda172543b11f943959ed8ca64f98fa10d86aa37052a35c59935002d2a20028d1a81999354a8d67a4a8993159ed67a002e48a002995564ce53e32253572b78af64d5592b5ca8e261659ea15cac5967a557231b3a875428c54642856db3899f9e1609ea11f6c7da1f5a25159fc6421bb567b655859a64a55e771b9c6a3899c6554ec9522529c054edd53a4ed8ad2579565f002a841555d72a6dd554f1b5a875551e05681e85327d455432f58ebd487e0ce487951d54fd94663e8b3e658553b4ed936154dddb61609d6554cde06765852e69e55233ba9e0952add661669e314f7cbaa2e98b2e8d2539b2e78ba203b53434d0858e1669e794d0dfb61609ee94c3dc121629fb54a8c58264a508f34680a213c4f577d187de1334e6fa5d8055133df467d584ce15a4dc311f953907ac25207a4c7f52fa36e0154ab72ada0bd200cbca39baa2105ecc3a1dc81791c7c9da97385d1184c78675445df1dca2b9125c9ba2ad887a086908e113a6222e38a7911fcfbe64c871ea2f889603d84964d0847e52a8206177954e12786111c7c0f655584964d0847e52a953293b824a42f965e55346132bd9e0e8b29c3d125cfbe03d954e03d955611f85de03d871e20090d64158f5654d883a18488961259531184c47e03d94aa1c78802435905642f824a370954231f954a3d59536a54875e30c8ff638092a21548612080821a551a0ee54f92c253652a365c80f6078847e52a90aa97a87fa1008c1a831844645995320d595464e193f64dca9053d5c7ae6844dc303d871e20090ca4428e02524955531fc0f61c78802432910a380955631f94925504c7f03d95561c7847e20090be421824a380997252a8c7e54f92a2100a0c654c881254d9292177a2564f74c7f42a96463cb8822216480342aa0c24c8a3da552953e55095225c8967d1c7c0f611f94aa42a8802080954e555881254d883aa2f9532a5b824a42fa0c24c8a3da1c7480303d954e03d847e17794aa5558c3a2049536a2f95320da8c7e5508ade8f68cb637390be43090d643293de092911e415910a2f9a2aaa548bfa1d7880131fcc7e54f8bc6a8faa025514c7f42aa0ea5919546a9195491c7d54a54f8f2e55044978d394d911fcfbe03d847e54c84964f7954e2f2871e5c38c7d1c7cade2bd8aea2b295421c793412e0c89a96c449703d954e03d939a4d084962b78aea2b295421c7d53e8a89545125c0f665c83724e693421239b4642a84965518dc208b912243090ca11ea3fa54fa0fa4428c0e3068c224c2a1665b68e025508aaa8ca89360bd967a8969549125c0f64e69342ad0885a31883721239b4611f953221c90aa383a23a2f8813a8b0a3861d782f64c3954230d84961c7a4fe5528b229a1a37a3d596951c7c9ba42f901642193822e38b821c7530f04e90aa2c18e765528bba30ca4fe4c390c2356a0faa32623b383953e85991024449086869ac0a2fa8c6d859e23a38e539b03d954e2bd825211f953221c955658da42e2269f66a9490be92785520808ff685951efa94a1ee1549399370c37203d848e448954e8be953d11fd6368bd820211f80f647b93423ef997290d9f66380855255384a22bd87a255590fe90b84fe370447f0e2889e11f8c2649c885a968848603d91ee4d08fbe21aa4369b6954e2bd9e0e7698a8eaf951ef0e2a3ee68491ee8a963ef65ca4363ef838a03d9a128a9a2f67d9822e0a4954e848954634f8aca80999ba59ba2398f6cc36ace62fb92b90aa03daa769a49342550822e2bf89c211ea3fa969a3ee01556c38bd87ba49c4ccf333a2f94abc0f25b0525749592ad885eae21735f279a085d1490c25e7c9484321092415f5c35e5f5618f2b0a2151a2c68a86363bf020a8fd5eac4be5ea48b704888b51d2c7a61d25fcb7f290a9173e56e173538b4e290a98ede7f242a63b31308e5233456e7ab196e5839c1828395f8f4e29f8d178eaae17857fb302a8b956fd7fa03d95bd585c022585638b322858e671637f0d086f9585c02a00996158dac252966636303d884e21097558d4d5ce03d98098d2c0ee01563436c7858e6b2629765a859a671570b3058c125c2a2956f6dbda71c825a7fa633b567884a602632f03288b9069ddd60699c39217c85e77562ef46aa2ee1f262fb4c6a7bd8bbdf2668e62b37759dde27c9dd17a2e2b280a51ab46a9e898afdaf21669a898acc59a7a562af6e185967554c8f05494e518ce1823e9863218d801632385598a6d4a61ff588b6228c298a5da1630a62936708c295f1cb9a93157ab34f97a9591d7225f1952259157935e48152557627f4ec81524d362377d18a6501ecd0a01e620b6e38596759508f09290be3ee908ea0a8b7688262030868835874e87a83583f5052c94205261cf9b18ebd86cc3ce12860df4bc8f0582cd22a6aa83d61ea5f270969a2146ac25e46a5e8b9719c7979de6fe82c54771cb947577be4ce1509e89770e372)) (q (packedGroup 6 0x235c7be1c2977d1c3da0613598ed10cd8de13599e506bcba62e6899e55289a9031cb9a0c580be1b886ea1b58ebe3439f8d02fc1ae34880c684280c61c180be63590ee1688c8a99c99c502fc0c606b80be2e68ba62688d221c197160af98ca1688df6655431f163858a63a40c70c581ae1b98baa02fa1061b6867e3068c16031831ea118c8a1ff99ae64299aa627a6021ef945a50780f61db8c821a240c70c581ae1b98baa02fa1061c180c616985b666b990a66d99c6635a60227f84364fc40c7306831606b86e62ea80be8418b9a2e989a21b68c1632287fe03185c250f82be12840c766b990a66a98d698087be10d93e502fc31606b86e61b6867e3068c1602f9b4e66b990a66d99aa01f80c616d85ca32287fe63583131ef84363e040c706b8d227fd40bf06b8d227fd831606b86e61b6867e1c1894202f8c8a169831e66b990a66d99aa67198d610d806e27f962653b95a241987863e2831102fc9420c581ae02386e61b68e5e19f870612d8c1a3058b1a12b85521ff8b4aa11a72666b990a62199b666a99c663d82da01f88ae1ef8cee05a9bd23fb900a8538f1612c863e23588d203180be1c38e4a2ce8b362798b9610c8f812d2cc1630685521ff867e250929e34b98da637988263198e263a87be01f8f8203d84325ee92a227c89e62d282b25904b4b2c880f65f080f22c68b2e2d2945a990812a3db8056a4381568654d2f3068c1615487fe19f816241b991668099e6676843601b8d8a1ef855a55f94e23fb878634b506f3068c1615487fe19f8076135996264799ee677905f1ef8f8355f94e21e1876e0c48c8318c8f81135c07633b89fe4a1962506bc1ae13599cd06bc1ae1c18ba62e69c9e16f89aa0a7abf5135c1ae0c78f7e1359c2e8e244d72c885ca54f99c50c7c70699b41af0c5894206b8c82135989e63599ce19f8b22017990a66d9ec610d906641b95aa4178f8a3d9958e812831e2028016aaf80fa53d44d71c18b2232095d62e68ba606b89aa34384d668198ee27f8df668744d73208b9a2e981ae26889aa1c1956e1358d0e37d556fa0f8b2263a953f3ba95fa03d9839320cb9a2e981ae26a8d0e1c1894254f8c821c18b9a2e981ae26a8d0e2688f7e37d84d729685a6135553f3df98ee37d8a5a54f973137dcdf6170858a32241af0c5894206b9b4e5d28f7e2c895aa55b958e20495f955bdb4e417c7ae2c895aa19f98d6673990a66d9ec601b905e4198fa63e286a20c799aa1b2864266b877255b574b06b9b4e635843664241af1c18b225d280f659c99623ba983a6078c822c880f660e8f7e06b8f5e0ae93b9658d8ea10d991d5d2c7062c8974a57595fa64c98ea3d7954a67159335d989fe649ceea68157673ba98ed5d2ca5a250973254f8c821c197322508a5a54f8eea5788f5e3df954b0ae862554fda0663b80765898cee27f92863df85a63224a5b296954a5cc953e16898ed552cb2257e883a56a4a5b59c8a5a54fd7321688c836318b3e6384a5b2c880f684e431754fa0d62968c820c5954959cd92610d98ed54fcb9a2e989aa3a7831659c8b9a2e989aa3ac8b221aa847e54f974959ccb9a2e989aa3a7831659c976637086ab64c99261aa99f164cc6ae1b099115d9c3162ea96728419932126554b2c8990a6358f7e67386c210d954959ccb9a2e98eb226a4c832c88b2ea638a5a2e98b9a32089aa2689f8216985c2135cc8a135943f25092a3632995665198fa058843659c4c8329689422e98b9a023aade6d39e6626785a613d82ba3228cd632084a2632995665198fa05884368c54c8302384f62e6812a320a19a3364c837998a5a6d3a0d61698c8a632995665189fe4a84a5b2e98b9a3208a5a72785be79989a9296e552a238b2264299c6af28f7e67386c25d947071c18a5a2c18c12300943e29a971634690ee3228da282e543f2968a461c18b065c5a75e8e250f732290ef16298d51c1d0f60c58c1230090ee29a8b222ca90f6a95870616d8c8a27792a32c898ca651996263e816273750f71c18c1230090ee29a85c212d8b2a4dc85b62968b062508ba62ea8b9a50f90f6ac98d764a889a943dcb222cb8baa2e683421b886ea0fe99a61e347073048c0243b8a6a12d8b2a4dc8a5a2c18ba62e6870686c8d7626a47072968b0612883963048c0243b8a6a17084b62ca937216d89de2c88706a9590f564cc0f60549842628c84a5d350f764299b667398d61b08436a7e470712784a212d8c1a3048b222cb8b9a50f87a635da6463af8056a93819211a990a66a98d666b99b210d870543bc9de25084b62cb8ba62ea8b9a026977a43d812a26a90eeae9aad943bc5b232285be1728b222cb8ba62ea8b9a98986ea1b599c68478cee362993243a90ee860a14e234800601a855a1ef98a164cebca89e50f716c8c8a1728a5a2c189de2508b222cb8ba62e684a242592a2655994663e989226a8cee01888d28a790f689e8eea3a799614a8c4a26518b222cb808e669834265398fa33892a264c85be64d5933) (packedGroup 6 0x1f87be40b80f63e041b33048c022c880be862831629a81ae3068c165f181b21698c8a1ff868663898de63198da62287be0e690a51a1c3163048c022c880be8628a6a06c80c63978c1a30585a61ff8c8a06b8baa1d486861c3991662a839a679470f1698c8a06b89fe1358b221c394ee5689566041876e629470f03d8c520c097863e696a51a1cc025f18c122c880be8628a6a1a189fe1c1d3f203d94711a1d9da62a997a67987be14b941d06cc1ae5f18baa1d48c1a3058c12300834a15d862a1c281b216898c60e6988906ccb2202fa18a4f8944e51281b2638462b16898dd15dc5a2636434b16898cd0c5c34a16f809a12d8c1a3058b2e2e98baa1ff83163c6817632780567fd81fe03b434b16f9c9e06b8b9a0d29e263af44c72e681ae7278ebd0d2c34a3229c9e06b8b2202fa18a13197c615d9a0267b991e6779a1662f894e0e687be517457716385bd131c5bea1186f6799434b16f809a12d8f1a05d85767968c9e7fd93dd06bc1ae16fa1321b2809a13c8c9e15c83173068c1684987fd06bc1ae2c88b2e3a9a98e2c880be86281ae0c58c1a3058b2a2cb80c6296990619c85a60d2431779785c106bcb2202fa18a3068c161b886ca1b980c6170a13e32287fe06b967203d8b22162881e63898c62cf97c106bcc1a2c880be8628c1615487fe2c8858a63898c663b98da2cf81ad031cc023068b2202fa18a3058c1229a8a5a1698c8a1ff80c60c599323ba967267884931ef95850c5cb2265899de5cc81af1ef958d031cb2202fa18a06b80f660797ce7aa80c506bcb2202fa18aa46959a031c7be67640bf0c580beafe80be06b84c61b980c62c88492881abcd124c4c606b86e61b284920318b2202f946627799ce3ba990a67198d666a806e967843632281621ef81c6176d32e1a844c786f80bd124c0be02a81ae2c88b2e1b8834d06bc0be2e68492264982202f84922648b2251984b6afe8b2a06b937202aa59e881831686f8d262e684c63538b261768c89131c0be0c581ae306a59e3228c162ea84c61ff87521c344c702f8492264a1be2e68b25124c0be06b8b2251984b6afe8b2a4dc8a362e98b9a35d89ad06bc31602fabfa2c8946612481e206b80be2c884c699f831603197c6a1eabcd131c0beafe84922c8946612d8b2e5de81e20c584c604a81ad124c0be2c894663048c022e69d7a5448a6626198220c58baa84181ad0c5c0be2c894663048c023d0919e1c141af1289935031c1ae3a780beafe80be2c8831632080c6881a69a34b99c1031c1ae02f8d262ca8b223a686ea30694660c58c82a938c163048c0229985b632287fe64298d666a8436031431706b8b2202f94662c1898628e8ea62ea83161baa106128993e624994e63298fa15186850c5c0be3a98b2e89180be2c894662c1898628e8baa84184a259e41af02f80aa3068c160c58492260aada1b886caafe8b4a3208c8a1ff862a66a8b3a06b462b02fabfa2d28c8a2608c8202a8d2612d951200485db66a990a63599ca3649125124c0beafe80be0c585da2618c8286f87a66708b2202f946602a89869a68b9618a8c8212d8c1a2cb8baa34ba20616daa1601580d20499a6e1248efe1224d2f66e8e2a6714c832c894663048c023d085be2994b97652994e38a99363d09955176c0be3498b225198ba62ea8b9a13189ae2c1a1bea1faba612898fa62498ca10d95024da80fa50143173f18b2202f946612d8b2a0c585da320431702f95127278b9a2cb83162ca8b9634b86762c8a67e55393c266ba6028e5940534bc0be190a1bd2e5c3162c880be2eaaa4a1b58fc699fa1061768b963d085be5444c8335d93712e5d9ae980942e515876e5214b4b16c85b65444b3b03d8b95176ebfa02f431702f85daafe8c1a305831667399ae66a99c61ab85b62ce43172e68f420c545db02fabfa36f85da30580be3068b4a66a8fc654485b232287fe2e5c7be5f34b4b02f8b9a0c5c5be0c545db3008dbe02f8b225198c1217685be1c1dd7a18945db03d80be2e699aa06b83175448ebd06bcc1a30585b232287fe031c7be56640bf3068c161c1831619f80be1b886ea1b580c606b85da66b99b666aabca23589fe63585b22cecc8a1ff87be5f3969e215876e18c9025235d81e03d95e118dceea63045db06b80c617688d632245db0c580be1b585da1c081ae03184e21ba867e1c199ce66a99c639187be1728636635900e0588ff22cdc55a3608ded176c1ae0318b3632285da17299c52cdc1ae03188d716d99c5176c7060c580be1b886d603181ae23585521768ba62e6a74e26aa8569c7470f1c399a9061c18655648d766a8c1630685521ff870f1ef870e03dabd2556470faf4977106bc31603184e202f86d61ba86e2028870625084b63068c162ea85be16985c232287fe06b870e1d4843267b99de63a997e1ef870a5dd968a3d7852e26598bd1c3cb222cb8ba62e68d4636ea6f2189a74e26882be926834110ccbaa1d484321c38eea2c684d663688d66334b1b676997a)))) (q (q (q (packedGroup 6 0x6bc08605b81ad53ed5fe05495b142dc07642da17206d547301c9e75517d3da8e95457126a64d513c31266595b5512ccaa3318dee29d543f95d84d950bc82a2119839507cd124fccda237c53b719e867215784de015530f4c385a21639bc94eadf6272685ea7ed539f8fdaa154abd2ae1f2536f69882b29185357ae48c12900403f00f9b2e81a894e81c403f00f9b2a254a06d00fc94a00f534b80089467fe532f19380554cac52a7ca532767199c238799c93d7c5a23d753031509e9d4a8c5a268852871639f914a0da7e1638e2a7e452577eb8b3e74452176d9858a718519f7e4858a6f950ef1be90a9429c3462d8983d423db861629da141cddde1689b8541bc6d6a64505f6049bdd2dccc5a2dc503715ea0e295f502f1499f75403da767a08e1e1c29d6d3f1d69a50896baa7596093e6cba62caa1b918ada9a14f86293e2c27607381da5a14f8344b93553dbdb1a8889a913d9c7a21e34f5f3879bf13d0cf4238a8e267c04f437ba8e1e7bb4f335658af655f88723cc9052869a42e5664f3355fa34e5384f1f4fa815251f440b18d987e0548c8d0ccc332102a60d0cce6ba52d43270cc8325392c5266c84df75328ade4774d2f070a19274b4c8f140955d320e6da41d9272a9f40e384a968603896950d4d8426118af6610825256d8152534849e101836a22292e20d494862ac9839314d3b603d93a9210e3622108dc12e6d0a277b4b97062a1352d2d6b203d94f92ced6ce00b402b130802a013a37d2c9ce9242a8e7e3a2a1f624e8cd12c6ccfa33fa0892c5c0ea3c74a7712d84be1744a5b56c95a22ae95a527cd72a6f949b34ee884a4d348d74d3939e4ec81b289fa9ae4db48cb1e78755207c5367944753689858a6b2470f1c39f0e1499ad51c3c54214a9aa51c2c54214a9abd1b1dabe14a9b511aac7a676caba51a1c536753463732396b118ac5321519a8115fde6a7bd85366a745770949715131c4c664386ba65b44c71a5869263f431f03d831d124d8d6165996910cdf2636b8d9617443b37e487be7f343a348580f64c0431f23296410c5d34a204934d0c4c81a212957d06cd32a03d932506bc0ca015407f02f81b201f829e1b1a44d01fc1b201f82a65c585bd01fc1b216f831206b928206c85be031807e2c8a75e59797250c4de2613141b32ea8b9a2e980be2c8a18a031807e3048c0229a95d606c81ae2c580022c28aaa12d8b2a33693d906ccf5e63898ea27c98e5031c61a170407f01f80c615c85c1031c07e17081b2008809a0ec80c601f85c22c880be8628c1a3058c8a1ffaa4e16298e20c498c506cc07e88385c1031c07e42385c101fcb222cb807e03181b201f81ae2c880be8628c1230083161b6831e29a8a5a1698c8a10c84923ba83a2638991610d95e23d79a8e65143a38d4a91a23183a1124d8ee59c834a68144332c880be86286da19f87ae190843263b99f259c9a0627f839910ccd8a2c880be8628eea33a88568d4902640da1823cc9bd2378816223198e10c7c1b212d809a16f858e3228f1a05d831e7fd93de09ea4890c7c1763c685be02684b632789b215f93dd0c5c1b20c585be7db8c9e163a126322431706c8b2202fa18a06b8316a93807d0c5cc023048a6a1aa847e3ef8a765d043132cf98ed06cc07e2c880be86281b2a93973106ccb222cb80c702886d60d3407f01f99de06b99ee2c880be8629a023048c020c58a6a2ea80c63228f1a1d4997e1c281b2658a98255841b31698b9a49540c767781ae67b98ea2c880be8629a023048c0229a8c1a3058ba615487be1ff902e22999fa6559a8e9348f5e2a79a0e5f497da2b097dd01fc31606c807ea1e81ae02f8fc6351a3d501fcf1a322831e3058c1a1ff8c123008b2202fa18a29a81ae031831201f98e10c4cb2202fa18a0c4834a64599da679806e417434b3628cee01d89fe89a95a25618f66204a4b90c4cb2202fa18a03d8436645990e1ef902d031c0c6348867eaa441b30c481b23048c022c880be862831629a8c1a305834a1698c8a1ff849210c98e263697661efa8a5124c0a22c88b2e1ba834d10ccc1630685a61ff8c8a2ea81ae1d48c123008b2202fa18a29a84321248b1a679449301d89fe12444332c880be8628c123008a6a64c8636649805e3058c1a16987fe1248c890d2c1b22ea81ae1d48c123008b2202fa18a0c58a6a0d2857618a9e261c285a22c880be86298e25d997a2231979d0c4c1b23048c022c880be862831629a8b9a49581ae0c4a87a2c880be8628c1a30585a632287fe10c88ce231849263697661ef97e1124c1620e8a26a3d48f668608f326f4a27a1ef8eea6784313a1e80f20bd8baa1d48b2202fa18a63899da681997a6798fc63ba870a35688d65e789fa41c41b33048c022c880be862831629a81ae3068c1606c80c6348a0d67fdaab219f8c8a1ff8492638991667699e601b8311124c07e27f8baa1d4868664499d210d84911a1c39a03d84365e199021c2990d0e6d4ee568876e559407f2c898de63198da) (packedGroup 6 0x411e986206c76e1d942fb0be881a91645df177a3113f1c87a85b481b3f194ba20693524668af60be80f6411956221c95ce90b90be2048ff656091ee7d94fc720693524668af60be80f610f849e573a42e42f824a081a4ee21e8306a89956203c87f24fb481b0be80f62068fc6ad094ba4669046558968e37089be570904b0828765411c2fa2068fc68c2968e11f4fc70be80f620695ce46693eea8890d6415971e20c9562af78dc1284e34e1d9481b0be80f63f19581152dbd662b43a72e98c1265299f663499b90bed88a52e959e0e9978222282f90e9c7020e9854a51b42fb46692ce0bea33e51b454b567988a52e919a4b3980a1528896a2f8ed6944884a086973e56f879e62b86423a093da2e8a161152d88a52e959e466a9ae5ed43a7466959e5e083a65ff89be5a3973d0e9c3a65cf93a260243a78c285490bec2fa092988a567a3a252e42fb42f9806466959e30fa0c29428c7a5ff935246c941e2c889be3169392602973e20697b665c96c5085c35e1dc8c4657fa8e220ea9523738bf62fe84124109046412824a420911e88aa96e3bc83a60858b3e0be8a123d6aabd466d5c66004fc720495cd2d2c7861d947c73598af2a74476753f8fc603d8b4a466942253788721f194a253693d61d98bba2f194f653a950230e883aa02933a3cb94ee2b7a3da373849643294f244292c51d9cfc603d8b4a53f942253788721f194a253693d62f993765388ed60da919a4b9aa3e9d8933a53c875e1d9847e54082f220ea8ea42f90ca092910a8aaa96e2fe820253990323848e163bf88b63338cd241892fd539cbe653f8fc603d8b4a83a94ea26f8aea53d933e283aa0253b54db0da8bca1dca7611f1cfc650894de21c80f62d287c654094da8cd93d5536e1ee7d9842222683722f9ab428fa86264cc9981508c7c63f180f6508950262d94d9508cfc603d8b4a528887a4dd94e254094224f5a2561008832935847d508cfc603d937653895028c294d94ddcfc603d98e13f1cfc6508937653794e65ae884a5a0a30a92853773f19422539863658284062d28c3e466a2aa222a4fa09296ae42f8c7a8ea8bc65a894fe8f68af65a98e764dd4fc73f196a618d960a5398b4a897a33e94490ca44294fea5296b93f1d69a5398b4a18d960a944820283b96a253f83965ae884a5a08fc6666abde537569b53986365828b4a5aaa511536c83253647c75a687c653998e32049501637dde69e29cb9636c08602385e1617e19e56d57ef5698ad256c514b45297055a3e33a20ca351596df4ea5754df53780f65a355ef568815257655cb0dda1d556ec36e0c883f5507e99e2b78aea56e50f746c97ee03d95ca57a8abe57f4f5f03d95e913cd1fa54684f2108a3ea2f9837262da71a1028ed67d98f064cc862665d8bb113cc4228fa87a662da85221c8b4a9c6985d13be0026b8894e7fe411b277941e7898d2278084f2afe9ff600784ee4a7a1123a7a7e6145a7e248d85727d990f60949afe6cc811913bd41e34884f200884ee3a486da7809e2684f8e9e37f9eb2ae098ba3d7541f173941e17850f7127908d3d7d0f63d7a69a21396593d7d1ba3d79bed43dd0f61689d2610d965a6ab98da20e90721278e0e2bf95ed636d5ae56a955e38394b62ee95a64b98afe4d3565b9a6883a56c52e361094864b896594dbd36e48e58d39348a9d44cc9ba44c58cf848819d632cc9e7ae58c770b914d630c5a272058bf1629f9d43dc5a28104d9f3b6a13e3668d9e43d8c29163daf21639ac54a8d2a26bc58ab80a85a26f95893720858e718588b6008152567588703d815260958832f78d7689b586b270aa41618c36e01558471738a46174583f2259385608cf3255650ef13090ed00ac02a42a569b5a680f65385813078862543cd0f221557e37a09aba69857df24e8bb20398d555f6d0aa1e993895f4ce226c757a3370847e054974d5e7e67eaeda6754c2c2f24c2487f61a80f6054887e5e4577f3b598615ddc89a5a15773158971662e5767353a3e261e819d571c0f657141ff02681fd5d2c9429e054771b294755cedebe16c572b0ba82de1bd5717341a3b156ec0f656e567b0a8a6b21784353023a71e32684f1002d73a0d4849e002971659ea48a453400b5ceabf60d4849e0028ed629581725ca573b0d4849e5ce9716423573b5cea13e5c5a2ad5ced71641c43530d483722269f5e8bc572b82d967b5c5967a94f8ced0d4d72a03d884e8d89ef20d497995cad6ce03d884e4ee56cf06c84a24d393625b393365ca9346225887a5ce572b0d68bca1dc88769d856cf03daa5249c9f6687b82024d18552380904f21c904e5c7569f20496415a2da8a1659a2159bd66e4c6567b127a7d959cda1258d944d597c0f61d352470dda11a0fd4ddf1e9878d33bc49e61c49ff01d89fe89a8cee3628ddd40bdb5a40b9efd18ac62a4914f6f77b8f6d491da9a491a92a6a45247150924555bdb1e6c489fe689554b2b98ae257f405f058805e6349d2d54fe45e9a45513547a7b5)) (q (packedGroup 6 0x29f89b690093da0be87661388ad6754926214f9d6d278c5065088c4e4bd995e7928ee6a438c6627889e627b8a7e78e9e2a6e693da0ab8dd659e8d264e4483f2f58e929fea9423458d028b4883e8554c4356c840631aa69a14194222f094a257f90c24588ee23104f5fa08965529fcf5e60a4507277850656c8a7e44e861529fd46229f92f6591513b518850656c94fa5958a7e57f92f683090be092a69a2128fbe44e92a9518c5063e4d65e56c450703d850657f80f63e494cead094022f2842229f92f659194a29a695f643090d683e905690f8fbe93590fb29e95753e4c0f629f92f63e4959643e964660d50fb03d8f9256595fe29fa0c242f824a43e95764bd920a44ec8961e798ae935913a039955143ec0f60daa96e080a0ee5354f9303d90fa3e495f543eca7e201ac263ef4f9357f80f629fa0c242f824aa70820283ba5c929fd0fa55d95fe3e480fe03d94ce0be8bc651894a242f824a52e959653795f629f94028c2920929fc35a29f8765537c0f64bd88f24a4973650093da0d694d7a8795e9528d4a257f54bb3e488129a6546343e95763e480f6a2f850543ed5fe3e480fe03d94ce0be8bc621d836a43e8a793e4d5fe0be8bc603f95b2595aa8a42f824a4aa946256c94ba5f288969a69dae3e454bb1eb965d518c0fe5959462080821aa809829528e8ea9a6546f03da96e9399576a2f9595518d5fe0be8bc603f95b2595aa8a8f990be0da824a55da4e6a2f97c9508d5de03d98194fbdaaa1d953d7194a2994e8dafe253a7e14e4e5ee1d95377368a492817802201096611a1da7615086854dbc49a61c536717884924014b5f2d78e994d4cbdead3533b12ea87252f87914b9cb2202fa1894b3d2ce75d86c272c52cf1af86ba73551e7383805247994914a6c05652994d6157819147bc13a0be51a32ba82f9459c52e7c850f726982f9422d58a03d97bd41dc38a44d4a7b5878765113c87a0868aca383a58a11391669888b8e2fd8a7931cc40630fa58a1108b7e2e3a52a31c50032498b022f8813aa4eac362688c023048c1a34295093e7cb0224996923dccbd204ca41d320d18683d4c772708ac792582f9219d22a1d9471336f929d153e8aa524438768d9c422539c4903fc14e153985e03f87ae0be952a53e8aea2f1a5f2432910a431a39230e8766a9992ca2af8dce380838657ba50e91aa27e24587c5153d85e53e80fe1eb82fa080854e08ba27e1d9952aaa090d68c99621153c20203f985e53e87ae0be90f60e1a18e42190be9a5952913ce3ea8e340ff05380fe617438762195a503fc3863f8854e0e1814e56ba27e0beaa520809f6687b8e0257f91a213c84a23c792728a98c822f380fe2b1a7b2a1483566218f722a3a22aa569d8e1c483ad13cd5ae226884a13c974d18dc1021d9454f0e18636053ab420be8f1e57f854e080822e609a18e422a3925fc96b1153d5fead08f1e0bea2f65e4876610297d61dd8f9e15346373f8838730e82fa0e1889a9278e0205394fa4b086350e1c15255f814f0e1886603d84ea053838621980f60be8c76204958a2af876531dc38654a414f0e1814e21982fa7568c76943952a03d90022049585400cc3a3738f8ba99876531dce0203d881254a959630e8b0b4b087652bbd29e17388cb3468ded1aac0f6204952a2ba95950e1c14e21980f60be889aad090021aaa2f20d58bae0e190f631d98562f380f61d9810618487865b8a22a431aa2221c95711f3cc3a4b1438722686aa8bc83862eb8baa96ca0da400a49e380814ead0a95662e9f661088ed621980f60be883a20c8f8a4bf8dc297e84de19487661f38c764f688ca4a682be030936e0418d5a4ff946250048cb1788d024db82b66aa47cf137a12234f936e2c282be28787cd1aad002226a49ea5598ba7d98ed6053886603d9f5e08b822641da7c284890f634f8832370a2261d993b6664a6be4a69a61053c86603d82fa05386aa4d893662f18aea97c90be3fd88ca7d9aa52a2f96ce154820238087a218384fe43f48cb1aa969e21946ab053889e0e2886603d82fa47b881258d952a565879e2328aeea9d90c243590ca83ea32644292e62f992ba4b3933e5638202953826a0bd80f21aa52e7b0ba4664f952cf227a3eaac38c1a572a6ed47bc14e400c86662d8c6f20c847d05ee2125d9414f21980f60be881220e88323708c6e40084a205e889a7d9a956a94a49e4878c821378766189814eafb417b03d8fe24f9817a55650030be886631b80f620c8dc220490026088fe1400c7a60dc8be610f82fa226aa529278f36a348af240088a666ba52267a500366ca52267d4c6f03d93620c5934630e889a7d9aa52927936615482023808c6e2fac872400486721980f65804abf3838abe4b292c24408bea421ac09219c86647b52c7a8b876547bc2fa03d959a9a6889a9278aea4c88e02432910a466d2ca1d9486703d82fa219919a501886a9a68aea2d2a985466c3722f980f655e886a94d889e1e88626593486721982fa9a68aea) (packedGroup 6 0xd804219881ca76fa586a1f8cca309a2753cfc5967a44b472f08f3e2d1480f203a322b104f572f882f91b1c6c615f4f1f17386ca1ff4ee733492ea4f54e97a5596693a3cae62b495d11b4c6d23a78ced3a1df8671c85fa7fc4cef1d98c673db90a29339aed1f9cd4234f8aa51acd4ae03d962d0b5cc6603d93d109fc7a60ff41fb1e79bc507dc5e217481f68af81763a1a10d07dc5e207d85d205d809e07e8a3a0b5840e1ac8e9e09f46b317485e22449aad09fc5e207d85d205d809e07e8a3a7a2a29615c8a4e28aa4160b5840e1bc87663ac926a38a930107dc27e15c85d217881f63ac86f21f487e669441f703ca7d649a81f6247427f03ca7d63a38e9e07dc5728a585d217893ee96a89a607d8a222c18a42839aa5233b41f717485e205dabf61ac81fa07d827e462a7b64db4e8f0be894e3a792693a1c29a61c403f00f90f5376d4d221394b5375d1460be4dc730ca3dd012c04a80d4da7804894e8094d6b1eb972134ed5262a84c433058c4126ac9aa0be4c935eb9b95319cf1e5044c433098da52fcc6e6520456f3d5856d2fac5e234487612d0cebe2b5ce8e1ba8761069c2ce069800929fceb65a549ef07288a1279c5e284b85cd0b0c2c24f3800926cd8c69f645f78fe9d2912cc626186876656c81e212c82fa17d8d6656b8e023838aea2f195a65c695b62458c3a9a5aa664318dbe8e4966512cd5b212c8e02383a9ce56944b3186862607895ae12c95b247295b627995a626c8f2e56a49e718991ca000e9ce384a0ee0a189262f7a5e60008d3e3bdabc23a78d7a33488e639682ea54949b32ee8aca93f90c2432a0fa4428e3636f8a622308eea2d045f756c82fa56b92c212ccc3a56d44af5698aca56b416b1af8d6901ac61a16f85a66f384b226c9b6a01a9a2e02384f6326a716279406b16985be6f389b26da816a12ca1be70188ae12b85c270680b601a85f66fe87be6f48fee3fc8f163e382da6dca87a7088eea1a6885517dc5be26c85f66da49e717a9bb926cc4b286f85be18982960a19c0e2699a2e54e82f912cc5be18984b26da828e6e444b316f89b26ee867e1699bce12b85c2706816a2799bfa1ef9bd23fb8ff24028f8e2158eea708a87a6dc82da12c863e1c08c929c4850e68b80b20188f15279c5be17dc9b26ee85a66f385f634e8d4e17e9c1d26cc5a616f89b117ddbfe17d85f27078b926da49e317e9b6926cdbce17a9b6a17989b126fc52e1d949b36ffa4d26e4491f25382f9235cbe6ad58bb11d8c5e2a1685cd159c5c229844ff2cb969511fe2ba8c4431f0d68bca1e1a7610c5c9260be42ff7969036159aac906cd042284400b0c5933600281b20bf80f64d896ce590886eae593690bfc00a235934e4ec800a06c83164cd847e0bf938eaf7831d11fd34e4ee83164cd93b230f800a06c847e212931e4e3875eae0447f4d3800a06c93b20c593360c7e51e4e5400b0c5849e4cd847e4ec934e101800a4e589b24e38ab296f93ad002c47e4d3831612787a26d287f202284fe3e8a8860b980d20c7800a3b592fd13fc8960c7447f03d93620c5849e4cd874e11f82fa4c890d641584fe4d1887628444ff03d87a26d287f24da808a2049642225a802a21447f03d847e4d1837a2f880f61e89b4a1fc936a04d8812590a30a225aad677a447f03d847e59088124da447f21d836a1d380f63b5844e4d684fe11f876222aa2ce9d890521008bf22eea1a64eb8f8231e44ff2ac904a4eb431789f80f64d8874e0c596425b3aa523b5889a7d98372080855213f93463c18e024cc8bea24744ff15482021d3a8be380933224790be3fd860e13f87a21d543171eba27e03d8315248df66848a1ed0c5c3164da491f4c8a0c20bea24a4eb483f1a68cea3ba90f2376474f103a4391d2e8ce42e450759280f65304497b0c97cd104c3364f0440f1038f365008f5e9a695fe53e8152a8890d6415881272d959662d90f9103c40e482883e500a69a1e995fe10495b210184968c29576222a4fa21398363a48e95125cf92104c83e500920a1e9840e9a680f610498361d28e923a584e9104c0f657fa69a83090d64158812565883e500920a8c290f9103d20a20f940214194229a68c4e2188efe1d395fe03d920648389be60da0c22ee90be43090c609290828e4946e080849629fa0ea0be8ad691fa0fe2318e5e3998e623778d5a2558962248a68a24780622fd840e10496fe3718a0526fd5fe1e9850650889beae7ac0e4ae8e9223a8c062eb878e5bb8a9a1258a7d1d3d5b21018efe218940214194221e995fe1d3983626fa2eaae7ac0e4ae8e9223a95763018bae1e396ee8f48a9a092a806b08474f56c95fe101886293e9576225874d20fc506508a69a313883e03d835a57fa5c242f824a85f959672d887a111840293594da55d483f3e48c4260da69a56c884a3ef8e862138ed6101835a0e58c6a10f85065088c4e4bd8e922f595fe126a7ee2f2a33e94490be43090c621882028e4a22a3c1883e2788ee23ba9952319907e))) (q (q (packedGroup 6 0x197c9a619782f9248ca3a876491f4c39c9e4d0488f4d48ebd20dc45a11792dd1dfcbaa619476b1da9e6214b8eb27b0476b14e85263ac9f41197c65e111858a7e9465f703858a7ec46475648aca2ae9815188d5a22b895ad182cad22b98e8e03d980d125dbe2168a019120c2fa5078ada57644477009a2a7038443269891d10ed28680a43c7191864e55643a34e68ebd0d6c40e06c8c3a2ba835a4b1955d0d6caea30ea5c2432910a944a33e18291990cce4ca0d6843e0cc97ba895a94a110430f359876506cc14e03d984230f83c60be8bc68ea90ca44281b265ca69a2ba830e2188f0638091990c3c14e03d984230f83c60be8bc68ea90be421985e53481b29a6888e9a88aea101824a8aa979a5d583a211192e20d58be61e8843a225a8be4a4983e60e93da0c390923368e5e1da443b06c96710f1c14e03d81b25d5985e53498420e8843a9a683c65e6889659c443b05380f606c975661794d2610843a521a68e1d9443b05380f60e8984261794d206c97569a683c65e699723c187a2a218d4e05380f60e8984261794d206c97569a683c65e687a2454944e4a4a77a14543c71018c3e03d843a222a2aaa02948693e824a002983a42f8e768f6981d06cc14e03d84825e6985e534984206c94868cf8886af797cd06cc14e03d84825e6a30a5f3837a06c985e53498428ba983a83090be09283c6125a4e6002a6a20809355120c1b205380f661794d21019842222a2aa8cfa4fa092948660e90be0cd8a6e607a3da9a643c703da4e208197ce944a30a52141b305380f66108c3e0be8bc68ea90be092985e534a69a2ba81b20f1979a1208862225916a1258202081a6a20028afea62448305380f60be81b20f1979a610a69a2ba8c3e2f1a3aa42f824a61794d2af797ce12590de938a4e69a8948600282022bf879aa21986aa6885150f1c14e03d98429a68aea2f1985e7c594d106cc14e03d98420bea69a2ba8bc661794d260781b27c5979906cc1b20be87668baa69a359814e03d98422ba8c3e2f1a3aa431a22a8e494860418bd63a496e506cc14e03d98420bea69a2ba8c3e2f1a3aa431a392430a0fa60e9eaa91f949a0bd94860de87663598f0a258414f56d862253481b29a8a69a120800a2b483c6580814e1979579053c14e911889e0e28663306841e1219876090462306ca6a29a695b61139601120d5b69a681b29a89602120844e534448358095b69a681b29a883c6120957a94d92725018662566448356d887256d814e06ca6a29a696022b283c618895e22c18481188d5b6580a69a177e3da43590562844483383aa0d06cd6029a695b6120800a17794d221e81b20be93222baa98642f90c643590ca092a392415910a1888a7a55e462356d887a188940685fa39e1df959a100a4d6370462356d83c61fc80f21d992ca3598e02ab1a8be18841b356d83c617794d221e8b0224981b230489c2ae495e20d5a3da2b790bea56824aa278aa5177c3c656d814e08b912283b83720e295e2248940506cd5b606c94d2879814d06cd5b60f183a221e81b255e85de080822220d903a3e794060bea97aa8948370f195b657ea0c242f824aa70aa2656694062259429177e4022a882fa2baa95906cd5b60f181b2536824a501a96e1778202a568aa1120d6029a684820beaa7642f90d6092a32603f94d22bd83c693d941a93b80f250187f255e44839a68af609483c61208afa43944839a695b657884825018b4a501a3da435905656d88aa20d892332d957920dd4060f195b63f2886a5349272566448312095e1188d11a56644832f8a69a8f690d68c9905642f824a2bd95b60f18482534a4ee93da95255e80f21d7a499120cbe20f195b60e8837292ba2a6566886a22a96361d7a1020fcaa9a04d9d0d0f1c48256d83a20f1957a0de8622534889e05387a2196a4364de8c163b4997259b878d196c14e13cc7a243f8d4e2278fa22f8848e28083ce19690762ca8c1a4f684f235ea5e5196c212248878a553862610c462356d887a10f83c655e84820e8a69a580849e113a6a2188a30aa2f92923708e1238595fa40082fa2ba98f2a6146231d9959a10f849e58095b69a683c655e963610595b6113a6a221e84828ba95fa2eea0c242f90c6432824a8e4910a111a4e62e3820218882fa2ba92ca3598956380aa02a4641b306c95b50f1d60258195b60f18af6196a6a2197d99e7468a79196d5b61208252127814e0dca81257e8c3291c87650f1d5b621c8482002848e534a69a113a6a217783c641182f90f1d5b621c8702120a93a2c089269d387668c683a61db83c67d045df56d83a22ba8ade0be95e239d904a57e448356d9406120957a21c960212684a2053840e32d85de5788aca8a8a6a1120ccca12684a25b0a2f60a382921208dfa21044838bd822e9a8822608088920e296020e8a8be03f98ba7d98e02197865a5ba8836578848223996d635d89a5332c49a0e284a2580959a50195b603f889e456a6a2581866321a8aca2d2847d072c08e) (packedGroup 6 0x549b7a38380f657b8c92475882638d8fe244098ba405908618b93822e2872104ec00206681aa03f813a2c1800205480f651f98320c09b7a38380fe2f7821a40c850ea1ca652648421b00080f6054840a086a28d0d6c82606c421b87b91d63178cc29a7997ea2b413b000815203d947e60c8302312819a0d781aa6de8e0e03f821a5ac840a1dd835a0d9a74e03f8d7604e43672f7ab8a26780f22308b450d6c0f6102815251f98320c080fe146892a04ec36604e83590d9e48662e95290d6dd027429cfe38a878a741421b06a80fe04c801e03f9882147802605480f651f98320c09b7a5ac840a1dd821a029909602889a60d683631e298cd0d6ceb20e7421b2f79d0a73f9cfa1e286463ac961506ac0fe2f7815203d9b3608b8b02249a1e683a935630196b210290320dc8d8e320947e04c918660c87760c0a2d604eceb273e400306680f6000888a06a813a30fa80a6668c728cfaaf200282fa8e8824a42fa3da31eaa8a1c1980e57591da2ab8a6e2ed89262c88f722eca86a618413b066800210180f60da888a06a9816a259b7a5c4800a08682ca5d381b203d987e5ac92ee222836a1018bde04e947e126a3a29c887763ed9832406a22a2c88b7a0eba87203c9d823aca2d504ecbde9e1813aa4e87a6213a74e56e88b60158e9e5b242cb21281b1086c1aa47580f65ac800206682fa1208d6638fa5ae44041ab03d819a000888a27782ca185aaf24bb81b20daa3a23ee884a3fe910a5d3835a1e9836208682fa06a8afea6896b21438d660d98e023848e163bf8e324c68eea50243672bf89c2893a9fe088952a0bc930a9818d39086c88a08687661408365086c202086a0ee6de4367ab0ab76380a9ce6de4363066800203d888a27782ca185aaf206c884a5d3835a1e9849e0d8aa9a5ac8626143a3650d8c00a081a3a23ee8f760be96221d9435babc80f651fa7221d942cb06c8c5622280f60b28e9242a835aa02999a8cf800a0be882639d9646516435b3a480f662842cb3168b22222836a10180f62d8a4da0be88f666692ee06a82ca51f845254a800a3b596c50b2c0f606cab0262841ab0be840603d9b7a46ca519000c1aa532819a03d835a1d985020d982ca5048dda00042cb03d835e416a6ae0bd8302586abb6531400307881b203d922e5328be60b2a71a209884a58e961a0bc80027c89bb22ba949610d82fa5499cf62499185000d22e0a3800276342cb0788be606c89de03d922e5328826212963a586ab021e9861611282ca14182f610d97c6a1c8361141e0c2432910a2ee922e4248dc6397933e2308ebe9ef9496af08a6263287e63408cd1112c2f2048812e4c289ca4a643672bf8b061418abe0be436348b9bb6000caea52580020be435b532849e0028af603d8c3e0668766189a4c28d99936861941106ad4ca06691de8f690d68c981aa002849e977a9ca03c82021d98626217a36664daafea1c41ab53291de03d8df630f819a06a941206c97e61d98bca496914247982fa03ca2321418bde91441ab06a94ca03d82fa30f97e63e24357212961906ad4ca37d813a06a850638391de53280f68f690be421a45624590c24208c3e0d58d5a45188c25f98ab50d5d29606c41ab477a3da432910a03da93a35697e638f419b03d97921ac819a0d681aa1ac80f60d89446a148c725e2836642f824a112a4aa08083564d5436749ea0c28f6978e39d97850d8e33ea14435b1aca8520be8bc60d8820203d8c725e2835a0d98e02a8082fa06c8c5603d92123e24367a1482fa4c890ca4428aea466435b1ac819b002819aa1441ab03d86b2650886206ca8529278c720668e025e2800a0d98d5a06a9446897a512432820244294925e1a0ee0d682f906ac19a00280f631c978aa4e82fa2f18aea06a436738081b203d927aa1492965e183662f18bba0be96465e3436703da85206c92965e18c560d8820283b91a23b2436330fa3aa432910a42f824a066800a03d81b231c978a49e843e944844a5118862650a49e3808e160d88aae2ba8ade0be97862f8813a249a786a4ea9a22688d5a2398d0a9cb96690d8ce0206acc3e8ea90ca4428eca356a93a46682f9066c0f606c927649f8c3e101843e0818af6942884e5e5916a3daa26642f90ca06681aa2188886650a4f62df83660d88ff64428f123c5a49e3f78fee3808eca38dac0674b860d31ccaca383821a31c44eb48284ea3cd8f3f57f874e094843e12795b22ac983683090be0928f3e59744eb3cd843e57f80f6482874e094849e06c8ab260da0c242f824a13a8f3f8c2a6793c2e2ee3b4c2ca00240bf7b680be0be8c1a30599b666e89468a44e8f6999dd60989b8537ed8c26d94da710e825e6244ccb4599fe92ead4a686a8ee52d2dfa625189526b3494b7ec9faa2529ad529ec9a60be8a7a2d28da66ba4b4b25189526b94a7b2698a7a0be4ae32ae894e5a24abb3cf9be120dc45620d4a7b8099aee252a01513ecbd213e4a6f120a7863244a13a2d9f36251a8a27a4495728da995)) (q (packedGroup 5 0x59c36630f80020cc840631a80f606c834e0be8bc68ea90be432910a09ba30a0c9821a0bd882683c92a65f085722c78dc6424a47e33d88ce3978eea3b88e623cf8f6641f8aea35681667308e2e06f8f6222c421b09b80020cc837a0f6a6fa30f834e0be8bc68ea90ca442821a06a80f62f98f3eac9aba62ba849e04b82820ad87660e0966238092c90c9c26e000a2ea0cc426f00083320de83da30f834e0be8bc68ea90c68e481aa2f9826e87d89160c9a1460fd849e03c8766426840d0c9c21a00083320de826e87d893665c83da9be832659c884222593c909bc33200083da2f981aa114a77a59c889609ba885114cbe60dea1460fd849e9d481220ac812e09ba2169b2a8861f496710f6c3321e880010d3c0020cc87a208680020cc837a2f891362cba81224981aa45484520d383daacd80a6af0849d114c332000a7068c2837a9be821aa0481aa03d91523cf82f62a480020cc837a2f8821a44d8b2a2cb81b283090924328e5e3ba910a3d98d5a35e9cc24f68fea0024333000845206c800208680f612084ce897a33e944884a43890be432886222182025cb800a1d3824a442879e0cc89c22bf8a9e2e78bae2e99de9133e396120c002af784822129439120c002a2f8e022258c3e08680f6897a51221290ca0808fbe442854e5d0a0ee2c282f9086c21a06c84822099089120c21a03d800206cabde212974503fd07603f444b2e9a3750e7c38a03f889e2498bde44d8afa2c0ab0a1dfa59690d41ab06c81aa00098b605495290d5c7561d6879a19d421b0e7800203d821a128849e6cd80fe2278be20d5879a8bf8a021b78ebe13c93790d5c39e086849e00080fe03d9b36128997213ca435086c39e002800206c8c561128356114a44a31c8219114c1b221280f654aabde5d3444b0e78a72000838a03f889e198a4450d5c1b200080f60d5439f000840e0d98c720e743af20996390e7c15203d81b20d5c82658eabde0d543670d68fe203d800206cabde62843030e783026a8852e7b343031488e49066cb16145400300084ea066421b3b5965d06ac84a5e8419b066800274c419b000940200095fe000874e00080f6438965504eceea06c400304e800203f8bde054819a03d96b2102862654aaa527d9a1ee9c6933265d8bb2118a36504ec00205480f66cd813a123a3ae5468fe220597a104ec19a00081aa03f8bde05480f66cd947e0d7813a2c896b2102a8721dd821a3cb8c5a59188de18684fa1339e55086c1b2) (packedGroup 2 0x4f6a8bd000c0021e781b203d81aa05983ae000821a0e3816606a81fa5318e9219086f60ce9505086c16606a81fa5318b2206c80f60008bd60eb86425b441fb06c80f606a8166594821a0b580022cc916239788261e7963a19081fa1bda6520289505086c1aa03d80028c281660d69639))))) (packedGroup 0 0x68c1a258441ab8b492d5059d5b2000c0f606a816600082ca58641fb))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,29),(2,73744),(10,16796049557144),(11,8530454175897132),(15,8177094332321854),(18,4259574315237824585),(20,4405826601398349),(21,11152187264132),(23,1006393938201792223753),(25,10277415978813961),(26,15966718447628),(30,8212278827882633),(31,55403173),(47,1040870511846724121989677),(49,62218917),(56,523249406687883181446730884),(63,14871647055519),(70,16863832643629),(71,21891659800),(78,60013),(80,3417358248718856),(82,10463783487561),(83,63516),(84,41730589),(89,57408),(90,20081802234372),(94,16452050307215),(97,25012237366),(102,30926808231),(103,31720032396),(104,7225601766267018),(105,14317315497100),(106,7332463243785906),(107,11152188578441),(108,124),(110,1894366523040995850),(112,9434640312967181),(114,2245393137985586275977),(115,19498604076),(117,27551667756),(118,19498601004),(120,27552717356),(121,27551664684),(122,9708002892305),(125,16242136139821),(126,8530313918377634),(127,12185530866221),(130,3418733986730527),(133,79347217931092528206496629797392),(142,10876906703889),(156,27686410889),(159,12459740310664),(176,12116140038280),(181,21246262296),(190,102472),(191,25550214799),(192,4293912199201610793),(193,3982508164915720),(195,29676105),(196,24997298229),(197,54365768),(199,3417359190867481),(210,1884922413485256357901),(212,12529402450477),(213,2235485325526850415762),(216,16454879103116),(225,4186247605340115470),(230,14043220832796),(231,28105862815),(232,4403688677339369607),(233,14527781183550),(234,1154671719863685752840),(236,7330605128261691),(241,6380691879652380),(258,24469340199),(260,7614486229103240),(268,16455679172772),(270,8317829131051053),(272,4186672290892909065),(273,4186672291437912076),(274,31999237774),(275,7778340733471),(287,3418390391189529),(292,14523474974765),(293,8317004489459757),(299,14171400077340),(300,14321212227612),(305,14523743414325),(306,25004376088),(309,7500104750605),(311,24336730668),(312,30783392300),(313,30779181612),(314,78448),(315,4186249671487820350),(319,3898087737656153220),(322,3843764788502817324),(338,3429327794382374956),(343,25143612972),(344,31590274604),(345,3754221179067766828),(346,25009394733),(347,16109940594221),(348,95277),(349,46422545),(351,2180900993045969785380),(353,9434640181114893),(355,8315629293558280),(361,23801449004),(362,23801436716),(363,31856088620),(364,22994557484),(365,31854512684),(366,31854500396),(367,23799863852),(368,31856085548),(369,31856073260),(370,31852927532),(371,23666968716),(372,31721608356),(373,22962928652814),(374,18501257946645),(375,3982510187117623),(376,31721605260),(381,2923973004637047940),(386,14183622287889),(388,9856649441587734),(390,90669),(392,14029661681681),(394,8175441031532585),(396,7009645431614101547),(397,19145225),(402,1968296401388114862673),(406,4311891138064495169),(407,2143576215278346870829),(411,12806297577125),(417,4185192351471260169),(418,9714810559146505),(423,8599298715445768),(426,12798621160001),(428,24469072926),(433,2180900993045969785352),(436,8632633458247816),(449,27420301336),(450,4257248014376391205),(451,4185333223152701989),(452,23666956397),(455,7262026715973770),(457,16039875521668),(466,13081173118623),(467,57360),(468,3320640307994843656),(472,15695467333772),(473,40),(474,4204684631569617417),(479,28369829518),(485,31332607143),(494,21648973449),(497,5912704602286346769),(499,4404723056930329),(502,4276815278063314573),(506,17273063298706),(512,4404721038930452),(515,813100180929024369166),(518,17068599),(519,1570969413876101433353),(525,5710953495465092),(527,2111632779948615212),(528,92205),(533,21732012877868),(534,25011713076),(537,15967660887204),(543,25012289087),(547,8600960361656452),(558,11770663865476),(559,17280318675652),(562,31871047845),(565,14457715389593),(578,15695472822345),(580,32122935853),(582,7755018630151834),(583,4259610324386750509),(584,8036633468541572),(594,2143576215277801607722),(597,16315025033860),(618,8177644358144072),(620,12117486934573),(623,14962185),(632,4184346270688630284),(633,12805488057996),(635,903690866350530418513028),(636,7330466070831149),(639,2021452477180426253),(643,2256100293731461709),(644,2143576215694697599533),(645,46220940),(647,8812407778810522),(662,14183613890588),(669,61956259),(670,15970887360648),(671,3790002927553025156),(684,28635906201),(685,5984586895491635780),(686,6908253605759021),(687,7778340737577),(689,16383207117896),(693,8634214274640524),(696,1810957233237235372589),(699,16107784197260),(710,8600956042267173),(713,16867734662279),(717,2752842315492876113418),(718,1145021189668403199945772),(720,2143720612908985559692),(722,3753902727493882410),(727,8636831928510613),(729,7614487974996645),(732,7508385101866661),(736,25140739726),(737,8390126317134441),(741,17209452222091),(742,2143143165613815648777),(746,293948973920147412584273349764),(762,16863698438284),(764,7755226537093797),(784,17280458143789),(788,27686658641),(793,8175442373709865),(795,47249985),(797,16383207119432),(799,3898089181165456516),(803,12515545468444),(804,27702387281),(809,11302786410495502),(814,8319547656459308),(816,62769870),(818,3753480931365638665),(819,16730300184245),(820,16661580728482),(827,15967660886152),(843,1006718690026908033037),(858,16654990649915),(863,8597655644089909),(867,3754289208930147460),(871,4277165125421045805),(873,2180468999738568745481),(880,47212572),(881,6677622720532),(885,15969545162824),(886,21223201310),(887,32810035865),(889,31871310380),(890,31869737516),(892,31871060013),(894,8315625536510478),(895,32122934317),(898,16792295903877),(917,14181892697743),(923,2309813295282202938500),(928,33618226869),(929,8386548607818808),(931,7330465533988881),(933,2125489549236556597292),(944,16384278494358),(948,7330463118069776),(950,31871027757),(953,1107159246434772405783684),(960,8424211452886699),(962,7330466205603976),(967,2309218223305695769740),(968,4124415236532245),(972,6550966796826641),(973,40165406),(974,15765799529108),(976,4295744672762221092),(981,56963656),(983,41476126),(985,32810036889),(991,8599512952154197),(998,4295675961901141154),(1002,7190406769177628),(1003,7435331997561385),(1004,8213655783550089),(1009,19662502638097),(1016,48807994),(1017,6203878423163433),(1027,1126104123916024759247401),(1035,2254687969340810121257),(1037,25550214794),(1042,6677214817823),(1043,3874755088757262),(1047,6697148178529325),(1048,8072089358905989),(1051,28501166741),(1052,16241460844589),(1058,27697650746),(1059,12117486934061),(1065,8599098481519241),(1066,92323),(1067,15761503766676),(1069,1006863192241060452874),(1083,32792200852),(1085,15970887340104),(1091,24470389302),(1099,17208511928986),(1100,11759358618409489),(1106,23933823029),(1111,21918941726),(1113,3753198757645406729),(1116,8317828323123245),(1124,7329363329851437),(1125,1966105741225107465),(1127,7330466876137517),(1129,24217763496528),(1130,7330463118008841),(1131,4168940335895766166),(1134,8319478390640685),(1136,2309812767516221054596),(1140,31333140553),(1141,53533280),(1142,53560908),(1143,27421874206),(1144,8597653224753205),(1145,8605126663757),(1147,20573393480),(1150,83552),(1152,4404723729076789),(1157,6204150894320142),(1158,8599302473544245),(1159,3429326967198006916),(1160,3982505344770574),(1161,1894364806262034950),(1164,8425304774218797),(1167,523249360643643884221522985),(1168,6202088489230863),(1169,7614280197548167),(1170,7614283567148175),(1171,7614280339639943),(1172,8597654838734901),(1173,2180252614335055047210),(1175,12735559834249),(1179,6697904098577540),(1184,2180902471618795985453),(1186,14385358901805),(1191,31721608332),(1192,8315625267026440),(1195,2143575792794359341097),(1196,19230167597),(1197,3320923432239000072),(1200,3983406231753257),(1203,16789606049845),(1204,62211629),(1206,4151346568494662810),(1207,3428446531646721156),(1209,55413413),(1212,33749059746),(1214,7506731262612614),(1215,4510297528240506924),(1217,8601226096736776),(1220,1021943322284477345501828),(1222,16867739134626),(1223,3419213808808468),(1225,8390129547567217),(1226,4257601919681581605),(1227,3375073215187061892),(1230,14871636546692),(1231,6636911137052222032),(1234,4186249671473402430),(1236,30658628228),(1241,2309542904346119313453),(1244,8530935485383724),(1245,4295779862920905773),(1250,64057507),(1254,14934443888775),(1255,4258730507979266187),(1256,1810957444343467905581),(1257,13378667733375053),(1258,4258728102260693072),(1261,1144494573170383030651948),(1265,1144938179460811415438490),(1266,17205419644460),(1270,16662251282082),(1271,3806889842917838980),(1275,15966584522888),(1276,31869457965),(1278,14588955636252),(1280,39903256),(1285,4186670233060135433),(1291,28476205613),(1292,26488162861),(1293,16245767637147),(1295,9471475030444548),(1296,6696184768699524),(1298,53567651),(1299,48791605),(1300,29497458204697),(1301,6485215704852533),(1303,8531072646991522),(1306,8142461861980327),(1308,923131247141161277962),(1309,24877289125),(1310,7367647746410540),(1314,25012813877),(1315,7332463237215788),(1321,12872326122628),(1322,8317827517816877),(1324,12803046143006),(1327,12597447169156),(1329,28495620126),(1330,41467934),(1347,8248979199191714),(1348,3374403406045713540),(1349,4511351342360238724),(1351,11153935504516),(1352,8597652681054776),(1354,95328),(1355,8175854962135099),(1356,4257883401645774889),(1357,7330053759213613),(1359,44988406345),(1360,32810052280),(1361,2180901838849315994665),(1362,21273105),(1365,2180251839729113278988),(1371,2180253106369050472456),(1390,7612493088499336),(1398,53526604),(1401,2199349215276430545934),(1407,57440),(1417,22279759104525),(1418,25146773151),(1420,22279225379337),(1427,3897807777736764478),(1430,3717980176168590892),(1436,95412),(1437,4186037594719822398),(1439,6592146573707412),(1441,3428446532183594116),(1445,3898512424428180612),(1453,7755017959060618),(1455,28642216117),(1462,2198339071537548927533),(1469,14177425957391),(1473,12668317542453),(1474,2254762352961772911208),(1477,16867739946163),(1482,16792295911059),(1486,31317641869),(1490,32935062089),(1492,7294318956584580),(1496,1144975108447993510577196),(1498,3027142627265470812697),(1499,24206058496025),(1500,4421741424143056428),(1501,3374403336655148164),(1502,7223948466261036),(1503,65885839),(1508,24469340214),(1511,16038126495881),(1514,16662252603563),(1524,2180035242878296158216),(1526,64046745),(1527,8389854536770695),(1528,1126104125393906362802729),(1530,8812409121240235),(1531,14167100635153),(1533,4259575133021458512),(1534,29711230122),(1540,27561105964),(1553,14389931496612),(1554,14183645110865),(1558,7614282085002919),(1560,5710402661452932),(1562,15902170782350),(1563,14164809490959),(1566,16454879893135),(1571,9432439138818569),(1578,8317829123186733),(1583,8385998030920205),(1590,31721591429),(1591,8598479471454293),(1606,4403689503316824149),(1610,2198915743396084865549),(1611,3320641684015961113),(1640,2254039803252123413037),(1663,16239850231853),(1670,923708835994545429002),(1682,3699934615313933),(1688,4186670233074835497),(1707,8390129546780785),(1712,4403830238657697877),(1744,4403867765539685420),(1747,31856085641),(1755,6274935713457197),(1758,54050894),(1782,3753480928160149521),(1827,16039726617222),(1837,47243329),(1843,14523476559917),(1878,24997322817),(1904,8106727068495015),(1947,32122936877),(1954,8317829129478189),(1974,31316054573),(1986,3754291133480246404),(1999,6486386620566060),(2018,1569452054015525235495980),(2034,28502476440),(2045,30644965933),(2070,32140284461),(2081,31871062573),(2092,2143107278382960814633),(2098,16039743163045),(2100,969248001152232199177),(2103,16386165406882),(2114,30644967981),(2116,62246445),(2117,6556409885693996),(2128,32140281901),(2141,4403832719008655473),(2147,22967492579854),(2152,12737439940243),(2160,7224499967170699),(2163,8600954440322180),(2164,4421140127780516502),(2173,55938198),(2174,17280318675596),(2176,7572182309407),(2178,7329640900239405),(2179,31852922925),(2181,12393172768900),(2182,32124524173),(2187,2923973005173920900),(2189,4259152931307984941),(2191,3970500135323244589),(2208,32140249645),(2214,4510191359877516420),(2219,12116681627693),(2220,8317831817019469),(2232,16245362603660),(2241,14457707508361),(2251,11770663867012),(2252,32139222187),(2256,4257883673281452552),(2266,27686406673),(2268,14321488055943),(2274,16246162674733),(2285,48318100),(2287,20075361884197),(2288,6023401176773467722),(2289,14868009003144),(2294,47274312269),(2298,13078081647246),(2301,16245767616140),(2306,17280317884556),(2313,56986277),(2320,28105056329),(2340,31451845677),(2345,31327866533),(2407,31861331621),(2420,8176267006382153),(2427,8174891006234665),(2429,7438219820994577),(2482,24608591001),(2509,2255783219915169837),(2514,55922326),(2533,4403830240805181525),(2580,47759414),(2611,13081847090847)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (packedGroup 6 0x36f80f68c490be421831e0d3843e061889e0e2835a46f891610393822a08366080848a83685725dea3f5104cbb20be877e1ee99490e9c3e210f81860c7834e0e280f60e583160e988620f68bb2306877e58f82d208b43a70c5831e0d3835a0538fe20e983da0f8843e061838a2ec43a730483a62a78af608b431f0f880f63f8887a0c7435b05383e23f880f62aba31242f824a0d6834e3f1844e1d690890d6caae3f880f68c490ca442814e0f8843e06183960d682020e28aae227ab0e121848a38082d20af82aa1078e3640d87110d6c0f60f8843e06183960d6908a1d682d20e2889eaf88a8e121435b0f88fe203d8aae8c490be421814e2f28e0e9558a820d98b8e1f9880e1d9420f2708205054cdbe37489b103dcfe20d6800255f843e06180f6054820e12787f1083cbe606c800255f843e06191be10489162e9820e03f9089104c89e0deab0a2eca436306865a8ee420f03d8ace0838412a5aa0c242f90862a08e0e0534413000957e10f818605484122c041531e680f61e88afea5aa2ea21681521279489054c79a2bfa96a8ba81b2054957e2c0c8322164aff1e6837a03c91be03d8bba06c83e2a3a90d68c98afe0538af609a82022278486196ab0d2bfc0f606c8bbaa3a90d68c9834e03ca502053479b1e68185258cbc683f88c639789623568f652bee11a2ec81461b74ab70f7878e185a3052a4d46642ba1d929cc3161d68aa50c7c31e1d9479b10f83e103dc00203d957e10f818659c841256381b2000957e3f8843e06196721e680f62f987f2280848e0bda0c20d390924328e5e4428f663568eea30e800255f814e113933e9ee8e324228aae3ea8e0231d4a6f1a99fe9104cbda1044a032f9a3c5257cd6605348772ba814d03dd67203d83e3000957d0f1c21e17d40f7048812e46f8876015ab7246f812e0488876015832210f81861e680f60f186ee1bd8d222cb837a3f889a60ac82b60f891ae1d9814e2ba8d66474a02521dc43e061879a0de8fe21d989a621d82b20ad83ce0f8814e2ba8d6666ea0263ce8fb121dc9a61d98fe210f818621d80f68b7958e83090c68e48c322f180f228082ba0538aea35992c2257a39a38089162a99089280c79a0de89a62f1812204b80f264d857207382ce2f9ab262ab8bb20bda1522458e5e2578d5a87348770a1828a08897b2422486f34788e9177c40e2ec443f3f8886e10f835a59c8fe203d85de5638876412834d21dd1be05387a62f98fe212383720feab721d9812e26993122af908910fc43e3f845df3f885de10f8359177cfe259c8a020d38876ac0814e1778365280c48e2ac49b30788a6121bc0f63cc477310188e11d3c3162a9443f1dc81b2acbaa21105c3da0c582f9094c2fa47c88dd053c1661d3814e10f8f3650082d210582527d9a1ee49ca5b21548e0255d82024134253094816513ac81206c44170538166226825375681b1081c3162a7414f05995fe3d780f60538206565841621ba256094420757f8f5e03d814e1d3820621e9cb6329abde22a95761dc825313a9401051c25205149af094a441240c252240413f094813d128c2522c342430948241042c252042449f094849d0b4c252128400b0b480090b1c2c600242cf0b380091f9c7e6002475b1d6800904cc13200241270498009269d1ee00241e30788009077c1de00249a32bf80090a4c29200242ab0aa80090afc2be00242a70a9800909dc27600242970a580090abc2ae002427b09e80090a3c28e00242b30ac80090a2c28a00242b70ad80090aec2ba002429f0a780090a8c2a20024227089800908ac22a002422f08b8009087c21e00241cf0738009076c1da00241d307480090a6c29a00241230488009123c48e002412f04b8009088c22200242830a080090a1c286002476b1da9415267c4be4ed421b0868c51266da4243d468703c8685265c4be4dd454ba558549264c4225dd45935dc9f65017c592017498f36f9281262d2ae18a49873568b99260c59234b497f300970925ecede3c349772ee8dc525ccc0a310496f26c908d21fc87e650496b12f945d259cc362ad494312f921d24be95649b4923027892124ad96651349273398b190c4c8320c4490f343a87d241c4b643b41472508145240c9422c448ef250890123ac94224348e725089050bec9ae0be48e326782f9237c9a20be48cf23a82f922dcafa0be48b326082f9217c9860be484b23782f9205c8e60be47e72c182f91d6cb020be475726282f904cc1320be472325d82f91b7c96e0be467725a82f9198c9660be464b23882f9191c8ee0be462735d82f9185c97a0be460f26682f9153cd7a0be450725c82f913ec9920be44f326582f9133c97e0be448326382f9049c1260be412b04a82f904dc1360be44532f482f9103c92e0be440724a82f90f6cbde0be43af42a8cd10e3d78603d95650e0d44603d93e10d9d7ba03d95850d6d45a03d93e50d3d4b258e43335e280f655a432746080f645b42cb443927909bd15e48b421b1929849) (packedGroup 6 0x20583da0d282ee3bf8efa78d900610d94a612e83a510dc05e75980720349db6058953603d81b224a8826ada84d90bbc0d276d9e0e24b87b603d400778b814e0c380d20179536652809e1719e323879e3600181d62938a2a0f68ef63bf8c2a10482ee13080560d2c40e84682f9001c0d201795361719e320539e2e3879e3610d809e8768442a5680d201795367599db61ed80063ba834a78e44430179d661af86ba78e8daa7314007215902a409a15e8608006a404437034805e54d9d6676d8d1e78e8eea1af8efe78387b6215902a409a15e860816a001c0066f4434b3a482d9017c0d276d81a601791721629b4e6e39c9e07f8a52a0f405f06980d276d85be1709b8e78c805e0d29e2e343aade01e9e1e13591d234f8d4678d83a717b9d8d01ec07a5e7434b06987661709e3216f9b8e0349db60d29e1e1358d6600089fd0d2c1a601787661709e321109dfe14c9d8e9bc83a678d405f06985be6e39a7212a9c460179dfe0d29e2e15187650d2d06a26f9d8d017da7206985c278c85be6e380d276d84427878a6207f84d62439cc61d98436040834a1eb805d110c1a60349db61709e3236285be6e380aa349a1bea1f86ca731912677c41ff78b9a721109e1d034c1fe113a20a03485ae069465b0008851034c44e75981fe0349a726e384aa711876618cc5261509d8e41a9e2d181d19676344ab08082560b140d3053844e07f85e278c9b8e7598072882a2720a19c460348fd23d8aab637381b1034c44e7598cf207f9b8e01ca20a13690b219f86921a99cc677c9dfe02280d1113c44e16981a5113c1fe464a13e78c41ff07f81a50eec00256841ff0ee85aa9ad81fe52a43bb71181a694f85aa88694aa78d8f1a1819d8d0b6c00237041a71d98063018806e06987ee0ee80f22039c2e0b6998d018c06e06987ee0ee873a25b806232e82db77786e6196406318c80f6069806e1fb83ba2439cba018844e75f80ba12a873a768896e70b8eba6e1816210d868e77197fa1a582da37084de1b99de687786a2255901277488ae3c9468f01b81a61fb83ba2439cba1b28eaa37086c277946331ce9da20ee81a61fb87ae18ca5b90eec1a61139d7e14b9dc9069c73a01b9a6606985d24a78d0e0ee9c8e1dc80ce64d8fb10eec68e01b8e9e0ee468f0699ddd0eec06e699873a06985d2343814e0ee8d3e47484fa1cd896e32e867e1139d7e7689dca7799dd28ac8d8a33a8eea4ef8de272e90ea1b58fa696e868e77143bb775998a77841a70699c2e1e641a701b8d02699873a173808e64d885a069810a47481462f980ce95641a71ce9da21139d7e64d806e173aade19f808e2858d02183861613e84f277481a6032813e17b9de234f8d964c68cd27798e422ec8f220ee9cb9216db861ce85ce01b8d0269989b213c885a77549b31ce9da21139d7e01b91d234f8ffd216c73a768816201baade25b84fa77489f601d81be3d68f52853a1822348c8633d855a77986da96e483fa2f80f51cec73a699844e75f852e1cd9dc9203ce8e00247ef1fb852675547ef1139d7d1cec73a1e6c06e3ac879a77247bb05d81ed1e6c44e75f8522755473b1dc99361ce47733ab806d1cec06eab7808e113873a19b877240786d69b2477301b808eab78736343873a19b83f27b691d232ca55a84683ba26787991cec06e5ce808e34384f2069a32e1dc82de1ce477301baade1cd808e5ce84f2069a32e1dc82ea1e6ce9e1bd477301b8d0e1cecfb201b43f30c8836e0fc47373ac806d19be11a05246135489e05113c06e0d49936929435301b8d467558352772853a9c59a650d4d93601b8d469d385163ae924d0c6c2e60f586ce98f40d30b9a63101bc61277680d24349d7e14a9d5676f9de6023844e25b9da20d49c2e346a85e6e1a87e19f86ca0589cba771a5ba0b6806e10d86a24048f623ca81c60c689de2cc8116637435314a9d5676f835277946331b280f619b87b61ca9dcd113ddbe779a13e0d4c13a77740d3184863277183521cd841277387b203d844e97b80d29bba8bd113e13e9d79dde11382c276f865b04e9de5113cb92113435318c9dc6184a71214390329c6a5ee0b0801e778835270ba75eaae9dde463a5ba7798d8620f4633184872e51da71297b43531468352afea5d237546133d3873a7769dca1519a66023865a034861270b8d1aa179b867fd867e16da712768816202387028739896a1e9dc696e9cba18c8f52aaf473b7768fe6772465b3d3808e034813e0518f5664d86591c4c81203d465b9c4837a72f46137769dca1519a6614c9d7e034a6ee113d18e053443f6ab814d104dda60f8c7ee03d43a7387814d0d9c72e1cd873aac2ab166168c1a64e87f61ec80f50d6c3161d688dd0d3cade053431f1898771061d3da2a640f703d8fe20f881861d9814e04193222ba8d66431a39288aaac6184418705383e210f81863f880f60e5835a0c7834e0e283a64228aca383aa9e38e889e35683660f684110d9c14e3f883a64228aca38383e2aa78e36)) (q (packedGroup 6 0x5f4814d071da926c7859a33c9ade0538d3e629a21a36ba122689807232084da3f38fd23e38f628a781c668f8a8e9b681826c587ae27e88560708eea2bc9b2658985926c4823a1d58fd9071dade8869a2601c9b1e33c859a1368fd23d882020568b8a09689b207189de55b89ae22c4c836a486be4ad97166c94c7b6a4867e1af92b60eb8e526c94b4b68f9aca17e9b21252cb4a2524c730118241000c0029d14c6b000a72912cc00212c44af00084ad188c0021884c5700097ed314c00242d4c4b0009471310c0023234c3f000a7a1260c0022604a5b0008a590e6c0020e64c33000986d047c0020474be3000a9f92f7c0025bd4bdb00093f92f4c0028344bb7000988d2e6c0026924b8f0009a1906ec00206e468b0008689161c002161459f000859d2e2c0028f34b7f00091e92dec00247241b700081b5071c00207141c300081c12d8c0025694b5f00095f12d3c0024ff4b47000955d2c6c00256a4b1700093e92c4c00247f4b0f00091cd2c2c0024714b0700091f52c0c00252d4aff3458df12b2dfce1ec9ffd27fce9e18a49bf036823913fc4fe015479b000814e2b28a6226fa1be37087661e689fe2bf877235984060f682fa89c82b24b34aff27f879a1d98aca298a1be26f8cb232690aaaa48e9a2d38c5a23d884a29989ca4ce8afe846814619b80560ac8ea6aa54aff3a9862927fcaca2988cb23268b5e0008aca29880a6ab58c9a4d489fe1e68766370a1be0538ebe2bf8b022eca24235297e12c0c3d64294aff42a94be2bf479b0008dc22b28a6286f8c9a42a86261e689fe029974a4d4aad695694be4788aff0ef87a91e6c0023508dc22b28a6286f8cb23268afe29989ca2b38e9a3aa88f687d879a5c14aff32c8c9a3168e9a2b3ceb27384acb21080020538c9a07881e613d8dc206c87666048aca34f8d4e48a8ace3a9a1752b3ceea1af9e9d2b2c00206c8dc2053843e1898d4220c8af2893a9f25694a830f688e127fca6201089ca976a21d26fca6286f85e126cdb160959c8925bcaf2255c2d2001491b3a99705243c002370aad613148af2469685216cf562f688e9213c84e3ac9cf26619d15214c2d2069484f80f869a7f4484789c929d20ac406ac2482789c85e11e6d0aa0ba94be9a9477373a9d421ae9efd0efc37a0ef8d7d1a8c1361a8473b2eb83c20be47379da950d1b4d75208346a304a80551a3c7a60cb84de7cf86d21bf427f0dd812209f46331e9ab72015832e04b83e9177c376177460b3269851148c3d20b4425f89c825d134db5e38a9b55097c14e18c852209784d26bd8e226bca53e17e9ac5148c14e18c852272198f63889c8294f8d0271885ee1e5a30d148c63205385223888e2671f86a2728452318c814e7298e2a72186a272a44d318c8aae0538af21d38ae61a3852289c9de210fa03a94f860a8079c2e7a896da134852a14f9f2e4978e851a5cbaa15c460b0538a52182452389c814e2bc8ae61cd80861a5817607a84fa80785b27a884d29c39f2e1488eb27fc46976729f9e174a4a61a5473794f86a27e7a70e1a5c5ea7cb468f18c8aae0538e2238986961a346a315d85c51a5e53e89c869617e9f951a5e53e9c397a51a3e27210fa70e45e46330538632096868e3888e261a5a2726fb469789c9bea6358d021e5917d1a3c25a89c9bf118cc63289c9c8518cc14e388863289c9c8118cc14e3898aae2bc868e18c8ae689c9c7e63d8d021e59c5e1a593f2485469713e9c761a59c5284f85ee718469713485223ac9bd91a3caae89c91a918cc63289c924118ce27268e460703d9b0262c87be30a8db66b4453b10182f914cc53220e88465d1453360b882a5d744d702681e9130ca3624244ab453891241c444f75c9e4214a9d99110cba22eb88e110dd2ce0b9a5410e9cd3e474434b00095ad0bbc502a1441ff26987f106fd1d23508d3e89340d3213883a56b4007034800677f40d306f8766034805e7599db614f852278b9d8e9bc906a07f9e35001c1be1d9814e00180d20179db63ac8eb678ba462359a6f20c79e3685681ff17e9c4506fc7660179d6600180d276d9a7207f852618c853a7639c4677f85f29d09e0d019c0d20e99db5001c05e034806600181171748a5217340070179d6601981162949b8e01c80d276d8162277800654da27206f8f5a857816a3a79e39045c0d20179536604819d019c00634280d20179536759994a99d9a7201985d20679e32027890a1e5a2721814067001a67669c844234280d201795367599db606985c66e3816212a9c4618c906a0199d8e3f085ee8609e362cd87b6a564007069805e7599e2e33980d254d9db6053830e001819e6e38d1605880720bb84421368fd23d8834a876a55e045801e0089cc669caabe12a9c4610582410d2c0d2017819e6e39e2e0349db601795360589d6633980721368fc28608b361eb8fd640f814e9a781b259c952a78d88262048ab234c85fa9d184ca4888d710bbc0066e3805e034819e78b814e0c39d663399db665289de) (packedGroup 6 0x1f9884a1d981e201e80f64b98ed299f81261b7885a3af88365a5838a11986da272819242ea59e21f954659d8ac905fc0aa34993524b984b6089821e11880560ec832104ec36e07880d601e80aa34992e612d81a617085a61ce813a4d4817e1c9879235b8412228879e27b485b02a92e62ec866e1b7417f05f82ba0a1939d05fc0f602a8d264b9935205f87e623a88baaed86d610496d2228417f053885a0b1413b05380f602a84b604e94be272817e0648296216c22201784ea12b417f1d980aa349a3f61f982ba23a81b23a4930604188122c5413b2e880f6228841205f86ca1b686d604e979e3af473b06985a60db81e202a84b61ce951e107821ea85473b06985c20db81e202a84b60f1873a0ae82868fda22d1cec36e07884b602a83c634983faa1e83b2015822688b89faaed88e90fec72602a8d264b984b60fea87e8689352aed80562ec88ea103472702a92e61c943fb02a8d2622343f34a790ce5ad8a32316800a99f843d0f1c0320f143b3a1e86da84a436f89c81a603582d104ec36e785813a786436f22987b664b8b150c8cebe19d8bb105fc4121b29df9035c4b602a817e0fe812a2698d2621692e6035977a0db8af9035c0aa05f83fa2698d2621692e603583722be40d705f83fa13e89a61278dde05f83fa2698322217807a03d9dbe1b680d62728a6684f85c20fc83b11b9e0363baa03d05fc17e0fe8d2602a885a12d8c821b9a87a39395ba0fa83f60dd83725de849e1f9a1fa1ce86264dc4c8305f83fa34984b61e9878e18992f125debaa25d417f34980aa21684b605f81e216f87a656e8c825de417f0fe884a0c88d2602a885a01e92e623087a6177817d25dc1b203d952a20489762c6417f03d84b656e80562728c2a05f841e27e849e0fa82c20bd85c229981b254a8aae204a3822c649fb1f98ed2170a3f50fecd2602aab0223a432334980aa31688ea2928a4e28c807a0c883fa26989fa2d2d29e0608f0927ec1b203d894b20484b10fec1b203d83f289c929e06088120838c3271e43f30fe814d0c8c3221e98d2602a8c5a23a89a621692e612d95ba252432334980aa31688ea216807a4b984b61e983f20c8894b17780550fecaf654a43f334980aa3168a4a28c885a035849e0dc83f699f83f2838aab210f43f32928a4e21140d734980aa21683f20fe407b03589fa12d80aa0bc92e63b58b4a0158d26216807a25284b602a8056349885a4b9a119320cd2602a885a4b9894b25285dd31ecaf2359a0252d2c42a075855e401929d0fecd2602a885a12d80560dd83fa1a888ea22ea2d90fec3eea1f83f927ec0d6214807926cc2d2018494b053876602a8d2623a8af204087ca28d9af23a4aa7206c40d789c807b035807924ec28206940df032814901eced602a8d264b984b61d9807a28d87e628c8a1a268894a05388ea30a842252981b2037849a3a493060418b4e1678c3a4b048bbaaea87e87840df02a8d2621683762da83361b983f501ec1e2037807a3b440df0788ed602a8d2612d85c2169807a8fd87fa1ff89fa0b186420378c5a23a840e22e889a12648bb02a8d264b988b9037e3f61ff864219484b602a89fa34992e64f1893a03788bb216aae9037c2c67d98499035c0aa34992e612d80d621680de3f694a5037ced601e80de26c828e0bc8d2602a885a07892e6401929e3f688b926cc1e200285c2169a3f61ff86ca1b583e9037c2f234980aa21684b61f98a320a488ea47083360fb40d71d980d60a5829201840d701e81e203584228fd85c22d240d701e81e23b580d608980de26c85a62d2c49a00249b34b990061d9814e4a787fa1ff828e1b286da26c40d793592e63b590061d9807a078814e02a84b6035929e1fea29a0a386ca1b6850e26cd5320178e2206c8efe45d40d707885a622e800a34da22501ec76601e82860a0806101ed2e63b581e225289b2401807a02a8d2612d80d627eaab2157843e0158efe88949fb8a6aa164cb40d702a8d2604980ce035a1f623a49b307880aa12d8422529a3f604885c212682cd252c2b60ae81a5225c9a28b989c26ad94a5215caf62b49b791d5ea726bc475328d929d17ccf5612645a322580f5166c17607a4583373814d136cf5a3d4a15e860a4b213641c76b7a27207145533f68239096c94a43d41c76b781c66c582be69a41c70969aca15485ae6c785a60538e2238a9b220719b19154dade1609a26154825a6b282ae886814e6c59b223889b1e165cda282145830969aca16585a26a4a13e6c745536c6825a6b29ade8869b220ab814e3899b15096c552096a3421d485826b79a920ab9c9e8a0814e6c59b1a3899b21096dade0969b1a3a7859a6c7813a6c9425b1669b1e0538e2a6c5829668f825a3bf85f26c3459b0968d9617185c26899a92058807206d8f5a857816a6c98d123a79b1a85ea90218a8d4e31e425b6c8859a6c59ade0538e223899b1e6c685c2096459b6b785520a58b49096da9216085526299ade096819e340879617b9ab1096c5c6))) (q (q (packedGroup 6 0x53805e1d98d660e8975a23b8c9a1459a750e8c9ae0178046063809e14b970200988fe10d8bd62c8a49e38591d20e844371f4843514bc5e234583ad10dd14a0b68e921be418f00984be0398046017818e0158436544822608d890110dc4be039805e0118026063805615884360b6852e1bf879e18890da1be443710d9149188c14e0098046017854a1d98d66018a2720ae86222c8abb62f5a8725bb9a75188c06289c82ba130814e23988ea2688c9a3428cc2144900d10dc43651592ce8f28b2621b443719f9b4a9a992cd063c4c200d818e1ad864e0ba82da10d8be60fb862205182a217844375158ea610d46b796082da14b86f9063c9421f4a129009c0e6011818e009857a327890a23aabb659c4623009803605182b9063c18e024801e0398046017814e1d9857a3598c9e32b8cbe474851618a86223a982da1be879e19e418f0178046039818a15e8c9e32b890a23a91d2aed86220b6418b0c3814d039c046017802201084c205380e6073819e063855e062876635986b60b6862234296ee3a7aa3223a46b714b86fe1be879ea7d87ea19e8c2a3288a32242462319f877285a891910bdb9275a9e3e73286ba2e240e700884c289c8725011c05e1ad947a89c842e039805e02984c21ad8a3a067855e03d818251e804600c974a2ab89a20ae87661888d0a9c288ea4748b2234f81b22e599722da8eb23be8302510952a204859e30e90de2c0462302984c228e819e00c842e5d2862232688ea2d48b221d981b25508b9665c879ea1c86864c146230538766359851640b862206c46b710b80e602984c201788e624296ee2c88b5232689ae07383a2178442f0298a322d688e5039c0e626b80a6039890a32688e62d496ee130805e2c883a22c885e20a8819a4fb43a305382ba1d98d660669a75039d74a02984c210b805e28e8a1a51e819e12fa2720ae829605387663598ed603994a639b40e73b584be02986b603993de0e887de9058d0a9278e5a5ea40e703983fe9d299591adc76606c8eb23ad9a764ce8c1a25f442f01780a613086b626b8a3a06784be15ea0e23278db223a8b22240a2e60b8842e0159752a054727017947a18446b702984c201786b628e82ae242a6f617446b702984c25d2805e178819e0ae857a1d9814e3278cae35988ea4748b222d481b2066902e188d52a3ba8eeea9944c334584c1184c5e2174809e1ee452f3a4886d142c0ca09044677069ef631a9ca10ebc90a0278761086c2aa0af85e23458761059d4a64b6413b126800503ae99a0d2405f017a1bd035c49e20d8c2901ec79a29989c60eb405f03585a616f807a519805e34980aa24284524b984b62acab9e3a487a62ad95ba89c85de015828e9fd40d701e94660178d2602a890a11492e62ac87a63a480d612783720c840d701e946634980aa24284524b9805e8baa8720cd8e921e986f61d984b6269aba656e8dde0dd88b2015814e0738ed2088821a7fa9166030405f01e946634980aa24284524b98e921d980ea2c5805e03880d603d94663a48d2602a890a11492e6059813a0e2832104ec13a1d941670ee81b21d986ca1e78c42a1c814e3739f2a99c9b81035c76603880d61b298b9035c7660388b16035813b5e48776310a8727c6405f0d28b162f283ba06c8d2602a890a170813a0598ade01491e63808b6229c875a0a3805d04ecb1606c82d218880fa017a6b24c140eb01e81b21d994663a4813a03a82d226c85c2169881203d86121b297fa2fc413b06c87861db8382af7871103ac07a06c876602a946603a814e373813a038849a17085a678188121b28bf20dbd7fa03d413b01e8d2602a9466242813a832807a06c94663a48d2602a890a114836e3af43fb22680f504ec1b203a813a16988120ecdf6603d413b06c814e373813a2b79fea0dbc6ca204817f62e80f504ec4b604e8c920c5822e363a1f504edfea80a86ca2fc952a99c97f903ac7661c195daa8890d641588aa204886203d854a587838d038c49a01840d7224850901ec0d602a8d2612d836e04e849a03888ea01e822608792fa01583b2909a1e101ee42634980aa03888ea22e80d604e849a1d9836e078807a4b9866e03a89ca1078192169817e0e284661d2887e6b89fe214b9f1d05fd2e61e483f903ac0aa4b980d6038866e34988ea22e813a12687660db81e212d951e5a5817e20d80ea0fe85c20afa3f50fec72648d417f02a80d604e849a12d951e4b980e219b8d2623a8c5a0db81e201e848a22786b65ad817e1d48ed105fc0aa4b980d6038866e34988ea22e876604e836e01e82be05387262628aea54a40e3035813a126836e07880aa34992e612d87e605faabaa1f86ca4d480e21ce85c2169a3f6a85951e0fe473b12d92e602a80d60db813a349817ea1f86ca4d480e2126879eaae81b286887e6078807a3b48126216883601584662728192967887e8038eea80140e31268d36116821e038417f0db87e601e80f606c894a0db813a035849a05f84b605380aa3499352) (packedGroup 6 0x3a9886509bc14200a814e31d81b20868f0622680f620484c212ba02d050c27a074802a1a18dea285814208389c20c5822a08b82220868f5626988aa0be805e04588162928d3e004a1163c08e95086c0e21d94143074827a1d981420178a620c78789050c1d209e864e162814e00a8a16173a3a606c923a4fb84ae04989a6204883203880f60b68ed6157889a216402b09e81d212a84520a1820e00a864e12c8362352a9e69bc813226982860ac87660538efe510813a9209a5e0509b7e7649d4e70d9d862e68d620e89d8a31a84823a9873295041430509c4a17f9e11050ce2a14a9d6e75883da16b83a21cc841100ac45204c89a604980f2074827a00a8a620c781b23798dea16b84b2204883203d82da7d9a8be3b9826e47e832605082c900ac3da11481322698126074827a13e864a21286de12a84b21598de616b802a12ea7129c5a48e086946a31f8bb299587461bb402b06c8d561828ea611b802aa2f8c7e5278f9a010a656188460b7f2888e4c68c6d11bcd563a987aa00a8f9a18292f23b98bb2401846e228456706ca1fa8fd819e1588812355879a03dabde9c444ab0178565114c45243d884a192827a01787261d984b212a85ae29281b20f682fa14e8bae2e9840e1e4862a20488323a9842e03d82da00a8ba912ac27a12c845243d864a01781d287ea3f606781b20f6853a158445309e84aa07488ce017864a114881619d88ba067a3f687e84b206c8626158c81220c80f60b685621cd48bb06c8de63a78eb219a862612c938a22388324dca0de22e88d5233ca621898de606c8e9e3ac84b24e2881220c937203d88bb33382d9114cc5a114884a44a44ab07484aa114884a29890f60d687eb34f878912ac27a1d981d212aa9e6162864e43d805e1fa82c60d88d4e14e8ba217c939a3bf92dd1fac28e2e48365193ccc20848d3e5ea878a1fa8a61162c1d21c9881634fa35512ac27a083822a0888efe0f684163ac86263a78e120d68d0a4e2805e2058e9619a864e223427b18681b2074814e09e84aa22e8c7620e84c26fca03a162992a84f9f9d22ec1d212aa1121e2a282365820e173822292444ab0748a620a9ebfa178427b05381b209e8a62178929e62a84fa3c29e6e20e885d09ec14e06c8d0281693f231d883a13098be6fc41d307881b222e81d209e814e12a827620e82a608384ad12ac27a07488ba07881b20538dd212aa02a8168c7623344ab07881d205388e622e885e81684a9239c83a06c48cf06ca02e20e84c109ec27a001827a07488ba07881b209d883a05382a706c8dd280aa05aa7f84c280b427b07881b205381df2ba80d1074c8ba07881b207481de09e82a6053857220e8b7a5448dda23384ae0838aea0d248cf233a9fe2d884c245548cf37fa05a24748bb078861a07881d223388baafe811522ec1e207488ba233e53e37f843d22ec1e206c814e37488ba284876670b8d6680d48bb07881de186876622e92d22948a7a110829a4ac812626985f603848bb078861a07481de10f883637f85728428cc23bf892e08a820d22cc9f284f919d22acf5626988dd224cc023048a5d195ca16885805619593725caa559223d95a011485f0d28aea31d84ad216e22601546871a18a6120dc1f6210481f0a681a51dac76a03047eb017819d1eee7760228ed11ddc9f22ae89466c147538468fda3b4431f0f6831d1d2e01e80e894680b473b15780f51c9c13220590f51c3d9ba6708e2667246ff54b8aca3899fda1eca0091adc93608a8a9d1a1c05e178466b2ca8e9e3ac86264e28cd1198d5da04fcc766de40cf033837204f43931278005013c3ca03387aa9b0839201382ea4c686f9193d35219388ea17798620c8464f316ab9e59c46230b684a61cc8669182cd56837452f8f28bb1133e1ee03d44c33838b610e8c87a21c86b10abd27203d40e754789bd009c766039802622c885e01783a20ab44371c39a862079e7d0e8c0e689c805e009885e22c8c6619884ce0e8442f1e982d90e8c21a670996a150989d0abe2726aa40e70ab802621788b2039805e1d9836769d868669642af00988b213382ae3af80260d98b2219884ce08643670ab80e60d980261f9885e133805e01180a6957995a326a49a144436703980261f986621338366143860a14442af00987e60178d1e36a82ae87689220078022145850e32b8cb2a158e9a067879e59f85790abc0261f988b221784ce0178b222338b560aba85606642af3a98b2233b82ae0678e9265c8b964ce421b616a871039c05e00987e60864027017802603982aa0af947a14b418f25d9671039c05e26ba27251e404773886fe0b64027039805e009804613085d206782ae28e81ed011c14e009805e007809e024819e3458a361d9a85635985164749a75009c026011805e063809e0e88a3628c8a1a51e88fa23d814e1d9a27235989a20a5842e0b684362b3877110dce9a393aa9208487de3c1442f10d8e9e712842e0569b9110dc6fe1bea4163ac994d0e8c18e024801e)) (q (packedGroup 6 0x186876612c85ae4b0a7f647e8056adc8c6d03ac9c21ad800a053802a07480ea0a180922a78b9e05087660528d66068a1f221b8ebe0f5877210b41a300a800a05380ea1d98d6627086b6024814a0a1986aa7f8a9e2e989162eb8e0203c88c236f8d162928e3223a911241e895a2f191fa4ae92f22259671050ebfa01740eb27086b600281420688a4a06a84b6017807e84480e906ac9c21ad81aa1d9a6ee0d941ab07482c68938b9e2eb8ba61d992be0d941a307481420b1822208b81b2053802a87ea3f687c81a223a80a602a819e06aa24e24ca32a04e99fe158885d06ac1d206796fa30ba3f687e81b2053802a38092321d992c20d28e1615841a307482c63268d261d9a15a0d94143002828e05081a23358d1e349861aa7f89c206c86b6002814e00a81d21d9a6ee12c8d6640b88323ba8465068c1d2050a1f28fda1fa002828e61aa9fe06c802a23a802202a9232067856212c4143002828e61aa9fe27081b21ad814e00a8dbe3458d96850805e1d9a6ee12c8d666988832ac886aa0b691fa54340eb345805e84f80aa1a59431037ce9e011400b07481ca28580de03a82ce00282260878092015951e2cb841a8a983f22798a4a367805d03ac1d207280de00a848e03a889a11b845e15c80923be81a903ac1d207280de00a80ea0508572017a1160688ed200c8149050ced692784227d981aa0778dfe4d981422d241ab1a18dea4018b2223a40eb07480de00a802202480aa23e81a217885ce4fc81a9037c1d2298802a03785ce0778dea77d80ea072824e008903609b893a06a426f173802240d8f06077814e3b4a2f6022ab7e1d983a62198d663a987728059e9a6fa9c7e80f8cf631a424f0748a16298802a03785ce0779df603a8f06072826e0bf81a27c2841e193a3a6219a3ea093426f03a81d200a8a6203785ce0779df60728a1625093ca264828206a424f0749df62858a6203785ce00a81de37a80ea3c188920728eb61d4824e62e93ca4bf86665478b39093c1d203785ce00a80ea3ad88920bf866e3b440eb07481ca11b802a037889a068802200c8a6217381de84582ce1238149037c1d2298a13e09380ea07481ca11b821e0239f6600a82820328a1659c863203740eb072889e7d980f607481b200a82ce1238efea7f881254a979203a87ce2c5424f074831e298a13e0728a16093808e09b82790c7cc0e88f948d09eea165a1426f0328282087a5a2015424f0729f66074889277d8a623b4800a15c822e1188f061e2864e4fd887e00f41cb074802a072824e09b8ed206a827a03d41ab1a18dea3b5a49e0c781aa0c9948e16d87f90c9c5ce0e993ee33ba3a68dc872e6cf431f3b58a161a18dea9278a4a289805e173831e4fb8cee8e9a37225a9b3e3a9928d0c7c0125eaa4163a78e5909ec68637a87ae845805e77d8f0601781b22048b020e9888613b426f074824e1a18dea07281b200a826e173805e5239df61fe8f0603d83a62048b02221934a7ff426f074802a072824e1a18dea36fa13e09b82ce0bf80ca060a49e9b88e163a5812e086426f053849a0c783ce1d980463598e9e800ab227fb88a60d2424f07281d200a814205381d206c802a3b48572210883a376824e077905e852888a2d1424f4a798aa79b885d050c24e29885e2050a42a3498c5a23a424f07785ce346a28225c8f05077cda284fa0862bf8775072c14e074802a07281de22c98a9077c1de06c41cb0748efe3be814e06c802a072826e173805e523824e1d284c2204883203d82da1ff8f1e1b687661e380e1093c1d2173805e224868636f814e00a8d5a3a78eb23ab875209e824e2728a5e30b82cb9ee9b7aa4f94c909ec1d2173805e224875252386863b4aa16023865509bc1d21a1a13e09b8e9e3ac8eae011827a3b482ce0f3849909ec0461ee818284b824e1f487521bc890d09bc1d209e868684f8a1600a826e4dc82ca35488664fb831e9b982cd0c7c3de12642cb074827a00a8d5687d871a3b482ce8fc849a1e3a30604b886e224426f2ca826e2ec8ea23ad8e5a1cf886509ece563b482ce0f0849909bcb2a32c8b9e1d4893d072c1d21a18efe3be8a16a7fa24e24c9372072a13e84b87d2a2f8e5a7708e9e0b241cb0748686285a24e24c93722e98bae2e7a9fe088822a37a85ce017948e44b81ca002849a09b8e9e3ac8e5a41ba46d072c08e72f805607288a2199a29909bc1d2173805e29e41434a7a2361a1402b00a827a09b805e0458142074868637a8a160c78c165df92f23b4840626984fa1208bb20868d560e2a7110c7c1d209e802a1a1826e2898a4a0178116050814e37a8de63c1831e19a870d0c7c7de5fa426f0749df60508f06074802a09e8686285826e3798dea224814277d83da1d48e9e936831e3348eb231d84520c9846e26981321858fb2223969611d85b6870446f3b4846a002432708688a20c989a622aa46e3a0a62d114c31e285889a086950e26988aa5968ed10c9c21a09389a63b4426f0749df643d89a609b42cb) (packedGroup 6 0x127837200a802600c8c1a8b8845e2ec8de63c18406386403306c800a240849e0b4a3ea3bf889a22780c600c83ce0f7a3b6010403300282d2127a3ea0dca272285984659c8032ae940c7002849e03d814e89c90ba204840a1309f2d010c14e00a800a1c884f29c4a30689c8d562ca93724c9403b004800a12788b600e8efe3be845ea05a46a1128a1e2e7804289c98da051404305382d212783721d9804a89ca30100ec00a0b4849e0dc877e8fa8c263c18be6a37401300282d2127837262680122a28a8e3c18c169e94013626800a0b4849e0dc802a009890200e8ed64f2801100ec00a0b489023d5803a626849e0dc802a00980d20bf801201080c604682128848355004cf56002803a09080121038ec100ec03a31c40d300282d22408f56127845a6268372034811b3c1882a83740d321f80f600a80263bd82129b68012010867a0318a1e32287be67540c72118009004cf560028242142840e17789aa3008c120048a6902acb2a2cb83d61e9842e1e88672131405b8468145012e55a47440330028efe227889aae180322e98a1e21140330f6802a00989aa2ec8032343862636e40331898e9e6d0402b00285760128032012805a02a80a2026802a4a78d1a28fa7e22778972367a2820468f06936a5666688cf650b88da419a1ca39c8e7a39188226db808f1f580f500ac04a026802200a8569012d84620d8a46012403300c808e15c802b84f802a4a8800a05381b23749bee09581a637e9e6e626a49d023c59a0024033883929e290a38a002857207a8ed605c402b031808e12d800a0319eda00a849e0b483de0dc814a03481ea2908a4628892b200ca38a0358efa4b7414b00280c67b682d20f7928a034c11a1e340c7611928a178804b1248a3e368856d00ac02a611928a8ab402b00a800a07a8176291914d00ad07284f908d002c00a2ab87e6268814e1d98d6600a81e201280d2009814a06c80c620c81520a582ba0e19e2275a9b9233f8c69054c76601280c601b414b06c804a031800a05389a21f98aae1d98d6600a80d220c82da20480f601b8ed6002802607887e60538766359804a03189de17085a601aa2e21fe87fe07086da1b58f5a8538efe7349e2287f9e45034cb622af8349012c00a05387e60c3814a034815216d89de00287e603182aa0ad82920af80260129bea6bb9c7e80581c20568f5a3148f862cc81b23baa03e3a9aa4e7fb9fd21a0868a0b686ea748415300287e626880c60aa82920af814e4a78dbeac89c7e54a9f6630f40d300287e605380c60ad82be61189a24fba3a60aa85e20c38dbe2ab80d2053414b00282be0ad82aa03187e605285e26c18a362b8414b00282aa0af82b603187e6052815228da13e4e8415305292a2253abfa125414b9f9a13e46e40eb09f8631031c00a26880c636f814e3568aae1f987ea034c1b238f9112869a6966dea93e532a1ee54a40c7031876600287e60ae82be03489a23ac8e9e3ab83ea0118cda01f83a692981b24c195320418eea1679e4d031c0d200280c600981e290289a21f985e24a78d0e8cc80ea4748cae32c8d423ac8e9e3ab86f63c187d236d857a29a80320108c021d0899d03ac00a26880c6078929e8cc85e234380d2009a40a35687e60b6931647484f632b8cb2008aa6e15e8f061f4884d034c0ea661800a26880c6078802690280ea034929e8cc80a234384b61f987664748cae3518d4200280265af81e24a7a40a3c1814a157a1ee03882f2015812209f82929f3414b36d857a29aa65630088d5034c0a234384b600280c600987e60af807e16999860e991d25af86d635080d28a68f063ab8bb223582de0d040eb03181e217880ea3a782da031800a0ae82be009a4da0d18be60ef91b503ac0c607885e21d9800a268819e8cc82ba0af81b2009a40a05396be034a70a3a78eb20c080ea1c484c103ac6f21f48f05034c27e99440c7356800a05387e62ab802b06c8dd238f9112869a696034400b00a814e03a81a2002814e05281b20548d020318d5a36f80ea00a81d238f91024449086869a69606a864e16b91d23519b7a3839c9686341ab4fc9ba5054c00a12c80ea053802a068814a002802a07481b205389de186876612a85ae3599ee67ec9c0e01c8586058883220484d9052c02a00280ea05281d212c814e1d98d6618684aa27781b205481a32ba8ac26de41538259c0e7b98dca070883201c943d052c1d22988d0a87e800a00a861a47484aa1e6819e002802a074861a12a83a63a78eb23c184b21bc81b21f4871103ac0ea00a81d20528a6234281bd052c0ea00a8d0206f40eb27081b2002814e00a81d203a8a620548a5e3038c2e316814a06884aa37a85ae1d981aaa99828e47e834a54a986a4dc88324b686520b641a320e80d22c68aea197a7363808995052c1d227080ea2978c0e29881b2002814e00a82b20a1a9fe2a78bae11e814a04e8efe2ba952a03485ae97a414b07489c203a8a5e00282b20a1a9fe3808a6230b81b21ad814e00a812e)))) (q (q (q (packedGroup 6 0x20e8af279b820e315406f06c801200288b22bc80828a085ce79b820e01b40830028af206c801231d806d00aceb20318012002814e00a834a2bd83920dc80821d9a2726ba99ba7fa8be6033c79245940c7020814e004800a1d9802a2c580fa07187820b68e9e5bc8af60d2402b06c881200a40831d9800a00e89b23a7803a1d9802a4e2808213e861602680122cb88921a88356075409b8c18061020c03a0538082002802a0048af266ea11a0bc8e0a0514083002860e2f9810900ac14e0268082031800a06f809a00a8af63bf834a127a2728c740c70728efe068409b0338029020c00a00a8af22b48af600489de1988082031809a004805e16d8a61026c00a00a8af234f80828488316031873a12f801203483ea0268046205808a29888de16b8f5621440d30028af20c58012083823a03680ca89c8012002a5f620385f22ec40c7020873a12f800a00a8af200481e616a85ba16c81b203180ce34fa1220838316039809a1d98e9eaf387562ec85f21fb409b020800a00a8af2004809a1b440cf0028af22b48af6004813d031c00a00a8af200480c631d827209740c702085b212f800a00a8af20048d3e848820e06b9ed2026c17e0fa82e60114083002802a2bc8ad2020809a0168176165801200280ce79b820e03140cf05d8596002801231d80c714c84d607d409b02085960028af20048a62212a67e15d800a00485e24a88f0a0989e6e6fb8e226fc40830028af2004809a02085764a7409b00280120318576174809a7b6858e369816e07a40c7004800a2bc80838168c7606c806f20e8c5500ac012002802a01699ba01ba8b610e919e0268a563b6842207a406f00a805a004859662a817600a800a004805a1359e89016c576002402b004802a06c805a17185aa01b80823418d0a22f943606886023bf80c63ba9fbe7da85ee82940c77ed9f6217ba09d020c02a01685aa17181b20658d5a004800a3a78f4a0209fb638f91123de87967d885ea099408306c80123ba9fbe00487967da85e681d85ee3bfa0a501bc02a01685be01b80d20b6406f004806e7b086be3a7a06101bc0123a79219016c05a0049fea1ab806d016c02a06c81e6004805a172805e16c948e22f814a625a0323baa029016c02a356805a03185d236f82da06c801227799ba7a59fea8048e3e33fa3be020a4be4418fce3f4a0fa3e3a29e19688da2298c462ef9ffe0fc960d031c1b200485ba80a8eea01bce9e80c405b00a82da0048a4e28a811666e80f500acd5a004802a36f81b200e805a0b680c6173806e66e9be638f8072441a0fa033a0122928a2603dc40a034ce9e1bc40cf0049fea2778cfe8efa4be3f38fd23e3a29e19688da2298c462ef9ffe046960d031c2da36f801200289de16d805e52384de77d814a1d998961b580d62dc9d1e6f99f9238fa01280c8b3e058911233d8be28d78b8e1878bce445405b00e802a004800a19f805a01b85b6017948eab79df60688f0a775846a127406f0049e95016c01229b404305884d900ac01200e8685004c14e002876600e805a240801213c80c5004c01200a800a1d9803a016847a2408f5607980f601089aa2eb8ba61e49aaa48daaba034404311e800a01689023d5801200a876600e8a4629d81e607580421c886a2033a36d016c01200a81b2002876600e847a29181e622d8102359806e6bb99c22f9805901bc06e2f9814684699c63a7abc911ec766002a27226c446f0158b7e47ea82e5f6446710389a903dc02a009403300c80f5116cb8203d416705980f5063c7ae06344531eb860510cc73603d41fb07e80f510aebde03d44273c780f5108c97a03d441f1eb88d5106c7ae279440b90580f5101c54a03d43f31f680f50fac59203d43c31eb89290c4c7ae0c443bf1eb84310e9e49e03d43871eb84c90d5c7ae15c43431eb95290c9d38603d402f00b80f50c7d62a03d430fa3380f50c0e3c203d42ff4df80f50bcc7ae59c42e38a280f5044c11203d42df62d80f50b3e8ae03d42c79da80f50a5d35e03d427b0bc80f509be7be03d424f8b180f5090d4a603d422797a80f5087e30a03d42138bd80f5078e2d203d41df10980f5074c42a03d41cb3b580f506fc42203d41ab1eb8579068c7fa03d41531fd80f5052c7fe03d411b1f480f5035c64203d40d3031800a00a801226c8be606c8a4629d81e62888a4207580261e387561e9810265c89aa5458ba61038e0601580d60b883ed031c00a00a801226c8be606c8a4629d81e6290806e040854e14186263a792f2545abce2ec406f3a78755010e752018401300a8012002814e010a27237a85e23438d221d98d661b981b1010c01222d8cc200a80420048dea002806e327aaca211406f22d8042002a1ee091404300a801237a804200e85e1010c042002a272002801200a84e21398dea32a849e4a796721578991010c0121d98d0e00e806d004c012069803b89c800900ce2a62e080da0904013004803a00282d212780323098efa8fa403300282d22408f56) (packedGroup 6 0x3ac88e608480c60b2849e0b4804a13a80a613f84a20c583722eca27266b40a71d98372142810202980ce23780de0f4813e67a8321037ceb20fd40cf0dc850a1d9810202980ce3aca46d033c3d289c9fe9029c76643d82fa0178ba610394169788a0204f8f65012c76608480c60128d5a151853e02982ee6a540a71d9804a151895e35682ca0b4877a0b683961db811e1d7849e0dc821203188e60f3813604a80a612880261c8ac0e0fb90d68c9826a08092de8c18efe11240a72f983724ae84fa23881b202b881209c404b0b282d21d98be61de82da1d7849e0dc821203188e603383ce0298f3a037a306012a272809404b0128615037da0a03799b9029c0f203184a213f80261c8ac0e0fb90d6432a326442826a0298202380844a8c140cf0b282d21d98be61de82da0e5876e047875e127837208480c60fd95ba0cb83360fb90ca44280a638080ce12884fe0c597521128bb1033c76614281020948ba689c80cd142e2726ba44eb0b28be60b440df01f80dd084c21212782c90bbc4fe2398505084c36255282ee08489560e784a1084c2ee1e88be60e28362552876689c84ea0b6877a7fa99ae20184a2492821113ae2720bb87a22f9838a0b7886a227964d0bbe85221c876658782ee1db9042405871618b84ea05f450712880260c58dd50b2c76689c8061053c2ca05344c3130814d002c00a18443af00283ad13fc00a26b44fb0028a91128c00a12841ef00281ed13dc00a2cd44f344c814d134c4d2053425300282510e3c00a0e344ef0028ad5139c00a2fa44d70028b41132c00a1d844c70028aed12ec14e0028c9112cd1e605344af1f1814d12ae176053449700288c9124cf42053447b002944911cc00a296439b002839911ad5e6053445f8f6814d114c00a1c7444700291dd10ec00aaff440b00291d50fcca0e05343ef00291a5014c05205343eb4b2814d0eecb8605343934cf814d0d8c00a57643070c1814d0d5ea6605342eb00291d90b8e8ee05342cfa02814d0a5e766053427300282e1099d6de0534263002a7fd097c00a408425b32d814d095c00a86b4247002a28508ec00a276420f00282cd07dc00aa2041eb002a855079e89a05341d7002a7f9071c00aa0d41af002a839068e3460534173002a60905bc00a9a74147951814d04fc00a36a4117357814d042c00a37b40fb00295d503dc00a1c140e72b6814d036ce2a05340d3389814d031caf605340c338b814d02fce3605340af0028c5d02ac00a0ee40a738e814d026ce3e0534087002814e2bd8ae657640833c18c1e2b1407ba06aaa101bd0be0929db9016d53e175403f00287e100cc4de02b402b2f9837a1e8a1d23d94013146a71e26a400b0538012002803200a8af2021402b0048032002a27280b802aa7f9c7a06c84c200f8bdd00ac00a89c801200c805a31d802a1d9405b004800a89c803280b824606c84c200fc8121334033002a272002803e1d989b200a812a9bb803100ac02a0048c7a0024033002876626c805a00480321a18de600f806e3528316386406f016802a031809a01780aa48a403f020803e00a8012002807a2bc896e0e48be60dc8a020fb903289c806d01ec08200c802a0048079020c032016802a004805e12a8a7900fc03200a801200f807b0f6841614e836100fc07a0028af23bf8082004803e002408300c800a02988ea345882500fc03e0e4407b0028af200c805a0048b2231688f22f580c242a80be39f974a01e8a5e020937227289c2091a36a3529695030cc5a004800aae7896d02fc00a2bc80120b686361a7408300c805a00a80120028a6277d8a5e266844630882561148a7a03085ae052403f00c805a00a80122988a7a00f85ae004802a0ec87b6096403b13f823900cc14e004800a02080be0e489562f9837200e80127ff99ba2ec80da12f805a00c8d4a0798012034a121036e9da0ec40d32a59f0902fc05a07581e600a80120028af22bd88560c5820e0f6841647ea72603440833bf803300e805a075802a004800a10f814e294870e29e80be2f980828468efa8948032a7f847208e403300e801200a843e016814e002870e02f80823bea2522948a7a06c81d609c885671e839230c845e204803102fc14e004800a25b8956021cc762154083004803a00a843e294805a0538a7a1c38de617285ba2f9a11a3c181ca65c8ecea4886fe1e997625de82ea890886501bc8660f793ed016c05a053802a004800a01b808210f80862bc891210e4087004802a020843e01b8912002806e004802a020843e021809e293a38a02f8efe0a581e9034d69615440bf004808200a898e1559f99021c012020800a22f9436021843a1748ad20318b9e0c5853202f8822202982d02fc02a35b8149021c082004802a10f891201b408301ba53e01b8012002802a2948a7a0218a5602f9ccea2d9f365b68ef602040c700a80122a040bf01b8012002802a2948a7a0218a2e2958eda02f8d9a020c17207a406f00a801200281b201b843e62a929e)) (q (packedGroup 6 0xf843a0098d1605ba02d00fc5ce10e82da010804a0768eb22ab80c600f812b02984b9031caae08480c5037c8760d840c7012881e43d40433ac80aa01080c6037810f0d38349037c5ce1e7876640c80cb4fb82a248e40c71e98851010c1b202a8c4e17381963ac843a36f8ea6031954a03280424209f8a26d89ba2d883162b18aaa05c8089010c0aa5528041032c0aa55280ca420910606280c1032c0aa55282962828b1a230926613f8955031c0aa173819610e8dbe06c8ea607680c600f80ca42082962c692662c5834a2f38051032c0aa03991060fa8765031c1b202a8c4e3ac80c600d83161d6a2622a040c702a843a36f8b6211c89ba7e29082010d10602f40371d68ac5007c76603181ea06c8ea6007801602a8eb200d843a6fda03e20481c20038f521319fa28608c9e05884f500dc0aa005843a17085ae20c82da1e7838e14485026f081c279c8f5a85780722048832a4080427f0401f3ac8ea600780c610e803625780ca037810e17080da0ec849a767852a75d40db03681b1043cea603885ce7e883b20bc87be1b29fdd037c00e07d89b1032c1b231381c63a987a21e9842e0bc88320d2834e03281f63109f31032cb4665c83b20bf8b023bf8c427da9f7e0b3875a13040373a9801e10ea03e17085ae032803610b40cb06c80ca0ec80db02d88120d0838644f834e51440cb1269e4500dc7720f5902d007c1c607a80ca2f987a21e9851e0078036a1786722439b9d032c1ea10e8ea603285c214485161e7872e87184a60b640bb01280b9032cea667380e23ad9b9e0c7949e0bc40c73a981ae70b87667a98eb280f854214a9afa7cc925e0d440bb117834902dcec620480aa16093a5022c4fe141401b0ac8005005c04a02a400f10e85ba84f85ae02c8d5a0039e960099e920059a8a253875a08e801a4fb817a1c6984e133401b10e80267a49a8a25384e67a99ba201d996a3569c520b08bb602d8f5a8538f4658c8cdeab4810e2cc9cda6aa89860e5801a02b8c2a038a6520d183da115879e978401b07181ca3be8d6a7a387b27a1401710e85ae003a13e02c9e960ad9d55003c43a16e800e16b80b26f9801668882b66e1401710e85ae00385ba02c9be60099be225385429cc80b66d982926e1400f10e8da216b8d5a00380ba003a13e10e85ae0068156005401b3398d5a2f48c4a0009aaa88886ba1a486be6939ada6be82e61cba1e9005c00e056876684f8da210e85ae35685422579aaa68e875a9c682921c681aa0ab400f10e85ba84f85ae1398ce684f843a16b800e0568c6a312867e257852a14f89a649487aa1af86927cc872e7f7400f02c843a16b8da203180da339800e71e82b670e400f01c843a16ea13e16b84be0a2818280c86be05a80023f0800e0058fa6032801a747808a01582e67f38e46106863d036e0120a29c7502cc0de02c843a16b8da284f85ba03680c66f89e920218ce604a8c6a71d8282774412b1af86a68088ea67f940db02c843a36885ae2ab8d5a02ec0c629e40b302180da02e812a6bc80de80681ba01785e202781767a78aae0ee8d5a12f92264fb8cee02c80b66cf805672083be5df8efe1cb81de054412b04a821321d80e60d8412b06e80ba03780da806805e2ab83ba021812a7a740bb02180de06e85aa169827203680ba7029ee233982120a1a6f27249f5a056852a31242130368aae356826a6ce40bb06e80de16a85a609c80da0a99bae0849a3248980b202ea6ee6ef421306e85a616a80da0a99bae037821209c42a706e80de16a85a609c80da0a9815a0b28ce62f48c4a31a895e14a853e1af86920bba6f21b7848265f9f4a7de852e7ce42ef14f870a6c794266c242cb0a9815a06e85a60368d5a0c89ceeaaf8f5a3d182ee6a782ca2549f06ab485463a99ec90c8c1ba16980da0a9813e7c182ca0bbc2b275b42cb03781ba16a85a609c80da3569a9e2548bb63d6900a3d1aad21519eca15f94263bf90327ad9ed61c087b29ba42a706e80de16a85a609c80da35682a671682862e4857e1d942a706e80de16a85a609c80da0a986ba1af82ca0a18b921c287650b2dc3204f9cad0a9cce606e80de16a85a609c80da000800e48982a669182b271342a70368d5a0a18b921b1876509cc0d20368aae356a08e70984920218ce609c8c6a0009caa003828648984d109cc6ba1af9d4604fa0ad06ec61a06e426b25490f506ec0de0368aae0eea01a24482a5037c0da2ab80de06e826a0ee9e6e7208b9a2449bed09ac61a06ec0de35688c22ab894643d8ce203480da04081ba16a85a67099bae084e6f26ef852a1d941bb02180de0368ce225181026fb85b27a78aae0ee8d5a23090f604ac1261d9a6ee4ca40df2518ce2034843a16b85ba04080de6fc410302189f601d88d285c81c1037cd5a2308aae25181ea1e283162a040cf058808606e40c73458109029cd16898816e2b1404b08480c60b282d201280a60f7a2727fa99ae13f87228c140a701284ea0b2849e0b4821203188e602982ee) (packedGroup 6 0xe3970e830401f2419732007849a6b0401f08393da13340133a9800e06c801e85580fa20488320b686fa035a35e1e980125c9401f0bd8ea6000800e34a81b220e883220482da1b3801e1e9879e5c9a35e2008b5d007cb220ca833a2f5a1b63028c0e0db81e239682c600b873a0158efe5f7400f06c883a00384e231b400f003a87e2cc804a00081b23a9876600786e69e58f7e25788322048eea10b84aa1d680ae08380e1007c04a1d9883a16f85a601f801e20c88120b686ca1e7803e4959556058806a2cf9d3e3ada872010406b74da04e176aabd010cb3e0339d0674e85360ae9a5500fdc2a82aa0927f180ce3ada07ea1c82ba7de85366d8401f01f883a169804a16f8766007895e0f685821d9804a20c88123ba82da1e7838ea1c85026f089827c4401f160883a169806a2048eea2609fc1003c1b23a9800e85580fa20c82da10b879e5c9a35e004c25a2d7400f01081b1000c1b23a9843a07a801e3ac800234685ca84f85c21258d9a003801200f80431b88c6d00fc05e855803e1b28c6d00fcc6e1e9879e5c9a35e0d788121d784260f8840206f88628b394c5004c04a01784b639a82da1b884de1b28766646895e3ad88120598126119400f00084963608d1a10e805e170a13e3ac801e07a81b23a98b0a2c3800e2c68766a1f8e663988e6a0b6991a3ad86ca1e7895e04580123258f8e1968c426e0400f000843a0178ea685586e20b6843a000805e84f80b9000c43a0108d16009800e3ac80020eb812a80940030108d160428da210e803e009800e3ac801e07a81ae89c80761af800101dde7e17e9c560a39d69000e2721d98e0233e80026f389e20a1a15a68b85266ee400331a8002058846a0a1a15a10d40430108eb207a843a06c876601d808a16e80a603182da1e788120d080aa0d3851204c40c701d843a02285ba0f080a71d9800e00f8e023ac801e07a80a620f82da144a0b273a40a70ec8151022c076003803e3808eb2007808a7a686be13381520b6408b06c831206c8ec601d801e3ac800e029804210e8dbe3bb88120d080aa318834e66fa0167a69bea026815e00040771d9804200f801e36f81b203180763bb88120d080aa13083560d3875a02240c710e85ae02ec01e07181b239a811101dc1ae10e85ae1d9801e3ac800e029804200f81ea01d82d9029ccfa33d9edd01dc0767b79c060379fa901dc0ba6ea9e7e0588076029a19206d40bb8ef8fc286080a63229bce3ad8c6a1e7a87271a828610d40a736485ee17e855a0589b6a8569bb9022c0420038eb2007843a06c8ea680985ae06b80c5010c00e36f808602e8099003c0420b6803e0348eb207a843a1e9879e1d9895e0f6800e009a262345825e029810a06684c23318da248e9a6201281ae02482861b7813a4278a7d003c76625783da07a801200380160128b162d180673e58349003c95e034800e04c808a43d82b2019408b034808a04cc0ca173408b0ae82be0d9404300781c606c8e6a0108d16022811319f81b23a98131022c04234581b20078e6a3ac843a3a981f6003808a044404306c801e39a867e00f80d20718ea60428da2010813320c82f22c68bd6855a1b6089836e1caa865010c01e19f803e38081c610e80261af82f21b0869a7399eae20fa86500fceb2007843a04c8026345816e00f8156010843a00987662578129055c6be7be403f04c8d1605b803e3ac81ea0b6879e144876689c9e820ac844d04cc1b205e813102ed11286980b904cc03e06b843a16b8eb20078dbe06c8ea605581322ab80be4409112421a1a6056413302a8b7a1d9810e02f910242180c625790f6110812604c83da0a182b217d88e22c08316040c1e62d840c70319ee62498101043c10e02a41573ac815605a821243d812604c90f69b188e20c584b9055c03e1d98eb207a81b20ae82be31b81560d9416b06c8c6e00f81ae10e85ae007867e05a816e8209eee7ee9c1633d80dd05ac67e10e876606b85ae3ac8cd6040895e00690f5040dfb27039ee6037c162000403f3ac801e10e81b23a9803e16e84ca3358d1605a82da05c8182003a02606280de6fa8102805418b6fa89f6805415f44289ea0578bfd060c01655287a625541733a981b207a801e3ac803e10e85ba1328cd6345817205ec01602e90ca44281a102ec0ba005417305a843a16e800e6faa03a7a6987a31a9c7d05ac43a36f8e6a0448aae022800e030910244490868698832056caae02a834a9a5a5f21d68b764e08b61022c04a2c68bd62db816a022411339a843a16e80c600380b20128b1a2f58b6e25585220f5880d031c8321af80aa6ea9ee627d9edd00fc1b200f8832173803e06c801e39a867e3ac81c63a980aa2c6834a2f5834e0318b6e86d815a05c93ee0bc836e044a86505cc2a205ac31a0f582d2950415b007867e0bc86be0898efe7bb40c710e8026345816e010c6be7bb403f1738eb20b6804200f80c60568a7a012829a001415b0128eb207a82a24fb81571e78511054c7a608640c7))) (q (q (packedGroup 6 0x44287a206c801e093883e16883260b68e02480826608f8b1a3568b623d98e8a07e401f00280120d2800e11790c68e4837a03982f28ba8b1a231896203c818d004c00a06c80020038b7a0d2845e42f90c24329086447910a0078b02127849a040837a0f6831687d8011007c3da0d2800e2de889e00a80fe0c5839e007808100ac00a0f6834e0038b6200a89ba0c08ebe39780b5007c03a1df40130de89a60c5875a0d6a78ea3082521918c12061400f002801e0d2834e004800e06c8002010803e93f976e2c68b160dca1f5010c00a0038b620d284c208f403f00285822d8834a430908225988c2432910a44783da00a8ebe23889aa39780b6128828a0ad845900ac00a35684c2099400f003802a004801e00f83722f98bb23bf877d00fc00a0038e020d28b162f2803d003c00a00a801e004834a0d38c361338aaa11289b63078f0610781b20008b16160976e43090ca03690824428a060e483da2f5800d00ac0120d2801e2de802a00ec00a08b823608c834e3808a8e25583720108f562ec803a2ca81364f6864623740430028bc600fc05206c402b002801e08b80120d2834e00a804200f84fe2558a9a304a7a5010c4763c1403f007801200a800a0d2834e06c80023c183da13384763b1a1f62c6a4fe0fc90ca442839100ac22e3058c1e3b381ca5df8a9a13f83da2ec846211d837e18e8411005c00a0d2834e42190be93fa80e2c68bca2c58ab20bc401300289160d2845e42f90860048b62130a455004c00a00a834a11790c68e489162eb834e00783162f180162c580121d940171238002005402b002834a11790be421803e00a8b6100fc4f2002402b002834a11790c68e489160c58bc612b8765007c00a0d2834e30d801e2e78b022d1803e2d8831620b90be43090ca092911e442a2aa2fe802a06c403f0d28b02002806e117402f090805608889d21ce81ce9fd8c2900ac58200083923bc401f002801e0d2845e432910a430911e42090be092834e30d8b022d1a2aa2fd8bfa06c80021608ef228188c62c68bd60e4401f002834a11790be092834e2c08b46007849a001802a002807a0d2401f0028b460d2845e42f824a0d38c362c0801e00182ce00a401f0028b4606c85820f6834a11790be0928b02127801e00ac75a76e8b61007c00a26990ca44290c2420834a0d38c3622a82fa2308d5a281896603089b62d88e0200d401b2578145004c95e5da400f2318b19002c1b202a88120038012111838e0da80aa21e83621d9839a8d3800a503a761003c0aa003821e31b400f004849a003401302a804a003848e0d880f6a8890d641580125c788320e382de0b6401320480a9003c0aa0038362a8890d6415881220c82da10a971e0e3400f0d880aa000804a0ba80f600382da2ac80ea03e801211180160de904a0e340170ff89a61d9821201882ba001401300883720f1400f20c80a9002c5020e340033ac800e00081b23a9801200580861608142002857600989567baa0a21af842d004c00e0508ea606c80023ad800e004861a1d98eb6009801a12e82120c5841602482860a78126081874e0678c063048c2227489ce38584be22b8bb231f804d006c026006895e5fda099006c026006853a69882fa2e98199004c76606c85e21748836027802610f8efe004883220482da10186e6af3a87202c80c9004c0aa0d285820d3a029003c766004800206c800e02a85823a98eb6007949e1b88b661e98b462c68b1600b802a0d28f961d684b22d8402b043a07d007c2da004800206c800e02a85823a9801e82a869a1b0a05274f82e6028a87e0cf8ca200aa865007cea606c80023ad800e02a858221082da004895e0078b1a2c8a1560d2a87e3288112169ab0681184b27ca869a2d88c427f583161cc401f25782da02a85822cc8e6a687801e6d88536ac19f79007da1e0b6a65e752830a26983ca0218bb21c8a0a1004c00206c800e02a85823a987660048b3200782da39a9f0682a85421ae9b629979d49007c00e02a87661e9879e2c58b463ad8066007402f2579f71007c00e0d281b200387a62c5879e2d180122f080aa00085823a98d2a1d9803e2d880422cc80ae313826e007835600b40431d980aa31385822208b0208b83560148e0229c403f02a84b206c402f00380aa0d3801293f90be318879e2d187a62c5835e2c7876606c8c4e1d782f61b3931e0ea8b0203c8dd60d68bae2e98b6205f923e26e87c1004c00e2c68ea600081b202a85822f5834a0d3a1562c8876631380120d5a27202a84b22d883161d688e1004c76617885d205d809607bab06032400f004800e06c804a000875e00b82f631b86ce1e9879e204803e0d8a8522d38b122c18bc205f8216532403f20487663118b322f6803e160834ea0390ca442809a0108382082817e0b5404300f834e1608766200a8d64c7847e03c85421ac88620c3857d00fc0f6200838d00bc0123a980020038d2a06c8c6e00081b23a987a6204879e09b8b3202b81b2007858210280f6) (packedGroup 5 0x1e1876e3eb9a5e0e0811e09180ea2ac80ae108400b001800a20488320b6842a007800e072883a160876600487861db99560e0a85204780ea09f827a12c802200b8331004c00a0008582781400f001804a0028006204858200080263808efe00a842a003834e005400f002800600483a2160800ea14881a815402b31b8005009c012126800620c881220f802a0e980022f982da009989a0a3828209d80323ce84ca1d9a71a33287c900ccbe613b84d65bc81f23328765009c00a001881200088320b6802609e8be620f802a0728012313858200c82f60f383b60cb833600d846e00e86ea3afa74e35680ee053840d00ec00a0018812072800220f8be620c82da00a803200d833602b83ce00983a60048c4e160803a33b878e0af813e1d990f6257814d00ec00620c82da2048e9e1bc811a023803a17384520aa99ba30a403b0af86021da876500dc00620e873a07481ce05281928ad86d62758ebe091819d00cc0062f9883e20e8f3a00d803204b84de011876614389fd00dc376048aba500cc006002a3b609e883a1608056090873a073a7f60648c12275825613182be14393a9009c00609e8be6072883a00d844a00e82aa0af80260ad847a00f924600c802d00fc27a2f981ca0ed832e2ec893600b403b09e8be60728aa22a98c2227489ce24c89360b18432418805500dc00620e828e088828208a847a1a3805500ac006002883a2ab80e60f6802a26984ba0d680361d3805e898828e09d85e100ac012126401b01c816213681b5004c006006802a00388120fe400f00081d6098800e340878e3af80462d383da2f582f62d780121d9402b002800620483fa1608832006804a00082da10aa85221c9e16815848e0f9401f0128005006c00620484ce380800a0d38582005e42e432910a02f40130028106006400f34681d5001c00a0d280162c080062d884c2880400700280162c0834a0d38c36004800e001883e4378b16002883e2218c361fc81b203c85820c181fe0d58765001c00a0058b020d2834e30d800e3808006007837a2c5a7ee43790be432842a092910a06c82da160a84e2fe8bee0b8a8d9001c00a0d2834e0048a86001401f87d8b1a06c800a0d28bba0144017002834a004800e2de82ae227abe20e284860058e02080a58e2d88a9600e40130d2800a0078012003849a0b4889e0e2802aac3877e1228e02308823e2d880fe2e7839e2a7402b002820208b805a2d8401f00280120038b7a0de834a11790ca)) (q (packedGroup 1 0x1b200381a6001800a07a881200088320b6842a007800e20e85c616b85c21d985120049d5e6e2801a76a40130018002) (packedGroup 0 0x0)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s11398 : Store4 := (N (N (N (N (L 4650039322884967428 7664849433 29679209 26862452776) (L 14175577117830 20746823 199997 8388192490790920) (L 7612941 28105872017 51138588 7612941) (L 56871 48719 12388849969168 56871)) (N (L 18094597 8809174868251802 64349877 14592720807988) (L 11422415381 31325522569 207763 16799269709932) (L 42283152 7755433910044820 26213896222 42283152) (L 5516420680164066322 118467 20430487576 5516420680164066322)) (N (L 43855495 97855 65922747 27409815616) (L 8139287 14649952781 216433 8139287) (L 30917873314 25473621 14594749278262 30917873314) (L 30698005 29151847 24191723548 30698005)) (N (L 72205 102083 202005 16246166313022) (L 6484940155332744 14321487285390 13424494929936 6484940155332744) (L 16105366963338 128733 51181632 16105366963338) (L 5586648824694721558 16805844557 27409815580 5586648824694721558))) (N (N (L 99973 48589465 32303731 29392936) (L 28089588361 60658375 202053 11015017736206) (L 10069198377858070 43603 26221245468 10069198377858070) (L 57901 24202299619416 14175560040464 57901)) (N (L 51712645 15493661 64334517 24457019446) (L 24333593235 104011 217441 24333593235) (L 85667 45639 26213908510 85667) (L 25146254995 30726757 23097004060 25146254995)) (N (L 9804456457 16545335 32828013 27681397824) (L 41759383 28105345677 202101 41759383) (L 14963239 23368217 14044994508858 14963239) (L 32930883237 62770855 24993887260 32930883237)) (N (L 73231 5840188786643076100 214297 7328538151626760) (L 7612490269927560 13040393805 14044983498768 7612490269927560) (L 55853 17209452237978 27700033614 55853) (L 25684176563 6561611630827837484 21223198750 25684176563))) (N (N (L 75403 32276027 16807945813 32563240) (L 40708755 8106588688450694 210255 8388193296097294) (L 13078217176214 108179 27700010012 13078217176214) (L 57921 58983 19359891472 57921)) (N (L 43330181 32801333 119513 24993890362) (L 28628560517 53843595 197987 28628560517) (L 5263726381306497570 60999 26213933086 5263726381306497570) (L 8527149196461202 62247653 28476198940 8527149196461202)) (N (L 27017941639 50165431 201607 32555072) (L 41758343 8318658068973708 215971 41758343) (L 27546149 111305 26886312000 27546149) (L 32930876053 12674084653025320 28476211228 32930876053)) (N (L 20725263 27567426181 217375 7329775102217224) (L 8140307 15192072783 13421544225816 8140307) (L 31720821900 25475613 32563267 31720821900) (L 13081444705446 31871047852 14591636559912 13081444705446))) (N (N (L 68101 13081846043802 13096641922902068 12806014399540) (L 11415071251 5912387943877872648 210263 14319194513470) (L 21650813585 6128138514200037396 29394460 21650813585) (L 29643281 124645 20430469144 29643281)) (N (L 37556871 11122667424864284 128635 14595394670656) (L 14588969297028 14649955909 203117 14588969297028) (L 15691169481860 111303 28505319464 15691169481860) (L 14969381 62245573 12805997094940 14969381)) (N (L 10464723799172 17071673 206083 14311929716744) (L 78361 6020685853485730830 211867 78361) (L 25144153739 47643 51167296 25144153739) (L 93751 29153899 14183076237340 93751)) (N (L 27824824975 30791797381 207155 7331424369671176) (L 41760395 15192072777 14594741413912 41760395) (L 22031 32815693 14587878455312 22031) (L 13081309170838 62772943 14592710305832 13081309170838)))) (N (N (N (L 69253 10981929802819624 29678185 27400372264) (L 74257 27038279 203069 8599298724896776) (L 9998687764228108 28105347729 24470383644 9998687764228108) (L 32271 48671 12526288923664 32271)) (N (L 9710085 17069621 32947153589 24191754292) (L 4973805503337735172 8177645701663940 211297 4973805503337735172) (L 18979 8600134121530516 12528863702046 18979) (L 5516420955041973266 124651 20433633304 5516420955041973266)) (N (L 52252295 8740697631 65918651 27412961344) (L 14430743 5984586550283113540 218023 14430743) (L 30913938566 23374361 25007259706 30913938566) (L 24877819557 62771943 24444431388 24877819557)) (N (L 27552717451 104131 205077 7327988395808776) (L 7612490269928596 16383207117966 13424763366416 7612490269928596) (L 88621 113307 14595423774792 88621) (L 5588619561984091174 16806894157 27678252060 5588619561984091174))) (N (N (L 71303 95803 30729779 32538664) (L 6040083 52792967 204101 11428945218574) (L 10069198377858062 109267 42762268 10069198377858062) (L 33321 24202299619408 14587878473744 33321)) (N (L 39131781 32798261 31254071 24460165174) (L 28628560531 20748875 218465 28628560531) (L 87715 61017 13770109259806 87715) (L 32664021683 28625445 24172843036 32664021683)) (N (L 9808654857 16545311 122559 28483561536) (L 40185479 31863442061 205173 40185479) (L 27546151 56994505 26221273146 27546151) (L 32930883221 60657319 24997032988 32930883221)) (N (L 8135183 5840189336398889988 220441 11291504691208) (L 79387 15187877453 26210263056 79387) (L 28596749 25475669 28505333844 28596749) (L 24878343847 31871310509 13765120655390 24878343847))) (N (N (L 99979 15492651 16807938645 23114842156) (L 47000211 102985 216399 15964972306468) (L 13078217176206 109141 51167260 13078217176206) (L 57873 58987 14587888969744 57873)) (N (L 51726981 32801309 119481 24997036090) (L 28635902613 54367883 207203 28635902613) (L 24338844293 36375 26213939230 24338844293) (L 8527424342803602 61196997 29380636 8527424342803602)) (N (L 20573393541 50165407 203659 32563264) (L 48053911 6020685853485732934 199555 48053911) (L 14107824677 56988313 26894700608 14107824677) (L 16792295924900 61198025 29392924 16792295924900)) (N (L 21378702987 28641168005 220447 7330049980126216) (L 8140299 13040393745 13424497027096 8140299) (L 31720818828 24422989 51181680 31720818828) (L 13081444705430 31869474988 23114831912 13081444705430))) (N (N (L 5509637 17205419664554 6705727163172169780 13768073445428) (L 7121154581 5912387943877871624 210267 16793901000772) (L 21650550928 6128983214411523092 51175452 21650550928) (L 29655569 117443 20417892376 29655569)) (N (L 39657095 11126791400351788 128755 26868748352) (L 14592728181394 10354461197 204141 14592728181394) (L 15692243223684 111255 26220199990 15692243223684) (L 14969365 62245541 24175994908 14969365)) (N (L 7047339141565572 33337 207763 14527765717012) (L 9857674860046344 32132931215 13420736819216 9857674860046344) (L 31590275755 38427 42786880 31590275755) (L 7664854567 62773995 26868748316 7664854567)) (N (L 27824823947 8036082504795268 210231 7331836686534664) (L 49102491 13040390673 26212360216 49102491) (L 56875 32815645 19356727312 56875) (L 94777 62770895 24188577832 94777)))) (N (N (N (L 71301 24878344857 12955629021876304 28476211240) (L 21647138445 19172871 205117 16789063919628) (L 81439 28105611408 26220194844 81439) (L 56895 12391577405141072 12801166832656 56895)) (N (L 18106885 17069597 64342741 13768341880886) (L 4974933053048890372 7614145052117128 213345 4974933053048890372) (L 26147 8599858840176788 13424767036446 26147) (L 25146780339 120515 13765120637980 25146780339)) (N (L 70153 8740695583 32831093 27674057792) (L 14433815 5984585725245949964 219505 14433815) (L 15829951136902 25473609 26221248570 15829951136902) (L 24877819541 61197991 24457014300 24877819541)) (N (L 27552717445 100933 206101 7328125834763272) (L 7612489329617032 16383207115918 13425300239376 7612489329617032) (L 23077 104091 26894721096 23077) (L 5588619149531696150 6561611630829422636 28483561500 5588619149531696150))) (N (N (L 75399 16545331 17212682118322 28486707240) (L 7088659 54365831 214345 16239308625934) (L 10069198377856014 108227 51150876 10069198377856014) (L 57897 24202299617360 19352551440 57897)) (N (L 43326085 32798237 125673 24460189750) (L 28635900563 54368971 220075 28635900563) (L 91811 45591 14044987168798 91811) (L 32664022707 30722629 24441802780 32664022707)) (N (L 20573393543 16543263 65658046 28486707264) (L 48050839 7754883078391948 207221 48050839) (L 14963237 111317 25007290426 14963237) (L 24877812373 119401 26862452764 24877812373)) (N (L 10611335695 5840189336935760900 212253 15964429144072) (L 8141339 13040393801 26210269200 8141339) (L 23264578189 25475661 51181664 23264578189) (L 25683650215 31869737645 21235793950 25683650215))) (N (N (L 99987 32273971 16807930421 23118012460) (L 7400970914441363 14112033289 221519 16239850215460) (L 13078217174158 15725791765 29378076 13078217174158) (L 17060369 6381115388755739682 19356762128 17060369)) (N (L 6907426824589445 32795165 111289 14045636759616) (L 28635900549 105037 201065 28635900549) (L 30783396517 60951 42762280 30783396517) (L 92725 61196965 14041878648860 92725)) (N (L 27017941637 50163359 204035 14311926571016) (L 48049799 6020121941324106766 201607 48049799) (L 27554345 111257 27431573568 27554345) (L 16792295924884 31333140680 32538652 16792295924884)) (N (L 27821153931 30791801541 199973 7330599735944200) (L 15482395 13040392777 13424765463576 15482395) (L 22055 32815701 19344144400 22055) (L 12668992310422 122479 23117977640 12668992310422))) (N (N (L 5511685 17205419664538 13097123361892404 24188583988) (L 11416121877 31327621829 212315 16245755795536) (L 42286232 32939281045 42792988 42286232) (L 91699 120551 12802240574488 91699)) (N (L 43851399 11126790593468444 128747 26872942656) (L 14592728181380 14649955853 205711 14592728181380) (L 14438951 102039 13770115551286 14438951) (L 30700085 64342693 14042952394780 30700085)) (N (L 44899979 35395 222127 31717382227) (L 9857679021583380 32132402831 26210220048 9857679021583380) (L 12804953031818 6237280849675981850 51175488 12804953031818) (L 15986880051 62248619 26872942620 15986880051)) (N (L 27824823943 8036632797480068 201017 8177086256685064) (L 49100435 15192072721 26213891100 49100435) (L 32295 58043085 19344150544 32295) (L 7664855577 32139496654 24444431400 7664855577)))) (N (N (N (L 75397 48590517 124531 25198632) (L 28093784719 54366919 222127 8314800625960972) (L 10069194215795726 28105609360 25007256604 10069194215795726) (L 56847 12391577405141072 13763241607184 56847)) (N (L 39129733 32801339 64342709 14043220836406) (L 4974933053049678340 8177644761352328 215393 4974933053049678340) (L 84643 8600133718083732 13425303909406 84643) (L 32662973107 8530729332999330 21235776540 32662973107)) (N (L 5509489161 17071647 32831085 27678252096) (L 40185491 5984586550283110412 199029 40185491) (L 15829951136902 25473561 13770116599866 15829951136902) (L 24340417173 62770887 24981304348 24340417173)) (N (L 27560059533 11428729413 211225 11015016163336) (L 7612490269928584 107089 26210238480 7612490269928584) (L 23053 128667 27431592012 23053) (L 5588619561984085014 6561611424266754092 29409308 5588619561984085014))) (N (N (L 99975 16545323 125557 29409320) (L 13380115 60657287 212301 8317824551395342) (L 11016497343630 124627 26894700572 11016497343630) (L 33297 58981 19356745744 33297)) (N (L 51714693 17066525 125625 13768878751802) (L 24333593221 61709003 221537 24333593221) (L 5262036981152760836 61011 14594742986782 5262036981152760836) (L 6556824359486610 30722597 16797724 6556824359486610)) (N (L 27015844487 25684700831 199555 29409344) (L 41758355 8317833031813260 203659 41758355) (L 10766857 56994457 26221279290 10766857) (L 32931932837 15194165801 27669331996 32931932837)) (N (L 20718095 28642218693 210207 7329637663262728) (L 15481371 15187877449 26212317208 15481371) (L 31855040165 32817757 32563235 31855040165) (L 25683644055 31871060172 23102249000 25683644055))) (N (N (L 6836920372497540 25684698795 13097123365570612 12805998670900) (L 76309 5912387943877872708 212309 14315973287974) (L 13078081645710 6128983214411523140 42786844 13078081645710) (L 29655593 120549 20417886232 29655593)) (N (L 3936775 32791069 32810053816 14183076237376) (L 12389946041476 14651005515 199021 12389946041476) (L 15692245060258 6165082517612825622 51150888 15692245060258) (L 30698035 64346853 23114831900 30698035)) (N (L 27017945737 33343 205711 14527762571272) (L 6414433838244998 6020685853485732878 213919 6414433838244998) (L 27546121 47691 27700010048 27546121) (L 16792295917716 120427 14045636759580 16792295917716)) (N (L 27821153927 28642216581 197939 7331012052807688) (L 41760403 15192072781 26212335640 41760403) (L 32299 24422941 13763241588752 32299) (L 13081444699286 29679183 24175994920 13081444699286))) (N (N (L 9705989 17205419660442 64349909 24191729716) (L 11422413333 28104297097 221531 16795511613520) (L 42286224 8600134121530564 51181596 42286224) (L 5514450355327091730 124647 13764315349016 5514450355327091730)) (N (L 52240007 11126791398774812 128699 26876088384) (L 77335 12502469133 211313 77335) (L 24471487622 29046181014 14044993460278 24471487622) (L 30698021 60132005 24188577820 30698021)) (N (L 7118946179815563 101059 198933 32791128147) (L 9857679021583368 16383207118022 13421542128656 9857679021583368) (L 16103487915146 113355 42793024 16103487915146) (L 8470687271 62772907 26876088348 8470687271)) (N (L 7258857692533894 101959 198973 8317823746088968) (L 49100427 28105874065 42749980 49100427) (L 19983 49759 19352539152 19983) (L 8739122713 29679213 24981304360 8739122713)))))
set_option maxRecDepth 524288 in
private def p11398 : Prog := (q (q (q (packedGroup 6 0x28cfd00fc0860a14023145802d006c03200683d609680220a3879234082f6339842e0c28cf1008c07a33282f2339842e0c18cf1006c0320f5825a005c01a00580220a3873e0d9401b096803e0a3801a01e836633287460bc804100fc73a1e482c234082f633940330968ce20bf82ea0c082fa3328d0233c80ba2da400b1db80063378032012804600f8cf63348cc612f863a002405b091875e0df8261010c2c2339403b07f81fa00b400b16584f9001c24e00182c6002827201682ce331400b00187760b48cfd001c006341803a051800e00c805a01980623318cf633481162248cfe1dd8006341803a051800e00c805a331806633d806233481162248cfe33b824e002881633a8386010400b05180623348006341806633d862a0168cc60808032002803a33b812604682660e18cea092811e05288be22788ee0d184260ae8ce5046c006341803a051800e00c805a331806633d806233481162248cfe0938043010826d045c62a1d6820233b81260938cb232a811611f847a12b841633c811a09d811e33a83860f4835d046c24e203881633a83860f48361045c62a1d684ba24188a62308912264814a05384d61368836045811a1a4857e15d88121ae893e06f88ba2354147074814509dc83605288b626641d309387760108271051c146334803a33b8006341812633f8752224829233e88060748ae230a8ade3088ae60e1826a0a58cea3388816047828a340827623b889e25b898e1f4883615a82d509dc792049824e09d428b1ec87820a2429300e886633b428b1f2872a25b89a625842771688341074ccd200e8cee0018d060498cae0af8cf618a8c4221a8649051c03a33b824e0e682761da877633e80063418cfe224880600e8cee0e68126311403b0018d0600e81461d68cf60108d5d051ccae049800634181460188cd20198cf618a82aa33e82da331820212e8032004803a1dd84b609382de0a48ce20a2878a1ea8526135891224581d222988ae33a890626583da11c883233c880e107874e1ee8ce50b7c06201982de0998b550b7cbe21cb86fa19342ab01880660aa82de099830d0b7c8ca2fc414705180390a2c78a0a28082021886219f42d7189862a13e8cf5051c376010c2de0db403b0b68cc612d800634181260938cae33f875222482d60de804212f80660af82e20e4856a13e8d6218986960e7838e33a881620d8992229890611d8416106833e33c8ce2051803a0a183de021867d0e7c62634188921d48cd2080883a11f439301082be12d80063418cfe22487520b68cc6049839233a838e334820211f890624288a622b899225d87ce1c9882d0e4c0420018d0633f88920b5837a1d481260ce88160e48972229899220b439312f80063418cfe22487520938cae1f387d21eb88061ff8cfa1e1874e0e0c876206404312d80063418cfe22482d60de87520b68cc6049824e33d84ba01085820e08cd201882760e38cea205839e13485260e488ae25d87d220187fe33e87861ea439333d82da3318cfe0018d061d484b622482d60de81260e08cd2093806209d838e33a88160e4439f0018d0633f88921d4812624588ae0e4c99620b4383160804212e88921d4820218a847e136899e24142d70b68d5e0dd80620b542db01683760b6836d0deccfe049876a09a8cfa20182aa2fd437709382721da877633e8cfe20182aa2f9430f2328be1074c81624588ae2658831001c36e0938006105833e33881460a1801601e81d2332830e340433f09383020bf827f3408cca02e81d1051c24e1ce87920b08d0202e830e332403b09f8282005873a0b040070db80060b68cc61de82de2168126093837609d83a20e783923348cee33a820200e84b6092811e11c88fe240890622788a222988ee25a88c20cf834605183b20ed871e1c8840233887a20a0878a33e43773318cfe0498066099806233d859e33485820808b79001c36e1de8126093826e09c83a20e78392002805a3348cee33a8cc608084b609282ba11c88fe227800623b8ce20ed833d0aec24e10582b90dbcce60ba82f20db807a332436f339824e0ba82f60a1879234042bf09380661df8275049c376341836a093837a0db838233b8cea334806209d873204983d60f482bd0ddc36a093877a09d80620dd8cd10afc2be33c485b33f88062168cf90ddc3762178ced148c4c201f85ba1e385210afc2fa3384007001800a0a1873a0af483b24188a626488390cfc11e0cf4d6312f80661df84f52dac42e07448cb1a6864922dc8b623242d73318cd20808cf633f859e16082d62da45a30ec8281167c5a21af859d267c99e2444d5f09380661df82711f9c07a0a147e302e87bf1ef82bd1cbc7e21cb87e5356c9b223742eb33882ea33948871ef87f9220c886220874d355c6a6072492f25285cb26b892d02fc1f202f443714385c9074c7be0b041c30748676070443310d86ce10c4d5307d8221353c6fe1a086d61c44d4b06282111ffcd021ff8cfd351c68e1c241270498361) (packedGroup 6 0x9483f110cc89634c43df096825610c40ef03b80390edc4a218e83f20ed84410a4c7721db81f1083c92a0a4820d0d4c30e0d441fb17f84b504ac606137859901ac1fa04a406322383dd015cbca0cb8b61013c4e6013805601880691a5c3162d9409f1378696008809e15247531b78379117c45e2e544fb17484f90cac32a30745d71288639008c4c2008458f0c5858b0c88c1d10dc60210d435317580e20d4453b16286ae16344db14e84d91d1c0da121472b17480f5052c2b210f40030528001143c5d232340eb14380e911ec5ea133847a0f543fb1ca83fa1f7470f1b686d50d4c7ee1c3418f130861a19f412b0d4818e04a43eb09682520fa46e718486e60f7464f2828a0600b45af2918a4a00b427318085ad05dc18605d4223128864d073c1a6088413f1a1813d046c35609c409b08c8192073811a026473f18684c21aa867d1cec6061ccc4be13080ae1a985491cbc69a0e7419b1aa861a130819a19f456706983ed03ac0ea15985c1047c47604782151b4c68a31c466b1f5874d150c40e21485410f4c6821b443c71e483d10f0c3c619a83c114fc53e358472b1ed87dd150c6aa059824e15083991c9c6a221b47231a2834501ec07a106471f19486660f5811e0844543066839321b81ca014c0521d985420e4471b10980fb1ab83d503dc6da0f5406703e80f600b406301880660e747171d0874a1fe441b0a38792226414b1068149005c6960054057015805e0e746d71a38379089c1f608946bb3568375146c6ba0f640ef14680ee170403f20a803d11fc6d611f428b06182891c4c5d21c3c556109419f068819d0fec87a22641bb06181b905ec5fa11d417704d83f9051c18a051400f05e800e05d470b04e82891bac63211c43fb0fe81b91b4c6d60f546bb0478d4d051c49a05141eb07a8496085466f1ed874d193c34a10ec87e10e45330368532109464b036820d191c08e0e046431fd87f21d3463f076821118ec87e226457f155840515ac6d61a085ea133856911fc57e11f463704783d518cc2ea254462b17484d114cc6b6083422312a82210aec53614c862a0ae413f1ba813e20a847d18bc4aa22646270ba88e10e8c34e0e8433f02e833d16cc4ca16745af14385c116ac7ee0378d21169c562166455f15786d111ec92e11e45a31b8837a07685972518d5a083457f172894a0de456b0d885ca25283d514ac52a202419f067802d145c50211c44fb155848513dc6b612144eb35883ad102c34210244db1d98391135c7c620244d3155842d12ec34a0f844b715685c10e0c4020e0404f01380520e744b313a81f112bc12e0e64127309831a04943871c083850a2c6fe0a2403f1b5803d0a6c6fe0a642171c182150d1c6fe1c6424b0928345121c70216a447f184863511ec61218b44771bf8715083c706083421b1c1821911cc70216c442f1c085a5109c70216b43df26b83dd107c9ae247440726c8405106c97a231440b2598729101c9361ae43df24e86b9000c8aa00042bf1bf82bd0f6c18a084c70608443d71bf870d07fc6961be81fd0f4c2521f943b71e488850e8c61e206412b18881290a3c2520a3428709482850a0c2520a0439f18586410e6c616192439312f84f5001c00633a430312783010e1c20e1ad85a90e0c1861a386fe06f827e35142df1bf84020b7404b1bf80490dfc1920b1437b1bf87110ddc1da0b643731c18182084436f26889190d9c69206f425f1438602097436318486310d7c50214c4343000894222c401b12880190a5c6e207687060a5433f09587bd0b6c7060b6430f26c892107fc61607f401718580150c2c98626042df0618289006c34a00642d70b58261087c6860b741c7064823208781ce07180e60548099006c40a00642c318582c10b5c87e12881f60b58301056c16a056802d0c0c1a60bec1f608b42f715686d1029c6c21b18439026c0a6026802d0bcc9b223d42ef26c893219b42eb26189250b8c09206f42df04e81b90b6c49a35242d71f8843d0b1c4a635442c305986450afc68a17c87090aec66606d42ab02481b50a6c68a17d870d012c6e20124297012818225782120a4c90e239428b1b8868e01281ba09fc94e09dc9a2234411f04788dd09cc61e0e0426f18588c9098c87e1298899097c0f2170424f18586fa1914247185864507fc4de18f41f3185863d074c95a25540470608045053c1a2145867d051c7060358219049cb522f784662fa411f26c8945046c1f2039821d045c1a6021c34a10383e5016c49e0698d51012c68e1c440471c1848607a821100fc6121a0863624b8d4d00cc9ae236401b06683e5005c6fa1378641002c25219f879600f400700c8006096800a33c83da005400b00282ee339400b001825a0c2830609f40070068cee0018cde0a6825a0118cf212c83720b2800a23a89aa23e82fa0c283063388d02332879201e828e0ec8405002c01a33b8006337829a0dc8009011c42e33988960bd8d01010c6aa21b400b0018cde0918262016825e1d58d06)) (q (packedGroup 6 0x3885d618e8a7e120804d009c006004802600a404f151815500ac55e17486da00785962a58aba11d8946356871617580e20fc809d009c55e17486da007835211d401f298855e1fb801e1578a5a298809217484be13081520748a5620286a21e681ae02b854d007c74a1d0859629387fa17540130018012182801e00980fe157802a17985961d287361f7804e21f80de34780b22988ace1b6853102cc5e6024838616a81c5024ca5a1f18a65013c7361d287de2a48a9e2938a9603687c63474013001859612f8012130801e18285921498a8e1a8854a13880b100ac9d615789d2174874a1cd860a27687de1f18d3a08f84e2090400700181f227681f200a89be15786de27380e212389ba18f811d00ac5da07c89ce13889b61a389da12f8752252894e172827600a89c606181ba0ff812e18982e208789b900ac1a6063820e02a813e270400707c8006138823e00781f200984e203f855e004802a1d080de066828e345873e05f804e16b827a290404f15780de179804e004802a009801e16682ca193404f179849a0e14007001804e023c592176404f15785e605b89f20f48946356801200a817227785da07c802600780fe278823603685120768d12120864a050817e06289e602189e9001c08e07c801e17680fa00986a61a3855e179859a0f5894e09d836e251830e004802a05b817207c801e02d870210b860e10f81860d786120aa8a1e140809201382ee0ee80050d7cac614080920d780de11c42ab061894e09d813a0aa81ba2a9443f004802a009801e29e864e2a0809204e8cd110bc09e1a385e616683d6253827628d842e04e8ad510bc1860aa8ac9023c08e07c8241023c0fa1a8842e1a3855e17981f2004802a009801e166816e0f58172253827610f86b2193808e28046b304e8a820238a7110fc026007810215780de34440fb17681f2157859a05b80fa1a8843e06b45ab1fa848218e40fb1a385e60f58946356801200a817208d801e02d85aa060864a03e81da28745ab29589fa29780921ac4527165855e27285e6149860e16a4473200847116ac5962a589ca157802600781021c585a91acc13a33341f307c85db1658a122a284662a741f316485da27e8a661198a5105bc4be004802a1a686fa07c816e189c6fa1cb45db166855e1c5863a175848203886b2178862617682962b2873a27d46b3004802a009801e0478476286864e2518d5a0fc46af11b81251a9c1020c0463f17985e2275447b1a08479189c5e228d4597165862518dc63618f459b1668a261bd8ad9166c6de16646272b0845a28645a725184f5166c6e228f4597113844a28f416f214816d063c69a063455f1578ad1164c716098455f2ab846628844e3064873d127c852109443f1c585d5109c69e109442f069818d109c1660e640d703585a1106c16607b42ab1a482a906bc01e00a81ae06343670258365023c68e061808d09fc27e06e437f16484d9073c1ce1b3862d0bec24208f81920be4347067867d0cfc13a0d842071a8854907bc8521db41cb1bb813a081414b056824504ac6aa10481c9048c6aa02640c721482c1027cc5a31484662e2401703286ca1b18606005812a008812207b80c60278159032c6ca1b1860613880ca166411707d887e129843d02ac49e04540a302880aa00bc02e00e814908cc2320df42e30838b150b4c5ee11d42cf157874d083cb261198af103dc5d203d820e25141bb0ff81b9055c0e20628219013c6920b8402302b86a61be84de0058606013854a055802203185a50b2c1da1658475047c1da047422f0b282cd068c1f621f82620cf843d01ec41a01e81a208b42c31a782c10b3c2d20b38d0d074c97e262830e07484760d186ae194842d083c7021b6857d07bc12205b41c717986262518426083409b10481c607b8099196c6e20de41ab06a83e5085c21a085865a1c846270c38d5a1d64547238871a0ba865211c420f11d83461ab820d13dc6de11d438713d89460e144b3212869a12c42bb1a482b90e1c0da17983860d186b21ab865208586261d1420f196820d109c6b211d420f036820e109453303685e60e1847612089462268d5a0c387ea14c451317984f50e1c5e611d84f6251429b1e9851215140fb17980da1a2829a140894603e830e0e1453b0fd886d0dcc8ce09d8d5a2538371121c63212144b714e84b631e453b17c8539023c08e1d9464717e86450dcc6d61ac83711dbc69a093438302583811d9c40206f44f70c38d5a036821a085866613d475f06082191d5c68e1d440eb18080e917dc5f62c385fa31e45f717d85f22c745c70288d5513bc5fe15685c50e7c4ee0e745331d585e614c475b03685321d5c66611c40fb2388d5a0ba894603e84851c8c6b20f5471b2388d5a0ba89461c644b717c84b514ec5e231b450f17b850d0d4c35225144971258295080c20214e46e715d86e518ac5f217b8c6912dc5da32341531408722251830e18a406b05480690fcc18a1228219013c6a6058804d094c25a) (packedGroup 6 0xa1800e1a3804b012894e09d817602a400f0a1807a02b400b02f830203c805a042810e03481f6002816e18b84aa069825202b80920b5835a022800e18580ca0a6400f012894a172813600187ea0a1800e01d82aa015846a02d8c8608984ca178859e32d80ca08740bf02b828601340af0a1800a30e831a2fb40ab11a8c55022c28601ec46a2d140770a1846a324404f114846a31940130a18c5e1168c7d002c31200281160ac80fe0d5887e02a81f6129807a105828605a80ea004824200982620b1807602e807e19d817e16d804e022805621480ae0e680fa05640af12f819e13c8641022c04a253827625285ca1a3828604e80b61c281b6132808a08185f610c83be34b404f2c183260274013002831202a828603a80ae02f8012329831a3054013105828605a80fe0ce82621fa80121a6885201289520c2894a1078a6e304804e30185ee1f181021e6886e0fd838a0a2839a1328201004c69a2148186012894e09d89460bc868e0a182de100812e06f81ee09180961af827a0f2831a3208c7a004825e32340bf0c4800a03a84160a1816a02a80fe0d581160ad826202b80c2015818604e82de012813a1c283f600a881e1fa89520c2828630480be0e7810215a879a1c98c0102fc28629b804a25285ca02d84ca1a3894e09d813a06d87ea03380be08a87861fe821e07340bf0a18c12012894a17280b600a89520c286721a881d212d8c02224852902bc286027831a2fe404f1a6885218581f602f876e01380ae056851e0d140eb0a18b420c68b35002c2860f482ce002845a0a18c5632986e203080ea2c8864630540eb01281de0a18ca625182f20478c861a6861631584920618ac22af868e0ed8c1609e82ca0f383c231f865e10a814e03d80ea324411f214828631586e207f8c7e17c838230540c30a18c560618c9a0ed8709002c40e06982ce012894e09d836e25285ca00c89461a383121b886fe0a183d63298c6607784aa083814a326802a04e8362072881e0028c86030824206b400b3268612103820e12a81a60fa858215d811e10186a221c84220bb800a18b813e33040c317286e204e868e0d884ca103834e0a18ac20fa80c231f82ba30540c318180e608780c10f5c28611683d331882860c68bfd052c40e08381a605242cf0a18b3a0a1845a2d140af21486161be80ae04682cd0f1cca61168c610c4c28604983c60c48ca50f1c2861ab434f0d383e5030c5ca00c81ca03080b5039c6a203941af12a81ad0aac6da0aa41af06981ad0eec3222db41232a18a8a048433f0a18b4d096c33e2d042571a086d105ac25a095816a2a142bb02585f21e782b9052c6161a6800903ac25e03a86be05243a321083a10a0c5360a081b50edcc161008c55089c2263294147051809d0e7cc4e1008c050e4cbd60a18b490e1cb0e0a18aed0dfc1821a385a10b2c6da0b2435f0a18bb90a3c4c2131828d0d4caf60a18b1d0cfc2862cc433330482862d9432b32782862f3417318581710bdc6962e941fb07e8af60c78ba5093c58e303831a3274143050832a327833230341432ca81422c641fb0c983222ba40ef17f855a03b82f5030c0c216c41c30938d6105ac87e07e40b71bb80b5058c69e058405f017837d028c3de028404f05a804d014c4121aa8852059841a127805207043370e2886d058c162013414b1a68852052432b0cd83290cbc69a214816612784120cb4053014886d0cbc41a0e4407f01f85ba02e431718580ae1be82cf22082cd0aac5d20aa87110bec5e21ba84750bbc40e21b42cb17a83810aac63211d429b22181150a3c5c200142871198322089428313284ad039c6060a640bf03380e615882b202f42371c0857d08ac02a1c2881e14e42270c58c21087c7da19a420f12a856507ec4a607d8441050c3360cb8afd00fc14200f41f31e987f9074c0f207e40cb1e3879219f886a0fb40631bd8061009c4a6009403b032803905ec6e205e41cf17f859d054c76a05441ab0d2840e06a405707380562e841cf0738466325831a30241cf326831630641c71ae894506ec1ba2838a9a1198a8506ec1ba28e844a2af41bb113845a28541ab0f8879206a41af07383c608a41ab0a081aa0a1419706585c5063c45a1198bfd040c5ee13540ff12980fd02ec0ba04041731a6867d05bc18e05c845a05b887e30b817211a818f05c816e21f818e1158b8d068c5f20e0418f05b8b7505cc17205b8ba905cc17205b887e1148c6505ccc3e05bc17205b8b8221f844a30c416f21f816e05cc46221f8446117416f119844e2dc41571138b91054c77a21b413f1e1861e186876219b411f31f84ce32640ff07d843903ec0fa2ae832627340fb0c8831e27540df12981a1036c6e20b2402b1a0802902dc6860cf40b31b6847902bc6fa12c409321f83b5023c6e218d404f1be839d00ac13a11f40270be8225001c006007cab22b6846628940070238005004c5d21b6865619883d618c84d1001c012001801e009855e2b385e21658a921fb8716))) (q (q (packedGroup 6 0x1b5894635680462e480920da848e084875e07581e2079822202780e60ff801e00d806e0258001008c07e00a80ba0898ba611a808e01d846e21f81da06081b21c1820a002807a1bc808a214869a0ca823a1c3868e0a5837e251894a2538482034836e09d889a00c8056222889232e823610180161548272028800600880be17a836601382a634a4057002807a1bc808a32f8d42223806208d856e15c857a0058d3e34d8d0a028805e030877e01a40331a688520fe82921dc8762029833609b402b2e981da1c18226002807a1a180720ca894a00a888a00c403b0cf8bd9005c11a323400b002803a015400b020800a022801500ec0820048ba603f8bda002832a0228d4e2518d5a089846a023803a0164083004807f0428ba500ec4a2103808608884ba020803901cc0aa0ca400b004832a001868a0028ba62f6865a2518d5a016807e2e980ca31884a208981aa01c40cb105810901fc00a2f6807e03480e213b8c8d02ac752089409b0a183f207a809e1758b9101fc32a001868a0028ba62f6865a16889460628d5a02781ea1758c6101ecbc20a18c8101ac06a008400b00480ca002845a03e400b00480ca093800a03a807a00484a618e87ea1b7800a00180fe17c82be251830e026830201f409b03480f21458b9d01fc00603f86de00282322cb8b86068802101ecb8e004c2860044067089803f0c68021004c0ee0084007001835e0c8800704583922e68012312849a00140130ec801200f8b3d001c07a2a880060a58b3d00fcb9a045839201e8aa231f803e12885d621f837e11a80e230d80da10380860d283a20288676019403f04583922e6807a1258c5d004c07a2e68c4a0048c7201280aa30d40130048c3600f8c7d004c01a00440070018d5a0458b9a0dd8391001c94631e807a2e686e2353817a11d8c720e1809a043861601286fa0588c7e30d8456317816e001407b0448c75008c3320c880ce2cd80220478b5e305846a2fb801a06340230338b362d7807a2f481da03d86e201f82da126851a3568c0a25184760de868a300833203785fa30180222be40cf01e8bd22d780f60a583060df40cb0328ba902ac0aa11880cd047cb5a0a18bf9043c62a17b85f2043411b0a18bc5045cc760028b99044c2862ed410f0a18bad030c11214f80c1042c2860f14103104804103fc32a0028ba503ec0ee2d740f71628c0d01ec07a30340ef0c682f503ac14200281f9039c68e09f8755035c556174848e03880d608682161998485037c6da0b440c308b80c1036cc6e0a18bb1033cbbe0a18c7d02acb9a11a8c7d01ec00a2d7401701e80ce00580a9035cd5a25188e20ba872a19484f9033c83e07f40cb0a1800a3284067054884e0e9402f00b8065030c2e601940bf09a806502ecbca0a18c9502bc0ae01c822502bc0922e9402700980ae2f680b7002832901cc46a01c40af2e980270a18b4e02480ae089828628b802605540af089828608c8155001c00603b40ab001831500ec00600e40170018015028c006190409b12d8c7632285de327408f2df80730a18c39007c68e060848a0ff837206f400703e800601c85fe0a380d213081d200780a22ae8a1a294809a1cf873205f8aa617c80d901cc08e06684e2028801e2ae8aaa2868ac2294807229d408f03e8006023828e03480f2028809b02a801d023c09a00780fa00185ce180808e03480f202880ab29489ee0df8a19023c01e1cd874a1f780a22ae8aaa27b8aa62868ac21f186920028d1a2948306060808d028c286028409b007823a0028099028c32228d409b28d8322286409701b813200d82f2061834223c82fe0f383c22158249019c0660a18125019c3ba04940270198025024c28608984622df408b2ad828628b407f29a828627f4033172803207286e602d407b13780e501ac06a33582ae349406b0a8829e336402f01a81661a782c210983ae0ea86c212f826601e81960f7802d01ec38e070839901dc846046407317b81c613d405b0dd809d013c0960a0400f1a38182035400b01e805a041800a064800e009826205c807e045400f01e805a041800e0028286009816a0198076013406709881921cf806a10480fe04580de0d580720198642057826621383ad01cc4121aa888602e878601c886e0e5812901ec2860038c6201dc326016c00a003807601681921b8828608c802609881722c780d21fa85ba13f82fa2c4407700286aa064800e0a1805a1cf84a608c802621f816a09880760b88b2200f8b0201a841203f811603780a20ad8d56057839601981f221b40770a18256002800e01686aa06486e21cf8232009816a0988b222c385f603487ea148837a11a867e2518b02188861e0c384121458b121908066054884e05783ad016c2863198b0a048846a30b404f3258c3a00f8ca5012c1661048852127841a13a400f003828611682260c98b21003c00a105828606e845a11486aa30f8ac2026400b003868e00280ae0a18049002c0ae0028286090805a013400b00280ae) (packedGroup 3 0x6809e126851a11b80ba214802d001c0ae000825a002807a08986f21208896007832a0a18a2a28c802202e8d4e1a08946252894e356841e0db809a03480d6005843600185ea15a80b2133881e2098822040879a14b8536142871e14180361ad81e2079840a1f08585008c32a104800a01e804a031849e0cb885213986be19e804213685be0358015007cba60768896120825a002807a104832a00780ba0128542031849e0cb8852139809e1af867a01084da0f685be356850e169401f2e9832a0768482146809e12883c5000c00a01e82261bc80220a18a3228a8182089832a)) (q (packedGroup 2 0xf825a00f832a00f800200f82860038bd9001c0ae00280260ca8002041820a08f8ba601480ba35389463568006042400b009820a0ca828602b8002041823e019805202e8d4e2518d5a05580070068145000c352000803a00480fd000c00602b80020968226104832a0048ba60768082) (packedGroup 0 0xf80060c78001001cba600f8006002803e02d400b))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11398 : (runProg 5 (evenMask 217) (s11398,get4 s11398 0) p11398).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h23 h30 h64 h78 h84 h87 h124 h127 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zc 4 (by decide)
  have Xab:=zc 2 (by decide)
  have Xac:=zc 0 (by decide)
  have Xad:=zc 3 (by decide)
  have Xae:=zc 11 (by decide)
  have Xaf:=zu 13 0 [9,5,29] (by decide)
  have Xag:=zl 15 1 [13,11,7,31,47] (by decide)
  have Xah:=zl 24 0 [25,26,16,8,56] (by decide)
  have Xaj:=zl 18 1 [19,16,22,26,50] (by decide)
  have Xak:=zu 25 0 [29,9,57] (by decide)
  have Xal:=zl 11 1 [10,9,15,3,27] (by decide)
  have Xam:=zl 20 1 [22,16,28,4,52] (by decide)
  have Xan:=zl 26 0 [27,24,30,18,10] (by decide)
  have Xao:=zl 14 0 [15,12,10,30,46] (by decide)
  have Xap:=zu 9 1 [8,11,25] (by decide)
  have Xar:=zu 24 1 [25,28,8] (by decide)
  have Xat:=zu 25 1 [24,17,57] (by decide)
  have Xau:=zl 11 1 [9,15,3,27,43] (by decide)
  have Xav:=zu 26 1 [27,24,30] (by decide)
  have Xaw:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xax:=zu 9 1 [11,1,41] (by decide)
  have Xay:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xaz:=zl 24 1 [25,26,16,8,56] (by decide)
  have XaB:=zu 25 1 [17,9,57] (by decide)
  have XaD:=zl 21 1 [20,23,29,5,53] (by decide)
  have XaE:=zl 26 1 [27,24,30,18,58] (by decide)
  have XaF:=zu 15 1 [14,11,7] (by decide)
  have XaG:=zl 9 1 [8,11,13,1,41] (by decide)
  have XaH:=zl 17 1 [16,19,21,1,49] (by decide)
  have XaI:=zu 25 0 [27,29,17] (by decide)
  have XaJ:=zs 11 (by decide)
  have XaK:=zc 6 (by decide)
  have XaL:=zu 20 1 [21,28,4] (by decide)
  have XaM:=zs 26 (by decide)
  have XaO:=zl 26 1 [24,30,18,10,58] (by decide)
  have XaP:=zl 13 0 [12,15,9,5,45] (by decide)
  have XaQ:=zl 9 0 [8,11,13,1,25] (by decide)
  have XaS:=zl 24 0 [25,28,16,8,56] (by decide)
  have XaU:=zl 18 1 [19,16,22,2,50] (by decide)
  have XaV:=zu 25 1 [24,27,17] (by decide)
  have XaW:=zl 11 1 [10,9,15,27,43] (by decide)
  have XaX:=zs 21 (by decide)
  have XaY:=zl 26 0 [27,24,30,18,58] (by decide)
  have XaZ:=zl 14 0 [15,12,6,30,46] (by decide)
  have Xba:=zu 9 1 [8,11,41] (by decide)
  have Xbc:=zu 24 1 [25,28,56] (by decide)
  have Xbe:=zu 25 1 [24,9,57] (by decide)
  have Xbf:=zs 12 (by decide)
  have Xbg:=zu 21 0 [29,5,53] (by decide)
  have Xbh:=zu 26 1 [27,24,18] (by decide)
  have Xbi:=zl 14 1 [15,12,6,30,46] (by decide)
  have Xbj:=zu 9 1 [11,25,41] (by decide)
  have Xbk:=zu 17 1 [21,25,1] (by decide)
  have Xbl:=zl 24 1 [26,28,16,8,56] (by decide)
  have Xbn:=zu 19 0 [17,27,51] (by decide)
  have Xbo:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xbq:=zl 21 1 [23,17,29,5,53] (by decide)
  have Xbr:=zl 26 1 [27,24,30,10,58] (by decide)
  have Xbs:=zl 15 1 [14,13,11,7,47] (by decide)
  have Xbt:=zl 9 1 [8,11,13,25,41] (by decide)
  have Xbu:=zl 17 1 [16,19,25,1,49] (by decide)
  have Xbv:=zu 25 0 [27,29,9] (by decide)
  have Xbw:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xbx:=zu 20 1 [21,28,52] (by decide)
  have Xby:=zu 26 0 [27,24,18] (by decide)
  have XbA:=zs 27 (by decide)
  have XbB:=zs 14 (by decide)
  have XbC:=zl 9 0 [8,13,1,25,41] (by decide)
  have XbE:=zu 24 1 [25,26,28] (by decide)
  have XbG:=zl 18 1 [19,16,26,2,50] (by decide)
  have XbH:=zu 25 1 [24,27,9] (by decide)
  have XbI:=zl 11 1 [10,9,3,27,43] (by decide)
  have XbJ:=zl 26 0 [27,24,18,10,58] (by decide)
  have XbK:=zl 14 0 [15,10,6,30,46] (by decide)
  have XbL:=zu 9 1 [8,25,41] (by decide)
  have XbM:=zc 10 (by decide)
  have XbO:=zu 24 1 [26,28,56] (by decide)
  have XbQ:=zu 25 1 [27,17,9] (by decide)
  have XbS:=zu 21 1 [20,17,5] (by decide)
  have XbT:=zu 26 1 [24,30,18] (by decide)
  have XbU:=zl 14 1 [15,10,6,30,46] (by decide)
  have XbV:=zu 9 1 [1,25,41] (by decide)
  have XbW:=zu 17 1 [21,25,49] (by decide)
  have XbX:=zs 25 (by decide)
  have XbZ:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xcb:=zl 26 1 [27,24,18,10,58] (by decide)
  have Xcc:=zl 15 1 [14,13,11,31,47] (by decide)
  have Xcd:=zs 24 (by decide)
  have Xce:=zl 9 1 [11,13,1,25,41] (by decide)
  have Xcf:=zu 18 0 [19,22,26] (by decide)
  have Xcg:=zu 25 0 [27,29,57] (by decide)
  have Xch:=zl 11 0 [10,9,15,27,43] (by decide)
  have Xci:=zl 20 1 [21,22,16,28,4] (by decide)
  have Xcj:=zu 26 0 [27,24,58] (by decide)
  have Xcl:=zu 27 0 [26,25,11] (by decide)
  have Xcm:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xcn:=zl 9 0 [11,13,1,25,41] (by decide)
  have Xcp:=zu 24 1 [25,26,56] (by decide)
  have Xcr:=zl 18 1 [16,22,26,2,50] (by decide)
  have Xcs:=zu 25 1 [24,17,9] (by decide)
  have Xct:=zl 11 1 [10,15,3,27,43] (by decide)
  have Xcu:=zl 26 0 [27,30,18,10,58] (by decide)
  have Xcv:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xcw:=zu 9 1 [11,1,25] (by decide)
  have Xcx:=zl 17 0 [16,19,21,25,1] (by decide)
  have Xcy:=zl 24 1 [25,26,28,16,8] (by decide)
  have XcA:=zu 25 1 [27,17,57] (by decide)
  have XcC:=zu 21 1 [20,17,53] (by decide)
  have XcD:=zl 14 1 [12,10,6,30,46] (by decide)
  have XcE:=zl 9 1 [8,11,13,1,25] (by decide)
  have XcF:=zl 17 1 [16,19,21,25,49] (by decide)
  have XcG:=zu 25 0 [24,29,57] (by decide)
  have XcH:=zl 10 1 [11,8,14,2,26] (by decide)
  have XcI:=zl 25 1 [27,29,17,9,57] (by decide)
  have XcK:=zl 26 1 [27,30,18,10,58] (by decide)
  have XcL:=zl 15 1 [14,13,7,31,47] (by decide)
  have XcM:=zl 24 0 [25,26,28,16,8] (by decide)
  have XcN:=zs 10 (by decide)
  have XcO:=zl 18 1 [19,16,22,26,2] (by decide)
  have XcP:=zu 25 0 [29,17,57] (by decide)
  have XcQ:=zl 11 0 [10,15,3,27,43] (by decide)
  have XcR:=zl 20 1 [21,22,16,4,52] (by decide)
  have XcS:=zu 26 0 [27,30,18] (by decide)
  have XcU:=zu 27 0 [26,31,11] (by decide)
  have XcV:=zu 27 0 [26,19,11] (by decide)
  have XcW:=zl 6 1 [7,4,2,22,38] (by decide)
  have XcY:=zu 39 1 [38,35,7] (by decide)
  have Xda:=zl 28 1 [30,24,20,12,60] (by decide)
  have Xdb:=zu 57 1 [56,59,25] (by decide)
  have Xdc:=zu 9 0 [13,25,41] (by decide)
  have Xdd:=zu 35 1 [33,51,3] (by decide)
  have Xde:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xdh:=zs 30 (by decide)
  have Xdj:=zu 37 0 [33,53,5] (by decide)
  have Xdm:=zs 5 (by decide)
  have Xdo:=zb 9 2 (by decide)
  have Xdp:=zl 38 1 [39,36,34,46,6] (by decide)
  have Xdr:=zu 53 0 [52,61,37] (by decide)
  have Xds:=zu 27 1 [25,11,59] (by decide)
  have Xdt:=zu 7 1 [5,3,39] (by decide)
  have Xdw:=zl 47 0 [46,45,43,63,15] (by decide)
  have Xdx:=zu 29 0 [28,25,13] (by decide)
  have Xdy:=zu 57 1 [59,41,25] (by decide)
  have Xdz:=zs 36 (by decide)
  have XdC:=zu 3 0 [7,11,35] (by decide)
  have XdD:=zu 30 0 [28,26,22] (by decide)
  have XdE:=zu 61 0 [57,53,29] (by decide)
  have XdF:=zu 37 1 [39,33,5] (by decide)
  have XdI:=zs 6 (by decide)
  have XdJ:=zl 33 0 [32,35,37,49,1] (by decide)
  have XdK:=zb 11 2 (by decide)
  have XdL:=zu 39 0 [38,37,47] (by decide)
  have XdM:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have XdN:=zu 28 0 [29,30,60] (by decide)
  have XdO:=zu 57 0 [56,61,41] (by decide)
  have XdQ:=zl 34 1 [35,32,38,50,2] (by decide)
  have XdT:=zu 29 0 [31,25,61] (by decide)
  have XdU:=zu 59 1 [63,51,43] (by decide)
  have XdY:=zu 3 1 [2,11,35] (by decide)
  have XdZ:=zu 30 1 [28,26,62] (by decide)
  have Xea:=zl 37 1 [39,33,45,53,5] (by decide)
  have Xec:=zl 51 0 [50,49,55,59,19] (by decide)
  have Xed:=zu 6 0 [14,22,38] (by decide)
  have Xee:=zu 33 1 [35,37,1] (by decide)
  have Xef:=zb 14 3 (by decide)
  have Xeg:=zu 39 0 [38,47,55] (by decide)
  have Xei:=zl 53 1 [52,55,61,37,21] (by decide)
  have Xej:=zl 28 1 [29,30,24,20,12] (by decide)
  have Xek:=zl 57 0 [56,59,49,41,25] (by decide)
  have Xel:=zu 9 0 [8,11,41] (by decide)
  have Xem:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xen:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xeq:=zl 29 0 [28,31,25,21,13] (by decide)
  have Xer:=zs 60 (by decide)
  have Xes:=zu 37 0 [36,33,53] (by decide)
  have Xev:=zl 3 1 [2,1,7,11,19] (by decide)
  have Xew:=zb 0 4 (by decide)
  have Xex:=zl 38 0 [39,34,46,54,6] (by decide)
  have XeA:=zu 6 1 [7,14,38] (by decide)
  have XeB:=zu 33 1 [41,49,1] (by decide)
  have XeC:=zu 39 0 [35,47,55] (by decide)
  have XeE:=zu 54 1 [52,62,38] (by decide)
  have XeF:=zl 27 0 [26,25,31,19,59] (by decide)
  have XeG:=zs 7 (by decide)
  have XeI:=zu 39 1 [37,35,7] (by decide)
  have XeK:=zu 29 0 [28,31,25] (by decide)
  have XeL:=zu 57 1 [56,41,25] (by decide)
  have XeM:=zl 35 1 [34,33,39,43,51] (by decide)
  have XeN:=zl 41 1 [40,43,45,57,9] (by decide)
  have XeQ:=zu 30 0 [31,28,14] (by decide)
  have XeS:=zl 37 0 [36,39,33,45,53] (by decide)
  have XeV:=zu 5 1 [4,7,37] (by decide)
  have XeX:=zb 9 3 (by decide)
  have XeY:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xfa:=zu 53 0 [55,61,37] (by decide)
  have Xfb:=zs 28 (by decide)
  have Xff:=zl 47 0 [46,45,39,63,15] (by decide)
  have Xfg:=zu 29 0 [28,25,61] (by decide)
  have Xfk:=zu 3 0 [11,19,35] (by decide)
  have Xfl:=zu 30 0 [28,22,14] (by decide)
  have Xfm:=zu 62 1 [63,54,30] (by decide)
  have Xfn:=zu 37 1 [33,53,5] (by decide)
  have Xfq:=zu 6 0 [7,14,22] (by decide)
  have Xfr:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xfs:=zb 11 5 (by decide)
  have Xft:=zu 39 0 [38,37,55] (by decide)
  have Xfv:=zu 53 1 [52,37,21] (by decide)
  have Xfw:=zu 28 0 [29,24,20] (by decide)
  have Xfx:=zu 57 0 [61,49,41] (by decide)
  have Xfz:=zs 35 (by decide)
  have XfA:=zs 41 (by decide)
  have XfC:=zu 29 0 [31,13,61] (by decide)
  have XfD:=zu 59 1 [63,51,27] (by decide)
  have XfH:=zu 3 1 [1,7,11] (by decide)
  have XfI:=zu 30 1 [28,14,62] (by decide)
  have XfJ:=zl 38 0 [39,36,34,46,54] (by decide)
  have XfL:=zu 51 1 [50,59,35] (by decide)
  have XfM:=zu 6 1 [7,4,14] (by decide)
  have XfN:=zu 33 1 [35,41,1] (by decide)
  have XfO:=zb 14 5 (by decide)
  have XfP:=zu 39 0 [38,47,7] (by decide)
  have XfR:=zl 53 1 [55,49,61,37,21] (by decide)
  have XfS:=zl 28 1 [29,30,24,20,60] (by decide)
  have XfT:=zl 57 0 [56,61,49,41,25] (by decide)
  have XfU:=zu 9 0 [11,13,25] (by decide)
  have XfV:=zl 35 0 [33,39,43,51,3] (by decide)
  have XfW:=zl 41 0 [40,43,45,57,9] (by decide)
  have XfZ:=zl 29 0 [28,31,25,21,61] (by decide)
  have Xgb:=zu 37 0 [36,33,5] (by decide)
  have Xge:=zl 3 1 [2,1,7,11,35] (by decide)
  have Xgf:=zu 38 1 [39,54,6] (by decide)
  have Xgi:=zu 6 1 [4,14,38] (by decide)
  have Xgj:=zl 33 1 [32,35,37,49,1] (by decide)
  have Xgk:=zu 39 0 [35,47,7] (by decide)
  have Xgm:=zu 54 1 [50,62,38] (by decide)
  have Xgn:=zu 27 1 [26,25,11] (by decide)
  have Xgo:=zl 55 0 [54,53,51,63,39] (by decide)
  have Xgp:=zu 7 1 [6,5,15] (by decide)
  have Xgr:=zl 39 1 [38,37,47,55,7] (by decide)
  have Xgs:=zl 47 0 [46,45,43,39,63] (by decide)
  have Xgt:=zu 29 0 [28,31,13] (by decide)
  have Xgu:=zu 57 1 [59,49,41] (by decide)
  have Xgv:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xgw:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xgy:=zs 3 (by decide)
  have Xgz:=zu 30 0 [31,26,14] (by decide)
  have XgA:=zu 61 0 [60,57,29] (by decide)
  have XgB:=zl 37 0 [36,39,33,53,5] (by decide)
  have XgE:=zu 5 1 [7,1,37] (by decide)
  have XgF:=zs 33 (by decide)
  have XgG:=zb 9 4 (by decide)
  have XgH:=zl 38 1 [39,34,46,54,6] (by decide)
  have XgJ:=zl 53 0 [52,55,49,61,21] (by decide)
  have XgK:=zu 28 0 [29,30,24] (by decide)
  have XgL:=zl 56 1 [57,58,60,40,24] (by decide)
  have XgO:=zl 47 0 [46,43,39,63,15] (by decide)
  have XgP:=zu 29 0 [28,13,61] (by decide)
  have XgQ:=zu 59 1 [57,63,51] (by decide)
  have XgU:=zu 3 1 [2,7,11] (by decide)
  have XgV:=zu 30 0 [26,22,14] (by decide)
  have XgW:=zl 62 1 [60,58,54,46,30] (by decide)
  have XgX:=zl 37 1 [36,39,33,45,5] (by decide)
  have XgZ:=zs 51 (by decide)
  have Xha:=zu 6 0 [7,14,38] (by decide)
  have Xhb:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xhc:=zb 13 1 (by decide)
  have Xhd:=zu 39 0 [38,35,47] (by decide)
  have Xhf:=zu 53 1 [49,37,21] (by decide)
  have Xhg:=zu 28 0 [29,24,60] (by decide)
  have Xhh:=zu 57 0 [61,41,25] (by decide)
  have Xhi:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xhj:=zu 35 0 [33,51,3] (by decide)
  have Xhk:=zu 41 0 [33,57,9] (by decide)
  have Xhl:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xhm:=zu 29 0 [25,13,61] (by decide)
  have Xhn:=zu 59 1 [63,43,27] (by decide)
  have Xho:=zs 37 (by decide)
  have Xhr:=zu 3 1 [1,11,35] (by decide)
  have Xhs:=zu 30 1 [26,14,62] (by decide)
  have Xht:=zb 0 3 (by decide)
  have Xhu:=zl 38 0 [39,36,34,46,6] (by decide)
  have Xhw:=zl 51 1 [50,49,55,35,19] (by decide)
  have Xhx:=zu 6 1 [7,4,38] (by decide)
  have Xhy:=zu 33 1 [37,41,49] (by decide)
  have Xhz:=zb 17 1 (by decide)
  have XhA:=zu 39 0 [37,35,47] (by decide)
  have XhC:=zs 54 (by decide)
  have XhD:=zl 28 1 [29,30,24,12,60] (by decide)
  have XhE:=zl 57 0 [59,61,49,41,25] (by decide)
  have XhF:=zu 9 0 [11,13,41] (by decide)
  have XhG:=zu 35 1 [33,39,51] (by decide)
  have XhH:=zu 41 1 [33,57,9] (by decide)
  have XhK:=zl 29 0 [28,25,21,13,61] (by decide)
  have XhM:=zu 37 0 [36,53,5] (by decide)
  have XhR:=zu 38 1 [34,54,6] (by decide)
  have XhS:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XhU:=zu 6 1 [2,14,38] (by decide)
  have XhV:=zl 33 1 [32,37,41,49,1] (by decide)
  have XhW:=zu 39 0 [47,55,7] (by decide)
  have XhY:=zl 54 1 [55,52,50,38,22] (by decide)
  have XhZ:=zu 27 1 [26,25,59] (by decide)
  have Xia:=zs 56 (by decide)
  have Xib:=zu 7 1 [6,15,39] (by decide)
  have Xid:=zl 39 1 [38,35,47,55,7] (by decide)
  have Xie:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xif:=zu 29 0 [28,31,61] (by decide)
  have Xig:=zu 57 1 [59,49,25] (by decide)
  have Xih:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xii:=zl 41 1 [40,45,33,57,9] (by decide)
  have Xij:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xik:=zu 3 0 [7,11,19] (by decide)
  have Xil:=zu 30 0 [31,22,14] (by decide)
  have Xim:=zu 61 0 [60,53,29] (by decide)
  have Xin:=zl 37 0 [39,33,45,53,5] (by decide)
  have Xiq:=zu 5 1 [7,21,37] (by decide)
  have Xir:=zu 33 0 [35,37,41] (by decide)
  have Xis:=zb 11 0 (by decide)
  have Xit:=zs 39 (by decide)
  have Xiv:=zl 53 0 [52,49,61,37,21] (by decide)
  have Xiw:=zu 28 0 [29,30,20] (by decide)
  have Xix:=zs 57 (by decide)
  have XiB:=zu 29 0 [31,25,13] (by decide)
  have XiC:=zu 59 1 [57,63,27] (by decide)
  have XiG:=zu 3 1 [2,7,35] (by decide)
  have XiH:=zu 30 1 [28,26,14] (by decide)
  have XiI:=zl 37 1 [36,39,33,53,5] (by decide)
  have XiK:=zu 51 0 [55,35,19] (by decide)
  have XiL:=zu 6 0 [7,22,38] (by decide)
  have XiM:=zu 33 1 [35,37,41] (by decide)
  have XiN:=zb 14 0 (by decide)
  have XiO:=zu 39 0 [38,35,55] (by decide)
  have XiQ:=zl 53 1 [52,55,49,61,37] (by decide)
  have XiR:=zu 28 1 [30,24,20] (by decide)
  have XiS:=zl 57 0 [56,59,61,49,25] (by decide)
  have XiT:=zs 9 (by decide)
  have XiU:=zl 35 0 [34,33,39,43,51] (by decide)
  have XiV:=zl 41 0 [40,43,45,33,57] (by decide)
  have XiY:=zu 29 0 [21,13,61] (by decide)
  have XiZ:=zl 59 1 [58,57,51,43,27] (by decide)
  have Xja:=zu 37 0 [36,39,53] (by decide)
  have Xjb:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Xjd:=zu 3 1 [7,11,35] (by decide)
  have Xje:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xjg:=zs 52 (by decide)
  have Xjh:=zu 6 1 [7,2,38] (by decide)
  have Xji:=zu 33 1 [37,41,1] (by decide)
  have Xjj:=zu 39 0 [37,47,55] (by decide)
  have Xjl:=zu 54 0 [55,38,22] (by decide)
  have Xjm:=zl 28 1 [29,30,20,12,60] (by decide)
  have Xjn:=zu 57 1 [56,59,41] (by decide)
  have Xjo:=zu 9 0 [11,25,41] (by decide)
  have Xjp:=zu 35 1 [33,39,3] (by decide)
  have Xjq:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xjt:=zl 29 0 [31,25,21,13,61] (by decide)
  have Xjv:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Xjx:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xjz:=zb 9 0 (by decide)
  have XjA:=zl 38 1 [39,36,34,46,54] (by decide)
  have XjD:=zl 6 1 [7,4,2,14,38] (by decide)
  have XjE:=zs 34 (by decide)
  have XjF:=zu 39 1 [38,37,7] (by decide)
  have XjH:=zc 5 (by decide)
  have XjI:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have XjO:=zc 1 (by decide)
  have XjP:=zs 1 (by decide)
  have Xkc:=zl 1 1 [3,5,9,17,33] (by decide)
  have Xki:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xkl:=zu 3 0 [7,19,35] (by decide)
  have Xkm:=zl 33 1 [32,35,37,41,49] (by decide)
  have Xkn:=zu 22 0 [18,30,54] (by decide)
  have Xko:=zu 37 0 [45,53,5] (by decide)
  have Xkp:=zu 62 1 [60,54,30] (by decide)
  have Xkq:=zu 29 0 [25,21,13] (by decide)
  have Xkr:=zu 19 0 [17,3,51] (by decide)
  have Xkt:=zu 37 1 [39,45,5] (by decide)
  have Xku:=zu 26 1 [24,30,10] (by decide)
  have Xkv:=zb 3 1 (by decide)
  have Xkw:=zu 30 0 [28,26,14] (by decide)
  have Xky:=zu 21 0 [20,17,29] (by decide)
  have Xkz:=zu 7 1 [6,3,15] (by decide)
  have XkA:=zu 25 0 [24,27,29] (by decide)
  have XkC:=zu 27 0 [25,19,11] (by decide)
  have XkF:=zl 5 0 [4,7,13,21,37] (by decide)
  have XkG:=zu 21 1 [23,17,53] (by decide)
  have XkH:=zu 53 0 [52,55,61] (by decide)
  have XkI:=zl 7 1 [6,5,3,15,23] (by decide)
  have XkJ:=zu 11 1 [10,15,3] (by decide)
  have XkK:=zu 28 0 [29,24,12] (by decide)
  have XkL:=zb 17 0 (by decide)
  have XkN:=zl 3 0 [2,1,7,19,35] (by decide)
  have XkO:=zu 6 0 [4,14,22] (by decide)
  have XkP:=zl 22 0 [23,20,30,6,54] (by decide)
  have XkQ:=zl 37 0 [36,33,45,53,5] (by decide)
  have XkR:=zb 0 1 (by decide)
  have XkS:=zl 14 0 [12,10,6,30,46] (by decide)
  have XkU:=zl 3 1 [1,7,11,19,35] (by decide)
  have XkV:=zs 20 (by decide)
  have XkW:=zu 35 0 [39,51,3] (by decide)
  have XkY:=zu 41 1 [43,33,9] (by decide)
  have XkZ:=zb 5 0 (by decide)
  have Xla:=zl 15 1 [14,13,11,7,31] (by decide)
  have Xlc:=zu 21 0 [20,5,53] (by decide)
  have Xle:=zu 25 0 [24,29,17] (by decide)
  have Xlf:=zu 38 1 [36,54,6] (by decide)
  have Xlg:=zl 27 0 [26,25,31,11,59] (by decide)
  have Xli:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xlj:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xlk:=zu 53 0 [55,61,21] (by decide)
  have Xll:=zl 7 1 [5,3,15,23,39] (by decide)
  have Xlm:=zu 25 1 [24,27,57] (by decide)
  have Xln:=zu 39 0 [38,55,7] (by decide)
  have Xlo:=zu 11 1 [9,15,27] (by decide)
  have Xlp:=zb 17 4 (by decide)
  have Xlq:=zu 29 0 [28,21,61] (by decide)
  have Xlr:=zu 19 0 [18,17,27] (by decide)
  have Xls:=zl 23 1 [22,21,31,7,55] (by decide)
  have Xlt:=zu 37 1 [36,39,5] (by decide)
  have Xlu:=zu 55 0 [54,53,39] (by decide)
  have Xlv:=zu 14 1 [15,10,6] (by decide)
  have Xlx:=zu 51 0 [49,55,19] (by decide)
  have Xly:=zu 7 0 [5,3,39] (by decide)
  have Xlz:=zu 24 1 [26,8,56] (by decide)
  have XlB:=zu 27 0 [26,25,31] (by decide)
  have XlC:=zb 5 4 (by decide)
  have XlD:=zl 30 1 [31,28,26,22,14] (by decide)
  have XlE:=zu 5 0 [4,13,37] (by decide)
  have XlF:=zu 25 0 [24,9,57] (by decide)
  have XlG:=zu 59 1 [57,63,43] (by decide)
  have XlH:=zu 27 1 [26,11,59] (by decide)
  have XlI:=zb 11 4 (by decide)
  have XlJ:=zu 33 1 [35,37,49] (by decide)
  have XlL:=zu 39 0 [37,47,7] (by decide)
  have XlM:=zu 11 1 [15,3,43] (by decide)
  have XlN:=zu 28 1 [30,20,60] (by decide)
  have XlO:=zb 19 2 (by decide)
  have XlP:=zu 13 0 [12,9,29] (by decide)
  have XlQ:=zu 3 1 [1,7,35] (by decide)
  have XlR:=zu 19 0 [18,27,51] (by decide)
  have XlT:=zu 37 1 [39,33,45] (by decide)
  have XlU:=zl 55 0 [54,53,51,63,23] (by decide)
  have XlV:=zu 26 1 [27,24,10] (by decide)
  have XlW:=zu 14 1 [12,6,30] (by decide)
  have XlX:=zu 30 0 [31,26,22] (by decide)
  have XlZ:=zu 35 1 [34,39,51] (by decide)
  have Xma:=zl 51 0 [50,49,59,35,19] (by decide)
  have Xmb:=zu 7 1 [6,5,3] (by decide)
  have Xmc:=zs 38 (by decide)
  have Xmd:=zb 7 2 (by decide)
  have Xme:=zs 2 (by decide)
  have Xmg:=zu 5 0 [13,21,37] (by decide)
  have Xmh:=zl 35 1 [33,39,43,51,3] (by decide)
  have Xmj:=zu 7 1 [3,15,23] (by decide)
  have Xmk:=zu 25 0 [27,17,9] (by decide)
  have Xml:=zu 39 0 [38,37,35] (by decide)
  have Xmm:=zl 11 0 [9,15,3,27,43] (by decide)
  have Xmn:=zl 5 1 [4,7,1,21,37] (by decide)
  have Xmo:=zu 22 0 [20,30,6] (by decide)
  have Xmp:=zu 37 0 [39,33,53] (by decide)
  have Xmq:=zl 53 1 [52,55,49,61,21] (by decide)
  have Xmr:=zu 39 0 [35,55,7] (by decide)
  have Xms:=zl 61 0 [60,63,57,53,45] (by decide)
  have Xmt:=zb 20 3 (by decide)
  have Xmu:=zl 18 0 [19,16,26,2,50] (by decide)
  have Xmv:=zl 33 1 [32,35,37,41,1] (by decide)
  have Xmx:=zu 22 0 [18,6,54] (by decide)
  have Xmy:=zu 54 0 [55,52,22] (by decide)
  have Xmz:=zu 9 0 [11,1,41] (by decide)
  have XmA:=zu 26 0 [27,24,30] (by decide)
  have XmB:=zu 29 0 [25,21,61] (by decide)
  have XmC:=zl 3 1 [2,1,7,19,35] (by decide)
  have XmD:=zu 19 0 [27,3,51] (by decide)
  have XmE:=zu 35 0 [33,39,51] (by decide)
  have XmF:=zl 6 1 [7,4,14,22,38] (by decide)
  have XmG:=zu 24 1 [25,26,8] (by decide)
  have XmH:=zu 37 1 [39,53,5] (by decide)
  have XmI:=zu 26 1 [24,18,10] (by decide)
  have XmJ:=zb 3 2 (by decide)
  have XmM:=zu 21 0 [20,17,5] (by decide)
  have XmN:=zu 7 1 [6,3,23] (by decide)
  have XmO:=zu 25 0 [24,27,17] (by decide)
  have XmP:=zu 38 1 [39,34,54] (by decide)
  have XmQ:=zu 27 0 [31,19,11] (by decide)
  have XmS:=zs 17 (by decide)
  have XmU:=zl 5 0 [4,1,13,21,37] (by decide)
  have XmV:=zu 21 1 [23,5,53] (by decide)
  have XmW:=zl 7 1 [6,5,3,15,39] (by decide)
  have XmX:=zu 25 0 [17,9,57] (by decide)
  have XmY:=zu 39 0 [38,35,7] (by decide)
  have Xna:=zu 11 1 [10,15,27] (by decide)
  have Xnc:=zl 3 0 [2,1,11,19,35] (by decide)
  have Xnd:=zu 6 0 [2,14,22] (by decide)
  have Xne:=zl 22 0 [23,18,30,6,54] (by decide)
  have Xnf:=zl 9 0 [8,11,1,25,41] (by decide)
  have Xng:=zl 39 1 [37,35,47,55,7] (by decide)
  have Xnh:=zb 0 2 (by decide)
  have Xni:=zu 14 1 [15,12,10] (by decide)
  have Xnj:=zs 4 (by decide)
  have Xnk:=zu 20 0 [21,22,28] (by decide)
  have Xnl:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xnm:=zu 7 0 [6,5,3] (by decide)
  have Xnn:=zu 24 1 [25,8,56] (by decide)
  have Xno:=zu 37 1 [45,53,5] (by decide)
  have Xnq:=zu 41 1 [45,33,57] (by decide)
  have Xnr:=zb 5 1 (by decide)
  have Xns:=zu 21 0 [17,29,5] (by decide)
  have Xnt:=zu 35 1 [39,51,3] (by decide)
  have Xnu:=zu 7 1 [6,23,39] (by decide)
  have Xnv:=zu 25 0 [24,29,9] (by decide)
  have Xnw:=zu 57 1 [49,41,25] (by decide)
  have Xnx:=zl 27 0 [25,31,19,11,59] (by decide)
  have Xny:=zb 11 1 (by decide)
  have XnA:=zl 17 0 [16,19,25,1,49] (by decide)
  have XnB:=zs 49 (by decide)
  have XnC:=zu 5 1 [4,21,37] (by decide)
  have XnD:=zl 21 1 [20,23,17,5,53] (by decide)
  have XnF:=zu 53 0 [61,37,21] (by decide)
  have XnG:=zs 8 (by decide)
  have XnH:=zu 11 1 [9,3,27] (by decide)
  have XnI:=zu 28 1 [30,24,12] (by decide)
  have XnJ:=zb 17 5 (by decide)
  have XnK:=zu 19 0 [18,17,3] (by decide)
  have XnL:=zu 6 1 [7,2,14] (by decide)
  have XnM:=zl 23 1 [22,19,31,7,55] (by decide)
  have XnN:=zu 37 1 [36,33,53] (by decide)
  have XnO:=zu 55 0 [54,51,39] (by decide)
  have XnP:=zu 14 1 [15,10,30] (by decide)
  have XnQ:=zu 30 0 [31,28,26] (by decide)
  have XnS:=zu 20 1 [21,4,52] (by decide)
  have XnT:=zu 35 1 [34,33,39] (by decide)
  have XnU:=zl 7 0 [6,5,15,23,39] (by decide)
  have XnV:=zu 24 1 [28,8,56] (by decide)
  have XnW:=zl 37 1 [36,39,45,53,5] (by decide)
  have XnY:=zu 27 0 [26,25,19] (by decide)
  have XnZ:=zb 5 5 (by decide)
  have Xoa:=zu 31 0 [30,29,27] (by decide)
  have Xob:=zu 5 0 [4,21,37] (by decide)
  have Xoc:=zu 21 1 [20,23,17] (by decide)
  have Xod:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xof:=zu 7 1 [5,15,23] (by decide)
  have Xoh:=zu 17 1 [21,1,49] (by decide)
  have Xoj:=zu 5 1 [1,21,37] (by decide)
  have Xok:=zu 22 0 [20,18,30] (by decide)
  have Xol:=zu 39 0 [37,55,7] (by decide)
  have Xom:=zu 11 1 [15,27,43] (by decide)
  have Xon:=zu 28 1 [24,20,12] (by decide)
  have Xoo:=zb 19 3 (by decide)
  have Xop:=zu 29 0 [31,21,13] (by decide)
  have Xoq:=zu 19 0 [18,3,51] (by decide)
  have Xos:=zl 24 0 [25,26,28,16,56] (by decide)
  have Xot:=zu 37 1 [39,33,53] (by decide)
  have Xou:=zl 55 0 [54,53,63,39,23] (by decide)
  have Xov:=zu 26 1 [27,30,18] (by decide)
  have Xow:=zu 41 0 [43,33,9] (by decide)
  have Xox:=zu 14 1 [10,6,30] (by decide)
  have Xoz:=zl 20 1 [21,16,28,4,52] (by decide)
  have XoA:=zu 35 1 [34,39,3] (by decide)
  have XoB:=zl 24 1 [25,28,16,8,56] (by decide)
  have XoC:=zb 7 3 (by decide)
  have XoD:=zl 5 0 [4,7,1,13,21] (by decide)
  have XoF:=zu 7 1 [3,15,39] (by decide)
  have XoG:=zu 25 0 [27,17,57] (by decide)
  have XoH:=zu 11 1 [10,9,15] (by decide)
  have XoI:=zs 43 (by decide)
  have XoJ:=zb 14 2 (by decide)
  have XoK:=zu 3 0 [1,19,35] (by decide)
  have XoL:=zl 5 1 [4,7,13,21,37] (by decide)
  have XoM:=zu 22 0 [20,30,54] (by decide)
  have XoN:=zu 37 0 [39,33,5] (by decide)
  have XoO:=zl 53 1 [52,55,49,37,21] (by decide)
  have XoP:=zu 62 1 [63,60,54] (by decide)
  have XoQ:=zb 22 0 (by decide)
  have XoR:=zu 29 0 [28,31,21] (by decide)
  have XoS:=zl 3 0 [2,1,7,11,19] (by decide)
  have XoT:=zu 18 1 [26,2,50] (by decide)
  have XoU:=zu 22 0 [30,6,54] (by decide)
  have XoV:=zu 54 0 [55,50,22] (by decide)
  have XoW:=zl 39 1 [38,37,35,47,55] (by decide)
  have XoX:=zb 0 0 (by decide)
  have XoY:=zl 3 1 [2,1,11,19,35] (by decide)
  have XoZ:=zl 19 0 [18,17,23,27,51] (by decide)
  have Xpa:=zu 35 0 [33,39,3] (by decide)
  have Xpb:=zl 6 1 [7,2,14,22,38] (by decide)
  have Xpc:=zu 37 1 [33,45,53] (by decide)
  have Xpe:=zl 9 1 [8,11,1,25,41] (by decide)
  have Xpf:=zb 3 4 (by decide)
  have Xph:=zu 21 0 [20,29,5] (by decide)
  have Xpi:=zu 35 1 [33,43,51] (by decide)
  have Xpk:=zu 7 1 [6,3,39] (by decide)
  have Xpl:=zu 25 0 [24,27,9] (by decide)
  have Xpm:=zu 38 1 [39,34,6] (by decide)
  have Xpn:=zl 27 0 [26,25,31,19,11] (by decide)
  have Xpo:=zu 33 0 [35,41,49] (by decide)
  have Xpq:=zl 5 0 [7,1,13,21,37] (by decide)
  have Xpr:=zu 21 1 [17,5,53] (by decide)
  have Xps:=zu 53 0 [55,49,61] (by decide)
  have Xpt:=zl 7 1 [6,5,3,23,39] (by decide)
  have Xpv:=zu 11 1 [10,3,27] (by decide)
  have Xpw:=zu 28 0 [29,20,12] (by decide)
  have Xpx:=zb 17 2 (by decide)
  have Xpz:=zl 3 0 [2,7,11,19,35] (by decide)
  have XpA:=zl 23 1 [22,21,19,31,55] (by decide)
  have XpB:=zu 37 1 [36,39,33] (by decide)
  have XpC:=zs 40 (by decide)
  have XpD:=zu 14 1 [15,12,6] (by decide)
  have XpF:=zl 20 0 [21,16,28,4,52] (by decide)
  have XpG:=zl 35 0 [34,33,43,51,3] (by decide)
  have XpH:=zu 7 0 [6,5,39] (by decide)
  have XpI:=zu 24 1 [26,28,8] (by decide)
  have XpJ:=zl 37 1 [36,39,33,45,53] (by decide)
  have XpK:=zu 41 1 [45,33,9] (by decide)
  have XpL:=zb 5 2 (by decide)
  have XpN:=zu 5 0 [4,7,13] (by decide)
  have XpO:=zu 21 0 [17,29,53] (by decide)
  have XpP:=zu 35 1 [43,51,3] (by decide)
  have XpR:=zu 7 1 [5,3,15] (by decide)
  have XpS:=zl 57 1 [56,61,49,41,25] (by decide)
  have XpT:=zu 11 0 [9,3,27] (by decide)
  have XpV:=zl 17 0 [16,21,25,1,49] (by decide)
  have XpX:=zu 5 1 [7,1,21] (by decide)
  have XpY:=zl 36 1 [37,38,32,52,4] (by decide)
  have XpZ:=zu 39 0 [37,35,55] (by decide)
  have Xqa:=zu 11 1 [9,3,43] (by decide)
  have Xqb:=zu 28 1 [30,24,60] (by decide)
  have Xqc:=zb 18 0 (by decide)
  have Xqd:=zu 29 0 [31,25,21] (by decide)
  have Xqe:=zu 19 0 [18,17,51] (by decide)
  have Xqf:=zl 49 1 [51,53,57,33,17] (by decide)
  have Xqg:=zl 23 1 [21,19,31,7,55] (by decide)
  have Xqh:=zu 37 1 [36,33,5] (by decide)
  have Xqi:=zu 55 0 [53,51,39] (by decide)
  have Xqj:=zu 14 1 [15,6,30] (by decide)
  have Xqk:=zu 30 0 [31,28,22] (by decide)
  have Xqm:=zu 35 1 [34,33,51] (by decide)
  have Xqn:=zl 7 0 [6,3,15,23,39] (by decide)
  have Xqo:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xqp:=zb 7 0 (by decide)
  have Xqr:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xqt:=zu 5 0 [7,1,13] (by decide)
  have Xqu:=zu 21 1 [20,23,5] (by decide)
  have Xqw:=zu 7 1 [5,15,39] (by decide)
  have Xqx:=zl 38 1 [36,34,46,54,6] (by decide)
  have Xqy:=zu 59 1 [57,51,27] (by decide)
  have Xqz:=zl 11 0 [10,9,3,27,43] (by decide)
  have XqA:=zl 27 1 [26,25,31,19,11] (by decide)
  have XqC:=zl 17 1 [16,19,21,25,1] (by decide)
  have XqD:=zl 5 1 [4,7,1,13,21] (by decide)
  have XqE:=zu 22 0 [20,18,6] (by decide)
  have XqG:=zu 28 1 [24,20,60] (by decide)
  have XqH:=zb 20 0 (by decide)
  have XqI:=zu 29 0 [31,21,61] (by decide)
  have XqJ:=zu 19 0 [17,27,3] (by decide)
  have XqL:=zl 6 1 [7,4,2,14,22] (by decide)
  have XqM:=zl 55 0 [54,51,63,39,23] (by decide)
  have XqN:=zu 26 1 [27,18,10] (by decide)
  have XqO:=zu 41 0 [45,33,9] (by decide)
  have XqQ:=zu 35 1 [34,51,3] (by decide)
  have XqR:=zu 51 1 [49,59,35] (by decide)
  have XqS:=zu 7 1 [6,5,23] (by decide)
  have XqT:=zu 27 0 [25,31,19] (by decide)
  have XqU:=zb 7 4 (by decide)
  have XqX:=zl 5 0 [4,7,1,13,37] (by decide)
  have XqY:=zu 21 1 [20,5,53] (by decide)
  have XqZ:=zl 52 1 [53,54,60,36,20] (by decide)
  have Xra:=zu 7 1 [3,23,39] (by decide)
  have Xrb:=zu 25 0 [29,17,9] (by decide)
  have Xrc:=zu 59 1 [51,43,27] (by decide)
  have Xrd:=zu 11 1 [10,9,3] (by decide)
  have Xre:=zl 17 1 [16,21,25,1,49] (by decide)
  have Xrf:=zu 33 1 [37,49,1] (by decide)
  have Xrg:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xrh:=zu 22 0 [20,6,54] (by decide)
  have Xri:=zu 37 0 [39,53,5] (by decide)
  have Xrj:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xrk:=zu 39 1 [38,37,35] (by decide)
  have Xrl:=zu 62 1 [63,60,30] (by decide)
  have Xrn:=zb 22 3 (by decide)
  have Xro:=zl 3 0 [2,1,7,11,35] (by decide)
  have Xrp:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xrq:=zl 22 0 [23,20,18,6,54] (by decide)
  have Xrr:=zl 37 0 [36,39,45,53,5] (by decide)
  have Xrs:=zl 3 1 [2,7,11,19,35] (by decide)
  have Xrt:=zl 19 0 [18,23,27,3,51] (by decide)
  have Xru:=zl 6 1 [4,2,14,22,38] (by decide)
  have Xrv:=zu 37 1 [33,45,5] (by decide)
  have Xrx:=zl 9 1 [8,13,1,25,41] (by decide)
  have Xry:=zu 41 1 [43,33,57] (by decide)
  have Xrz:=zb 3 5 (by decide)
  have XrA:=zl 30 0 [31,28,26,14,62] (by decide)
  have XrC:=zu 21 0 [20,29,53] (by decide)
  have XrD:=zu 35 1 [33,43,3] (by decide)
  have XrF:=zu 7 1 [6,15,23] (by decide)
  have XrG:=zu 25 0 [24,27,57] (by decide)
  have XrI:=zu 33 0 [35,41,1] (by decide)
  have XrK:=zu 5 1 [4,7,21] (by decide)
  have XrL:=zl 21 1 [20,23,17,29,5] (by decide)
  have XrN:=zl 7 1 [6,5,15,23,39] (by decide)
  have XrO:=zu 11 1 [9,15,3] (by decide)
  have XrP:=zu 28 0 [29,20,60] (by decide)
  have XrQ:=zb 17 3 (by decide)
  have XrR:=zu 29 0 [28,21,13] (by decide)
  have XrT:=zl 3 0 [1,7,11,19,35] (by decide)
  have XrV:=zl 23 1 [22,21,19,7,55] (by decide)
  have XrW:=zu 37 1 [36,39,53] (by decide)
  have XrX:=zu 55 0 [54,53,51] (by decide)
  have XrY:=zl 26 0 [27,24,30,10,58] (by decide)
  have XrZ:=zu 14 1 [15,12,30] (by decide)
  have Xsa:=zl 45 1 [47,41,37,61,13] (by decide)
  have Xsc:=zu 51 0 [50,55,19] (by decide)
  have Xsd:=zu 7 0 [6,3,39] (by decide)
  have Xse:=zb 5 3 (by decide)
  have Xsf:=zu 5 0 [4,13,21] (by decide)
  have Xsg:=zu 21 0 [17,5,53] (by decide)
  have Xsi:=zu 7 1 [5,3,23] (by decide)
  have Xsj:=zu 25 0 [24,17,57] (by decide)
  have Xsk:=zl 11 0 [10,9,15,3,27] (by decide)
  have Xsl:=zb 11 3 (by decide)
  have Xsn:=zl 21 1 [20,17,29,5,53] (by decide)
  have Xso:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xsq:=zu 11 1 [15,3,27] (by decide)
  have Xsr:=zu 28 1 [30,20,12] (by decide)
  have Xss:=zb 18 1 (by decide)
  have Xst:=zl 12 1 [13,14,8,4,28] (by decide)
  have Xsu:=zs 45 (by decide)
  have Xsv:=zu 19 0 [18,27,3] (by decide)
  have Xsw:=zs 50 (by decide)
  have Xsx:=zu 37 1 [36,53,5] (by decide)
  have Xsy:=zb 0 5 (by decide)
  have Xsz:=zu 14 1 [12,10,30] (by decide)
  have XsB:=zl 20 1 [21,22,16,28,52] (by decide)
  have XsC:=zu 35 1 [34,33,3] (by decide)
  have XsD:=zl 51 0 [50,49,55,35,19] (by decide)
  have XsE:=zl 7 0 [5,3,15,23,39] (by decide)
  have XsF:=zl 24 1 [25,26,28,16,56] (by decide)
  have XsG:=zu 27 0 [26,31,19] (by decide)
  have XsH:=zb 7 1 (by decide)
  have XsJ:=zu 5 0 [7,13,37] (by decide)
  have XsK:=zu 21 1 [20,23,53] (by decide)
  have XsL:=zl 35 1 [34,39,43,51,3] (by decide)
  have XsM:=zu 7 1 [5,23,39] (by decide)
  have XsN:=zb 13 2 (by decide)
  have XsO:=zl 2 1 [3,6,10,18,34] (by decide)
  have XsP:=zu 33 1 [35,49,1] (by decide)
  have XsR:=zl 5 1 [4,7,1,13,37] (by decide)
  have XsS:=zu 22 0 [20,18,54] (by decide)
  have XsU:=zl 25 1 [24,27,29,17,9] (by decide)
  have XsV:=zu 61 0 [57,45,29] (by decide)
  have XsW:=zl 11 1 [10,9,15,3,43] (by decide)
  have XsY:=zb 20 2 (by decide)
  have XsZ:=zu 37 1 [39,45,53] (by decide)
  have Xta:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xtc:=zu 35 1 [33,39,43] (by decide)
  have Xtd:=zu 7 1 [6,5,39] (by decide)
  have Xte:=zu 27 0 [25,31,11] (by decide)
  have Xtf:=zb 7 5 (by decide)
  have Xth:=zl 5 0 [4,7,1,21,37] (by decide)
  have Xti:=zu 21 1 [23,17,5] (by decide)
  have Xtj:=zl 36 0 [37,38,32,52,4] (by decide)
  have Xtk:=zs 53 (by decide)
  have Xtl:=zu 7 1 [15,23,39] (by decide)
  have Xtm:=zu 11 1 [10,9,27] (by decide)
  have Xto:=zs 18 (by decide)
  have Xtq:=zl 5 1 [7,1,13,21,37] (by decide)
  have Xtr:=zu 22 0 [18,30,6] (by decide)
  have Xts:=zl 28 1 [29,24,20,12,60] (by decide)
  have Xtt:=zb 22 4 (by decide)
  have Xtu:=zp true [19,31,35] [] 0 0 (by decide)
  have Xtv:=zp false [3,39,54] [] 0 0 (by decide)
  have Xtw:=zp true [13,19] [32] 0 1 (by decide)
  have Xtx:=zu 22 0 [23,18,54] (by decide)
  have Xty:=zp true [7,25,31] [] 0 0 (by decide)
  have Xtz:=zp true [25,41,61] [] 0 0 (by decide)
  have XtA:=zp false [15,53,57] [] 0 0 (by decide)
  have XtB:=zp true [14,19] [32] 0 1 (by decide)
  have XtC:=zp true [11,31,55] [] 0 0 (by decide)
  have XtD:=zp true [31,37,55] [] 0 0 (by decide)
  have XtE:=zb 55 3 (by decide)
  have XtF:=zp true [26,41] [32] 0 1 (by decide)
  have XtG:=zp true [13,25,61] [] 0 0 (by decide)
  have XtH:=zp false [30,53] [40] 1 0 (by decide)
  have XtI:=zp true [7,25] [32] 0 1 (by decide)
  have XtJ:=zp true [31,61] [32] 0 1 (by decide)
  have XtK:=zp true [13,37,55] [] 0 0 (by decide)
  have XtL:=zp true [19,31,55] [] 0 0 (by decide)
  have XtM:=zb 33 2 (by decide)
  have XtN:=zp false [6,9,15] [] 0 0 (by decide)
  have XtO:=zp true [13,28] [32] 0 1 (by decide)
  have XtP:=zu 23 0 [22,21,55] (by decide)
  have XtQ:=zp true [7,31,38] [] 0 0 (by decide)
  have XtR:=zp true [26,31,55] [] 0 0 (by decide)
  have XtS:=zb 47 3 (by decide)
  have XtT:=zp true [14,31] [32] 0 1 (by decide)
  have XtU:=zp true [13,19,21] [] 0 0 (by decide)
  have XtV:=zp true [31,38,61] [] 0 0 (by decide)
  have XtW:=zb 57 2 (by decide)
  have XtX:=zu 19 0 [18,23,27] (by decide)
  have XtY:=zp true [28,37] [32] 0 1 (by decide)
  have XtZ:=zp true [13,28,55] [] 0 0 (by decide)
  have Xua:=zp false [3,9,39] [] 0 0 (by decide)
  have Xub:=zp true [7,37] [32] 0 1 (by decide)
  have Xuc:=zu 21 0 [23,29,53] (by decide)
  have Xud:=zp true [38,61] [32] 0 1 (by decide)
  have Xue:=zp true [14,19,31] [] 0 0 (by decide)
  have Xuf:=zp true [19,55,61] [] 0 0 (by decide)
  have Xug:=zb 38 0 (by decide)
  have Xuh:=zp false [6,39,54] [] 0 0 (by decide)
  have Xui:=zp true [13,38] [32] 0 1 (by decide)
  have Xuj:=zu 23 0 [22,31,55] (by decide)
  have Xuk:=zp true [7,31,61] [] 0 0 (by decide)
  have Xul:=zp true [28,31,55] [] 0 0 (by decide)
  have Xum:=zb 48 0 (by decide)
  have Xun:=zp true [14,55] [32] 0 1 (by decide)
  have Xuo:=zp true [13,19,41] [] 0 0 (by decide)
  have Xup:=zp true [31,47,61] [] 0 0 (by decide)
  have Xuq:=zc 8 (by decide)
  have Xur:=zu 19 0 [17,23,51] (by decide)
  have Xus:=zp true [31,35] [16] 1 0 (by decide)
  have Xut:=zp true [13,31,41] [] 0 0 (by decide)
  have Xuu:=zp false [3,18,39] [] 0 0 (by decide)
  have Xuv:=zp true [11,14] [32] 0 1 (by decide)
  have Xuw:=zp true [25,28,61] [] 0 0 (by decide)
  have Xux:=zb 42 0 (by decide)
  have Xuy:=zp false [15,30,39] [] 0 0 (by decide)
  have Xuz:=zp true [13,55] [32] 0 0 (by decide)
  have XuA:=zu 23 0 [19,7,55] (by decide)
  have XuB:=zp true [11,13,55] [] 0 0 (by decide)
  have XuC:=zp true [31,35,41] [] 0 0 (by decide)
  have XuD:=zb 53 2 (by decide)
  have XuE:=zp true [19,41] [32] 0 1 (by decide)
  have XuF:=zp true [13,25,28] [] 0 0 (by decide)
  have XuG:=zp false [3,39] [46] 0 0 (by decide)
  have XuH:=zp true [31,47] [32] 0 1 (by decide)
  have XuI:=zp true [13,35,38] [] 0 0 (by decide)
  have XuJ:=zb 24 4 (by decide)
  have XuK:=zp false [3,30,39] [] 0 0 (by decide)
  have XuL:=zp true [11,41] [32] 0 1 (by decide)
  have XuM:=zu 22 0 [23,20,6] (by decide)
  have XuN:=zp true [7,13,41] [] 0 0 (by decide)
  have XuO:=zp true [19,31,37] [] 0 0 (by decide)
  have XuP:=zb 29 2 (by decide)
  have XuQ:=zp false [3,39,57] [] 0 0 (by decide)
  have XuR:=zp true [13,26] [16] 1 0 (by decide)
  have XuS:=zu 22 0 [23,30,6] (by decide)
  have XuT:=zp true [7,26,31] [] 0 0 (by decide)
  have XuU:=zp true [25,55,61] [] 0 0 (by decide)
  have XuV:=zb 47 0 (by decide)
  have XuW:=zp true [14,26] [16] 1 0 (by decide)
  have XuX:=zp true [11,31,61] [] 0 0 (by decide)
  have XuY:=zp true [31,37,61] [] 0 0 (by decide)
  have XuZ:=zc 9 (by decide)
  have Xva:=zp true [28,31] [16] 1 0 (by decide)
  have Xvb:=zp true [13,26,31] [] 0 0 (by decide)
  have Xvc:=zp false [3,5,39] [] 0 0 (by decide)
  have Xvd:=zp true [7,26] [32] 0 1 (by decide)
  have Xve:=zp true [35,41] [32] 0 1 (by decide)
  have Xvf:=zp true [13,38,55] [] 0 0 (by decide)
  have Xvg:=zp true [19,31,61] [] 0 0 (by decide)
  have Xvh:=zb 33 3 (by decide)
  have Xvi:=zp false [6,15,18] [] 0 0 (by decide)
  have Xvj:=zp true [13,31] [16] 1 0 (by decide)
  have Xvk:=zu 23 0 [22,19,31] (by decide)
  have Xvl:=zp true [7,31,41] [] 0 0 (by decide)
  have Xvm:=zp true [26,31,61] [] 0 0 (by decide)
  have Xvn:=zb 47 4 (by decide)
  have Xvo:=zp true [14,35] [32] 0 1 (by decide)
  have Xvp:=zp true [13,19,25] [] 0 0 (by decide)
  have Xvq:=zp true [31,41,55] [] 0 0 (by decide)
  have Xvr:=zb 57 3 (by decide)
  have Xvs:=zu 19 0 [18,23,51] (by decide)
  have Xvt:=zp true [28,55] [32] 0 1 (by decide)
  have Xvu:=zp true [13,28,61] [] 0 0 (by decide)
  have Xvv:=zp false [3,15,17] [] 0 0 (by decide)
  have Xvw:=zp true [7,55] [32] 0 1 (by decide)
  have Xvx:=zp true [14,31,35] [] 0 0 (by decide)
  have Xvy:=zp true [21,31,55] [] 0 0 (by decide)
  have Xvz:=zb 38 3 (by decide)
  have XvA:=zp false [15,17,51] [] 0 0 (by decide)
  have XvB:=zp true [13,47] [32] 0 1 (by decide)
  have XvC:=zu 23 0 [22,7,55] (by decide)
  have XvD:=zp true [7,41,61] [] 0 0 (by decide)
  have XvE:=zp true [28,31,61] [] 0 0 (by decide)
  have XvF:=zb 48 4 (by decide)
  have XvG:=zp true [14,61] [32] 0 1 (by decide)
  have XvH:=zp true [13,19,55] [] 0 0 (by decide)
  have XvI:=zp true [31,55,61] [] 0 0 (by decide)
  have XvJ:=zp true [31,35] [32] 0 1 (by decide)
  have XvK:=zp true [13,31,55] [] 0 0 (by decide)
  have XvL:=zp false [3,20,39] [] 0 0 (by decide)
  have XvM:=zp true [11,25] [32] 0 1 (by decide)
  have XvN:=zp true [25,31,35] [] 0 0 (by decide)
  have XvO:=zb 44 0 (by decide)
  have XvP:=zp false [15,33,57] [] 0 0 (by decide)
  have XvQ:=zp true [13,55] [32] 0 1 (by decide)
  have XvR:=zu 23 0 [31,7,55] (by decide)
  have XvS:=zp true [11,19,31] [] 0 0 (by decide)
  have XvT:=zp true [31,35,47] [] 0 0 (by decide)
  have XvU:=zb 53 3 (by decide)
  have XvV:=zp true [26,31] [32] 0 1 (by decide)
  have XvW:=zp true [13,25,31] [] 0 0 (by decide)
  have XvX:=zp false [9,39] [40] 1 0 (by decide)
  have XvY:=zp true [7,11] [32] 0 1 (by decide)
  have XvZ:=zp true [31,55] [16] 1 0 (by decide)
  have Xwa:=zp true [13,35,47] [] 0 0 (by decide)
  have Xwb:=zb 26 0 (by decide)
  have Xwc:=zp false [3,33,39] [] 0 0 (by decide)
  have Xwd:=zp true [11,55] [32] 0 1 (by decide)
  have Xwe:=zu 22 0 [23,20,54] (by decide)
  have Xwf:=zp true [7,13,55] [] 0 0 (by decide)
  have Xwg:=zp true [19,31,41] [] 0 0 (by decide)
  have Xwh:=zb 29 3 (by decide)
  have Xwi:=zp false [5,15,57] [] 0 0 (by decide)
  have Xwj:=zp true [13,26] [32] 0 1 (by decide)
  have Xwk:=zu 22 0 [23,30,54] (by decide)
  have Xwl:=zp true [7,28,31] [] 0 0 (by decide)
  have Xwm:=zp true [26,31,35] [] 0 0 (by decide)
  have Xwn:=zb 47 1 (by decide)
  have Xwo:=zp true [14,26] [32] 0 1 (by decide)
  have Xwp:=zp true [13,14,35] [] 0 0 (by decide)
  have Xwq:=zp true [31,38,47] [] 0 0 (by decide)
  have Xwr:=zb 55 4 (by decide)
  have Xws:=zp true [28,31] [32] 0 1 (by decide)
  have Xwt:=zp true [13,26,55] [] 0 0 (by decide)
  have Xwu:=zp false [3,6,39] [] 0 0 (by decide)
  have Xwv:=zp true [7,28] [32] 0 1 (by decide)
  have Xww:=zu 21 0 [23,17,29] (by decide)
  have Xwx:=zp true [35,55] [32] 0 1 (by decide)
  have Xwy:=zp true [13,41,55] [] 0 0 (by decide)
  have Xwz:=zp true [19,41,61] [] 0 0 (by decide)
  have XwA:=zb 35 2 (by decide)
  have XwB:=zp false [6,15,53] [] 0 0 (by decide)
  have XwC:=zp true [13,31] [32] 0 1 (by decide)
  have XwD:=zu 23 0 [22,19,55] (by decide)
  have XwE:=zp true [7,31,47] [] 0 0 (by decide)
  have XwF:=zp true [26,55,61] [] 0 0 (by decide)
  have XwG:=zp true [14,37] [32] 0 1 (by decide)
  have XwH:=zp true [13,19,26] [] 0 0 (by decide)
  have XwI:=zp true [31,41,61] [] 0 0 (by decide)
  have XwJ:=zb 57 4 (by decide)
  have XwK:=zu 19 0 [17,23,27] (by decide)
  have XwL:=zp true [28,61] [16] 1 0 (by decide)
  have XwM:=zp true [13,31,35] [] 0 0 (by decide)
  have XwN:=zp false [3,15,51] [] 0 0 (by decide)
  have XwO:=zp true [7,61] [32] 0 1 (by decide)
  have XwP:=zp true [47,61] [32] 0 1 (by decide)
  have XwQ:=zp true [14,31,55] [] 0 0 (by decide)
  have XwR:=zp true [21,55,61] [] 0 0 (by decide)
  have XwS:=zb 38 5 (by decide)
  have XwT:=zp false [15,17,53] [] 0 0 (by decide)
  have XwU:=zp true [13,55] [16] 0 0 (by decide)
  have XwV:=zu 23 0 [19,31,7] (by decide)
  have XwW:=zp true [31,35,37] [] 0 0 (by decide)
  have XwX:=zp true [19,31] [16] 1 0 (by decide)
  have XwY:=zp true [13,21,37] [] 0 0 (by decide)
  have XwZ:=zp false [3,39] [40] 0 0 (by decide)
  have Xxa:=zu 19 0 [23,27,51] (by decide)
  have Xxb:=zp true [31,37] [32] 0 1 (by decide)
  have Xxc:=zp true [13,31,61] [] 0 0 (by decide)
  have Xxd:=zp false [3,24,39] [] 0 0 (by decide)
  have Xxe:=zp true [11,26] [32] 0 1 (by decide)
  have Xxf:=zu 22 0 [23,20,18] (by decide)
  have Xxg:=zp true [7,13,31] [] 0 0 (by decide)
  have Xxh:=zp true [19,21,61] [] 0 0 (by decide)
  have Xxi:=zp true [25,31,55] [] 0 0 (by decide)
  have Xxj:=zb 44 1 (by decide)
  have Xxk:=zp false [15,39,53] [] 0 0 (by decide)
  have Xxl:=zp true [13,61] [16] 1 0 (by decide)
  have Xxm:=zp true [11,28,31] [] 0 0 (by decide)
  have Xxn:=zp true [31,35,55] [] 0 0 (by decide)
  have Xxo:=zp true [26,35] [32] 0 1 (by decide)
  have Xxp:=zp true [13,25,37] [] 0 0 (by decide)
  have Xxq:=zp false [15,53] [40] 0 0 (by decide)
  have Xxr:=zp true [7,13] [32] 0 1 (by decide)
  have Xxs:=zp true [31,55] [32] 0 1 (by decide)
  have Xxt:=zp true [13,35,55] [] 0 0 (by decide)
  have Xxu:=zb 27 1 (by decide)
  have Xxv:=zp false [3,39,51] [] 0 0 (by decide)
  have Xxw:=zp true [13,14] [32] 0 1 (by decide)
  have Xxx:=zu 22 0 [23,18,30] (by decide)
  have Xxy:=zp true [7,19,31] [] 0 0 (by decide)
  have Xxz:=zp true [19,26,31] [] 0 0 (by decide)
  have XxA:=zp true [19,31,47] [] 0 0 (by decide)
  have XxB:=zp false [5,17,53] [] 0 0 (by decide)
  have XxC:=zp true [13,28] [16] 1 0 (by decide)
  have XxD:=zu 22 0 [23,6,54] (by decide)
  have XxE:=zp true [7,31,35] [] 0 0 (by decide)
  have XxF:=zp true [26,31,37] [] 0 0 (by decide)
  have XxG:=zb 47 2 (by decide)
  have XxH:=zp true [14,28] [32] 0 1 (by decide)
  have XxI:=zp true [13,14,55] [] 0 0 (by decide)
  have XxJ:=zp true [31,38,55] [] 0 0 (by decide)
  have XxK:=zb 57 0 (by decide)
  have XxL:=zp true [28,35] [32] 0 1 (by decide)
  have XxM:=zp true [13,28,31] [] 0 0 (by decide)
  have XxN:=zp false [3,9,15] [] 0 0 (by decide)
  have XxO:=zp true [7,31] [32] 0 1 (by decide)
  have XxP:=zu 21 0 [23,29,5] (by decide)
  have XxQ:=zp true [37,55] [32] 0 1 (by decide)
  have XxR:=zp true [13,47,55] [] 0 0 (by decide)
  have XxS:=zb 37 1 (by decide)
  have XxT:=zp false [6,39,53] [] 0 0 (by decide)
  have XxU:=zp true [13,35] [32] 0 1 (by decide)
  have XxV:=zu 23 0 [22,31,7] (by decide)
  have XxW:=zp true [7,31,55] [] 0 0 (by decide)
  have XxX:=zp true [28,31,35] [] 0 0 (by decide)
  have XxY:=zb 47 5 (by decide)
  have XxZ:=zp true [14,41] [32] 0 1 (by decide)
  have Xya:=zp true [13,19,31] [] 0 0 (by decide)
  have Xyb:=zp true [31,47,55] [] 0 0 (by decide)
  have Xyc:=zu 19 0 [17,23,3] (by decide)
  have Xyd:=zp true [28,61] [32] 0 1 (by decide)
  have Xye:=zp true [13,31,38] [] 0 0 (by decide)
  have Xyf:=zp false [3,17,39] [] 0 0 (by decide)
  have Xyg:=zp true [11,13] [32] 0 1 (by decide)
  have Xyh:=zu 26 1 [30,18,10] (by decide)
  have Xyi:=zp true [19,21,31] [] 0 0 (by decide)
  have Xyj:=zp true [25,28,31] [] 0 0 (by decide)
  have Xyk:=zb 41 1 (by decide)
  have Xyl:=zp false [15,18,39] [] 0 0 (by decide)
  have Xym:=zp true [13,55] [16] 1 0 (by decide)
  have Xyn:=zu 23 0 [19,31,55] (by decide)
  have Xyo:=zp true [11,13,31] [] 0 0 (by decide)
  have Xyp:=zp true [31,35,38] [] 0 0 (by decide)
  have Xyq:=zb 53 0 (by decide)
  have Xyr:=zp true [19,31] [32] 0 1 (by decide)
  have Xys:=zp true [13,21,55] [] 0 0 (by decide)
  have Xyt:=zp false [3,39] [40] 1 0 (by decide)
  have Xyu:=zc 7 (by decide)
  have Xyv:=zu 19 0 [23,3,51] (by decide)
  have Xyw:=zp true [31,38] [32] 0 1 (by decide)
  have Xyx:=zp true [13,35,37] [] 0 0 (by decide)
  have Xyy:=zb 24 0 (by decide)
  have Xyz:=zp false [3,27,39] [] 0 0 (by decide)
  have XyA:=zp true [11,31] [32] 0 1 (by decide)
  have XyB:=zu 22 0 [23,20,30] (by decide)
  have XyC:=zp true [7,13,35] [] 0 0 (by decide)
  have XyD:=zp true [19,25,31] [] 0 0 (by decide)
  have XyE:=zp true [25,31,61] [] 0 0 (by decide)
  have XyF:=zp false [15,39,57] [] 0 0 (by decide)
  have XyG:=zp true [13,61] [32] 0 1 (by decide)
  have XyH:=zp true [11,31,35] [] 0 0 (by decide)
  have XyI:=zp true [31,35,61] [] 0 0 (by decide)
  have XyJ:=zb 55 0 (by decide)
  have XyK:=zp true [26,37] [32] 0 1 (by decide)
  have XyL:=zp true [13,25,55] [] 0 0 (by decide)
  have XyM:=zp false [15,57] [40] 0 0 (by decide)
  have XyN:=zp true [7,14] [32] 0 1 (by decide)
  have XyO:=zp true [31,61] [16] 1 0 (by decide)
  have XyP:=zp true [13,35,61] [] 0 0 (by decide)
  have XyQ:=zb 29 0 (by decide)
  have XyR:=zp false [3,39,53] [] 0 0 (by decide)
  have XyS:=zp true [13,19] [16] 1 0 (by decide)
  have XyT:=zu 22 0 [23,18,6] (by decide)
  have XyU:=zp true [19,28,31] [] 0 0 (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u94 := (R u30 (zs 29 (by decide)) 30)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u123 := (R u127 (R u124 (R u107 (zu 58 1 [59,62,42] (by decide)) 107) 124) 127)
  have u60 := (R u124 (zs 59 (by decide)) 124)
  have u126 := (R u128 (R u127 (R u124 (zu 63 1 [62,61,59] (by decide)) 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 (zu 63 1 [62,59,55] (by decide)) 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 (zu 63 1 [62,59,47] (by decide)) 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 (zu 63 1 [62,59,31] (by decide)) 124) 127) 128)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xai:=bk43.1.1.1.1.1
  have Xaq:=bk65.1.2.2.2.2.1
  have Xas:=bk107.1.1.1.1.1
  have XaA:=bk107.1.1.1.2.1.2
  have XaC:=bk45.1.1.2.1.1
  have XaN:=bk109.1.1.1.1.2
  have XaR:=bk1.1.2.2.2.1.2
  have XaT:=bk43.1.1.1.1.2.2
  have Xbb:=bk65.1.2.2.2.2.2
  have Xbd:=bk107.1.1.1.1.2.1
  have Xbm:=bk107.1.1.1.2.2.1
  have Xbp:=bk45.1.1.1.2.2.2
  have Xbz:=bk109.1.1.1.1.1
  have XbD:=bk1.2.1.1.1.1
  have XbF:=bk43.1.1.1.2.2.1
  have XbN:=bk65.2.1.1.1.1
  have XbP:=bk107.1.1.1.1.2.2
  have XbR:=bk45.1.1.1.1.1
  have XbY:=bk107.1.1.1.2.2.2
  have Xca:=bk45.1.1.1.2.2.1
  have Xck:=bk109.1.1.1.2.2.2
  have Xco:=bk65.1.2.2.2.1.2
  have Xcq:=bk107.1.1.1.2.1.1
  have Xcz:=bk107.1.1.2.1.1
  have XcB:=bk45.1.1.1.1.2.1
  have XcJ:=bk109.1.1.1.2.1
  have XcT:=bk109.1.1.1.2.2.1
  have XcX:=bk43.1.1.2.1.2.2
  have XcZ:=bk43.2.2.1.1.2.2
  have Xdf:=bk113.1.1.2.1.2.1
  have Xdg:=bk65.2.1.1.1.2.1
  have Xdi:=bk109.2.2.1.2.2.1
  have Xdk:=bk43.2.1.2.1.2.2
  have Xdl:=bk49.2.1.2.1.2.1
  have Xdn:=bk65.2.1.2.2.1.2
  have Xdq:=bk109.2.1.1.1.1
  have Xdu:=bk107.1.1.2.2.1.2
  have Xdv:=bk43.1.2.1.1.2.1
  have XdA:=bk43.1.2.2.2.1.2
  have XdB:=bk49.1.2.2.2.1
  have XdG:=bk43.2.1.1.2.2.1
  have XdH:=bk113.2.1.1.1.2.2
  have XdP:=bk65.2.2.2.2.2.2
  have XdR:=bk107.1.2.1.2.1.2
  have XdS:=bk49.1.1.2.1.2.2
  have XdV:=bk109.1.1.2.1.2
  have XdW:=bk43.1.2.1.2.2.2
  have XdX:=bk113.1.2.2.1.1
  have Xeb:=bk107.2.1.1.2.2.2
  have Xeh:=bk45.2.1.2.2.2.2
  have Xeo:=bk113.1.1.1.2.2.2
  have Xep:=bk65.2.1.2.1.2.2
  have Xet:=bk107.1.2.2.2.1.2
  have Xeu:=bk113.1.2.2.2.1
  have Xey:=bk45.1.2.2.1.2.2
  have Xez:=bk49.2.2.1.1.2.2
  have XeD:=bk45.2.1.2.1.2.1
  have XeH:=bk43.1.1.2.2.1.2
  have XeJ:=bk43.2.2.1.1.2.1
  have XeO:=bk113.1.2.1.1.1
  have XeP:=bk65.2.1.1.1.2.2
  have XeR:=bk109.2.2.1.2.1
  have XeT:=bk43.2.1.2.1.1
  have XeU:=bk113.2.1.2.1.2.2
  have XeW:=bk65.2.1.2.2.2.1
  have XeZ:=bk109.1.2.2.1.2
  have Xfc:=bk49.2.2.2.1.1
  have Xfd:=bk107.1.1.2.2.1.1
  have Xfe:=bk107.1.2.1.1.2.1
  have Xfh:=bk45.1.1.2.2.1
  have Xfi:=bk43.2.1.1.1.1
  have Xfj:=bk49.1.2.2.1.2.1
  have Xfo:=bk107.2.1.2.1.2.1
  have Xfp:=bk113.2.1.1.1.2.1
  have Xfu:=bk45.2.2.1.1.2.1
  have Xfy:=bk65.2.2.2.2.1.2
  have XfB:=bk49.1.1.2.2.2.2
  have XfE:=bk109.1.1.2.2.2.1
  have XfF:=bk43.1.2.1.2.2.1
  have XfG:=bk113.1.2.1.2.2.2
  have XfK:=bk107.2.1.1.2.2.1
  have XfQ:=bk45.2.1.2.2.1
  have XfX:=bk113.1.1.1.1.2.2
  have XfY:=bk65.2.1.1.2.1.1
  have Xga:=bk109.2.2.2.2.2.2
  have Xgc:=bk107.1.2.2.2.1.1
  have Xgd:=bk113.1.2.2.1.2.2
  have Xgg:=bk45.1.2.1.2.1
  have Xgh:=bk113.2.2.1.2.1
  have Xgl:=bk45.2.2.1.2.1
  have Xgq:=bk43.1.1.2.2.1.1
  have Xgx:=bk113.1.1.2.2.2.2
  have XgC:=bk43.2.1.2.2.2.1
  have XgD:=bk113.2.1.2.1.1
  have XgI:=bk109.1.2.1.1.2
  have XgM:=bk107.1.1.2.2.2.1
  have XgN:=bk107.1.2.1.1.2.2
  have XgR:=bk109.1.1.2.1.1
  have XgS:=bk43.1.2.2.2.1.1
  have XgT:=bk49.1.2.2.2.2.2
  have XgY:=bk107.2.1.2.2.1.1
  have Xhe:=bk45.2.2.1.1.1
  have Xhp:=bk43.2.1.1.2.1.2
  have Xhq:=bk113.1.2.1.2.2.1
  have Xhv:=bk107.2.2.1.1.1
  have XhB:=bk45.2.1.2.2.2.1
  have XhI:=bk113.1.1.2.1.2.2
  have XhJ:=bk65.2.1.1.2.1.2
  have XhL:=bk109.2.2.2.2.2.1
  have XhN:=bk107.1.2.1.2.2.1
  have XhO:=bk113.1.2.2.2.2.2
  have XhP:=bk65.2.2.1.2.2.2
  have XhQ:=bk1.2.1.2.2.1.1
  have XhT:=bk113.2.2.1.1.1
  have XhX:=bk109.2.1.2.2.1
  have Xic:=bk107.1.1.2.1.2.2
  have Xio:=bk43.2.1.2.2.1.2
  have Xip:=bk113.2.1.1.2.1
  have Xiu:=bk109.2.1.2.1.1
  have Xiy:=bk1.2.2.2.2.1.2
  have Xiz:=bk107.1.2.1.1.1
  have XiA:=bk107.1.2.1.2.1.1
  have XiD:=bk109.1.1.2.2.1
  have XiE:=bk43.1.2.2.1.2.2
  have XiF:=bk49.1.2.2.2.2.1
  have XiJ:=bk107.2.1.2.1.1
  have XiP:=bk45.2.2.1.1.2.2
  have XiW:=bk113.1.1.1.2.2.1
  have XiX:=bk1.2.1.2.1.2.2
  have Xjc:=bk113.1.2.2.2.2.1
  have Xjf:=bk45.1.2.2.2.1
  have Xjk:=bk45.2.1.2.1.2.2
  have Xjr:=bk113.1.1.2.2.1
  have Xjs:=bk65.2.1.1.2.2.1
  have Xju:=bk109.2.2.2.2.1
  have Xjw:=bk113.1.2.1.2.1
  have Xjy:=bk65.2.1.2.2.1.1
  have XjB:=bk109.1.2.2.2.1
  have XjC:=bk113.2.2.1.2.2.1
  have XjG:=bk43.2.2.1.2.1.2
  have XjJ:=bk1.1.2.2.1.1
  have XjK:=bk65.1.1.1.1.2.2
  have XjL:=bk65.1.2.1.2.1.1
  have XjM:=bk65.1.1.2.2.2.1
  have XjN:=bk65.1.2.2.1.2.2
  have XjQ:=bk65.1.1.1.1.2.1
  have XjR:=bk1.1.2.2.1.2.2
  have XjS:=bk65.1.1.2.1.2.1
  have XjT:=bk65.1.2.2.1.2.1
  have XjU:=bk65.1.1.2.2.1.2
  have XjV:=bk65.1.2.1.1.2.1
  have XjW:=bk1.1.2.1.2.2.1
  have XjX:=bk65.1.1.1.2.1
  have XjY:=bk1.1.2.1.1.2.1
  have XjZ:=bk65.1.1.2.1.2.2
  have Xka:=bk65.1.2.1.2.2.2
  have Xkb:=bk65.1.2.1.1.1
  have Xkd:=bk1.1.2.2.1.2.1
  have Xke:=bk65.1.1.1.2.2.1
  have Xkf:=bk65.1.2.1.2.2.1
  have Xkg:=bk65.1.1.2.1.1
  have Xkh:=bk65.1.2.2.1.1
  have Xkj:=bk1.1.2.1.2.2.2
  have Xkk:=bk109.1.2.2.2.2.1
  have Xks:=bk113.2.1.2.1.2.1
  have Xkx:=bk49.1.1.1.1.2.2
  have XkB:=bk107.1.1.2.1.2.1
  have XkD:=bk43.1.2.2.1.2.1
  have XkE:=bk1.2.1.1.2.1.2
  have XkM:=bk109.1.2.1.2.2.2
  have XkT:=bk45.2.1.2.1.1
  have XkX:=bk113.2.2.2.1.2.1
  have Xlb:=bk49.1.2.1.1.2.1
  have Xld:=bk49.2.2.1.2.1
  have Xlh:=bk65.2.1.2.1.1
  have Xlw:=bk1.2.2.1.1.2.2
  have XlA:=bk43.1.1.2.1.1
  have XlK:=bk49.1.2.1.2.2.1
  have XlS:=bk107.1.1.2.2.2.2
  have XlY:=bk65.2.2.1.1.2.1
  have Xmf:=bk1.2.1.2.2.2.1
  have Xmi:=bk113.2.1.2.2.2.2
  have Xmw:=bk113.1.2.2.1.2.1
  have XmK:=bk49.1.1.1.2.1
  have XmL:=bk65.2.2.2.1.1
  have XmR:=bk1.2.1.1.2.2.1
  have XmT:=bk113.1.1.2.2.2.1
  have XmZ:=bk45.2.2.2.1.1
  have Xnb:=bk109.1.2.2.1.1
  have Xnp:=bk113.2.2.2.2.2.2
  have Xnz:=bk65.2.1.2.1.2.1
  have XnE:=bk109.1.2.1.1.1
  have XnR:=bk1.2.2.1.2.1.1
  have XnX:=bk43.1.1.1.2.1.2
  have Xoe:=bk113.2.2.2.1.1
  have Xog:=bk107.1.2.2.1.2.1
  have Xoi:=bk49.1.2.1.2.1
  have Xor:=bk49.2.1.1.2.2.2
  have Xoy:=bk65.2.2.1.1.2.2
  have XoE:=bk113.2.1.2.2.2.1
  have Xpd:=bk49.2.2.2.2.2.2
  have Xpg:=bk65.2.1.2.2.2.2
  have Xpj:=bk49.2.1.2.2.2.2
  have Xpp:=bk113.1.2.1.1.2.2
  have Xpu:=bk45.2.2.1.2.2.2
  have Xpy:=bk109.1.2.1.2.2.1
  have XpE:=bk1.2.2.1.2.1.2
  have XpM:=bk113.1.1.1.2.1
  have XpQ:=bk113.2.2.1.1.2.2
  have XpU:=bk107.1.2.2.2.2.1
  have XpW:=bk49.1.2.1.2.2.2
  have Xql:=bk1.2.2.1.2.2.2
  have Xqq:=bk1.1.2.2.2.2.1
  have Xqs:=bk113.1.1.1.1.2.1
  have Xqv:=bk113.2.2.1.2.2.2
  have XqB:=bk107.1.2.2.1.1
  have XqF:=bk65.2.2.2.1.2.1
  have XqK:=bk49.2.1.1.1.2.1
  have XqP:=bk65.2.2.1.2.1.1
  have XqV:=bk1.2.1.2.1.1
  have XqW:=bk113.1.1.2.1.1
  have Xrm:=bk45.2.1.1.2.2.2
  have Xrw:=bk113.2.2.2.2.1.1
  have XrB:=bk65.2.2.1.1.1
  have XrE:=bk49.2.2.1.2.2.1
  have XrH:=bk65.2.1.1.2.2.2
  have XrJ:=bk113.1.2.1.1.2.1
  have XrM:=bk109.1.1.2.2.2.2
  have XrS:=bk109.1.2.1.2.1
  have XrU:=bk113.2.1.1.1.1
  have Xsb:=bk1.2.2.1.1.2.1
  have Xsh:=bk113.2.2.1.1.2.1
  have Xsm:=bk49.1.2.2.1.1
  have Xsp:=bk65.2.2.2.2.2.1
  have XsA:=bk65.2.2.1.2.1.2
  have XsI:=bk1.1.2.2.2.2.2
  have XsQ:=bk49.1.2.2.1.2.2
  have XsT:=bk65.2.2.2.2.1.1
  have XsX:=bk45.2.1.1.1.1
  have Xtb:=bk65.2.2.1.2.2.1
  have Xtg:=bk1.2.1.1.2.1.1
  have Xtn:=bk43.2.1.2.1.2.1
  have Xtp:=bk49.1.2.1.1.2.2
  by_cases h24 : (∃ i, (z i).2.val=23 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0)
  · have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
    have u88 := (R u24 (zs 23 (by decide)) 24)
    have good : Claims4 f s11398 := ⟨⟨⟨⟨⟨(R u1 XjI 1),XcV,(R u24 (zu 55 0 [54,51,23] (by decide)) 24),(R (R Xtu u84 84) u96 96)⟩,⟨(R XcW u87 87),XcX,(zb 29 1 (by decide)),Xtv⟩,⟨(R u30 Xaf 30),XcY,(R (R Xtw u78 78) u84 84),(R u30 Xaf 30)⟩,⟨(R u24 (R u23 Xtx 23) 24),(R u45 XcZ 45),(R Xty u96 96),(R u24 (R u23 Xtx 23) 24)⟩⟩,⟨⟨XjJ,Xda,(R u124 Xdb 124),(R Xtz u126 126)⟩,⟨Xdc,Xdd,Xaa,(R XtA u16 16)⟩,⟨(R (R (R Xag u78 78) u96 96) u112 112),Xde,(R XtB u84 84),(R (R (R Xag u78 78) u96 96) u112 112)⟩,⟨Xah,Xdf,(R (R XtC u96 96) u120 120),Xah⟩⟩,⟨⟨Xdg,Xdh,Xdi,(R (R XtD u96 96) u120 120)⟩,⟨Xai,Xdj,XtE,Xai⟩,⟨(R (R Xaj u84 84) u87 87),Xdk,XtF,(R (R Xaj u84 84) u87 87)⟩,⟨(R u30 Xak 30),Xdl,(R (R XtG u78 78) u126 126),(R u30 Xak 30)⟩⟩,⟨⟨Xdm,(R u113 Xdn 113),Xdo,XtH⟩,⟨Xal,(R Xdp u111 111),XtI,Xal⟩,⟨(R Xam u87 87),Xdq,(R (R XtJ u96 96) u126 126),(R Xam u87 87)⟩,⟨Xan,Xdr,(R (R XtK u78 78) u120 120),Xan⟩⟩⟩,⟨⟨⟨XjK,(R u124 Xds 124),bk49.2.2.2.1.2.2,(R (R (R XtL u84 84) u96 96) u120 120)⟩,⟨Xdt,Xdu,XtM,(R XtN u16 16)⟩,⟨(R Xao u16 16),(R u45 Xdv 45),(R XtO u78 78),(R Xao u16 16)⟩,⟨(R u24 (R u23 XtP 23) 24),(R (R Xdw u16 16) u64 64),(R XtQ u96 96),(R u24 (R u23 XtP 23) 24)⟩⟩,⟨⟨XjL,(R u30 Xdx 30),(R u124 Xdy 124),(R (R XtR u96 96) u120 120)⟩,⟨Xap,Xdz,XtS,Xap⟩,⟨(R u113 Xaq 113),XdA,(R XtT u96 96),(R u113 Xaq 113)⟩,⟨Xar,XdB,(R (R XtU u78 78) u84 84),Xar⟩⟩,⟨⟨XdC,(R u23 XdD 23),(R u30 XdE 30),(R (R XtV u96 96) u126 126)⟩,⟨Xas,XdF,XtW,Xas⟩,⟨(R u24 XtX 24),XdG,XtY,(R u24 XtX 24)⟩,⟨Xat,XdH,(R (R XtZ u78 78) u120 120),Xat⟩⟩,⟨⟨XdI,XdJ,XdK,Xua⟩,⟨Xau,XdL,Xub,Xau⟩,⟨(R u30 (R u24 Xuc 24) 30),(R (R u109 XdM 109) u111 111),(R Xud u126 126),(R u30 (R u24 Xuc 24) 30)⟩,⟨Xav,(zl 53 0 [55,49,61,37,21] (by decide)),(R (R Xue u84 84) u96 96),Xav⟩⟩⟩,⟨⟨⟨XjM,(R u30 XdN 30),XdO,(R (R (R Xuf u84 84) u120 120) u126 126)⟩,⟨XdP,XdQ,Xug,Xuh⟩,⟨(R Xaw u111 111),(R u109 XdR 109),(R Xui u78 78),(R Xaw u111 111)⟩,⟨(R u24 (R u23 Xuj 23) 24),XdS,(R (R Xuk u96 96) u126 126),(R u24 (R u23 Xuj 23) 24)⟩⟩,⟨⟨XjN,(R u30 XdT 30),(R u128 (R u124 XdU 124) 128),(R (R Xul u96 96) u120 120)⟩,⟨Xax,XdV,Xum,Xax⟩,⟨Xay,XdW,(R Xun u120 120),Xay⟩,⟨Xaz,XdX,(R (R Xuo u78 78) u84 84),Xaz⟩⟩,⟨⟨XdY,(R u127 XdZ 127),XjO,(R (R (R Xup u96 96) u112 112) u126 126)⟩,⟨XaA,Xea,Xuq,XaA⟩,⟨(R u24 Xur 24),(R u124 Xeb 124),(R Xus u96 96),(R u24 Xur 24)⟩,⟨XaB,(R Xec u60 60),(R (R Xut u78 78) u96 96),XaB⟩⟩,⟨⟨(R u23 Xed 23),Xee,Xef,Xuu⟩,⟨XaC,Xeg,Xuv,XaC⟩,⟨(R (R XaD u88 88) u94 94),Xeh,(R (R (zp true [55,61] [32] 0 0 (by decide)) u120 120) u126 126),(R (R XaD u88 88) u94 94)⟩,⟨(R XaE u123 123),(R (R Xei u120 120) u126 126),(R (zp true [19,21,41] [] 0 0 (by decide)) u84 84),(R XaE u123 123)⟩⟩⟩,⟨⟨⟨XjP,(R Xej u94 94),(R Xek u60 60),(R Xuw u126 126)⟩,⟨Xel,Xem,Xux,(R Xuy u16 16)⟩,⟨XaF,Xen,(R (R Xuz u78 78) u120 120),XaF⟩,⟨(R u24 XuA 24),Xeo,(R (R XuB u78 78) u120 120),(R u24 XuA 24)⟩⟩,⟨⟨Xep,(R u30 Xeq 30),Xer,(R XuC u96 96)⟩,⟨(R XaG u78 78),Xes,XuD,(R XaG u78 78)⟩,⟨(R XaH u84 84),Xet,(R XuE u84 84),(R XaH u84 84)⟩,⟨(R u30 XaI 30),Xeu,(R XuF u78 78),(R u30 XaI 30)⟩⟩,⟨⟨(R Xev u84 84),(R u24 (zu 31 0 [30,27,23] (by decide)) 24),Xew,XuG⟩,⟨XaJ,Xex,XaK,XaJ⟩,⟨XaL,Xey,(R (R XuH u96 96) u112 112),XaL⟩,⟨XaM,Xez,(R XuI u78 78),XaM⟩⟩,⟨⟨XeA,XeB,XuJ,XuK⟩,⟨XaN,XeC,XuL,XaN⟩,⟨(R u24 (R u23 XuM 23) 24),XeD,(R XuN u78 78),(R u24 (R u23 XuM 23) 24)⟩,⟨(R XaO u123 123),(R u127 XeE 127),(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),(R XaO u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨XjQ,(R XeF u60 60),(R u24 (zu 55 0 [53,51,23] (by decide)) 24),(R (R XuO u84 84) u96 96)⟩,⟨XeG,XeH,XuP,XuQ⟩,⟨(R XaP u16 16),XeI,(R XuR u78 78),(R XaP u16 16)⟩,⟨(R u24 (R u23 XuS 23) 24),(R u45 XeJ 45),(R XuT u96 96),(R u24 (R u23 XuS 23) 24)⟩⟩,⟨⟨XjR,(R u30 XeK 30),XeL,(R (R XuU u120 120) u126 126)⟩,⟨XaQ,XeM,XuV,XaQ⟩,⟨(R u49 XaR 49),XeN,XuW,(R u49 XaR 49)⟩,⟨XaS,XeO,(R (R XuX u96 96) u126 126),XaS⟩⟩,⟨⟨XeP,XeQ,XeR,(R (R XuY u96 96) u126 126)⟩,⟨XaT,XeS,XuZ,XaT⟩,⟨(R (R XaU u84 84) u87 87),XeT,(R Xva u96 96),(R (R XaU u84 84) u87 87)⟩,⟨XaV,XeU,(R (R Xvb u78 78) u96 96),XaV⟩⟩,⟨⟨XeV,(R u113 XeW 113),XeX,Xvc⟩,⟨XaW,(R XeY u111 111),Xvd,XaW⟩,⟨XaX,XeZ,Xve,XaX⟩,⟨XaY,Xfa,(R (R Xvf u78 78) u120 120),XaY⟩⟩⟩,⟨⟨⟨XjS,Xfb,Xfc,(R (R (R Xvg u84 84) u96 96) u126 126)⟩,⟨bk1.2.2.2.2.2.1,Xfd,Xvh,(R Xvi u16 16)⟩,⟨(R XaZ u16 16),(R u109 Xfe 109),(R (R Xvj u78 78) u96 96),(R XaZ u16 16)⟩,⟨(R u24 (R u23 Xvk 23) 24),(R (R Xff u16 16) u64 64),(R Xvl u96 96),(R u24 (R u23 Xvk 23) 24)⟩⟩,⟨⟨XjT,(R u30 Xfg 30),bk43.2.2.1.2.2.2,(R (R Xvm u96 96) u126 126)⟩,⟨Xba,Xfh,Xvn,Xba⟩,⟨(R u113 Xbb 113),Xfi,Xvo,(R u113 Xbb 113)⟩,⟨Xbc,Xfj,(R (R Xvp u78 78) u84 84),Xbc⟩⟩,⟨⟨Xfk,(R u23 Xfl 23),(R u128 (R u127 Xfm 127) 128),(R (R Xvq u96 96) u120 120)⟩,⟨Xbd,Xfn,Xvr,Xbd⟩,⟨(R u24 Xvs 24),Xfo,(R Xvt u120 120),(R u24 Xvs 24)⟩,⟨Xbe,Xfp,(R (R Xvu u78 78) u126 126),Xbe⟩⟩,⟨⟨(R u23 Xfq 23),Xfr,Xfs,(R Xvv u16 16)⟩,⟨Xbf,Xft,(R Xvw u120 120),Xbf⟩,⟨(R u30 Xbg 30),Xfu,(R (zp true [41,55] [32] 0 1 (by decide)) u120 120),(R u30 Xbg 30)⟩,⟨Xbh,Xfv,(R Xvx u96 96),Xbh⟩⟩⟩,⟨⟨⟨XjU,(R u30 Xfw 30),Xfx,(R (R Xvy u96 96) u120 120)⟩,⟨Xfy,Xfz,Xvz,(R XvA u16 16)⟩,⟨(R Xbi u111 111),XfA,(R (R XvB u78 78) u112 112),(R Xbi u111 111)⟩,⟨(R u24 (R u23 XvC 23) 24),XfB,(R XvD u126 126),(R u24 (R u23 XvC 23) 24)⟩⟩,⟨⟨XjV,(R u30 XfC 30),(R u128 (R u124 XfD 124) 128),(R (R XvE u96 96) u126 126)⟩,⟨Xbj,XfE,XvF,Xbj⟩,⟨Xbk,XfF,(R XvG u126 126),Xbk⟩,⟨Xbl,XfG,(R (R (R XvH u78 78) u84 84) u120 120),Xbl⟩⟩,⟨⟨XfH,(R u127 XfI 127),Xab,(R (R (R XvI u96 96) u120 120) u126 126)⟩,⟨Xbm,XfJ,Xac,Xbm⟩,⟨Xbn,XfK,(R XvJ u96 96),Xbn⟩,⟨(R Xbo u94 94),(R u124 XfL 124),(R (R (R XvK u78 78) u96 96) u120 120),(R Xbo u94 94)⟩⟩,⟨⟨XfM,XfN,XfO,XvL⟩,⟨Xbp,XfP,XvM,Xbp⟩,⟨(R (R Xbq u88 88) u94 94),XfQ,(R (R (zp true [55,61] [32] 0 1 (by decide)) u120 120) u126 126),(R (R Xbq u88 88) u94 94)⟩,⟨(R Xbr u123 123),(R (R XfR u120 120) u126 126),(R (R (zp true [19,21,55] [] 0 0 (by decide)) u84 84) u120 120),(R Xbr u123 123)⟩⟩⟩,⟨⟨⟨XjW,(R XfS u94 94),XfT,(R XvN u96 96)⟩,⟨XfU,XfV,XvO,(R XvP u16 16)⟩,⟨(R (R Xbs u78 78) u112 112),XfW,(R (R XvQ u78 78) u120 120),(R (R Xbs u78 78) u112 112)⟩,⟨(R u24 XvR 24),XfX,(R (R XvS u84 84) u96 96),(R u24 XvR 24)⟩⟩,⟨⟨XfY,(R u30 XfZ 30),(R u127 Xga 127),(R (R XvT u96 96) u112 112)⟩,⟨(R Xbt u78 78),Xgb,XvU,(R Xbt u78 78)⟩,⟨(R Xbu u84 84),Xgc,(R XvV u96 96),(R Xbu u84 84)⟩,⟨(R u30 Xbv 30),Xgd,(R (R XvW u78 78) u96 96),(R u30 Xbv 30)⟩⟩,⟨⟨Xge,(R u30 (R u24 (zu 31 0 [29,27,23] (by decide)) 24) 30),Xaa,XvX⟩,⟨(R Xbw u16 16),Xgf,XvY,(R Xbw u16 16)⟩,⟨Xbx,Xgg,(R (R XvZ u96 96) u120 120),Xbx⟩,⟨Xby,Xgh,(R (R Xwa u78 78) u112 112),Xby⟩⟩,⟨⟨Xgi,Xgj,Xwb,Xwc⟩,⟨Xbz,Xgk,(R Xwd u120 120),Xbz⟩,⟨(R u24 (R u23 Xwe 23) 24),Xgl,(R (R Xwf u78 78) u120 120),(R u24 (R u23 Xwe 23) 24)⟩,⟨XbA,(R u127 Xgm 127),(R (R (zp true [19,25,55] [] 0 0 (by decide)) u84 84) u120 120),XbA⟩⟩⟩⟩,⟨⟨⟨⟨XjX,Xgn,(R Xgo u64 64),(R (R Xwg u84 84) u96 96)⟩,⟨Xgp,Xgq,Xwh,(R Xwi u16 16)⟩,⟨XbB,(R (R Xgr u112 112) u120 120),(R Xwj u78 78),XbB⟩,⟨(R u24 (R u23 Xwk 23) 24),(R Xgs u64 64),(R Xwl u96 96),(R u24 (R u23 Xwk 23) 24)⟩⟩,⟨⟨XjY,(R u30 Xgt 30),(R u124 Xgu 124),(R Xwm u96 96)⟩,⟨XbC,Xgv,Xwn,XbC⟩,⟨(R u49 XbD 49),Xgw,Xwo,(R u49 XbD 49)⟩,⟨XbE,Xgx,(R Xwp u78 78),XbE⟩⟩,⟨⟨Xgy,Xgz,(R u30 XgA 30),(R (R Xwq u96 96) u112 112)⟩,⟨XbF,XgB,Xwr,XbF⟩,⟨(R XbG u84 84),XgC,(R Xws u96 96),(R XbG u84 84)⟩,⟨XbH,XgD,(R (R Xwt u78 78) u120 120),XbH⟩⟩,⟨⟨XgE,XgF,XgG,Xwu⟩,⟨XbI,(R XgH u111 111),Xwv,XbI⟩,⟨(R u30 (R u24 Xww 24) 30),XgI,(R Xwx u120 120),(R u30 (R u24 Xww 24) 30)⟩,⟨XbJ,XgJ,(R (R Xwy u78 78) u120 120),XbJ⟩⟩⟩,⟨⟨⟨XjZ,(R u30 XgK 30),(R XgL u123 123),(R (R Xwz u84 84) u126 126)⟩,⟨bk1.2.2.2.2.2.2,XgM,XwA,(R XwB u16 16)⟩,⟨(R XbK u16 16),(R u109 XgN 109),(R (R XwC u78 78) u96 96),(R XbK u16 16)⟩,⟨(R u24 (R u23 XwD 23) 24),(R (R XgO u16 16) u64 64),(R (R XwE u96 96) u112 112),(R u24 (R u23 XwD 23) 24)⟩⟩,⟨⟨Xka,(R u30 XgP 30),(R u128 (R u124 XgQ 124) 128),(R (R XwF u120 120) u126 126)⟩,⟨XbL,XgR,XbM,XbL⟩,⟨(R u113 XbN 113),XgS,XwG,(R u113 XbN 113)⟩,⟨XbO,XgT,(R (R XwH u78 78) u84 84),XbO⟩⟩,⟨⟨XgU,(R u23 XgV 23),(R u127 (R (R XgW u111 111) u123 123) 127),(R (R XwI u96 96) u126 126)⟩,⟨XbP,XgX,XwJ,XbP⟩,⟨(R u24 XwK 24),(R u124 XgY 124),(R XwL u126 126),(R u24 XwK 24)⟩,⟨XbQ,XgZ,(R (R XwM u78 78) u96 96),XbQ⟩⟩,⟨⟨Xha,Xhb,Xhc,(R XwN u16 16)⟩,⟨XbR,Xhd,(R XwO u126 126),XbR⟩,⟨XbS,Xhe,(R (R XwP u112 112) u126 126),XbS⟩,⟨XbT,Xhf,(R (R XwQ u96 96) u120 120),XbT⟩⟩⟩,⟨⟨⟨Xkb,(R u30 Xhg 30),Xhh,(R (R XwR u120 120) u126 126)⟩,⟨Xhi,Xhj,XwS,(R XwT u16 16)⟩,⟨(R XbU u111 111),Xhk,(R (R XwU u78 78) u120 120),(R XbU u111 111)⟩,⟨(R u24 XwV 24),(R u49 Xhl 49),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u112 112) u120 120),(R u24 XwV 24)⟩⟩,⟨⟨Xkc,(R u30 Xhm 30),(R u128 (R u124 Xhn 124) 128),(R XwW u96 96)⟩,⟨XbV,Xho,(zb 51 1 (by decide)),XbV⟩,⟨XbW,Xhp,(R (R XwX u84 84) u96 96),XbW⟩,⟨XbX,Xhq,(R XwY u78 78),XbX⟩⟩,⟨⟨Xhr,(R u127 Xhs 127),Xht,XwZ⟩,⟨XbY,Xhu,XjO,XbY⟩,⟨(R u24 Xxa 24),(R u124 Xhv 124),(R Xxb u96 96),(R u24 Xxa 24)⟩,⟨(R XbZ u94 94),(R (R Xhw u84 84) u120 120),(R (R (R Xxc u78 78) u96 96) u126 126),(R XbZ u94 94)⟩⟩,⟨⟨Xhx,Xhy,Xhz,Xxd⟩,⟨Xca,XhA,Xxe,Xca⟩,⟨(R u24 (R u23 Xxf 23) 24),XhB,(R (R Xxg u78 78) u96 96),(R u24 (R u23 Xxf 23) 24)⟩,⟨(R Xcb u123 123),XhC,(R (R Xxh u84 84) u126 126),(R Xcb u123 123)⟩⟩⟩,⟨⟨⟨Xkd,(R XhD u94 94),(R XhE u60 60),(R (R Xxi u96 96) u120 120)⟩,⟨XhF,XhG,Xxj,(R Xxk u16 16)⟩,⟨(R (R (R Xcc u78 78) u96 96) u112 112),XhH,(R (R Xxl u78 78) u126 126),(R (R (R Xcc u78 78) u96 96) u112 112)⟩,⟨Xcd,XhI,(R Xxm u96 96),Xcd⟩⟩,⟨⟨XhJ,(R u30 XhK 30),(R u127 XhL 127),(R (R Xxn u96 96) u120 120)⟩,⟨(R Xce u78 78),XhM,Xad,(R Xce u78 78)⟩,⟨(R u23 Xcf 23),XhN,Xxo,(R u23 Xcf 23)⟩,⟨(R u30 Xcg 30),XhO,(R Xxp u78 78),(R u30 Xcg 30)⟩⟩,⟨⟨XhP,(R u49 XhQ 49),Xae,(R Xxq u16 16)⟩,⟨(R Xch u16 16),XhR,(R Xxr u78 78),(R Xch u16 16)⟩,⟨(R Xci u87 87),(R u45 XhS 45),(R (R Xxs u96 96) u120 120),(R Xci u87 87)⟩,⟨Xcj,XhT,(R (R Xxt u78 78) u120 120),Xcj⟩⟩,⟨⟨XhU,XhV,Xxu,Xxv⟩,⟨Xck,XhW,(R Xxw u78 78),Xck⟩,⟨(R u24 (R u23 Xxx 23) 24),XhX,(R (R Xxy u84 84) u96 96),(R u24 (R u23 Xxx 23) 24)⟩,⟨Xcl,(R (R XhY u87 87) u120 120),(R (R Xxz u84 84) u96 96),Xcl⟩⟩⟩⟩,⟨⟨⟨⟨Xke,(R u124 XhZ 124),Xia,(R (R (R XxA u84 84) u96 96) u112 112)⟩,⟨Xib,Xic,Xae,XxB⟩,⟨(R Xcm u16 16),(R (R Xid u112 112) u120 120),(R XxC u78 78),(R Xcm u16 16)⟩,⟨(R u24 (R u23 XxD 23) 24),(R Xie u16 16),(R XxE u96 96),(R u24 (R u23 XxD 23) 24)⟩⟩,⟨⟨Xkf,(R u30 Xif 30),(R u124 Xig 124),(R XxF u96 96)⟩,⟨Xcn,Xih,XxG,Xcn⟩,⟨(R u113 Xco 113),Xii,XxH,(R u113 Xco 113)⟩,⟨Xcp,(R u113 Xij 113),(R (R XxI u78 78) u120 120),Xcp⟩⟩,⟨⟨Xik,(R u23 Xil 23),(R u30 Xim 30),(R (R XxJ u96 96) u120 120)⟩,⟨Xcq,Xin,XxK,Xcq⟩,⟨(R Xcr u87 87),Xio,XxL,(R Xcr u87 87)⟩,⟨Xcs,Xip,(R (R XxM u78 78) u96 96),Xcs⟩⟩,⟨⟨Xiq,Xir,Xis,(R XxN u16 16)⟩,⟨Xct,Xit,(R XxO u96 96),Xct⟩,⟨(R u30 (R u24 XxP 24) 30),Xiu,(R XxQ u120 120),(R u30 (R u24 XxP 24) 30)⟩,⟨Xcu,Xiv,(R (R (R XxR u78 78) u112 112) u120 120),Xcu⟩⟩⟩,⟨⟨⟨Xkg,(R u30 Xiw 30),Xix,(R (R (R (zp true [19,47,55] [] 0 0 (by decide)) u84 84) u112 112) u120 120)⟩,⟨Xiy,Xiz,XxS,XxT⟩,⟨(R Xcv u111 111),(R u109 XiA 109),(R XxU u78 78),(R Xcv u111 111)⟩,⟨(R u24 (R u23 XxV 23) 24),bk49.1.1.1.2.2.1,(R (R XxW u96 96) u120 120),(R u24 (R u23 XxV 23) 24)⟩⟩,⟨⟨Xkh,(R u30 XiB 30),(R u128 (R u124 XiC 124) 128),(R XxX u96 96)⟩,⟨Xcw,XiD,XxY,Xcw⟩,⟨Xcx,XiE,XxZ,Xcx⟩,⟨Xcy,XiF,(R (R (R Xya u78 78) u84 84) u96 96),Xcy⟩⟩,⟨⟨XiG,XiH,Xac,(R (R (R Xyb u96 96) u112 112) u120 120)⟩,⟨Xcz,XiI,Xab,Xcz⟩,⟨(R u24 Xyc 24),XiJ,(R Xyd u126 126),(R u24 Xyc 24)⟩,⟨XcA,XiK,(R (R Xye u78 78) u96 96),XcA⟩⟩,⟨⟨(R u23 XiL 23),XiM,XiN,Xyf⟩,⟨XcB,XiO,(R Xyg u78 78),XcB⟩,⟨XcC,XiP,(R (R (zp true [55,61] [16] 0 0 (by decide)) u120 120) u126 126),XcC⟩,⟨Xyh,(R (R XiQ u120 120) u126 126),(R (R Xyi u84 84) u96 96),Xyh⟩⟩⟩,⟨⟨⟨(R u65 Xki 65),XiR,(R XiS u60 60),(R Xyj u96 96)⟩,⟨XiT,XiU,Xyk,(R Xyl u16 16)⟩,⟨(R XcD u111 111),XiV,(R (R Xym u78 78) u120 120),(R XcD u111 111)⟩,⟨(R u24 Xyn 24),XiW,(R (R Xyo u78 78) u96 96),(R u24 Xyn 24)⟩⟩,⟨⟨XiX,(R u30 XiY 30),(R u124 (R XiZ u123 123) 124),(R Xyp u96 96)⟩,⟨(R XcE u78 78),Xja,Xyq,(R XcE u78 78)⟩,⟨(R XcF u84 84),(R u43 Xjb 43),(R (R Xyr u84 84) u96 96),(R XcF u84 84)⟩,⟨(R u30 XcG 30),Xjc,(R (R Xys u78 78) u120 120),(R u30 XcG 30)⟩⟩,⟨⟨Xjd,(R u30 (R u24 (zu 31 0 [30,29,23] (by decide)) 24) 30),Xad,Xyt⟩,⟨XcH,Xje,Xyu,XcH⟩,⟨(R u24 Xyv 24),Xjf,(R Xyw u96 96),(R u24 Xyv 24)⟩,⟨(R XcI u94 94),Xjg,(R Xyx u78 78),(R XcI u94 94)⟩⟩,⟨⟨Xjh,Xji,Xyy,Xyz⟩,⟨XcJ,Xjj,(R XyA u96 96),XcJ⟩,⟨(R u24 (R u23 XyB 23) 24),Xjk,(R XyC u78 78),(R u24 (R u23 XyB 23) 24)⟩,⟨(R XcK u123 123),(R u23 Xjl 23),(R (R XyD u84 84) u96 96),(R XcK u123 123)⟩⟩⟩,⟨⟨⟨Xkj,(R Xjm u94 94),(R u124 Xjn 124),(R (R XyE u96 96) u126 126)⟩,⟨Xjo,Xjp,(zb 44 5 (by decide)),(R XyF u16 16)⟩,⟨(R (R (R XcL u78 78) u96 96) u112 112),Xjq,(R (R XyG u78 78) u126 126),(R (R (R XcL u78 78) u96 96) u112 112)⟩,⟨XcM,Xjr,(R XyH u96 96),XcM⟩⟩,⟨⟨Xjs,(R u30 Xjt 30),(R u127 Xju 127),(R (R XyI u96 96) u126 126)⟩,⟨XcN,(zu 37 0 [33,45,5] (by decide)),XyJ,XcN⟩,⟨(R (R XcO u84 84) u87 87),(R (R (R u107 Xjv 107) u111 111) u123 123),XyK,(R (R XcO u84 84) u87 87)⟩,⟨(R u30 XcP 30),Xjw,(R (R XyL u78 78) u120 120),(R u30 XcP 30)⟩⟩,⟨⟨Xjx,(R u113 Xjy 113),Xjz,(R XyM u16 16)⟩,⟨(R XcQ u16 16),(R XjA u111 111),XyN,(R XcQ u16 16)⟩,⟨(R XcR u87 87),XjB,(R (R XyO u96 96) u126 126),(R XcR u87 87)⟩,⟨XcS,XjC,(R (R XyP u78 78) u126 126),XcS⟩⟩,⟨⟨XjD,XjE,XyQ,XyR⟩,⟨XcT,XjF,(R (R XyS u78 78) u84 84),XcT⟩,⟨(R u24 (R u23 XyT 23) 24),(R u45 XjG 45),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R u24 (R u23 XyT 23) 24)⟩,⟨XcU,(R u24 (zu 55 0 [54,53,23] (by decide)) 24),(R (R XyU u84 84) u96 96),XcU⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p11398 ok11398)
  · have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
    have u63 := (R u127 (zs 62 (by decide)) 127)
    have good : Claims4 f s39250 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 22 5 (by decide)),(R (zp false [23,30,51] [] 0 0 (by decide)) u24 24),bk1.1.1.1.1.2.1⟩,⟨Xbf,(R (R XuB u78 78) u120 120),Xbf,Xbf⟩,⟨Xda,(R (R XvT u96 96) u112 112),Xda,Xda⟩,⟨Xkk,(zp false [5,33,39] [] 0 0 (by decide)),Xkk,Xkk⟩⟩,⟨⟨Xkl,XyJ,Xkl,Xkl⟩,⟨(R u23 Xcf 23),(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84) u126 126),(R u23 Xcf 23),(R u23 Xcf 23)⟩,⟨Xkm,(zp false [9,18] [40] 1 0 (by decide)),Xkm,Xkm⟩,⟨XdX,(zp false [9,18,51] [] 0 0 (by decide)),XdX,XdX⟩⟩,⟨⟨XdI,(R (R XvB u78 78) u112 112),XdI,XdI⟩,⟨(R u23 Xkn 23),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112) u126 126),(R u23 Xkn 23),(R u23 Xkn 23)⟩,⟨Xko,(zp false [33,53] [40] 1 0 (by decide)),Xko,Xko⟩,⟨XhC,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),XhC,XhC⟩⟩,⟨⟨XhF,(R (R XyO u96 96) u126 126),XhF,XhF⟩,⟨XaM,(R (R Xvy u96 96) u120 120),XaM,XaM⟩,⟨XcY,Xxd,XcY,XcY⟩,⟨(R u127 Xkp 127),(zp false [17,53,54] [] 0 0 (by decide)),(R u127 Xkp 127),(R u127 Xkp 127)⟩⟩⟩,⟨⟨⟨XjM,(zb 31 0 (by decide)),(R (zp false [23,53,54] [] 0 0 (by decide)) u24 24),XjM⟩,⟨(R Xcm u16 16),(R (zp true [11,25,61] [] 0 0 (by decide)) u126 126),(R Xcm u16 16),(R Xcm u16 16)⟩,⟨(R u30 Xkq 30),(R (R (R Xup u96 96) u112 112) u126 126),(R u30 Xkq 30),(R u30 Xkq 30)⟩,⟨XfQ,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),XfQ,XfQ⟩⟩,⟨⟨Xge,XaK,Xge,Xge⟩,⟨Xkr,(R Xxp u78 78),Xkr,Xkr⟩,⟨Xfz,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),Xfz,Xfz⟩,⟨Xks,(zp false [9,51,57] [] 0 0 (by decide)),Xks,Xks⟩⟩,⟨⟨(R XcW u87 87),(R Xun u120 120),(R XcW u87 87),(R XcW u87 87)⟩,⟨XbE,(R Xvx u96 96),XbE,XbE⟩,⟨Xkt,Xwu,Xkt,Xkt⟩,⟨Xia,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Xia,Xia⟩⟩,⟨⟨(R XaG u78 78),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R XaG u78 78),(R XaG u78 78)⟩,⟨Xku,(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),Xku,Xku⟩,⟨XiV,Xxv,XiV,XiV⟩,⟨Xkv,(zp false [18,27,39] [] 0 0 (by decide)),Xkv,Xkv⟩⟩⟩,⟨⟨⟨XjY,XxS,(zp false [33,39,54] [] 0 0 (by decide)),XjY⟩,⟨(R Xbi u111 111),(R (R XtC u96 96) u120 120),(R Xbi u111 111),(R Xbi u111 111)⟩,⟨Xkw,(zp false [5] [40,46] 1 0 (by decide)),Xkw,Xkw⟩,⟨Xkx,(R (zp false [6,23,53] [] 0 0 (by decide)) u24 24),Xkx,Xkx⟩⟩,⟨⟨XhP,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),XhP,XhP⟩,⟨(R u30 Xky 30),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u30 Xky 30),(R u30 Xky 30)⟩,⟨XhG,(R (zp false [20,23] [40] 1 0 (by decide)) u24 24),XhG,XhG⟩,⟨Xjg,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),Xjg,Xjg⟩⟩,⟨⟨Xkz,(R XvV u96 96),Xkz,Xkz⟩,⟨(R u30 XkA 30),(R (R XyD u84 84) u96 96),(R u30 XkA 30),(R u30 XkA 30)⟩,⟨Xex,(zp false [3,17,18] [] 0 0 (by decide)),Xex,Xex⟩,⟨(R u124 Xdb 124),(zp false [17,20,53] [] 0 0 (by decide)),(R u124 Xdb 124),(R u124 Xdb 124)⟩⟩,⟨⟨XkB,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),XkB,XkB⟩,⟨XkC,(R Xwm u96 96),XkC,XkC⟩,⟨XkD,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),XkD,XkD⟩,⟨Xjz,(R (zp false [20,23,24] [] 0 0 (by decide)) u24 24),Xjz,Xjz⟩⟩⟩,⟨⟨⟨XkE,Xwn,XkE,XkE⟩,⟨(R u113 XbN 113),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u113 XbN 113),(R u113 XbN 113)⟩,⟨XgF,(zp false [3,57] [40] 1 0 (by decide)),XgF,XgF⟩,⟨Xgx,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),Xgx,Xgx⟩⟩,⟨⟨XkF,(R XtO u78 78),XkF,XkF⟩,⟨XkG,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),XkG,XkG⟩,⟨XgR,(R (zp false [23,51] [40] 1 0 (by decide)) u24 24),XgR,XgR⟩,⟨XkH,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),XkH,XkH⟩⟩,⟨⟨XkI,(R XwL u126 126),XkI,XkI⟩,⟨(R u30 Xak 30),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u84 84) u126 126),(R u30 Xak 30),(R u30 Xak 30)⟩,⟨XiO,(zp false [3,18,54] [] 0 0 (by decide)),XiO,XiO⟩,⟨Xer,(zp false [17,27,39] [] 0 0 (by decide)),Xer,Xer⟩⟩,⟨⟨XkJ,(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),XkJ,XkJ⟩,⟨(R u30 XkK 30),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R u30 XkK 30),(R u30 XkK 30)⟩,⟨XeT,(zp false [5,18,57] [] 0 0 (by decide)),XeT,XeT⟩,⟨XkL,(zp false [20,51,57] [] 0 0 (by decide)),XkL,XkL⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,XuJ,(R (zp false [23,33,39] [] 0 0 (by decide)) u24 24),bk1.1.1.2.1.2.2⟩,⟨Xbp,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Xbp,Xbp⟩,⟨(R u30 Xif 30),(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),(R u30 Xif 30),(R u30 Xif 30)⟩,⟨XkM,(zp false [5,39,53] [] 0 0 (by decide)),XkM,XkM⟩⟩,⟨⟨XkN,Xwr,XkN,XkN⟩,⟨(R (R Xaj u84 84) u87 87),(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),(R (R Xaj u84 84) u87 87),(R (R Xaj u84 84) u87 87)⟩,⟨XhV,(zp false [9,27] [40] 1 0 (by decide)),XhV,XhV⟩,⟨Xjc,(zp false [9,20,53] [] 0 0 (by decide)),Xjc,Xjc⟩⟩,⟨⟨(R u23 XkO 23),(R (R XvQ u78 78) u120 120),(R u23 XkO 23),(R u23 XkO 23)⟩,⟨(R (R u23 XkP 23) u24 24),(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),(R (R u23 XkP 23) u24 24),(R (R u23 XkP 23) u24 24)⟩,⟨XkQ,(zp false [39,57] [40] 1 0 (by decide)),XkQ,XkQ⟩,⟨(R u127 XeE 127),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R u127 XeE 127),(R u127 XeE 127)⟩⟩,⟨⟨XaQ,(R (zp true [35,47] [16] 1 0 (by decide)) u112 112),XaQ,XaQ⟩,⟨XcS,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),XcS,XcS⟩,⟨(R (R Xid u112 112) u120 120),(zp false [3,27,33] [] 0 0 (by decide)),(R (R Xid u112 112) u120 120),(R (R Xid u112 112) u120 120)⟩,⟨XkR,(zp false [18,20,57] [] 0 0 (by decide)),XkR,XkR⟩⟩⟩,⟨⟨⟨Xkb,(zb 31 4 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),Xkb⟩,⟨XkS,(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),XkS,XkS⟩,⟨(R u30 Xeq 30),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R u30 Xeq 30),(R u30 Xeq 30)⟩,⟨XkT,(R (zp false [6,17,23] [] 0 0 (by decide)) u24 24),XkT,XkT⟩⟩,⟨⟨(R XkU u84 84),XtI,(R XkU u84 84),(R XkU u84 84)⟩,⟨XkV,(R (R XyL u78 78) u120 120),XkV,XkV⟩,⟨XkW,(R Xxq u16 16),XkW,XkW⟩,⟨Xfp,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Xfp,Xfp⟩⟩,⟨⟨XeG,(R (R Xyr u84 84) u96 96),XeG,XeG⟩,⟨Xbc,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),Xbc,Xbc⟩,⟨Xfn,Xua,Xfn,Xfn⟩,⟨XkX,(zp false [17,18,20] [] 0 0 (by decide)),XkX,XkX⟩⟩,⟨⟨(R Xce u78 78),(R XyC u78 78),(R Xce u78 78),(R Xce u78 78)⟩,⟨(R Xcb u123 123),(R (R Xxi u96 96) u120 120),(R Xcb u123 123),(R Xcb u123 123)⟩,⟨XkY,(zp false [3,51,53] [] 0 0 (by decide)),XkY,XkY⟩,⟨XkZ,(zp false [18,30,53] [] 0 0 (by decide)),XkZ,XkZ⟩⟩⟩,⟨⟨⟨XjL,(zb 38 4 (by decide)),(zp false [33,53,57] [] 0 0 (by decide)),XjL⟩,⟨(R (R Xla u78 78) u96 96),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R (R Xla u78 78) u96 96),(R (R Xla u78 78) u96 96)⟩,⟨XiH,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),XiH,XiH⟩,⟨Xlb,(zp false [6,33,53] [] 0 0 (by decide)),Xlb,Xlb⟩⟩,⟨⟨Xjx,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Xjx,Xjx⟩,⟨Xlc,(R (R (zp true [13,28,47] [] 0 0 (by decide)) u78 78) u112 112),Xlc,Xlc⟩,⟨Xdd,(zp false [20,33] [40] 1 0 (by decide)),Xdd,Xdd⟩,⟨Xld,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Xld,Xld⟩⟩,⟨⟨Xib,(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),Xib,Xib⟩,⟨(R u30 Xle 30),(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),(R u30 Xle 30),(R u30 Xle 30)⟩,⟨Xlf,(zp false [3,17,27] [] 0 0 (by decide)),Xlf,Xlf⟩,⟨(R u124 Xdy 124),(R (zp false [17,23,33] [] 0 0 (by decide)) u24 24),(R u124 Xdy 124),(R u124 Xdy 124)⟩⟩,⟨⟨XcH,(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),XcH,XcH⟩,⟨(R Xlg u60 60),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R Xlg u60 60),(R Xlg u60 60)⟩,⟨Xhp,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Xhp,Xhp⟩,⟨Xis,(R (zp false [20,23,39] [] 0 0 (by decide)) u24 24),Xis,Xis⟩⟩⟩,⟨⟨⟨Xlh,XbM,Xlh,Xlh⟩,⟨Xli,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),Xli,Xli⟩,⟨XdJ,(zp false [5,20] [40] 1 0 (by decide)),XdJ,XdJ⟩,⟨(R u113 Xij 113),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),(R u113 Xij 113),(R u113 Xij 113)⟩⟩,⟨⟨XeV,(R (R XwC u78 78) u96 96),XeV,XeV⟩,⟨(R Xlj u94 94),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R Xlj u94 94),(R Xlj u94 94)⟩,⟨XfE,(zp false [24,27] [40] 1 0 (by decide)),XfE,XfE⟩,⟨Xlk,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u24 24),Xlk,Xlk⟩⟩,⟨⟨Xll,(R XvJ u96 96),Xll,Xll⟩,⟨Xlm,(R (R (R Xuf u84 84) u120 120) u126 126),Xlm,Xlm⟩,⟨Xln,XvL,Xln,Xln⟩,⟨(R u127 XhL 127),(zp false [17,27,57] [] 0 0 (by decide)),(R u127 XhL 127),(R u127 XhL 127)⟩⟩,⟨⟨Xlo,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Xlo,Xlo⟩,⟨XiR,(zp true [28,35,37] [] 0 0 (by decide)),XiR,XiR⟩,⟨Xfo,(zp false [5,20,53] [] 0 0 (by decide)),Xfo,Xfo⟩,⟨Xlp,(R (zp false [23,24,51] [] 0 0 (by decide)) u24 24),Xlp,Xlp⟩⟩⟩⟩,⟨⟨⟨⟨XjX,(zb 27 3 (by decide)),(R (zp false [23,33,57] [] 0 0 (by decide)) u24 24),XjX⟩,⟨Xbz,(R (R XvS u84 84) u96 96),Xbz,Xbz⟩,⟨(R u30 Xlq 30),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R u30 Xlq 30),(R u30 Xlq 30)⟩,⟨XgI,(zp false [5,51,57] [] 0 0 (by decide)),XgI,XgI⟩⟩,⟨⟨XgU,XwJ,XgU,XgU⟩,⟨Xlr,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Xlr,Xlr⟩,⟨Xgq,(zp false [9,54] [40] 1 0 (by decide)),Xgq,Xgq⟩,⟨XhO,(R (zp false [9,23,51] [] 0 0 (by decide)) u24 24),XhO,XhO⟩⟩,⟨⟨Xhx,XuW,Xhx,Xhx⟩,⟨(R (R (R Xls u87 87) u96 96) u120 120),(R (zp true [14,25,55] [] 0 0 (by decide)) u120 120),(R (R (R Xls u87 87) u96 96) u120 120),(R (R (R Xls u87 87) u96 96) u120 120)⟩,⟨Xlt,(R (zp false [3,5,23] [] 0 0 (by decide)) u24 24),Xlt,Xlt⟩,⟨Xlu,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Xlu,Xlu⟩⟩,⟨⟨Xap,(R (R XwP u112 112) u126 126),Xap,Xap⟩,⟨XbJ,(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),XbJ,XbJ⟩,⟨(R u109 Xfe 109),(zp false [3,27,54] [] 0 0 (by decide)),(R u109 Xfe 109),(R u109 Xfe 109)⟩,⟨Xad,(R (zp false [18,23,39] [] 0 0 (by decide)) u24 24),Xad,Xad⟩⟩⟩,⟨⟨⟨XjW,XtM,(zp false [27,39,57] [] 0 0 (by decide)),XjW⟩,⟨Xlv,(zp true [11,28,37] [] 0 0 (by decide)),Xlv,Xlv⟩,⟨Xdh,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Xdh,Xdh⟩,⟨(R u45 XjG 45),(R (zp false [6,20,23] [] 0 0 (by decide)) u24 24),(R u45 XjG 45),(R u45 XjG 45)⟩⟩,⟨⟨Xlw,Xub,Xlw,Xlw⟩,⟨Xbx,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Xbx,Xbx⟩,⟨XfV,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),XfV,XfV⟩,⟨Xlx,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Xlx,Xlx⟩⟩,⟨⟨Xly,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),Xly,Xly⟩,⟨Xlz,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Xlz,Xlz⟩,⟨XiI,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),XiI,XiI⟩,⟨XdO,(zp false [17,18,39] [] 0 0 (by decide)),XdO,XdO⟩⟩,⟨⟨XlA,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u78 78) u112 112),XlA,XlA⟩,⟨XlB,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),XlB,XlB⟩,⟨Xjq,(zp false [3,53,57] [] 0 0 (by decide)),Xjq,Xjq⟩,⟨XlC,(zp false [18,39,53] [] 0 0 (by decide)),XlC,XlC⟩⟩⟩,⟨⟨⟨XjN,Xux,(zp false [39,53,57] [] 0 0 (by decide)),XjN⟩,⟨(R (R (R Xag u78 78) u96 96) u112 112),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R (R (R Xag u78 78) u96 96) u112 112),(R (R (R Xag u78 78) u96 96) u112 112)⟩,⟨(R (R XlD u87 87) u96 96),(zp false [3,24] [40] 1 0 (by decide)),(R (R XlD u87 87) u96 96),(R (R XlD u87 87) u96 96)⟩,⟨Xeo,(zp false [6,51,53] [] 0 0 (by decide)),Xeo,Xeo⟩⟩,⟨⟨XlE,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),XlE,XlE⟩,⟨(R u30 Xbg 30),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),(R u30 Xbg 30),(R u30 Xbg 30)⟩,⟨Xgv,(zp false [20,54] [40] 1 0 (by decide)),Xgv,Xgv⟩,⟨XhT,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u24 24),XhT,XhT⟩⟩,⟨⟨Xdt,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Xdt,Xdt⟩,⟨XlF,(R (R Xtu u84 84) u96 96),XlF,XlF⟩,⟨(R XeY u111 111),(zp false [3,17,54] [] 0 0 (by decide)),(R XeY u111 111),(R XeY u111 111)⟩,⟨(R u128 (R u124 XlG 124) 128),(R (zp false [17,23,54] [] 0 0 (by decide)) u24 24),(R u128 (R u124 XlG 124) 128),(R u128 (R u124 XlG 124) 128)⟩⟩,⟨⟨(R Xbw u16 16),(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),(R Xbw u16 16),(R Xbw u16 16)⟩,⟨(R u124 XlH 124),(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),(R u124 XlH 124),(R u124 XlH 124)⟩,⟨Xgc,(R (zp false [5,17,23] [] 0 0 (by decide)) u24 24),Xgc,Xgc⟩,⟨XlI,(R (zp false [20,23,57] [] 0 0 (by decide)) u24 24),XlI,XlI⟩⟩⟩,⟨⟨⟨Xjs,XvF,Xjs,Xjs⟩,⟨XbW,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),XbW,XbW⟩,⟨XlJ,(zp false [5,33] [40] 1 0 (by decide)),XlJ,XlJ⟩,⟨XlK,(zp false [9,17,27] [] 0 0 (by decide)),XlK,XlK⟩⟩,⟨⟨Xiq,(R Xui u78 78),Xiq,Xiq⟩,⟨(R Xbq u94 94),(R (R (zp true [13,37,61] [] 0 0 (by decide)) u78 78) u126 126),(R Xbq u94 94),(R Xbq u94 94)⟩,⟨Xja,(zp false [24,57] [40] 1 0 (by decide)),Xja,Xja⟩,⟨Xiv,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u24 24),Xiv,Xiv⟩⟩,⟨⟨XdP,(R Xyw u96 96),XdP,XdP⟩,⟨XbQ,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),XbQ,XbQ⟩,⟨XlL,(R (zp false [3,23,30] [] 0 0 (by decide)) u24 24),XlL,XlL⟩,⟨(R u30 XgA 30),(zp false [17,33,53] [] 0 0 (by decide)),(R u30 XgA 30),(R u30 XgA 30)⟩⟩,⟨⟨XlM,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),XlM,XlM⟩,⟨XlN,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),XlN,XlN⟩,⟨XfK,(R (zp false [5,23,33] [] 0 0 (by decide)) u24 24),XfK,XfK⟩,⟨XlO,(R (zp false [23,27,30] [] 0 0 (by decide)) u24 24),XlO,XlO⟩⟩⟩⟩,⟨⟨⟨⟨XjS,(zb 29 4 (by decide)),(R (zp false [23,39,57] [] 0 0 (by decide)) u24 24),XjS⟩,⟨(R u30 XlP 30),(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),(R u30 XlP 30),(R u30 XlP 30)⟩,⟨(R u30 XdT 30),(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),(R u30 XdT 30),(R u30 XdT 30)⟩,⟨Xfu,(zp false [6,9,53] [] 0 0 (by decide)),Xfu,Xfu⟩⟩,⟨⟨XlQ,XjO,XlQ,XlQ⟩,⟨XlR,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),XlR,XlR⟩,⟨XlS,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),XlS,XlS⟩,⟨Xdl,(zp false [9,27,57] [] 0 0 (by decide)),Xdl,Xdl⟩⟩,⟨⟨Xgi,(R XtT u96 96),Xgi,Xgi⟩,⟨XcM,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),XcM,XcM⟩,⟨XlT,(zp false [3,5,53] [] 0 0 (by decide)),XlT,XlT⟩,⟨(R (R XlU u24 24) u64 64),(R Xxk u16 16),(R (R XlU u24 24) u64 64),(R (R XlU u24 24) u64 64)⟩⟩,⟨⟨Xax,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Xax,Xax⟩,⟨XlV,(zp true [25,28,37] [] 0 0 (by decide)),XlV,XlV⟩,⟨XfA,(zp false [3,30,51] [] 0 0 (by decide)),XfA,XfA⟩,⟨XjH,(R (zp false [18,23,57] [] 0 0 (by decide)) u24 24),XjH,XjH⟩⟩⟩,⟨⟨⟨Xkj,(zb 35 1 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Xkj⟩,⟨XlW,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),XlW,XlW⟩,⟨(R u23 XlX 23),(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),(R u23 XlX 23),(R u23 XlX 23)⟩,⟨(R Xie u16 16),(R (zp false [6,23,27] [] 0 0 (by decide)) u24 24),(R Xie u16 16),(R Xie u16 16)⟩⟩,⟨⟨XlY,(R Xyg u78 78),XlY,XlY⟩,⟨(R XcR u87 87),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R XcR u87 87),(R XcR u87 87)⟩,⟨XlZ,(zp false [18,20] [40] 1 0 (by decide)),XlZ,XlZ⟩,⟨(R Xma u60 60),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R Xma u60 60),(R Xma u60 60)⟩⟩,⟨⟨Xmb,(zp true [25,37] [32] 0 1 (by decide)),Xmb,Xmb⟩,⟨Xaz,(R (R (zp true [14,55,61] [] 0 0 (by decide)) u120 120) u126 126),Xaz,Xaz⟩,⟨Xmc,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Xmc,Xmc⟩,⟨(R Xek u60 60),(zp false [17,18,57] [] 0 0 (by decide)),(R Xek u60 60),(R Xek u60 60)⟩⟩,⟨⟨Xas,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Xas,Xas⟩,⟨XcU,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),XcU,XcU⟩,⟨Xii,(zp false [5,9,51] [] 0 0 (by decide)),Xii,Xii⟩,⟨Xmd,(zp false [18,51,54] [] 0 0 (by decide)),Xmd,Xmd⟩⟩⟩,⟨⟨⟨Xme,(zb 44 2 (by decide)),Xme,Xme⟩,⟨(R u49 XbD 49),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u49 XbD 49),(R u49 XbD 49)⟩,⟨(R u49 Xmf 49),Xyt,(R u49 Xmf 49),(R u49 Xmf 49)⟩,⟨Xjr,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Xjr,Xjr⟩⟩,⟨⟨Xmg,(R XuR u78 78),Xmg,Xmg⟩,⟨XbS,(R (R (R XvK u78 78) u96 96) u120 120),XbS,XbS⟩,⟨Xmh,(R (zp false [23,30] [40] 1 0 (by decide)) u24 24),Xmh,Xmh⟩,⟨Xmi,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Xmi,Xmi⟩⟩,⟨⟨Xmj,XxL,Xmj,Xmj⟩,⟨Xmk,(R (R (R XxA u84 84) u96 96) u112 112),Xmk,Xmk⟩,⟨Xml,(zp false [3,18,27] [] 0 0 (by decide)),Xml,Xml⟩,⟨(R u128 (R u124 XfD 124) 128),(zp false [17,24,51] [] 0 0 (by decide)),(R u128 (R u124 XfD 124) 128),(R u128 (R u124 XfD 124) 128)⟩⟩,⟨⟨(R Xmm u16 16),(R (R XwE u96 96) u112 112),(R Xmm u16 16),(R Xmm u16 16)⟩,⟨(R u30 XgK 30),(R (R XwF u120 120) u126 126),(R u30 XgK 30),(R u30 XgK 30)⟩,⟨(R (R (R u107 Xjv 107) u111 111) u123 123),(R (zp false [5,18,23] [] 0 0 (by decide)) u24 24),(R (R (R u107 Xjv 107) u111 111) u123 123),(R (R (R u107 Xjv 107) u111 111) u123 123)⟩,⟨XiN,(zp false [20,39,51] [] 0 0 (by decide)),XiN,XiN⟩⟩⟩,⟨⟨⟨Xgy,XvU,Xgy,Xgy⟩,⟨(R XaH u84 84),(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),(R XaH u84 84),(R XaH u84 84)⟩,⟨Xhy,(zp false [6,20] [40] 1 0 (by decide)),Xhy,Xhy⟩,⟨Xfj,(zp false [9,17,57] [] 0 0 (by decide)),Xfj,Xfj⟩⟩,⟨⟨Xmn,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Xmn,Xmn⟩,⟨(R u23 Xmo 23),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R u23 Xmo 23),(R u23 Xmo 23)⟩,⟨Xmp,(zp false [27,57] [40] 1 0 (by decide)),Xmp,Xmp⟩,⟨(R (R Xmq u120 120) u126 126),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R (R Xmq u120 120) u126 126),(R (R Xmq u120 120) u126 126)⟩⟩,⟨⟨Xhi,(R (R XuH u96 96) u112 112),Xhi,Xhi⟩,⟨(R Xbo u94 94),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R Xbo u94 94),(R Xbo u94 94)⟩,⟨Xmr,(R (zp false [3,23,53] [] 0 0 (by decide)) u24 24),Xmr,Xmr⟩,⟨(R Xms u64 64),(zp false [17,39,57] [] 0 0 (by decide)),(R Xms u64 64),(R Xms u64 64)⟩⟩,⟨⟨XaW,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),XaW,XaW⟩,⟨(R XfS u94 94),(R (R (zp true [28,55,61] [] 0 0 (by decide)) u120 120) u126 126),(R XfS u94 94),(R XfS u94 94)⟩,⟨Xey,(R (zp false [5,23,54] [] 0 0 (by decide)) u24 24),Xey,Xey⟩,⟨Xmt,(R (zp false [23,27,54] [] 0 0 (by decide)) u24 24),Xmt,Xmt⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,Xyy,(R (zp false [23,30,53] [] 0 0 (by decide)) u24 24),bk1.1.1.1.2.1⟩,⟨XbR,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u78 78) u126 126),XbR,XbR⟩,⟨(R u30 XeK 30),(R (R Xxn u96 96) u120 120),(R u30 XeK 30),(R u30 XeK 30)⟩,⟨XjB,(zp false [5,33,51] [] 0 0 (by decide)),XjB,XjB⟩⟩,⟨⟨Xfk,(zb 55 1 (by decide)),Xfk,Xfk⟩,⟨Xmu,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Xmu,Xmu⟩,⟨Xmv,(zp false [9,20] [40] 1 0 (by decide)),Xmv,Xmv⟩,⟨Xmw,(zp false [9,18,53] [] 0 0 (by decide)),Xmw,Xmw⟩⟩,⟨⟨(R u23 Xfq 23),(R (R XwU u78 78) u120 120),(R u23 Xfq 23),(R u23 Xfq 23)⟩,⟨(R u23 Xmx 23),(R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u78 78) u120 120) u126 126),(R u23 Xmx 23),(R u23 Xmx 23)⟩,⟨XeS,(zp false [33,57] [40] 1 0 (by decide)),XeS,XeS⟩,⟨(R u23 Xmy 23),(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),(R u23 Xmy 23),(R u23 Xmy 23)⟩⟩,⟨⟨Xmz,(R (R (zp true [31,61] [32] 0 0 (by decide)) u96 96) u126 126),Xmz,Xmz⟩,⟨XmA,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),XmA,XmA⟩,⟨XeI,(zp false [3,24,51] [] 0 0 (by decide)),XeI,XeI⟩,⟨(R u127 (R (R XgW u111 111) u123 123) 127),(zp false [17,53,57] [] 0 0 (by decide)),(R u127 (R (R XgW u111 111) u123 123) 127),(R u127 (R (R XgW u111 111) u123 123) 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 1 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u24 24),bk65.1.1.2.2.1.1⟩,⟨(R Xao u16 16),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R Xao u16 16),(R Xao u16 16)⟩,⟨(R u30 XmB 30),(R (R (R XvI u96 96) u120 120) u126 126),(R u30 XmB 30),(R u30 XmB 30)⟩,⟨XhB,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),XhB,XhB⟩⟩,⟨⟨(R XmC u84 84),XvY,(R XmC u84 84),(R XmC u84 84)⟩,⟨XmD,(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),XmD,XmD⟩,⟨XmE,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),XmE,XmE⟩,⟨XgD,(zp false [9,53,54] [] 0 0 (by decide)),XgD,XgD⟩⟩,⟨⟨(R XmF u87 87),(R XvG u126 126),(R XmF u87 87),(R XmF u87 87)⟩,⟨XmG,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),XmG,XmG⟩,⟨XmH,(zp false [3,6,53] [] 0 0 (by decide)),XmH,XmH⟩,⟨Xfc,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Xfc,Xfc⟩⟩,⟨⟨(R Xbt u78 78),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R Xbt u78 78),(R Xbt u78 78)⟩,⟨XmI,(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),XmI,XmI⟩,⟨Xen,XyR,Xen,Xen⟩,⟨XmJ,(zp false [18,27,51] [] 0 0 (by decide)),XmJ,XmJ⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,Xug,(zp false [33,51,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R XbU u111 111),(R (R XuX u96 96) u126 126),(R XbU u111 111),(R XbU u111 111)⟩,⟨(R u23 Xfl 23),(R (zp false [23] [40,46] 1 0 (by decide)) u24 24),(R u23 Xfl 23),(R u23 Xfl 23)⟩,⟨XmK,(R (zp false [6,23,54] [] 0 0 (by decide)) u24 24),XmK,XmK⟩⟩,⟨⟨XmL,(R XyA u96 96),XmL,XmL⟩,⟨XmM,(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),XmM,XmM⟩,⟨Xjp,(zp false [20,24] [40] 1 0 (by decide)),Xjp,Xjp⟩,⟨Xez,(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Xez,Xez⟩⟩,⟨⟨XmN,Xxo,XmN,XmN⟩,⟨XmO,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u84 84) u126 126),XmO,XmO⟩,⟨XmP,(zp false [3,17,20] [] 0 0 (by decide)),XmP,XmP⟩,⟨XeL,(R (zp false [17,23,24] [] 0 0 (by decide)) u24 24),XeL,XeL⟩⟩,⟨⟨XaA,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),XaA,XaA⟩,⟨XmQ,(R XxF u96 96),XmQ,XmQ⟩,⟨XiE,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u24 24),XiE,XiE⟩,⟨Xdo,(R (zp false [20,23,27] [] 0 0 (by decide)) u24 24),Xdo,Xdo⟩⟩⟩,⟨⟨⟨XmR,XxG,XmR,XmR⟩,⟨XmS,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),XmS,XmS⟩,⟨Xir,(zp false [5,9] [40] 1 0 (by decide)),Xir,Xir⟩,⟨XmT,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),XmT,XmT⟩⟩,⟨⟨XmU,(R (R (zp true [13,31] [16] 0 0 (by decide)) u78 78) u96 96),XmU,XmU⟩,⟨XmV,(R (R Xwa u78 78) u112 112),XmV,XmV⟩,⟨XiD,(R (zp false [23,53] [40] 1 0 (by decide)) u24 24),XiD,XiD⟩,⟨Xdr,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u24 24),Xdr,Xdr⟩⟩,⟨⟨XmW,(R (zp true [28,61] [32] 0 0 (by decide)) u126 126),XmW,XmW⟩,⟨XmX,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u84 84) u126 126),XmX,XmX⟩,⟨XmY,(R (zp false [3,20,23] [] 0 0 (by decide)) u24 24),XmY,XmY⟩,⟨XmZ,(zp false [17,27,51] [] 0 0 (by decide)),XmZ,XmZ⟩⟩,⟨⟨Xna,(R XvD u126 126),Xna,Xna⟩,⟨(R u30 Xhg 30),(R (R (zp true [28,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u30 Xhg 30),(R u30 Xhg 30)⟩,⟨XgC,(R (zp false [5,20,23] [] 0 0 (by decide)) u24 24),XgC,XgC⟩,⟨Xhz,(zp false [20,53,57] [] 0 0 (by decide)),Xhz,Xhz⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,Xwb,(R (zp false [23,33,51] [] 0 0 (by decide)) u24 24),bk1.1.1.2.2.2.1⟩,⟨Xca,(zp true [11,14,41] [] 0 0 (by decide)),Xca,Xca⟩,⟨(R u30 Xdx 30),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),(R u30 Xdx 30),(R u30 Xdx 30)⟩,⟨Xnb,(zp false [5,39,54] [] 0 0 (by decide)),Xnb,Xnb⟩⟩,⟨⟨Xnc,XxK,Xnc,Xnc⟩,⟨(R (R XaU u84 84) u87 87),(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),(R (R XaU u84 84) u87 87),(R (R XaU u84 84) u87 87)⟩,⟨XjE,(zp false [9,33] [40] 1 0 (by decide)),XjE,XjE⟩,⟨Xeu,(R (zp false [9,23,24] [] 0 0 (by decide)) u24 24),Xeu,Xeu⟩⟩,⟨⟨(R u23 Xnd 23),(R (R Xxl u78 78) u126 126),(R u23 Xnd 23),(R u23 Xnd 23)⟩,⟨(R (R u23 Xne 23) u24 24),(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),(R (R u23 Xne 23) u24 24),(R (R u23 Xne 23) u24 24)⟩,⟨Xin,(zp false [51,53] [40] 1 0 (by decide)),Xin,Xin⟩,⟨(R u127 Xgm 127),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R u127 Xgm 127),(R u127 Xgm 127)⟩⟩,⟨⟨Xnf,(R Xwx u120 120),Xnf,Xnf⟩,⟨Xan,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Xan,Xan⟩,⟨(R (R Xng u112 112) u120 120),Xyz,(R (R Xng u112 112) u120 120),(R (R Xng u112 112) u120 120)⟩,⟨Xnh,(R (zp false [18,23,24] [] 0 0 (by decide)) u24 24),Xnh,Xnh⟩⟩⟩,⟨⟨⟨(R u65 Xki 65),(zb 31 5 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),(R u65 Xki 65)⟩,⟨Xni,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Xni,Xni⟩,⟨(R u30 XfZ 30),(R (zp true [35,37,55] [] 0 0 (by decide)) u120 120),(R u30 XfZ 30),(R u30 XfZ 30)⟩,⟨Xgl,(zp false [6,17,51] [] 0 0 (by decide)),Xgl,Xgl⟩⟩,⟨⟨Xnj,Xvd,Xnj,Xnj⟩,⟨(R u23 Xnk 23),(R (R XtG u78 78) u126 126),(R u23 Xnk 23),(R u23 Xnk 23)⟩,⟨XiU,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),XiU,XiU⟩,⟨(R Xnl u123 123),(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u24 24),(R Xnl u123 123),(R Xnl u123 123)⟩⟩,⟨⟨Xnm,(R XuE u84 84),Xnm,Xnm⟩,⟨Xnn,(R (R XwQ u96 96) u120 120),Xnn,Xnn⟩,⟨Xno,(zp false [3,9,53] [] 0 0 (by decide)),Xno,Xno⟩,⟨Xnp,(R (zp false [17,18,23] [] 0 0 (by decide)) u24 24),Xnp,Xnp⟩⟩,⟨⟨XcN,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),XcN,XcN⟩,⟨(R XcK u123 123),(R (R XyE u96 96) u126 126),(R XcK u123 123),(R XcK u123 123)⟩,⟨Xnq,(zp false [3,51,54] [] 0 0 (by decide)),Xnq,Xnq⟩,⟨Xnr,(zp false [18,30,57] [] 0 0 (by decide)),Xnr,Xnr⟩⟩⟩,⟨⟨⟨XjT,XwS,(zp false [39,51,53] [] 0 0 (by decide)),XjT⟩,⟨(R (R Xbs u78 78) u112 112),(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),(R (R Xbs u78 78) u112 112),(R (R Xbs u78 78) u112 112)⟩,⟨(R u127 XdZ 127),(zp false [3,17] [40] 1 0 (by decide)),(R u127 XdZ 127),(R u127 XdZ 127)⟩,⟨(R u49 Xhl 49),(zp false [6,39,51] [] 0 0 (by decide)),(R u49 Xhl 49),(R u49 Xhl 49)⟩⟩,⟨⟨Xdm,(R Xxw u78 78),Xdm,Xdm⟩,⟨(R u30 Xns 30),(R (R XtZ u78 78) u120 120),(R u30 Xns 30),(R u30 Xns 30)⟩,⟨Xnt,(zp false [20,39] [40] 1 0 (by decide)),Xnt,Xnt⟩,⟨Xgh,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Xgh,Xgh⟩⟩,⟨⟨Xnu,(R (zp true [26,61] [16] 0 0 (by decide)) u126 126),Xnu,Xnu⟩,⟨(R u30 Xnv 30),(R (R (zp true [19,26,61] [] 0 0 (by decide)) u84 84) u126 126),(R u30 Xnv 30),(R u30 Xnv 30)⟩,⟨XhR,Xyf,XhR,XhR⟩,⟨Xnw,(R (zp false [17,23,39] [] 0 0 (by decide)) u24 24),Xnw,Xnw⟩⟩,⟨⟨XaJ,(R XuT u96 96),XaJ,XaJ⟩,⟨(R Xnx u60 60),(R (R XtR u96 96) u120 120),(R Xnx u60 60),(R Xnx u60 60)⟩,⟨(R u43 Xjb 43),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u43 Xjb 43),(R u43 Xjb 43)⟩,⟨Xny,(R (zp false [20,23,51] [] 0 0 (by decide)) u24 24),Xny,Xny⟩⟩⟩,⟨⟨⟨Xnz,XxY,Xnz,Xnz⟩,⟨XnA,(R (R XtU u78 78) u84 84),XnA,XnA⟩,⟨Xfr,(R (zp false [5,23] [40] 1 0 (by decide)) u24 24),Xfr,Xfr⟩,⟨XnB,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),XnB,XnB⟩⟩,⟨⟨XnC,(R XxU u78 78),XnC,XnC⟩,⟨XnD,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),XnD,XnD⟩,⟨XnE,(zp false [24,30] [40] 1 0 (by decide)),XnE,XnE⟩,⟨XnF,(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u24 24),XnF,XnF⟩⟩,⟨⟨XnG,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),XnG,XnG⟩,⟨Xcs,(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),Xcs,Xcs⟩,⟨XhA,(zp false [3,20,51] [] 0 0 (by decide)),XhA,XhA⟩,⟨(R u127 Xju 127),(zp false [17,30,53] [] 0 0 (by decide)),(R u127 Xju 127),(R u127 Xju 127)⟩⟩,⟨⟨XnH,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),XnH,XnH⟩,⟨XnI,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),XnI,XnI⟩,⟨(R u124 XgY 124),(R (zp false [5,23,24] [] 0 0 (by decide)) u24 24),(R u124 XgY 124),(R u124 XgY 124)⟩,⟨XnJ,(R (zp false [23,24,53] [] 0 0 (by decide)) u24 24),XnJ,XnJ⟩⟩⟩⟩,⟨⟨⟨⟨Xke,XyQ,(R (zp false [23,39,51] [] 0 0 (by decide)) u24 24),Xke⟩,⟨Xck,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Xck,Xck⟩,⟨(R u30 XgP 30),(R (R Xwq u96 96) u112 112),(R u30 XgP 30),(R u30 XgP 30)⟩,⟨Xiu,(zp false [5,53,54] [] 0 0 (by decide)),Xiu,Xiu⟩⟩,⟨⟨XiG,Xab,XiG,XiG⟩,⟨XnK,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),XnK,XnK⟩,⟨Xic,(zp false [9,57] [40] 1 0 (by decide)),Xic,Xic⟩,⟨Xjw,(R (zp false [9,23,53] [] 0 0 (by decide)) u24 24),Xjw,Xjw⟩⟩,⟨⟨XnL,Xwo,XnL,XnL⟩,⟨(R (R (R (R XnM u84 84) u87 87) u96 96) u120 120),(R (zp true [14,25,61] [] 0 0 (by decide)) u126 126),(R (R (R (R XnM u84 84) u87 87) u96 96) u120 120),(R (R (R (R XnM u84 84) u87 87) u96 96) u120 120)⟩,⟨XnN,(zp false [3,5,27] [] 0 0 (by decide)),XnN,XnN⟩,⟨XnO,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),XnO,XnO⟩⟩,⟨⟨Xba,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Xba,Xba⟩,⟨Xcu,(zp true [25,26,41] [] 0 0 (by decide)),Xcu,Xcu⟩,⟨(R u109 XgN 109),(zp false [3,27,57] [] 0 0 (by decide)),(R u109 XgN 109),(R u109 XgN 109)⟩,⟨Xew,(R (zp false [18,23,51] [] 0 0 (by decide)) u24 24),Xew,Xew⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,Xvh,(zp false [27,51,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨XnP,(zp true [11,28,41] [] 0 0 (by decide)),XnP,XnP⟩,⟨XnQ,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),XnQ,XnQ⟩,⟨(R u45 XcZ 45),(zp false [6,20,39] [] 0 0 (by decide)),(R u45 XcZ 45),(R u45 XcZ 45)⟩⟩,⟨⟨XnR,(R Xvw u120 120),XnR,XnR⟩,⟨XnS,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),XnS,XnS⟩,⟨XnT,(zp false [17,20] [40] 1 0 (by decide)),XnT,XnT⟩,⟨XiK,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),XiK,XiK⟩⟩,⟨⟨(R (R XnU u16 16) u24 24),(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),(R (R XnU u16 16) u24 24),(R (R XnU u16 16) u24 24)⟩,⟨XnV,(R (zp true [14,41,55] [] 0 0 (by decide)) u120 120),XnV,XnV⟩,⟨XnW,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u24 24),XnW,XnW⟩,⟨Xfx,(zp false [17,18,51] [] 0 0 (by decide)),Xfx,Xfx⟩⟩,⟨⟨XnX,(R (R Xwf u78 78) u120 120),XnX,XnX⟩,⟨XnY,(R Xtz u126 126),XnY,XnY⟩,⟨Xde,(R (zp false [5,6,23] [] 0 0 (by decide)) u24 24),Xde,Xde⟩,⟨XnZ,(zp false [18,39,54] [] 0 0 (by decide)),XnZ,XnZ⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 42 2 (by decide)),(zp false [39,54,57] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R u49 XaR 49),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u49 XaR 49),(R u49 XaR 49)⟩,⟨(R u30 Xoa 30),(zp false [3,27] [40] 1 0 (by decide)),(R u30 Xoa 30),(R u30 Xoa 30)⟩,⟨XfX,(zp false [6,51,54] [] 0 0 (by decide)),XfX,XfX⟩⟩,⟨⟨Xob,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),Xob,Xob⟩,⟨Xoc,(R (R Xye u78 78) u96 96),Xoc,Xoc⟩,⟨Xod,(zp false [20,57] [40] 1 0 (by decide)),Xod,Xod⟩,⟨Xoe,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Xoe,Xoe⟩⟩,⟨⟨Xof,(R (zp true [28,31] [16] 0 0 (by decide)) u96 96),Xof,Xof⟩,⟨(R u30 XaI 30),(R (R XuO u84 84) u96 96),(R u30 XaI 30),(R u30 XaI 30)⟩,⟨(R XgH u111 111),(zp false [3,18,20] [] 0 0 (by decide)),(R XgH u111 111),(R XgH u111 111)⟩,⟨(R u128 (R u124 XiC 124) 128),(R (zp false [17,23,57] [] 0 0 (by decide)) u24 24),(R u128 (R u124 XiC 124) 128),(R u128 (R u124 XiC 124) 128)⟩⟩,⟨⟨(R Xch u16 16),(R XxE u96 96),(R Xch u16 16),(R Xch u16 16)⟩,⟨(R u124 Xds 124),(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),(R u124 Xds 124),(R u124 Xds 124)⟩,⟨Xog,(zp false [5,17,39] [] 0 0 (by decide)),Xog,Xog⟩,⟨Xfs,(zp false [20,33,39] [] 0 0 (by decide)),Xfs,Xfs⟩⟩⟩,⟨⟨⟨Xdg,(zb 51 5 (by decide)),Xdg,Xdg⟩,⟨Xoh,(R (R (R Xya u78 78) u84 84) u96 96),Xoh,Xoh⟩,⟨Xee,(zp false [5,39] [40] 1 0 (by decide)),Xee,Xee⟩,⟨Xoi,(zp false [9,17,39] [] 0 0 (by decide)),Xoi,Xoi⟩⟩,⟨⟨Xoj,(R (zp true [13,41] [16] 0 0 (by decide)) u78 78),Xoj,Xoj⟩,⟨(R u23 Xok 23),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R u23 Xok 23),(R u23 Xok 23)⟩,⟨Xes,(zp false [27,33] [40] 1 0 (by decide)),Xes,Xes⟩,⟨Xfv,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u24 24),Xfv,Xfv⟩⟩,⟨⟨Xfy,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Xfy,Xfy⟩,⟨XcA,(R (zp true [21,28,31] [] 0 0 (by decide)) u96 96),XcA,XcA⟩,⟨Xol,(R (zp false [3,23,33] [] 0 0 (by decide)) u24 24),Xol,Xol⟩,⟨(R u30 Xim 30),(zp false [17,39,51] [] 0 0 (by decide)),(R u30 Xim 30),(R u30 Xim 30)⟩⟩,⟨⟨Xom,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Xom,Xom⟩,⟨Xon,(R (zp true [28,41,47] [] 0 0 (by decide)) u112 112),Xon,Xon⟩,⟨(R u124 Xhv 124),(R (zp false [5,23,39] [] 0 0 (by decide)) u24 24),(R u124 Xhv 124),(R u124 Xhv 124)⟩,⟨Xoo,(R (zp false [23,27,33] [] 0 0 (by decide)) u24 24),Xoo,Xoo⟩⟩⟩⟩,⟨⟨⟨⟨XjZ,(zb 29 5 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u24 24),XjZ⟩,⟨(R u30 Xaf 30),(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),(R u30 Xaf 30),(R u30 Xaf 30)⟩,⟨(R u30 Xop 30),(R (R Xvq u96 96) u120 120),(R u30 Xop 30),(R u30 Xop 30)⟩,⟨Xhe,(R Xvi u16 16),Xhe,Xhe⟩⟩,⟨⟨Xhr,(zb 61 1 (by decide)),Xhr,Xhr⟩,⟨Xoq,(R XuF u78 78),Xoq,Xoq⟩,⟨XgM,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u24 24),XgM,XgM⟩,⟨Xor,(zp false [9,33,53] [] 0 0 (by decide)),Xor,Xor⟩⟩,⟨⟨XhU,Xvo,XhU,XhU⟩,⟨Xos,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Xos,Xos⟩,⟨Xot,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Xot,Xot⟩,⟨(R (R Xou u24 24) u64 64),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),(R (R Xou u24 24) u64 64),(R (R Xou u24 24) u64 64)⟩⟩,⟨⟨Xbj,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Xbj,Xbj⟩,⟨Xov,(R (zp true [25,28,47] [] 0 0 (by decide)) u112 112),Xov,Xov⟩,⟨Xow,Xwc,Xow,Xow⟩,⟨XbM,(zp false [18,24,51] [] 0 0 (by decide)),XbM,XbM⟩⟩⟩,⟨⟨⟨XjJ,XwA,(zp false [30,39,57] [] 0 0 (by decide)),XjJ⟩,⟨Xox,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Xox,Xox⟩,⟨Xgz,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),Xgz,Xgz⟩,⟨(R (R Xdw u16 16) u64 64),(R (zp false [6,23,33] [] 0 0 (by decide)) u24 24),(R (R Xdw u16 16) u64 64),(R (R Xdw u16 16) u64 64)⟩⟩,⟨⟨Xoy,Xuv,Xoy,Xoy⟩,⟨Xoz,(R (R Xwt u78 78) u120 120),Xoz,Xoz⟩,⟨XoA,(R (zp false [18,23] [40] 1 0 (by decide)) u24 24),XoA,XoA⟩,⟨(R u124 XfL 124),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u124 XfL 124),(R u124 XfL 124)⟩⟩,⟨⟨Xgp,(R (zp true [26,31] [16] 0 0 (by decide)) u96 96),Xgp,Xgp⟩,⟨XoB,(R (zp true [19,21,28] [] 0 0 (by decide)) u84 84),XoB,XoB⟩,⟨XfJ,(R XwN u16 16),XfJ,XfJ⟩,⟨XfT,(R (zp false [17,20,23] [] 0 0 (by decide)) u24 24),XfT,XfT⟩⟩,⟨⟨Xbd,(R (R Xxy u84 84) u96 96),Xbd,Xbd⟩,⟨XcV,(zp true [26,28,37] [] 0 0 (by decide)),XcV,XcV⟩,⟨XdA,(zp false [5,9,53] [] 0 0 (by decide)),XdA,XdA⟩,⟨XoC,(zp false [18,51,57] [] 0 0 (by decide)),XoC,XoC⟩⟩⟩,⟨⟨⟨XiX,(zb 44 3 (by decide)),XiX,XiX⟩,⟨(R u113 Xco 113),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),(R u113 Xco 113),(R u113 Xco 113)⟩,⟨(R u113 Xjy 113),XuG,(R u113 Xjy 113),(R u113 Xjy 113)⟩,⟨Xdf,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Xdf,Xdf⟩⟩,⟨⟨XoD,(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),XoD,XoD⟩,⟨XcC,(R (R (R Xxc u78 78) u96 96) u126 126),XcC,XcC⟩,⟨Xdz,(R (zp false [23,33] [40] 1 0 (by decide)) u24 24),Xdz,Xdz⟩,⟨XoE,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),XoE,XoE⟩⟩,⟨⟨XoF,XtY,XoF,XoF⟩,⟨XoG,(R (R (R XtL u84 84) u96 96) u120 120),XoG,XoG⟩,⟨XdL,Xuu,XdL,XdL⟩,⟨(R u128 (R u124 Xhn 124) 128),(zp false [17,24,53] [] 0 0 (by decide)),(R u128 (R u124 Xhn 124) 128),(R u128 (R u124 Xhn 124) 128)⟩⟩,⟨⟨XoH,(R (R XxW u96 96) u120 120),XoH,XoH⟩,⟨(R u30 Xiw 30),(R XxX u96 96),(R u30 Xiw 30),(R u30 Xiw 30)⟩,⟨XoI,(zp false [5,18,39] [] 0 0 (by decide)),XoI,XoI⟩,⟨XoJ,(zp false [20,39,53] [] 0 0 (by decide)),XoJ,XoJ⟩⟩⟩,⟨⟨⟨XoK,(zb 53 4 (by decide)),XoK,XoK⟩,⟨(R Xbu u84 84),(R (R Xuo u78 78) u84 84),(R Xbu u84 84),(R Xbu u84 84)⟩,⟨Xji,(R (zp false [6,23] [40] 1 0 (by decide)) u24 24),Xji,Xji⟩,⟨XgT,(R (zp false [9,18,23] [] 0 0 (by decide)) u24 24),XgT,XgT⟩⟩,⟨⟨(R XoL u78 78),(R (R (zp true [13,47] [16] 0 0 (by decide)) u78 78) u112 112),(R XoL u78 78),(R XoL u78 78)⟩,⟨(R u23 XoM 23),(R (R Xwy u78 78) u120 120),(R u23 XoM 23),(R u23 XoM 23)⟩,⟨XoN,(zp false [30,39] [40] 1 0 (by decide)),XoN,XoN⟩,⟨(R XoO u120 120),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R XoO u120 120),(R XoO u120 120)⟩⟩,⟨⟨XiT,(R (R XvZ u96 96) u120 120),XiT,XiT⟩,⟨(R XbZ u94 94),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R XbZ u94 94),(R XbZ u94 94)⟩,⟨XhW,(R (zp false [3,23,54] [] 0 0 (by decide)) u24 24),XhW,XhW⟩,⟨(R u128 (R u127 XoP 127) 128),(zp false [17,51,53] [] 0 0 (by decide)),(R u128 (R u127 XoP 127) 128),(R u128 (R u127 XoP 127) 128)⟩⟩,⟨⟨XbI,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),XbI,XbI⟩,⟨(R XhD u94 94),(R XwW u96 96),(R XhD u94 94),(R XhD u94 94)⟩,⟨Xgg,(R (zp false [5,23,57] [] 0 0 (by decide)) u24 24),Xgg,Xgg⟩,⟨XoQ,(R (zp false [23,27,57] [] 0 0 (by decide)) u24 24),XoQ,XoQ⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 24 2 (by decide)),(R (zp false [23,30,54] [] 0 0 (by decide)) u24 24),bk1.1.1.1.2.2.1⟩,⟨XcB,(zp true [11,14,25] [] 0 0 (by decide)),XcB,XcB⟩,⟨(R u30 XoR 30),(R (R XyI u96 96) u126 126),(R u30 XoR 30),(R u30 XoR 30)⟩,⟨Xdq,(zp false [5,33,53] [] 0 0 (by decide)),Xdq,Xdq⟩⟩,⟨⟨XoS,XtE,XoS,XoS⟩,⟨XoT,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),XoT,XoT⟩,⟨Xgj,(R (zp false [9,23] [40] 1 0 (by decide)) u24 24),Xgj,Xgj⟩,⟨XfG,(zp false [9,18,54] [] 0 0 (by decide)),XfG,XfG⟩⟩,⟨⟨Xha,(R (R Xym u78 78) u120 120),Xha,Xha⟩,⟨(R u23 XoU 23),(R (R Xue u84 84) u96 96),(R u23 XoU 23),(R u23 XoU 23)⟩,⟨XgB,(zp false [39,51] [40] 1 0 (by decide)),XgB,XgB⟩,⟨(R u23 XoV 23),(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),(R u23 XoV 23),(R u23 XoV 23)⟩⟩,⟨⟨Xjo,(R (R XtJ u96 96) u126 126),Xjo,Xjo⟩,⟨Xby,(zp true [21,35,41] [] 0 0 (by decide)),Xby,Xby⟩,⟨(R (R XoW u112 112) u120 120),(zp false [3,24,53] [] 0 0 (by decide)),(R (R XoW u112 112) u120 120),(R (R XoW u112 112) u120 120)⟩,⟨XoX,(R (zp false [18,20,23] [] 0 0 (by decide)) u24 24),XoX,XoX⟩⟩⟩,⟨⟨⟨XjU,(zb 31 2 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),XjU⟩,⟨(R XaZ u16 16),(zp true [11,26,35] [] 0 0 (by decide)),(R XaZ u16 16),(R XaZ u16 16)⟩,⟨(R u30 Xhm 30),(zp true [35,37,38] [] 0 0 (by decide)),(R u30 Xhm 30),(R u30 Xhm 30)⟩,⟨Xjk,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Xjk,Xjk⟩⟩,⟨⟨(R XoY u84 84),(R Xxr u78 78),(R XoY u84 84),(R XoY u84 84)⟩,⟨(R XoZ u24 24),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R XoZ u24 24),(R XoZ u24 24)⟩,⟨Xpa,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Xpa,Xpa⟩,⟨Xip,(zp false [9,53,57] [] 0 0 (by decide)),Xip,Xip⟩⟩,⟨⟨(R Xpb u87 87),(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),(R Xpb u87 87),(R Xpb u87 87)⟩,⟨Xcp,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Xcp,Xcp⟩,⟨Xpc,(R XxN u16 16),Xpc,Xpc⟩,⟨Xpd,(R XtA u16 16),Xpd,Xpd⟩⟩,⟨⟨Xpe,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Xpe,Xpe⟩,⟨(R XaE u123 123),(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),(R XaE u123 123),(R XaE u123 123)⟩,⟨XfW,Xtv,XfW,XfW⟩,⟨Xpf,(zp false [18,27,53] [] 0 0 (by decide)),Xpf,Xpf⟩⟩⟩,⟨⟨⟨Xkf,(zb 38 2 (by decide)),(zp false [33,51,57] [] 0 0 (by decide)),Xkf⟩,⟨(R XcD u111 111),(zp true [11,35,41] [] 0 0 (by decide)),(R XcD u111 111),(R XcD u111 111)⟩,⟨(R u23 XgV 23),(zp false [3,5] [40] 1 0 (by decide)),(R u23 XgV 23),(R u23 XgV 23)⟩,⟨XdS,(zp false [6,27,39] [] 0 0 (by decide)),XdS,XdS⟩⟩,⟨⟨Xpg,XuL,Xpg,Xpg⟩,⟨(R u30 Xph 30),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u30 Xph 30),(R u30 Xph 30)⟩,⟨Xpi,(zp false [20,27] [40] 1 0 (by decide)),Xpi,Xpi⟩,⟨Xpj,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),Xpj,Xpj⟩⟩,⟨⟨Xpk,XyK,Xpk,Xpk⟩,⟨Xpl,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Xpl,Xpl⟩,⟨Xpm,(R (zp false [3,17,23] [] 0 0 (by decide)) u24 24),Xpm,Xpm⟩,⟨(R u124 Xgu 124),(R (zp false [17,23,27] [] 0 0 (by decide)) u24 24),(R u124 Xgu 124),(R u124 Xgu 124)⟩⟩,⟨⟨Xbm,(zp true [7,25,26] [] 0 0 (by decide)),Xbm,Xbm⟩,⟨Xpn,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Xpn,Xpn⟩,⟨XdW,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),XdW,XdW⟩,⟨XeX,(R (zp false [20,23,30] [] 0 0 (by decide)) u24 24),XeX,XeX⟩⟩⟩,⟨⟨⟨Xep,XtS,Xep,Xep⟩,⟨Xcx,(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),Xcx,Xcx⟩,⟨Xpo,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),Xpo,Xpo⟩,⟨Xpp,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Xpp,Xpp⟩⟩,⟨⟨Xpq,(R (R Xvj u78 78) u96 96),Xpq,Xpq⟩,⟨Xpr,(R (R Xxt u78 78) u120 120),Xpr,Xpr⟩,⟨XdV,(R (zp false [23,54] [40] 1 0 (by decide)) u24 24),XdV,XdV⟩,⟨Xps,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u24 24),Xps,Xps⟩⟩,⟨⟨Xpt,(R Xyd u126 126),Xpt,Xpt⟩,⟨XaV,(R (R Xwz u84 84) u126 126),XaV,XaV⟩,⟨Xeg,(zp false [3,20,27] [] 0 0 (by decide)),Xeg,Xeg⟩,⟨Xpu,(zp false [17,27,53] [] 0 0 (by decide)),Xpu,Xpu⟩⟩,⟨⟨Xpv,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u112 112) u126 126),Xpv,Xpv⟩,⟨(R u30 Xpw 30),(R (R Xul u96 96) u120 120),(R u30 Xpw 30),(R u30 Xpw 30)⟩,⟨Xio,(zp false [5,20,39] [] 0 0 (by decide)),Xio,Xio⟩,⟨Xpx,(R (zp false [23,24,27] [] 0 0 (by decide)) u24 24),Xpx,Xpx⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 XjI 1),(zb 26 2 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u24 24),(R u1 XjI 1)⟩,⟨XcJ,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),XcJ,XcJ⟩,⟨(R u30 Xfg 30),(R (R XtD u96 96) u120 120),(R u30 Xfg 30),(R u30 Xfg 30)⟩,⟨Xpy,(zp false [5,51,53] [] 0 0 (by decide)),Xpy,Xpy⟩⟩,⟨⟨Xpz,XtW,Xpz,Xpz⟩,⟨(R XbG u84 84),(R XwY u78 78),(R XbG u84 84),(R XbG u84 84)⟩,⟨XcX,XvX,XcX,XcX⟩,⟨Xgd,(R (zp false [9,23,27] [] 0 0 (by decide)) u24 24),Xgd,Xgd⟩⟩,⟨⟨(R u23 Xed 23),(R (R XyG u78 78) u126 126),(R u23 Xed 23),(R u23 Xed 23)⟩,⟨(R (R (R (R XpA u84 84) u87 87) u96 96) u120 120),(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),(R (R (R (R XpA u84 84) u87 87) u96 96) u120 120),(R (R (R (R XpA u84 84) u87 87) u96 96) u120 120)⟩,⟨XpB,(zp false [51,57] [40] 1 0 (by decide)),XpB,XpB⟩,⟨(R (R XhY u87 87) u120 120),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),(R (R XhY u87 87) u120 120),(R (R XhY u87 87) u120 120)⟩⟩,⟨⟨XbC,(R XxQ u120 120),XbC,XbC⟩,⟨XaY,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),XaY,XaY⟩,⟨XpC,(zp false [3,27,51] [] 0 0 (by decide)),XpC,XpC⟩,⟨Xab,(R (zp false [18,23,27] [] 0 0 (by decide)) u24 24),Xab,Xab⟩⟩⟩,⟨⟨⟨XjP,Xae,(zp false [27,30,57] [] 0 0 (by decide)),XjP⟩,⟨XpD,(R Xxm u96 96),XpD,XpD⟩,⟨(R u30 XhK 30),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R u30 XhK 30),(R u30 XhK 30)⟩,⟨XhX,(zp false [6,17,53] [] 0 0 (by decide)),XhX,XhX⟩⟩,⟨⟨XpE,Xwv,XpE,XpE⟩,⟨XpF,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),XpF,XpF⟩,⟨XpG,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),XpG,XpG⟩,⟨XgZ,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),XgZ,XgZ⟩⟩,⟨⟨XpH,(R (R (zp true [19,47] [16] 1 0 (by decide)) u84 84) u112 112),XpH,XpH⟩,⟨XpI,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),XpI,XpI⟩,⟨XpJ,(R Xvv u16 16),XpJ,XpJ⟩,⟨(R XgL u123 123),(zp false [17,18,24] [] 0 0 (by decide)),(R XgL u123 123),(R XgL u123 123)⟩⟩,⟨⟨Xai,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Xai,Xai⟩,⟨(R XaO u123 123),(R (zp true [25,37,61] [] 0 0 (by decide)) u126 126),(R XaO u123 123),(R XaO u123 123)⟩,⟨XpK,(zp false [3,51,57] [] 0 0 (by decide)),XpK,XpK⟩,⟨XpL,(zp false [18,33,53] [] 0 0 (by decide)),XpL,XpL⟩⟩⟩,⟨⟨⟨Xka,Xyk,(zp false [39,51,57] [] 0 0 (by decide)),Xka⟩,⟨(R (R (R Xcc u78 78) u96 96) u112 112),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R (R (R Xcc u78 78) u96 96) u112 112),(R (R (R Xcc u78 78) u96 96) u112 112)⟩,⟨(R u127 XfI 127),(zp false [3,20] [40] 1 0 (by decide)),(R u127 XfI 127),(R u127 XfI 127)⟩,⟨XpM,XxT,XpM,XpM⟩⟩,⟨⟨XpN,(R (R XyS u78 78) u84 84),XpN,XpN⟩,⟨(R u30 XpO 30),(R (R Xvu u78 78) u126 126),(R u30 XpO 30),(R u30 XpO 30)⟩,⟨XpP,(zp false [20,51] [40] 1 0 (by decide)),XpP,XpP⟩,⟨XpQ,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),XpQ,XpQ⟩⟩,⟨⟨XpR,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),XpR,XpR⟩,⟨(R u30 XcG 30),(R (R XyU u84 84) u96 96),(R u30 XcG 30),(R u30 XcG 30)⟩,⟨(R XjA u111 111),(zp false [3,17,51] [] 0 0 (by decide)),(R XjA u111 111),(R XjA u111 111)⟩,⟨(R XpS u126 126),(R (zp false [17,23,51] [] 0 0 (by decide)) u24 24),(R XpS u126 126),(R XpS u126 126)⟩⟩,⟨⟨XpT,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),XpT,XpT⟩,⟨Xgn,(R (R Xvm u96 96) u126 126),Xgn,Xgn⟩,⟨XpU,(R Xwi u16 16),XpU,XpU⟩,⟨XdK,(R (zp false [20,23,53] [] 0 0 (by decide)) u24 24),XdK,XdK⟩⟩⟩,⟨⟨⟨XfY,Xum,XfY,XfY⟩,⟨XpV,(R (R Xvp u78 78) u84 84),XpV,XpV⟩,⟨Xhb,(zp false [5,24] [40] 1 0 (by decide)),Xhb,Xhb⟩,⟨XpW,(R (zp false [9,17,23] [] 0 0 (by decide)) u24 24),XpW,XpW⟩⟩,⟨⟨XpX,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),XpX,XpX⟩,⟨(R XaD u94 94),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),(R XaD u94 94),(R XaD u94 94)⟩,⟨XpY,(zp false [24,33] [40] 1 0 (by decide)),XpY,XpY⟩,⟨XgJ,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u24 24),XgJ,XgJ⟩⟩,⟨⟨Xiy,(R Xxb u96 96),Xiy,Xiy⟩,⟨Xat,(R (zp true [21,25,61] [] 0 0 (by decide)) u126 126),Xat,Xat⟩,⟨XpZ,(R (zp false [3,23,24] [] 0 0 (by decide)) u24 24),XpZ,XpZ⟩,⟨Xdi,(zp false [17,30,57] [] 0 0 (by decide)),Xdi,Xdi⟩⟩,⟨⟨Xqa,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Xqa,Xqa⟩,⟨Xqb,(zp true [28,37,38] [] 0 0 (by decide)),Xqb,Xqb⟩,⟨XiJ,(R (zp false [5,23,27] [] 0 0 (by decide)) u24 24),XiJ,XiJ⟩,⟨Xqc,(R (zp false [23,24,54] [] 0 0 (by decide)) u24 24),Xqc,Xqc⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,XuP,(R (zp false [23,39,53] [] 0 0 (by decide)) u24 24),bk65.1.1.1.1.1⟩,⟨XcT,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u84 84) u112 112),XcT,XcT⟩,⟨(R u30 Xqd 30),(R (R XxJ u96 96) u120 120),(R u30 Xqd 30),(R u30 Xqd 30)⟩,⟨(R (R u109 XdM 109) u111 111),(zp false [5,53,57] [] 0 0 (by decide)),(R (R u109 XdM 109) u111 111),(R (R u109 XdM 109) u111 111)⟩⟩,⟨⟨XdY,Xuq,XdY,XdY⟩,⟨Xqe,(R (R Xys u78 78) u120 120),Xqe,Xqe⟩,⟨Xdu,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Xdu,Xdu⟩,⟨Xqf,(zp false [9,24,27] [] 0 0 (by decide)),Xqf,Xqf⟩⟩,⟨⟨Xjh,XxH,Xjh,Xjh⟩,⟨(R (R (R Xqg u84 84) u96 96) u120 120),(zp true [14,26,28] [] 0 0 (by decide)),(R (R (R Xqg u84 84) u96 96) u120 120),(R (R (R Xqg u84 84) u96 96) u120 120)⟩,⟨Xqh,Xvc,Xqh,Xqh⟩,⟨Xqi,(R XvP u16 16),Xqi,Xqi⟩⟩,⟨⟨XbL,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),XbL,XbL⟩,⟨Xav,(R (zp true [25,26,61] [] 0 0 (by decide)) u126 126),Xav,Xav⟩,⟨(R u109 XiA 109),(zp false [3,30,33] [] 0 0 (by decide)),(R u109 XiA 109),(R u109 XiA 109)⟩,⟨Xaa,(R (zp false [18,23,53] [] 0 0 (by decide)) u24 24),Xaa,Xaa⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 4 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Xqj,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Xqj,Xqj⟩,⟨(R u23 Xqk 23),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u23 Xqk 23),(R u23 Xqk 23)⟩,⟨(R u45 XeJ 45),(zp false [6,20,51] [] 0 0 (by decide)),(R u45 XeJ 45),(R u45 XeJ 45)⟩⟩,⟨⟨Xql,(R XwO u126 126),Xql,Xql⟩,⟨(R Xci u87 87),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R Xci u87 87),(R Xci u87 87)⟩,⟨Xqm,(R (zp false [17,23] [40] 1 0 (by decide)) u24 24),Xqm,Xqm⟩,⟨(R Xec u60 60),(R XvA u16 16),(R Xec u60 60),(R Xec u60 60)⟩⟩,⟨⟨(R (R Xqn u16 16) u24 24),(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),(R (R Xqn u16 16) u24 24),(R (R Xqn u16 16) u24 24)⟩,⟨Xcy,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Xcy,Xcy⟩,⟨Xqo,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),Xqo,Xqo⟩,⟨Xhh,(zp false [17,18,53] [] 0 0 (by decide)),Xhh,Xhh⟩⟩,⟨⟨XbF,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u78 78) u126 126),XbF,XbF⟩,⟨Xcl,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u112 112) u126 126),Xcl,Xcl⟩,⟨XeN,(zp false [5,6,51] [] 0 0 (by decide)),XeN,XeN⟩,⟨Xqp,(zp false [18,39,57] [] 0 0 (by decide)),Xqp,Xqp⟩⟩⟩,⟨⟨⟨XjV,XvO,(zp false [51,53,57] [] 0 0 (by decide)),XjV⟩,⟨(R u49 Xqq 49),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R u49 Xqq 49),(R u49 Xqq 49)⟩,⟨(R (R (R Xqr u16 16) u24 24) u64 64),(zp false [3,33] [40] 1 0 (by decide)),(R (R (R Xqr u16 16) u24 24) u64 64),(R (R (R Xqr u16 16) u24 24) u64 64)⟩,⟨Xqs,(zp false [6,53,54] [] 0 0 (by decide)),Xqs,Xqs⟩⟩,⟨⟨Xqt,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Xqt,Xqt⟩,⟨Xqu,(R (R Xut u78 78) u96 96),Xqu,Xqu⟩,⟨Xih,(R (zp false [23,24] [40] 1 0 (by decide)) u24 24),Xih,Xih⟩,⟨Xqv,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),Xqv,Xqv⟩⟩,⟨⟨Xqw,(R Xva u96 96),Xqw,Xqw⟩,⟨(R u30 Xbv 30),(R (R (zp true [19,31,38] [] 0 0 (by decide)) u84 84) u96 96),(R u30 Xbv 30),(R u30 Xbv 30)⟩,⟨(R Xqx u111 111),(R (zp false [3,18,23] [] 0 0 (by decide)) u24 24),(R Xqx u111 111),(R Xqx u111 111)⟩,⟨(R u124 Xqy 124),(zp false [17,24,27] [] 0 0 (by decide)),(R u124 Xqy 124),(R u124 Xqy 124)⟩⟩,⟨⟨Xqz,(R XtQ u96 96),Xqz,Xqz⟩,⟨(R (R XqA u84 84) u96 96),(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),(R (R XqA u84 84) u96 96),(R (R XqA u84 84) u96 96)⟩,⟨XqB,(zp false [5,17,51] [] 0 0 (by decide)),XqB,XqB⟩,⟨Xhc,(zp false [20,33,51] [] 0 0 (by decide)),Xhc,Xhc⟩⟩⟩,⟨⟨⟨XeP,Xyq,XeP,XeP⟩,⟨(R XqC u84 84),(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),(R XqC u84 84),(R XqC u84 84)⟩,⟨XfN,(zp false [5,53] [40] 1 0 (by decide)),XfN,XfN⟩,⟨XdB,(zp false [9,17,51] [] 0 0 (by decide)),XdB,XdB⟩⟩,⟨⟨(R XqD u78 78),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R XqD u78 78),(R XqD u78 78)⟩,⟨(R u23 XqE 23),(R (R Xvf u78 78) u120 120),(R u23 XqE 23),(R u23 XqE 23)⟩,⟨Xgb,(zp false [27,39] [40] 1 0 (by decide)),Xgb,Xgb⟩,⟨Xhf,(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),Xhf,Xhf⟩⟩,⟨⟨XqF,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),XqF,XqF⟩,⟨XaB,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),XaB,XaB⟩,⟨XeC,(R (zp false [3,23,39] [] 0 0 (by decide)) u24 24),XeC,XeC⟩,⟨(R u30 XdE 30),(zp false [17,39,53] [] 0 0 (by decide)),(R u30 XdE 30),(R u30 XdE 30)⟩⟩,⟨⟨Xal,(R (R Xyo u78 78) u96 96),Xal,Xal⟩,⟨XqG,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),XqG,XqG⟩,⟨Xjf,(R (zp false [5,23,51] [] 0 0 (by decide)) u24 24),Xjf,Xjf⟩,⟨XqH,(R (zp false [23,27,39] [] 0 0 (by decide)) u24 24),XqH,XqH⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 30 3 (by decide)),(R (zp false [23,51,54] [] 0 0 (by decide)) u24 24),bk65.1.1.1.2.2.2⟩,⟨(R XaP u16 16),(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),(R XaP u16 16),(R XaP u16 16)⟩,⟨(R u30 XqI 30),(R (R XwI u96 96) u126 126),(R u30 XqI 30),(R u30 XqI 30)⟩,⟨XiP,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u24 24),XiP,XiP⟩⟩,⟨⟨Xjd,Xyu,Xjd,Xjd⟩,⟨XqJ,(R (R XvW u78 78) u96 96),XqJ,XqJ⟩,⟨Xiz,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Xiz,Xiz⟩,⟨XqK,(zp false [9,39,53] [] 0 0 (by decide)),XqK,XqK⟩⟩,⟨⟨(R XqL u87 87),XwG,(R XqL u87 87),(R XqL u87 87)⟩,⟨Xah,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Xah,Xah⟩,⟨XdF,(R (zp false [3,6,23] [] 0 0 (by decide)) u24 24),XdF,XdF⟩,⟨(R (R XqM u24 24) u64 64),(R XyF u16 16),(R (R XqM u24 24) u64 64),(R (R XqM u24 24) u64 64)⟩⟩,⟨⟨XbV,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),XbV,XbV⟩,⟨XqN,(R Xuw u126 126),XqN,XqN⟩,⟨XqO,(zp false [3,33,53] [] 0 0 (by decide)),XqO,XqO⟩,⟨Xae,(zp false [18,24,53] [] 0 0 (by decide)),Xae,Xae⟩⟩⟩,⟨⟨⟨XjR,(zb 35 4 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),XjR⟩,⟨(R Xcv u111 111),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R Xcv u111 111),(R Xcv u111 111)⟩,⟨(R u23 Xil 23),(R (R (zp true [41,55,61] [] 0 0 (by decide)) u120 120) u126 126),(R u23 Xil 23),(R u23 Xil 23)⟩,⟨(R (R Xff u16 16) u64 64),(R (zp false [6,23,39] [] 0 0 (by decide)) u24 24),(R (R Xff u16 16) u64 64),(R (R Xff u16 16) u64 64)⟩⟩,⟨⟨XqP,XvM,XqP,XqP⟩,⟨(R Xam u87 87),(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u126 126),(R Xam u87 87),(R Xam u87 87)⟩,⟨XqQ,(zp false [18,33] [40] 1 0 (by decide)),XqQ,XqQ⟩,⟨(R u124 XqR 124),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u124 XqR 124),(R u124 XqR 124)⟩⟩,⟨⟨XqS,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),XqS,XqS⟩,⟨Xbl,(R (R Xyi u84 84) u96 96),Xbl,Xbl⟩,⟨Xhu,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Xhu,Xhu⟩,⟨(R XhE u60 60),(zp false [17,20,39] [] 0 0 (by decide)),(R XhE u60 60),(R XhE u60 60)⟩⟩,⟨⟨XbP,(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),XbP,XbP⟩,⟨XqT,(R (zp true [26,28,47] [] 0 0 (by decide)) u112 112),XqT,XqT⟩,⟨Xfi,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Xfi,Xfi⟩,⟨XqU,(zp false [18,53,57] [] 0 0 (by decide)),XqU,XqU⟩⟩⟩,⟨⟨⟨XqV,Xaa,XqV,XqV⟩,⟨(R u113 Xaq 113),(R Xwp u78 78),(R u113 Xaq 113),(R u113 Xaq 113)⟩,⟨(R u113 Xdn 113),(zp false [3,51] [40] 1 0 (by decide)),(R u113 Xdn 113),(R u113 Xdn 113)⟩,⟨XqW,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u24 24),XqW,XqW⟩⟩,⟨⟨XqX,(R Xwj u78 78),XqX,XqX⟩,⟨XqY,(R Xyx u78 78),XqY,XqY⟩,⟨Xfh,(R (zp false [23,39] [40] 1 0 (by decide)) u24 24),Xfh,Xfh⟩,⟨XqZ,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),XqZ,XqZ⟩⟩,⟨⟨Xra,(R Xvt u120 120),Xra,Xra⟩,⟨(R u30 Xrb 30),(R (R (R Xvg u84 84) u96 96) u126 126),(R u30 Xrb 30),(R u30 Xrb 30)⟩,⟨Xft,(zp false [3,18,51] [] 0 0 (by decide)),Xft,Xft⟩,⟨(R u124 Xrc 124),(zp false [17,24,57] [] 0 0 (by decide)),(R u124 Xrc 124),(R u124 Xrc 124)⟩⟩,⟨⟨Xrd,(R (R Xuk u96 96) u126 126),Xrd,Xrd⟩,⟨(R u30 XdN 30),(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),(R u30 XdN 30),(R u30 XdN 30)⟩,⟨Xdk,(zp false [5,18,51] [] 0 0 (by decide)),Xdk,Xdk⟩,⟨Xef,(zp false [20,39,54] [] 0 0 (by decide)),Xef,Xef⟩⟩⟩,⟨⟨⟨Xik,(zb 53 5 (by decide)),Xik,Xik⟩,⟨Xre,(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84) u112 112),Xre,Xre⟩,⟨Xrf,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Xrf,Xrf⟩,⟨XiF,(zp false [9,18,27] [] 0 0 (by decide)),XiF,XiF⟩⟩,⟨⟨(R Xrg u78 78),(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),(R Xrg u78 78),(R Xrg u78 78)⟩,⟨(R u23 Xrh 23),(R (R (zp true [13,41,61] [] 0 0 (by decide)) u78 78) u126 126),(R u23 Xrh 23),(R u23 Xrh 23)⟩,⟨Xri,XtH,Xri,Xri⟩,⟨(R (R Xei u120 120) u126 126),(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),(R (R Xei u120 120) u126 126),(R (R Xei u120 120) u126 126)⟩⟩,⟨⟨Xel,(R (R Xxs u96 96) u120 120),Xel,Xel⟩,⟨(R Xrj u94 94),(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),(R Xrj u94 94),(R Xrj u94 94)⟩,⟨Xrk,(R (zp false [3,23,57] [] 0 0 (by decide)) u24 24),Xrk,Xrk⟩,⟨(R u128 (R u127 Xrl 127) 128),(zp false [17,51,54] [] 0 0 (by decide)),(R u128 (R u127 Xrl 127) 128),(R u128 (R u127 Xrl 127) 128)⟩⟩,⟨⟨Xct,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Xct,Xct⟩,⟨(R Xjm u94 94),(R Xyp u96 96),(R Xjm u94 94),(R Xjm u94 94)⟩,⟨Xrm,(zp false [5,24,51] [] 0 0 (by decide)),Xrm,Xrm⟩,⟨Xrn,(R (zp false [23,30,33] [] 0 0 (by decide)) u24 24),Xrn,Xrn⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 24 3 (by decide)),(R (zp false [23,30,57] [] 0 0 (by decide)) u24 24),bk1.1.1.2.1.2.1⟩,⟨XaC,(zp true [11,14,28] [] 0 0 (by decide)),XaC,XaC⟩,⟨(R u30 Xgt 30),(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),(R u30 Xgt 30),(R u30 Xgt 30)⟩,⟨XeZ,(zp false [5,39,51] [] 0 0 (by decide)),XeZ,XeZ⟩⟩,⟨⟨Xro,XuZ,Xro,Xro⟩,⟨(R (R XcO u84 84) u87 87),(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),(R (R XcO u84 84) u87 87),(R (R XcO u84 84) u87 87)⟩,⟨Xrp,(zp false [9,24] [40] 1 0 (by decide)),Xrp,Xrp⟩,⟨Xhq,(R (zp false [9,20,23] [] 0 0 (by decide)) u24 24),Xhq,Xhq⟩⟩,⟨⟨(R u23 XiL 23),(R (R Xuz u78 78) u120 120),(R u23 XiL 23),(R u23 XiL 23)⟩,⟨(R (R u23 Xrq 23) u24 24),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u84 84) u126 126),(R (R u23 Xrq 23) u24 24),(R (R u23 Xrq 23) u24 24)⟩,⟨Xrr,(zp false [39,53] [40] 1 0 (by decide)),Xrr,Xrr⟩,⟨(R u23 Xjl 23),(R Xuy u16 16),(R u23 Xjl 23),(R u23 Xjl 23)⟩⟩,⟨⟨Xdc,Xve,Xdc,Xdc⟩,⟨Xcj,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Xcj,Xcj⟩,⟨(R (R Xgr u112 112) u120 120),(zp false [3,27,30] [] 0 0 (by decide)),(R (R Xgr u112 112) u120 120),(R (R Xgr u112 112) u120 120)⟩,⟨Xac,(zp false [18,20,51] [] 0 0 (by decide)),Xac,Xac⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 31 3 (by decide)),(zp false [24,33,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R XbK u16 16),(zp true [11,26,37] [] 0 0 (by decide)),(R XbK u16 16),(R XbK u16 16)⟩,⟨(R u30 XiY 30),(zp true [35,37,41] [] 0 0 (by decide)),(R u30 XiY 30),(R u30 XiY 30)⟩,⟨XeD,(R XwB u16 16),XeD,XeD⟩⟩,⟨⟨(R Xrs u84 84),XyN,(R Xrs u84 84),(R Xrs u84 84)⟩,⟨(R Xrt u24 24),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R Xrt u24 24),(R Xrt u24 24)⟩,⟨Xhj,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),Xhj,Xhj⟩,⟨XdH,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),XdH,XdH⟩⟩,⟨⟨(R Xru u87 87),(R (R XwX u84 84) u96 96),(R Xru u87 87),(R Xru u87 87)⟩,⟨Xar,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Xar,Xar⟩,⟨Xrv,(R (zp false [3,9,23] [] 0 0 (by decide)) u24 24),Xrv,Xrv⟩,⟨Xrw,(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),Xrw,Xrw⟩⟩,⟨⟨(R Xrx u78 78),(R (R Xxg u78 78) u96 96),(R Xrx u78 78),(R Xrx u78 78)⟩,⟨(R Xbr u123 123),(R (R (zp true [25,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R Xbr u123 123),(R Xbr u123 123)⟩,⟨Xry,XuQ,Xry,Xry⟩,⟨Xrz,(zp false [18,27,54] [] 0 0 (by decide)),Xrz,Xrz⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,Xvz,(zp false [33,53,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨XaF,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),XaF,XaF⟩,⟨(R XrA u63 63),(zp false [3,9] [40] 1 0 (by decide)),(R XrA u63 63),(R XrA u63 63)⟩,⟨XfB,(zp false [6,33,39] [] 0 0 (by decide)),XfB,XfB⟩⟩,⟨⟨XrB,(R Xwd u120 120),XrB,XrB⟩,⟨(R u30 XrC 30),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u30 XrC 30),(R u30 XrC 30)⟩,⟨XrD,(zp false [20,30] [40] 1 0 (by decide)),XrD,XrD⟩,⟨XrE,(R Xyl u16 16),XrE,XrE⟩⟩,⟨⟨XrF,XtF,XrF,XrF⟩,⟨XrG,(R (R Xxz u84 84) u96 96),XrG,XrG⟩,⟨Xgf,(zp false [3,17,24] [] 0 0 (by decide)),Xgf,Xgf⟩,⟨(R u124 Xig 124),(R (zp false [17,23,30] [] 0 0 (by decide)) u24 24),(R u124 Xig 124),(R u124 Xig 124)⟩⟩,⟨⟨XbY,(R Xty u96 96),XbY,XbY⟩,⟨(R XeF u60 60),(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),(R XeF u60 60),(R XeF u60 60)⟩,⟨XfF,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),XfF,XfF⟩,⟨XgG,(R (zp false [20,23,33] [] 0 0 (by decide)) u24 24),XgG,XgG⟩⟩⟩,⟨⟨⟨XrH,Xvn,XrH,XrH⟩,⟨Xay,(R (R XxI u78 78) u120 120),Xay,Xay⟩,⟨XrI,(zp false [5,18] [40] 1 0 (by decide)),XrI,XrI⟩,⟨XrJ,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),XrJ,XrJ⟩⟩,⟨⟨XrK,(R (R (zp true [13,31] [32] 0 0 (by decide)) u78 78) u96 96),XrK,XrK⟩,⟨(R XrL u94 94),(R (R XyP u78 78) u126 126),(R XrL u94 94),(R XrL u94 94)⟩,⟨XrM,(R (zp false [23,57] [40] 1 0 (by decide)) u24 24),XrM,XrM⟩,⟨Xfa,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u24 24),Xfa,Xfa⟩⟩,⟨⟨XrN,(R Xus u96 96),XrN,XrN⟩,⟨XbH,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112) u126 126),XbH,XbH⟩,⟨XfP,(zp false [3,20,33] [] 0 0 (by decide)),XfP,XfP⟩,⟨(R u127 Xga 127),(zp false [17,27,54] [] 0 0 (by decide)),(R u127 Xga 127),(R u127 Xga 127)⟩⟩,⟨⟨XrO,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u120 120) u126 126),XrO,XrO⟩,⟨(R u30 XrP 30),(R (R XvE u96 96) u126 126),(R u30 XrP 30),(R u30 XrP 30)⟩,⟨XdG,(zp false [5,20,51] [] 0 0 (by decide)),XdG,XdG⟩,⟨XrQ,(R (zp false [23,24,39] [] 0 0 (by decide)) u24 24),XrQ,XrQ⟩⟩⟩⟩,⟨⟨⟨⟨XjQ,Xxu,(R (zp false [23,33,54] [] 0 0 (by decide)) u24 24),XjQ⟩,⟨XaN,(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),XaN,XaN⟩,⟨(R u30 XrR 30),(R (R XuY u96 96) u126 126),(R u30 XrR 30),(R u30 XrR 30)⟩,⟨XrS,(zp false [5,51,54] [] 0 0 (by decide)),XrS,XrS⟩⟩,⟨⟨XrT,Xvr,XrT,XrT⟩,⟨(R Xcr u87 87),(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),(R Xcr u87 87),(R Xcr u87 87)⟩,⟨XeH,(zp false [9,53] [40] 1 0 (by decide)),XeH,XeH⟩,⟨XrU,(R (zp false [9,23,39] [] 0 0 (by decide)) u24 24),XrU,XrU⟩⟩,⟨⟨XfM,(R XtB u84 84),XfM,XfM⟩,⟨(R (R (R XrV u84 84) u87 87) u120 120),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R (R (R XrV u84 84) u87 87) u120 120),(R (R (R XrV u84 84) u87 87) u120 120)⟩,⟨XrW,(zp false [53,57] [40] 1 0 (by decide)),XrW,XrW⟩,⟨XrX,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),XrX,XrX⟩⟩,⟨⟨Xcn,(R Xud u126 126),Xcn,Xcn⟩,⟨XrY,(R (R XwR u120 120) u126 126),XrY,XrY⟩,⟨(R u45 Xdv 45),(zp false [3,27,53] [] 0 0 (by decide)),(R u45 Xdv 45),(R u45 Xdv 45)⟩,⟨Xht,(R (zp false [18,23,30] [] 0 0 (by decide)) u24 24),Xht,Xht⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 0 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨XrZ,(zp true [11,28,35] [] 0 0 (by decide)),XrZ,XrZ⟩,⟨(R u30 Xjt 30),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u30 Xjt 30),(R u30 Xjt 30)⟩,⟨(R (R (R Xsa u78 78) u112 112) u126 126),(R (zp false [6,18,23] [] 0 0 (by decide)) u24 24),(R (R (R Xsa u78 78) u112 112) u126 126),(R (R (R Xsa u78 78) u112 112) u126 126)⟩⟩,⟨⟨Xsb,(R XxO u96 96),Xsb,Xsb⟩,⟨XaL,(R (R Xvb u78 78) u96 96),XaL,XaL⟩,⟨Xem,(R XyM u16 16),Xem,Xem⟩,⟨Xsc,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),Xsc,Xsc⟩⟩,⟨⟨Xsd,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),Xsd,Xsd⟩,⟨XbO,(zp true [14,35,37] [] 0 0 (by decide)),XbO,XbO⟩,⟨XgX,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),XgX,XgX⟩,⟨Xix,(zp false [17,18,27] [] 0 0 (by decide)),Xix,Xix⟩⟩,⟨⟨XaT,(R XuN u78 78),XaT,XaT⟩,⟨XbA,(R (zp true [25,38,61] [] 0 0 (by decide)) u126 126),XbA,XbA⟩,⟨XhH,(zp false [3,53,54] [] 0 0 (by decide)),XhH,XhH⟩,⟨Xse,(zp false [18,39,51] [] 0 0 (by decide)),Xse,Xse⟩⟩⟩,⟨⟨⟨Xkh,(zb 41 2 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Xkh⟩,⟨(R (R (R XcL u78 78) u96 96) u112 112),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u120 120) u126 126),(R (R (R XcL u78 78) u96 96) u112 112),(R (R (R XcL u78 78) u96 96) u112 112)⟩,⟨(R u127 Xhs 127),(R (zp false [3,23] [40] 1 0 (by decide)) u24 24),(R u127 Xhs 127),(R u127 Xhs 127)⟩,⟨XiW,Xuh,XiW,XiW⟩⟩,⟨⟨Xsf,(R (R Xtw u78 78) u84 84),Xsf,Xsf⟩,⟨Xsg,(R (R XwM u78 78) u96 96),Xsg,Xsg⟩,⟨XeM,(zp false [20,53] [40] 1 0 (by decide)),XeM,XeM⟩,⟨Xsh,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),Xsh,Xsh⟩⟩,⟨⟨Xsi,(R (zp true [26,61] [32] 0 0 (by decide)) u126 126),Xsi,Xsi⟩,⟨Xsj,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u84 84) u126 126),Xsj,Xsj⟩,⟨(R Xdp u111 111),(zp false [3,17,53] [] 0 0 (by decide)),(R Xdp u111 111),(R Xdp u111 111)⟩,⟨(R u128 (R u124 XgQ 124) 128),(R (zp false [17,23,53] [] 0 0 (by decide)) u24 24),(R u128 (R u124 XgQ 124) 128),(R u128 (R u124 XgQ 124) 128)⟩⟩,⟨⟨(R Xsk u16 16),(R Xwl u96 96),(R Xsk u16 16),(R Xsk u16 16)⟩,⟨(R u124 XhZ 124),(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),(R u124 XhZ 124),(R u124 XhZ 124)⟩,⟨Xet,(zp false [5,17,20] [] 0 0 (by decide)),Xet,Xet⟩,⟨Xsl,(R (zp false [20,23,54] [] 0 0 (by decide)) u24 24),Xsl,Xsl⟩⟩⟩,⟨⟨⟨XhJ,(zb 48 3 (by decide)),XhJ,XhJ⟩,⟨Xbk,(R (R XwH u78 78) u84 84),Xbk,Xbk⟩,⟨XiM,(zp false [5,27] [40] 1 0 (by decide)),XiM,XiM⟩,⟨Xsm,(zp false [9,17,24] [] 0 0 (by decide)),Xsm,Xsm⟩⟩,⟨⟨XgE,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),XgE,XgE⟩,⟨(R Xsn u94 94),(R (R XtK u78 78) u120 120),(R Xsn u94 94),(R Xsn u94 94)⟩,⟨Xho,(zp false [24,53] [40] 1 0 (by decide)),Xho,Xho⟩,⟨Xso,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u24 24),Xso,Xso⟩⟩,⟨⟨Xsp,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),Xsp,Xsp⟩,⟨Xbe,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Xbe,Xbe⟩,⟨Xjj,(R (zp false [3,23,27] [] 0 0 (by decide)) u24 24),Xjj,Xjj⟩,⟨XeR,(zp false [17,33,51] [] 0 0 (by decide)),XeR,XeR⟩⟩,⟨⟨Xsq,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Xsq,Xsq⟩,⟨Xsr,(R (zp true [28,37,55] [] 0 0 (by decide)) u120 120),Xsr,Xsr⟩,⟨(R u124 Xeb 124),(R (zp false [5,23,30] [] 0 0 (by decide)) u24 24),(R u124 Xeb 124),(R u124 Xeb 124)⟩,⟨Xss,(R (zp false [23,24,57] [] 0 0 (by decide)) u24 24),Xss,Xss⟩⟩⟩⟩,⟨⟨⟨⟨XjK,Xwh,(R (zp false [23,39,54] [] 0 0 (by decide)) u24 24),XjK⟩,⟨(R Xst u78 78),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u84 84) u126 126),(R Xst u78 78),(R Xst u78 78)⟩,⟨(R u30 XiB 30),(R (R XtV u96 96) u126 126),(R u30 XiB 30),(R u30 XiB 30)⟩,⟨Xsu,(R XtN u16 16),Xsu,Xsu⟩⟩,⟨⟨XfH,Xac,XfH,XfH⟩,⟨Xsv,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u78 78) u126 126),Xsv,Xsv⟩,⟨Xfd,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Xfd,Xfd⟩,⟨Xsw,(zp false [9,24,57] [] 0 0 (by decide)),Xsw,Xsw⟩⟩,⟨⟨XeA,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),XeA,XeA⟩,⟨Xcd,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Xcd,Xcd⟩,⟨Xsx,(zp false [3,5,51] [] 0 0 (by decide)),Xsx,Xsx⟩,⟨(R Xgo u64 64),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R Xgo u64 64),(R Xgo u64 64)⟩⟩,⟨⟨Xcw,(zp true [7,11,41] [] 0 0 (by decide)),Xcw,Xcw⟩,⟨Xbh,(R Xyj u96 96),Xbh,Xbh⟩,⟨(R u109 XdR 109),XuK,(R u109 XdR 109),(R u109 XdR 109)⟩,⟨Xsy,(R (zp false [18,23,54] [] 0 0 (by decide)) u24 24),Xsy,Xsy⟩⟩⟩,⟨⟨⟨Xkd,(zb 33 5 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Xkd⟩,⟨Xsz,(R XyH u96 96),Xsz,Xsz⟩,⟨XeQ,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u120 120) u126 126),XeQ,XeQ⟩,⟨(R Xgs u64 64),(zp false [6,20,54] [] 0 0 (by decide)),(R Xgs u64 64),(R Xgs u64 64)⟩⟩,⟨⟨XsA,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),XsA,XsA⟩,⟨(R XsB u87 87),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R XsB u87 87),(R XsB u87 87)⟩,⟨XsC,(zp false [17,24] [40] 1 0 (by decide)),XsC,XsC⟩,⟨XsD,(R XwT u16 16),XsD,XsD⟩⟩,⟨⟨(R (R XsE u16 16) u24 24),(R (zp true [25,31] [32] 0 1 (by decide)) u96 96),(R (R XsE u16 16) u24 24),(R (R XsE u16 16) u24 24)⟩,⟨XsF,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u112 112) u126 126),XsF,XsF⟩,⟨Xea,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Xea,Xea⟩,⟨(R XiS u60 60),(zp false [17,18,54] [] 0 0 (by decide)),(R XiS u60 60),(R XiS u60 60)⟩⟩,⟨⟨Xcq,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Xcq,Xcq⟩,⟨XsG,(R (R XuU u120 120) u126 126),XsG,XsG⟩,⟨Xgw,(R (zp false [5,9,23] [] 0 0 (by decide)) u24 24),Xgw,Xgw⟩,⟨XsH,(zp false [18,51,53] [] 0 0 (by decide)),XsH,XsH⟩⟩⟩,⟨⟨⟨Xkc,Xxj,(zp false [53,54,57] [] 0 0 (by decide)),Xkc⟩,⟨(R u49 XsI 49),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R u49 XsI 49),(R u49 XsI 49)⟩,⟨(R u49 XhQ 49),XwZ,(R u49 XhQ 49),(R u49 XhQ 49)⟩,⟨XhI,(zp false [6,53,57] [] 0 0 (by decide)),XhI,XhI⟩⟩,⟨⟨XsJ,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),XsJ,XsJ⟩,⟨XsK,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96) u112 112),XsK,XsK⟩,⟨XsL,(R (zp false [23,27] [40] 1 0 (by decide)) u24 24),XsL,XsL⟩,⟨XjC,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),XjC,XjC⟩⟩,⟨⟨XsM,(R Xws u96 96),XsM,XsM⟩,⟨(R u30 Xcg 30),(R (R Xwg u84 84) u96 96),(R u30 Xcg 30),(R u30 Xcg 30)⟩,⟨Xit,(zp false [3,18,24] [] 0 0 (by decide)),Xit,Xit⟩,⟨(R u128 (R u124 XdU 124) 128),(zp false [17,24,39] [] 0 0 (by decide)),(R u128 (R u124 XdU 124) 128),(R u128 (R u124 XdU 124) 128)⟩⟩,⟨⟨(R XcQ u16 16),(R Xvl u96 96),(R XcQ u16 16),(R XcQ u16 16)⟩,⟨Xfb,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),Xfb,Xfb⟩,⟨XhN,XxB,XhN,XhN⟩,⟨XsN,(zp false [20,33,53] [] 0 0 (by decide)),XsN,XsN⟩⟩⟩,⟨⟨⟨XsO,XuD,XsO,XsO⟩,⟨(R XcF u84 84),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),(R XcF u84 84),(R XcF u84 84)⟩,⟨XsP,(zp false [5,57] [40] 1 0 (by decide)),XsP,XsP⟩,⟨XsQ,(zp false [9,17,53] [] 0 0 (by decide)),XsQ,XsQ⟩⟩,⟨⟨(R XsR u78 78),(R (zp true [13,41] [32] 0 0 (by decide)) u78 78),(R XsR u78 78),(R XsR u78 78)⟩,⟨(R u23 XsS 23),(R (R (zp true [13,38,61] [] 0 0 (by decide)) u78 78) u126 126),(R u23 XsS 23),(R u23 XsS 23)⟩,⟨XhM,(zp false [27,53] [40] 1 0 (by decide)),XhM,XhM⟩,⟨(R (R XiQ u120 120) u126 126),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R (R XiQ u120 120) u126 126),(R (R XiQ u120 120) u126 126)⟩⟩,⟨⟨XsT,(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),XsT,XsT⟩,⟨(R XsU u94 94),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R XsU u94 94),(R XsU u94 94)⟩,⟨Xgk,(R (zp false [3,23,51] [] 0 0 (by decide)) u24 24),Xgk,Xgk⟩,⟨(R u30 XsV 30),(zp false [17,39,54] [] 0 0 (by decide)),(R u30 XsV 30),(R u30 XsV 30)⟩⟩,⟨⟨XsW,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),XsW,XsW⟩,⟨(R Xej u94 94),(R (R (zp true [28,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R Xej u94 94),(R Xej u94 94)⟩,⟨XsX,(R (zp false [5,23,53] [] 0 0 (by decide)) u24 24),XsX,XsX⟩,⟨XsY,(R (zp false [23,27,51] [] 0 0 (by decide)) u24 24),XsY,XsY⟩⟩⟩⟩,⟨⟨⟨⟨Xkg,XjH,(R (zp false [23,51,57] [] 0 0 (by decide)) u24 24),Xkg⟩,⟨XbB,(zp true [11,25,41] [] 0 0 (by decide)),XbB,XbB⟩,⟨(R u30 XfC 30),(R (R (R Xyb u96 96) u112 112) u120 120),(R u30 XfC 30),(R u30 XfC 30)⟩,⟨Xeh,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Xeh,Xeh⟩⟩,⟨⟨(R Xev u84 84),(zb 61 4 (by decide)),(R Xev u84 84),(R Xev u84 84)⟩,⟨Xbn,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Xbn,Xbn⟩,⟨XdQ,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),XdQ,XdQ⟩,⟨XeU,(zp false [9,51,53] [] 0 0 (by decide)),XeU,XeU⟩⟩,⟨⟨XjD,XxZ,XjD,XjD⟩,⟨XaS,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),XaS,XaS⟩,⟨XsZ,(zp false [3,6,27] [] 0 0 (by decide)),XsZ,XsZ⟩,⟨(R (R Xta u24 24) u64 64),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R (R Xta u24 24) u64 64),(R (R Xta u24 24) u64 64)⟩⟩,⟨⟨(R XcE u78 78),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R XcE u78 78),(R XcE u78 78)⟩,⟨XbT,(R XvN u96 96),XbT,XbT⟩,⟨Xhk,(zp false [3,33,57] [] 0 0 (by decide)),Xhk,Xhk⟩,⟨XaK,(zp false [18,27,30] [] 0 0 (by decide)),XaK,XaK⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 36 0 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R Xaw u111 111),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R Xaw u111 111),(R Xaw u111 111)⟩,⟨(R u23 XdD 23),(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u120 120) u126 126),(R u23 XdD 23),(R u23 XdD 23)⟩,⟨(R (R XgO u16 16) u64 64),(R (zp false [6,23,51] [] 0 0 (by decide)) u24 24),(R (R XgO u16 16) u64 64),(R (R XgO u16 16) u64 64)⟩⟩,⟨⟨Xtb,Xxe,Xtb,Xtb⟩,⟨XaX,(R (R XxM u78 78) u96 96),XaX,XaX⟩,⟨Xtc,(zp false [18,53] [40] 1 0 (by decide)),Xtc,Xtc⟩,⟨(R (R Xhw u84 84) u120 120),(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u24 24),(R (R Xhw u84 84) u120 120),(R (R Xhw u84 84) u120 120)⟩⟩,⟨⟨Xtd,(R (zp true [26,31] [32] 0 0 (by decide)) u96 96),Xtd,Xtd⟩,⟨XbX,(R (R Xxh u84 84) u126 126),XbX,XbX⟩,⟨Xje,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Xje,Xje⟩,⟨(R u124 Xjn 124),(zp false [17,20,51] [] 0 0 (by decide)),(R u124 Xjn 124),(R u124 Xjn 124)⟩⟩,⟨⟨Xcz,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u84 84) u126 126),Xcz,Xcz⟩,⟨Xte,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Xte,Xte⟩,⟨XgS,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),XgS,XgS⟩,⟨Xtf,(zp false [18,54,57] [] 0 0 (by decide)),Xtf,Xtf⟩⟩⟩,⟨⟨⟨Xtg,XuV,Xtg,Xtg⟩,⟨(R u113 Xbb 113),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u113 Xbb 113),(R u113 Xbb 113)⟩,⟨(R u113 XeW 113),(zp false [3,53] [40] 1 0 (by decide)),(R u113 XeW 113),(R u113 XeW 113)⟩,⟨XeO,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),XeO,XeO⟩⟩,⟨⟨Xth,(R XxC u78 78),Xth,Xth⟩,⟨Xti,(R XuI u78 78),Xti,Xti⟩,⟨Xtj,(R (zp false [23,51] [40] 0 0 (by decide)) u24 24),Xtj,Xtj⟩,⟨Xtk,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Xtk,Xtk⟩⟩,⟨⟨Xtl,(R (zp true [28,61] [16] 0 0 (by decide)) u126 126),Xtl,Xtl⟩,⟨(R u30 XcP 30),(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),(R u30 XcP 30),(R u30 XcP 30)⟩,⟨Xhd,(zp false [3,18,53] [] 0 0 (by decide)),Xhd,Xhd⟩,⟨(R u124 (R XiZ u123 123) 124),(zp false [17,27,30] [] 0 0 (by decide)),(R u124 (R XiZ u123 123) 124),(R u124 (R XiZ u123 123) 124)⟩⟩,⟨⟨Xtm,(zp true [7,35,41] [] 0 0 (by decide)),Xtm,Xtm⟩,⟨(R u30 Xfw 30),(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),(R u30 Xfw 30),(R u30 Xfw 30)⟩,⟨Xtn,(zp false [5,18,53] [] 0 0 (by decide)),Xtn,Xtn⟩,⟨XfO,(zp false [20,39,57] [] 0 0 (by decide)),XfO,XfO⟩⟩⟩,⟨⟨⟨XdC,Xad,XdC,XdC⟩,⟨Xto,(R (R (R XvH u78 78) u84 84) u120 120),Xto,Xto⟩,⟨XeB,(zp false [9,17] [40] 1 0 (by decide)),XeB,XeB⟩,⟨Xtp,(zp false [9,18,39] [] 0 0 (by decide)),Xtp,Xtp⟩⟩,⟨⟨(R Xtq u78 78),(R (R (zp true [13,47] [32] 0 0 (by decide)) u78 78) u112 112),(R Xtq u78 78),(R Xtq u78 78)⟩,⟨(R u23 Xtr 23),(R (R (R XxR u78 78) u112 112) u120 120),(R u23 Xtr 23),(R u23 Xtr 23)⟩,⟨Xdj,(zp false [33,39] [40] 1 0 (by decide)),Xdj,Xdj⟩,⟨(R (R XfR u120 120) u126 126),(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),(R (R XfR u120 120) u126 126),(R (R XfR u120 120) u126 126)⟩⟩,⟨⟨XfU,(R (R (zp true [31,61] [16] 0 0 (by decide)) u96 96) u126 126),XfU,XfU⟩,⟨(R XcI u94 94),(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R XcI u94 94),(R XcI u94 94)⟩,⟨XjF,(zp false [3,24,27] [] 0 0 (by decide)),XjF,XjF⟩,⟨(R u128 (R u127 Xfm 127) 128),(zp false [17,51,57] [] 0 0 (by decide)),(R u128 (R u127 Xfm 127) 128),(R u128 (R u127 Xfm 127) 128)⟩⟩,⟨⟨Xau,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Xau,Xau⟩,⟨(R Xts u94 94),(R XuC u96 96),(R Xts u94 94),(R Xts u94 94)⟩,⟨(R u45 XhS 45),(zp false [5,30,51] [] 0 0 (by decide)),(R u45 XhS 45),(R u45 XhS 45)⟩,⟨Xtt,(R (zp false [23,30,39] [] 0 0 (by decide)) u24 24),Xtt,Xtt⟩⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
