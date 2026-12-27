import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s34111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 855787287454646284) (lf 57349)) (node (lf 15637881001) (lf 116561319755860) (lf 15637881001) (lf 15637881001)) (node (lf 125907840311429) (lf 9371783751342576058408) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258181) (lf 900825486912454720) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812293645844612) (lf 3391829) (lf 7674593222366639472676) (lf 900812293645844612)) (node (lf 131403384971431) (lf 9371729699350954491928) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 7527136367765052981292) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941613) (lf 116009886015530) (lf 1941613) (lf 1941613))) (node (node (lf 954846693886673028) (lf 3383707) (lf 9445534699940041080874) (lf 954846693886673028)) (node (lf 66524279021593) (lf 83571206193176) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728659) (lf 927837189072076846) (lf 1728659) (lf 1728659)) (node (lf 68727329415253) (lf 1153044112770859068) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 532511) (lf 13691805772) (lf 8560172059089269456956) (lf 532511)) (node (lf 69823216705567) (lf 7379562407478526738462) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 13825343566) (lf 1810587) (lf 1810587)) (node (lf 141304358887615) (lf 8560136001704948105224) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597579) (lf 3326251) (lf 1153049056546455564) (lf 1597579)) (node (lf 8633913991695816810658) (lf 6420178589958019465240) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729259986953) (lf 918826691014000680) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1008911877701107776) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154370575) (lf 3440993) (lf 8560118002699601379364) (lf 3154370575)) (node (lf 1466419) (lf 8264961083723387158552) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 927836089292013612) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 129756532932620) (lf 1957999) (lf 1957999))) (node (node (lf 1677893641) (lf 900827138058944536) (lf 9445588743135569625130) (lf 1677893641)) (node (lf 34638710399019) (lf 6420241643651337650206) (lf 34638710399019) (lf 34638710399019)) (node (lf 778329) (lf 1144009971320455214) (lf 778329) (lf 778329)) (node (lf 17114783987) (lf 1153055659991761012) (lf 17114783987) (lf 17114783987))) (node (node (lf 10773096719422698307588) (lf 878304194132918326) (lf 9445831947411052724284) (lf 10773096719422698307588)) (node (lf 140200686117023) (lf 918821192918990878) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369933) (lf 1015928) (lf 8389369933) (lf 8389369933)) (node (lf 70927023808577) (lf 8781587002582412951560) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13221568645) (lf 3178813) (lf 8707691943194918322190) (lf 13221568645)) (node (lf 12684992683) (lf 6715371531134182948888) (lf 12684992683) (lf 12684992683)) (node (lf 128107668906181) (lf 1144006672785571880) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 9371900862525073948744) (lf 15503777959) (lf 15503777959))) (node (node (lf 927837191354310790) (lf 3342701) (lf 9445777891021384646692) (lf 927837191354310790)) (node (lf 34638441930791) (lf 864774698855563288) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750412365) (lf 116559910174766) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773255855) (lf 1153037514090479652) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 972878684850667656) (lf 107212987826206) (lf 8707800049377184710706) (lf 972878684850667656)) (node (lf 9224227824150620029082) (lf 7527055295275178770462) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826967) (lf 116560715481146) (lf 1826967) (lf 1826967)) (node (lf 113643749955258445145505848) (lf 8707529810309797806088) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 88859811120682653817520134) (lf 900827140743299136) (lf 9003074065242245660740) (lf 88859811120682653817520134)) (node (lf 4362592317) (lf 1144001175227334686) (lf 4362592317) (lf 4362592317)) (node (lf 106390194929471084095537232) (lf 8265096208204882935862) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17249059008) (lf 765702099425329164) (lf 17249059008) (lf 17249059008)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 9003074035555431710734) (lf 13356032135)) (node (lf 34637770711055) (lf 8264916047727113371672) (lf 34637770711055) (lf 34637770711055)) (node (lf 15772262603) (lf 11543642156) (lf 15772262603) (lf 15772262603)) (node (lf 128108541313192) (lf 1008922872817385556) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10403094675) (lf 3375481) (lf 7674692302657953431590) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 927825093638864920) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510223433) (lf 8265006131814288850990) (lf 6510223433) (lf 6510223433)) (node (lf 70926084153425) (lf 1153037514493132842) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 14765490330) (lf 107213927350316) (lf 8707746009480191049784) (lf 14765490330)) (node (lf 105565801365676) (lf 6863008537417445982238) (lf 105565801365676) (lf 105565801365676)) (node (lf 15101272277) (lf 113263120072776) (lf 15101272277) (lf 15101272277)) (node (lf 114852675792889672658419804) (lf 7231889363602151653384) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57728185999399) (lf 1144024269602144328) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620231151800) (lf 112161460944936) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 900822188377571386) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 828755793682972684) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 1062952873400696844) (lf 155655)) (node (lf 32438747504683) (lf 123158389522528) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412670170696942895236) (lf 8265006128515753967656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 918839884616663104) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3539285) (lf 6567806592340562624548) (lf 1006739467)) (node (lf 131403384938639) (lf 109961363914776) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306960662733) (lf 900814490990870572) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129722466349) (lf 1004417075240370184) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3691241495) (lf 3506559) (lf 9445561721537805353002) (lf 3691241495)) (node (lf 11511308769138242289688) (lf 92369580261406) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 102762974726248130400632900) (lf 954858786567913518) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101522781798484) (lf 1098994320709419076) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 794649) (lf 14228676692) (lf 8560226102284798001212) (lf 794649)) (node (lf 69823216607263) (lf 8265006123018195828766) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056403) (lf 123159530176596) (lf 2056403) (lf 2056403)) (node (lf 9445881521099734106334) (lf 7674701293364533772296) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3227955) (lf 1153052355081388044) (lf 1089541)) (node (lf 1417261) (lf 7084261376612771282968) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 9371873823335123632168) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 105561438683200) (lf 7047274535) (lf 7047274535))) (node (node (lf 81605370723245044522893318) (lf 3162467) (lf 7010609514903689986084) (lf 81605370723245044522893318)) (node (lf 102816619585683) (lf 7379535382582227583000) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858267791) (lf 94566053969964) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438324303) (lf 140752454680588) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5973155865) (lf 1008913529116033048) (lf 8707908131370195288106) (lf 5973155865)) (node (lf 105016045559987) (lf 7379472335485979164702) (lf 105016045559987) (lf 105016045559987)) (node (lf 974919) (lf 112162400469046) (lf 974919) (lf 974919)) (node (lf 16577781943) (lf 846751500762972168) (lf 16577781943) (lf 16577781943))) (node (node (lf 10773348923200854310916) (lf 954870335600754742) (lf 8560226103384309628990) (lf 10773348923200854310916)) (node (lf 140200551866543) (lf 927828392710619166) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832804045) (lf 7822257256844736544822) (lf 14832804045) (lf 14832804045)) (node (lf 70926889590897) (lf 8781695088973470040072) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 882795696851320965) (lf 3211583) (lf 8560136005003482988558) (lf 882795696851320965)) (node (lf 12684992677) (lf 7822176175558769311768) (lf 12684992677) (lf 12684992677)) (node (lf 119311039013001) (lf 7527055302971760164908) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642313) (lf 8265069198701746569292) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 122889) (lf 3375473) (lf 9445804912619148918820) (lf 122889)) (node (lf 105015777091763) (lf 7600959361861928157208) (lf 105015777091763) (lf 105015777091763)) (node (lf 62127843434569) (lf 11677958190) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144045712696787118) (lf 950367284655325222) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1269907) (lf 1144021518340046878) (lf 7010609525898806263864) (lf 1269907)) (node (lf 68723839311931) (lf 100066161770526) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076798002143725928598) (lf 12483264570) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615675) (lf 6936714436824497684488) (lf 8389615675) (lf 8389615675))) (node (node (lf 127005875314855) (lf 1008913531800387648) (lf 9003056057440805912656) (lf 127005875314855)) (node (lf 70922862567481) (lf 94569274638376) (lf 70922862567481) (lf 70922862567481)) (node (lf 1153045214564942040) (lf 1008906380411404342) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3219847) (lf 855774093314916364) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899151881) (lf 3457353) (lf 9445471637450629873684) (lf 4899151881)) (node (lf 11142328850567594852366) (lf 9371720692151699734552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 7379517379178834346028) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 116556555026516) (lf 7315742763) (lf 7315742763))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 9445579733737291612198) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 8265096191712208519192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085573325) (lf 7822320302841473335342) (lf 123709085573325) (lf 123709085573325)) (node (lf 13577380161132323242064) (lf 1071972721737187378) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 4228112399) (lf 13087653934) (lf 9003056044246666379320) (lf 4228112399)) (node (lf 35738356244511) (lf 7822239229252087496734) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272217) (lf 13422755912) (lf 15101272217) (lf 15101272217)) (node (lf 114852675792886373586534460) (lf 9445498652451324379144) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57727112224777) (lf 1008918477656555596) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 11275206696) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 8265096210403906191418) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 1044928579017981964) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1044939574134423564) (lf 1335429)) (node (lf 90068884532266470469812234) (lf 13087244400) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6912860231) (lf 7600959370658021179432) (lf 6912860231) (lf 6912860231)) (node (lf 16443580645) (lf 7822347334334842257472) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3473751) (lf 7674611236765148987428) (lf 11476787339)) (node (lf 12953444521) (lf 123155503644696) (lf 12953444521) (lf 12953444521)) (node (lf 1062963875027697860) (lf 7600977387255553949740) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110016824868412175078228012) (lf 116009617113100) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282175639) (lf 774708756306296856) (lf 8560136020396645777450) (lf 12282175639)) (node (lf 106115288604825) (lf 7379454321087469649950) (lf 106115288604825) (lf 106115288604825)) (node (lf 134704738771141) (lf 1008901982096457774) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443654356) (lf 1099005866588143720) (lf 16443654356) (lf 16443654356))) (node (node (lf 319523) (lf 1597552) (lf 8707908141265799938108) (lf 319523)) (node (lf 106115691405487) (lf 9371810767442782191646) (lf 106115691405487) (lf 106115691405487)) (node (lf 2056347) (lf 139652204838996) (lf 2056347) (lf 2056347)) (node (lf 9408965512754617893054) (lf 7674728314962298044424) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3506487) (lf 7010501416418004992014) (lf 1409392645)) (node (lf 33538124898317) (lf 7822131139562495524888) (lf 33538124898317) (lf 33538124898317)) (node (lf 128106595147973) (lf 1008898683561574440) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 1144019866925105216) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911367) (lf 3178857) (lf 8781496945983028166692) (lf 96217938911367)) (node (lf 837769598262853778) (lf 837753101628162072) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131405532684431) (lf 1144008871808794668) (lf 131405532684431) (lf 131405532684431)) (node (lf 110620845065368920025317422) (lf 950352989795991572) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 101715094462601) (lf 1144021517937393688) (lf 9445795908718429044778) (lf 101715094462601)) (node (lf 105015911276715) (lf 774706004842872862) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827033) (lf 12214730806) (lf 1827033) (lf 1827033)) (node (lf 70926621122617) (lf 1152996279987568648) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 8412490009117514285188) (lf 878307492936286266) (lf 9445777905315035807806) (lf 8412490009117514285188)) (node (lf 140200551833759) (lf 954849990743326750) (lf 140200551833759) (lf 140200551833759)) (node (lf 778319) (lf 9371783759039157452854) (lf 778319) (lf 778319)) (node (lf 70926889525313) (lf 9003074032256896827400) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 8560145012202737745934) (lf 9597689991)) (node (lf 1062952877763674276) (lf 756688308603781144) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560226109437932765320) (lf 100067101294636) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820840) (lf 9371954907919625748556) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 663565) (lf 3482023) (lf 9445498668943998795814) (lf 663565)) (node (lf 105015777091751) (lf 900803496679899160) (lf 105015777091751) (lf 105015777091751)) (node (lf 7583965263) (lf 8264961095818015064110) (lf 7583965263) (lf 7583965263)) (node (lf 70926084202605) (lf 950362886877184042) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10671579275) (lf 900827139132686376) (lf 8707709980683172020280) (lf 10671579275)) (node (lf 11658900736126696767532) (lf 112160789856286) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8120901717) (lf 113262583201856) (lf 8120901717) (lf 8120901717)) (node (lf 17114816699) (lf 8707601867903835865096) (lf 17114816699) (lf 17114816699))) (node (node (lf 8486285992611741450374) (lf 1144021520621748288) (lf 9445795942803289505896) (lf 8486285992611741450374)) (node (lf 12953575613) (lf 6715398561528040243240) (lf 12953575613) (lf 12953575613)) (node (lf 876645) (lf 100063880609846) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 1153011673150554124) (lf 3350935) (lf 3350935)))) (node (node (node (lf 92919001325703) (lf 3490125) (lf 8707691946493453205524) (lf 92919001325703)) (node (lf 11745452175) (lf 7084333434206809341976) (lf 11745452175) (lf 11745452175)) (node (lf 44535388872717) (lf 9371765739143089799212) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 1144037459111051360) (lf 15906726091) (lf 15906726091))) (node (node (lf 1243039678052057092) (lf 3219847) (lf 8560226090190170095654) (lf 1243039678052057092)) (node (lf 35737953558553) (lf 9371900836136794882072) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159329751244) (lf 9371846805035894243374) (lf 123159329751244) (lf 123159329751244)) (node (lf 7852679219) (lf 1062965522885083192) (lf 7852679219) (lf 7852679219))) (node (node (lf 999886538786652302) (lf 12215148598) (lf 9445804923614265196600) (lf 999886538786652302)) (node (lf 35738356146207) (lf 819742001921966110) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007709) (lf 116561923440716) (lf 1007709) (lf 1007709)) (node (lf 115457138711704186634616894) (lf 7674674271766769500168) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11342766217) (lf 112163273277516) (lf 11342766217) (lf 11342766217)) (node (lf 97926681079912863791333380) (lf 6863008542915004121128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 1008908579166224442) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 1062947375842476044) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335431) (lf 3162411) (lf 1062963868517138444) (lf 1335431)) (node (lf 129205167038635) (lf 139651063988344) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 900812292772921384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 954868682172563520) (lf 15906676933) (lf 15906676933))) (node (node (lf 909820593553129611) (lf 3440987) (lf 6936777502612443775012) (lf 909820593553129611)) (node (lf 11678351528) (lf 139648178307096) (lf 11678351528) (lf 11678351528)) (node (lf 1695823) (lf 918828890037256236) (lf 1695823) (lf 1695823)) (node (lf 1067481769849749676) (lf 116011093688332) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282224791) (lf 878301993096364056) (lf 8560145027595900534826) (lf 12282224791)) (node (lf 864792845495894168) (lf 756691606333358110) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9003002018649834406084) (lf 95665834033198) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 1099008066416705644) (lf 2023543) (lf 2023543))) (node (node (lf 1368227) (lf 1335420) (lf 8781713131959281877052) (lf 1368227)) (node (lf 106115691372703) (lf 900806794946347038) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 139653010145376) (lf 6510321741) (lf 6510321741)) (node (lf 70927023841377) (lf 9002893888271801679880) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630683653) (lf 3309881) (lf 6936741461720796839950) (lf 4630683653)) (node (lf 59927477723173) (lf 711652312329994264) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147913) (lf 92367299149864) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 918844283200045128) (lf 16577847527) (lf 16577847527))) (node (node (lf 783713206178758790) (lf 3342697) (lf 8560226089090658467876) (lf 783713206178758790)) (node (lf 8929061901273685835922) (lf 7527136356769936703512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092566125265038) (lf 105564793733166) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407411798191) (lf 1062965521542905892) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 828746454143238280) (lf 900827138461597726) (lf 8707691962986127622194) (lf 828746454143238280)) (node (lf 102816351084699) (lf 95668115193886) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728711) (lf 105565599039546) (lf 1728711) (lf 1728711)) (node (lf 113643749955258445950943320) (lf 8707502788712033533960) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 30239724216359) (lf 1008913531397734458) (lf 9445831948510564352062) (lf 30239724216359)) (node (lf 9371810785588751483038) (lf 1008893186271871006) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1827023) (lf 9371810780636921724982) (lf 1827023) (lf 1827023)) (node (lf 70926620958785) (lf 765690004797243404) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10134610055) (lf 3178821) (lf 8707908115977032499214) (lf 10134610055)) (node (lf 61026049810471) (lf 6862963498122637312024) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663051) (lf 112161729380396) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 1144026463994871884) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 3422724115) (lf 3228021) (lf 8707691956389057855526) (lf 3422724115)) (node (lf 135802505322675) (lf 918817894920978456) (lf 135802505322675) (lf 135802505322675)) (node (lf 62128917192781) (lf 7600896323561772761134) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202577) (lf 1044951123436044330) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12684845205) (lf 878307491996762156) (lf 8560145035292481929272) (lf 12684845205)) (node (lf 106115557187757) (lf 10604118046) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510288921) (lf 12885884992) (lf 6510288921) (lf 6510288921)) (node (lf 70926889558125) (lf 8560036922513145774088) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31338833174565) (lf 109962102440008) (lf 9445831973799331790956) (lf 31338833174565)) (node (lf 12953559225) (lf 100066832859176) (lf 12953559225) (lf 12953559225)) (node (lf 106994141370981130044981282) (lf 7600923351756606799930) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 1044926379994693644) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110512261111941) (lf 3457359) (lf 9445795896623801139220) (lf 110512261111941)) (node (lf 16040452263) (lf 8264925054926368129048) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114947140) (lf 7600896322462261133356) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 8322482288) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876933) (lf 3441021) (lf 9445795906519405789222) (lf 10268876933)) (node (lf 66524279136281) (lf 9371954879332323426328) (lf 66524279136281) (lf 66524279136281)) (node (lf 696403) (lf 918829989817319470) (lf 696403) (lf 696403)) (node (lf 16577880243) (lf 1062965523153518652) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140077751713934) (lf 13087801408) (lf 8707718990081450033212) (lf 8191210140077751713934)) (node (lf 34638576148511) (lf 8264979101420431556638) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827037) (lf 13691224140) (lf 1827037) (lf 1827037)) (node (lf 141304358985975) (lf 9445561702846107680776) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 15637749925) (lf 113262784872526) (lf 15637749925) (lf 15637749925)) (node (lf 125907840344261) (lf 9371765736944066543656) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 1144016568390189114) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522841) (lf 1044936275599491084) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 882808885621522444) (lf 90117)) (node (lf 15637749897) (lf 116561319788628) (lf 15637749897) (lf 15637749897)) (node (lf 8412670172896167502018) (lf 7379562412976084877352) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 9371846814931498893376) (lf 7047258149) (lf 7047258149))) (node (node (lf 900812294652502150) (lf 3424597) (lf 8560036937906308562980) (lf 900812294652502150)) (node (lf 105015105904783) (lf 100065759117336) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886871749) (lf 7527172396562072010796) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930667) (lf 950352988990685192) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1237015) (lf 3408255) (lf 6936804527508742930474) (lf 1237015)) (node (lf 11511056563710617518104) (lf 1143997876692516888) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1744981) (lf 9371873826633658515502) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 1062965523287736382) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 794655) (lf 13825761358) (lf 8707746011679214305340) (lf 794655)) (node (lf 34638307647519) (lf 7527136360068471586846) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827019) (lf 13825409102) (lf 1827019) (lf 1827019)) (node (lf 140204578889919) (lf 8707709954294892953608) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1335443) (lf 3457327) (lf 1071986461069115404) (lf 1335443)) (node (lf 8633859947400709554314) (lf 86871619387416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 918826691282436136) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 1008911877969543232) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5301854223) (lf 3473761) (lf 8707691955289546227748) (lf 5301854223)) (node (lf 11289668611578869858322) (lf 819738703118647320) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 100949364644899552838074382) (lf 927836089560449068) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826572574799) (lf 129757338238988) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3825410069) (lf 918841536568459288) (lf 9445615764733333897258) (lf 3825410069)) (node (lf 33539064487979) (lf 94568603549726) (lf 33539064487979) (lf 33539064487979)) (node (lf 729159) (lf 102266795671606) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 738665108095467528) (lf 16577880247) (lf 16577880247))) (node (node (lf 10773348923201055662114) (lf 878307492667850806) (lf 8707746012778725933118) (lf 10773348923201055662114)) (node (lf 105015911309471) (lf 918821193455861790) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305045) (lf 17046683768) (lf 15101305045) (lf 15101305045)) (node (lf 70927023743073) (lf 9002947931467330224136) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 11074183301) (lf 3244349) (lf 8781478919489890746382) (lf 11074183301)) (node (lf 15906218155) (lf 7084306412609045069848) (lf 15906218155) (lf 15906218155)) (node (lf 119310502109321) (lf 95669054717996) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 1008916275210747976) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739465) (lf 3162479) (lf 8781713118765142343716) (lf 1006739465)) (node (lf 34638307680295) (lf 864774699392434200) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843434573) (lf 123156980039726) (lf 62127843434573) (lf 62127843434573)) (node (lf 1144045712696983758) (lf 1153044111160246308) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 972878684850651272) (lf 107212987891742) (lf 8707908135768241799218) (lf 972878684850651272)) (node (lf 9224227824150619963546) (lf 8264925058224903012382) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023623) (lf 123157785346106) (lf 2023623) (lf 2023623)) (node (lf 113643749955257345633878072) (lf 6125057697579801018376) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 88859811120685952352403462) (lf 918841539252813888) (lf 9445795923012080205892) (lf 88859811120685952352403462)) (node (lf 4362592313) (lf 86869741076510) (lf 4362592313) (lf 4362592313)) (node (lf 141302345441489) (lf 954863184882860086) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304291655872) (lf 801730896981164044) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 7305658333200028598407) (lf 3342661) (lf 9445795893325266255886) (lf 7305658333200028598407)) (node (lf 61027123585063) (lf 774702706307989528) (lf 61027123585063) (lf 61027123585063)) (node (lf 13758980235) (lf 11543707692) (lf 13758980235) (lf 13758980235)) (node (lf 128108407095464) (lf 9371954912317672259668) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 12013707411) (lf 3408249) (lf 8560136018197622521894) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 927825094175735832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7583965257) (lf 864786794020339758) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991999184976) (lf 1153044111562899498) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 120958896783508) (lf 107213927448620) (lf 8560226100085774745656) (lf 120958896783508)) (node (lf 1564735) (lf 7084369466302363254814) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 116561655005256) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658419772) (lf 7674611221371986198536) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 57727112241161) (lf 927853686511222860) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 113260972589096) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 9371846811632964010042) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 846770192460890124) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1071960072789655564) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 123158389555296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670172895966150788) (lf 864783495485456424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 918839885153534016) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885787659) (lf 3359063) (lf 6789167521225479897124) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 112160387203096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 900814491527741484) (lf 130306960629957) (lf 130306960629957)) (node (lf 68726792233005) (lf 1044951121154342920) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268893331) (lf 3539327) (lf 7010609518202224869418) (lf 10268893331)) (node (lf 106115288719529) (lf 6715371534432717832222) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762089264516544363790356) (lf 954858786836348974) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936103172250566740) (lf 1153037516237963332) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6510092313) (lf 15033172003) (lf 8707800054874742849596) (lf 6510092313)) (node (lf 96111964126363120197550110) (lf 864777997390446622) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1728667) (lf 14227996756) (lf 1728667) (lf 1728667)) (node (lf 9445881521099733975230) (lf 8560145008904202862600) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 872488965) (lf 3277107) (lf 1153055653616320524) (lf 872488965)) (node (lf 33538124898341) (lf 7379409281792660979736) (lf 33538124898341) (lf 33538124898341)) (node (lf 99135754527527676485877828) (lf 8265096200508301541416) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 1144019866925006912) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 3195235) (lf 7674692301558441803812) (lf 96217938911371)) (node (lf 133603213631667) (lf 7822257240352062128152) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405666967695) (lf 94566322405420) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 950352989393338382) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 84628054252196339615170568) (lf 107212585173016) (lf 9003056036550084984874) (lf 84628054252196339615170568)) (node (lf 105016045559979) (lf 7527046288075924013086) (lf 105016045559979) (lf 105016045559979)) (node (lf 581655) (lf 113261912113206) (lf 581655) (lf 581655)) (node (lf 1144050111280365750) (lf 936823494652559368) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 125905424130181) (lf 1008913531129298998) (lf 9445669818923978719294) (lf 125905424130181)) (node (lf 140200551866527) (lf 927828392979054622) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810645) (lf 8264979114614571089974) (lf 1810645) (lf 1810645)) (node (lf 70926889590881) (lf 9003056017858387312648) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1105927) (lf 3277119) (lf 8707709957593427836942) (lf 1105927)) (node (lf 15906218149) (lf 8264898033328603856920) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035209) (lf 8264925065921484406828) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 927853680941187148) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 663567) (lf 3408241) (lf 9445831934216913190948) (lf 663567)) (node (lf 101717107957927) (lf 7822320290746845429784) (lf 101717107957927) (lf 101717107957927)) (node (lf 5436465225) (lf 139649654702126) (lf 5436465225) (lf 5436465225)) (node (lf 1144045712428351662) (lf 1062965521677123622) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1269899) (lf 11275624488) (lf 7231970454783723536440) (lf 1269899)) (node (lf 68723570860077) (lf 102265185058846) (lf 68723570860077) (lf 68723570860077)) (node (lf 1777753) (lf 139650460008506) (lf 1777753) (lf 1777753)) (node (lf 8523833403) (lf 7010501413119470108680) (lf 8523833403) (lf 8523833403))) (node (node (lf 127005875298439) (lf 107215269527616) (lf 9445777915210640457808) (lf 127005875298439)) (node (lf 8657575993) (lf 7527046293573482151976) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564942032) (lf 9371954895824997842998) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3252619) (lf 936838887815544844) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4899282953) (lf 3490121) (lf 6789167512429386874900) (lf 4899282953)) (node (lf 11142328850567594819598) (lf 95667712540696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551710789) (lf 7527091331768779194412) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 1144030862041382996) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 3506553) (lf 8560145025396877279270) (lf 1220629)) (node (lf 9076653868811560468630) (lf 954846691403137048) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709085573321) (lf 900815590502498350) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577380161132323209296) (lf 1098994319501459506) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 86441664369572064459407374) (lf 878307492130979886) (lf 9445777902016500924472) (lf 86441664369572064459407374)) (node (lf 69823350956091) (lf 8264961087021922041886) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564270233) (lf 13422788680) (lf 14564270233) (lf 14564270233)) (node (lf 2089087) (lf 7674647250169005228040) (lf 2089087) (lf 2089087))) (node (node (lf 57728185999369) (lf 1008918479804039244) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 11275272232) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 954865383100809274) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 1062942977795899404) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1062953972912341004) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 139651063988336) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893181639) (lf 7822320299542938452008) (lf 13893181639) (lf 13893181639)) (node (lf 15638241477) (lf 927847083871420480) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624270987) (lf 3490135) (lf 8560054952304818077732) (lf 13624270987)) (node (lf 12953428137) (lf 10201464856) (lf 12953428137) (lf 12953428137)) (node (lf 1062970472298815690) (lf 7822338316140471222316) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 130307497500845) (lf 116009885581324) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546515) (lf 878296495538143256) (lf 8707709972986590625834) (lf 10671546515)) (node (lf 105565532897448) (lf 7600815249972386922526) (lf 105565532897448) (lf 105565532897448)) (node (lf 119311307415701) (lf 1008901982364893230) (lf 119311307415701) (lf 119311307415701)) (node (lf 134706416615636) (lf 1071986467847127148) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 352291) (lf 1335416) (lf 8781695117560772362300) (lf 352291)) (node (lf 106115691405471) (lf 7527172388865490616350) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956932425629850) (lf 15033303136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2105473) (lf 8560172030501967134728) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3178809) (lf 6936723447322287325198) (lf 2483134469)) (node (lf 59927477723179) (lf 8264852997332330070040) (lf 59927477723179) (lf 59927477723179)) (node (lf 110514274869385) (lf 1008898683830009896) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577798375) (lf 7600977402648716738632) (lf 16577798375) (lf 16577798375))) (node (node (lf 113810124955783) (lf 3211625) (lf 9445579732637779984420) (lf 113810124955783)) (node (lf 1089973376620322978) (lf 837753101896597528) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8781650092566125297862) (lf 1144008871808827436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110621361574202983892762670) (lf 1062965520469164052) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 101715094446217) (lf 10940039198) (lf 9445804915917683802154) (lf 101715094446217)) (node (lf 105015911276699) (lf 774706005379743774) (lf 105015911276699) (lf 105015911276699)) (node (lf 1777863) (lf 12214796342) (lf 1777863) (lf 1777863)) (node (lf 66528306077753) (lf 6789041405042750504968) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1026913085091496068) (lf 900827140340645946) (lf 9003074061943710777406) (lf 1026913085091496068)) (node (lf 140200551768223) (lf 9371900839435329765406) (lf 140200551768223) (lf 140200551768223)) (node (lf 1040479) (lf 7527136373262611120182) (lf 1040479) (lf 1040479)) (node (lf 70926889394241) (lf 9445795890026731372552) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 9002866869972572291086) (lf 10134560903)) (node (lf 1433647) (lf 9371702677753190219800) (lf 1433647) (lf 1433647)) (node (lf 8560262138234951729288) (lf 102266124582956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 112158240014412) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 663561) (lf 3506545) (lf 6936804525309719674918) (lf 663561)) (node (lf 101717107859607) (lf 9371846792941266337816) (lf 101717107859607) (lf 101717107859607)) (node (lf 53331750395977) (lf 819750797746552878) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 950363986388828202) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12550660251) (lf 107213658914856) (lf 8781496956978144444472) (lf 12550660251)) (node (lf 11658900736126696767532) (lf 113260301500446) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 5973385241) (lf 116561118134336) (lf 5973385241) (lf 5973385241)) (node (lf 16846315707) (lf 6272640657369000624136) (lf 16846315707) (lf 16846315707))) (node (node (lf 8486322021408760414342) (lf 918844288233209928) (lf 9003083092232709718120) (lf 8486322021408760414342)) (node (lf 141300197744829) (lf 8264925063722461151272) (lf 141300197744829) (lf 141300197744829)) (node (lf 942181) (lf 1144014369366966326) (lf 942181) (lf 942181)) (node (lf 3482023) (lf 765703198936973324) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187370119) (lf 3359055) (lf 9445579723841686962196) (lf 110511187370119)) (node (lf 16040452267) (lf 7379481339386699038744) (lf 16040452267) (lf 16040452267)) (node (lf 59928820162573) (lf 7084387488397454164012) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 123153624793184) (lf 15906726059) (lf 15906726059))) (node (node (lf 1243039678253408260) (lf 3375485) (lf 8707800042780114944038) (lf 1243039678253408260)) (node (lf 66524816023607) (lf 1008889886931681304) (lf 66524816023607) (lf 66524816023607)) (node (lf 123159329751240) (lf 7822338317239982850094) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577896691) (lf 1098994319904112696) (lf 16577896691) (lf 16577896691))) (node (node (lf 999903581552459926) (lf 12483584058) (lf 9445831945212029468728) (lf 999903581552459926)) (node (lf 69823350956079) (lf 9371765731446508404766) (lf 69823350956079) (lf 69823350956079)) (node (lf 1007691) (lf 123158993305676) (lf 1007691) (lf 1007691)) (node (lf 115457138711704186097745982) (lf 8560117987306438590472) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 15637749927) (lf 1144026468625399884) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 7084369471799921393704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 1008908579434659898) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 1153019369732063244) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597575) (lf 3195179) (lf 1153035862406725644) (lf 1597575)) (node (lf 102816082649227) (lf 139651063988348) (lf 102816082649227) (lf 102816082649227)) (node (lf 1646665) (lf 9371846801737359360040) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 954868682440998976) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167751181) (lf 3318163) (lf 8707664933691781955620) (lf 5167751181)) (node (lf 12886327468) (lf 7379517368183718068248) (lf 12886327468) (lf 12886327468)) (node (lf 100949364644900102929465414) (lf 918828890305691692) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307833036972) (lf 122608163454988) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 12282159239) (lf 878304192119652376) (lf 8707718980185845383210) (lf 12282159239)) (node (lf 105565532782744) (lf 756691606870229022) (lf 105565532782744) (lf 105565532782744)) (node (lf 8117540287063797563540) (lf 1144009971320356910) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523817079) (lf 1153051261139943532) (lf 8523817079) (lf 8523817079))) (node (node (lf 1400995) (lf 1597564) (lf 9003074060844199149628) (lf 1400995)) (node (lf 140200686117047) (lf 900806795214782494) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389402717) (lf 983152) (lf 8389402717) (lf 8389402717)) (node (lf 70927023841345) (lf 9445615746041636225032) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 8781451897892126474254) (lf 4630814725)) (node (lf 59926403915789) (lf 9371657641756916432920) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013061) (lf 1144006672785473576) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040911047) (lf 918844283468480584) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394254614662) (lf 3178861) (lf 8707800041680603316260) (lf 927828394254614662)) (node (lf 1499191) (lf 7600923333064909127704) (lf 1499191) (lf 1499191)) (node (lf 8781650092016033906830) (lf 109962840309806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 1062972118612672548) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 972861642219094152) (lf 918841536971112478) (lf 8707709977384637136946) (lf 972861642219094152)) (node (lf 138001260109995) (lf 6715398556030482104350) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023635) (lf 109963645616186) (lf 2023635) (lf 2023635)) (node (lf 113643749955258445950943288) (lf 6272559592575707807752) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88858040197222780681601030) (lf 107214866874426) (lf 8560226106682844512324) (lf 88858040197222780681601030)) (node (lf 9371806279240076607646) (lf 9371954882630858309662) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2089183) (lf 8265060179407863906358) (lf 2089183) (lf 2089183)) (node (lf 70926084087873) (lf 846754799297871884) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 8781695092272004923406) (lf 11208351879)) (node (lf 34637770743823) (lf 7084324427007554584600) (lf 34637770743823) (lf 34637770743823)) (node (lf 5302231115) (lf 113261241024556) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542568) (lf 1008919573745631310) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 3422740499) (lf 3277173) (lf 9002839861568947552294) (lf 3422740499)) (node (lf 100617327796375) (lf 918817895189413912) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510223437) (lf 7822257252446690033710) (lf 6510223437) (lf 6510223437)) (node (lf 70926084186217) (lf 1062965521945559082) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12617728148) (lf 918828887084204067) (lf 8707718987882426777656) (lf 12617728148)) (node (lf 12953559227) (lf 10604183582) (lf 12953559227) (lf 12953559227)) (node (lf 8120901705) (lf 12885917760) (lf 8120901705) (lf 8120901705)) (node (lf 70926889558077) (lf 8707610875103090622472) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 22542605918217) (lf 109964249923656) (lf 9445831974898843418734) (lf 22542605918217)) (node (lf 141300197728441) (lf 102265856147496) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 7822284280641524072506) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 1062940778772611084) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261243017) (lf 3490127) (lf 6272640672762163413028) (lf 110512261243017)) (node (lf 12819226767) (lf 783709905562746904) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947084) (lf 837764096207568940) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 139646433427568) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295441557) (lf 3473789) (lf 9445831935316424818726) (lf 14295441557)) (node (lf 35737953443865) (lf 83570937692184) (lf 35737953443865) (lf 35737953443865)) (node (lf 1745107) (lf 9371864819434403758126) (lf 1745107) (lf 1745107)) (node (lf 16846315699) (lf 1062972120223285308) (lf 16846315699) (lf 16846315699))) (node (node (lf 253977) (lf 13423108168) (lf 8781505966376422457404) (lf 253977)) (node (lf 69823216705591) (lf 837756400163045406) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810643) (lf 139651667968076) (lf 1810643) (lf 1810643)) (node (lf 141304358985967) (lf 7010609499510527197192) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 128105521160357) (lf 113262784905294) (lf 128105521160357) (lf 128105521160357)) (node (lf 117111478853765) (lf 7822257249148155150376) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 7527172407557188288576) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 1062950674377408524) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 936852081955274764) (lf 155653)) (node (lf 8560118005452542083208) (lf 1144030866671910996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7822338331541218279556) (lf 7527136365566029725736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 7822338327135587500096) (lf 7315693637) (lf 7315693637))) (node (node (lf 900812294652502148) (lf 3473749) (lf 8707610890496253411364) (lf 900812294652502148)) (node (lf 131403384971407) (lf 102264782405656) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510062301381) (lf 7600959372857044434988) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930637) (lf 950362884595482632) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2080579607) (lf 3441023) (lf 8560118005998136262698) (lf 2080579607)) (node (lf 11511308769138242404392) (lf 1143997876692549656) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 64327403610181) (lf 8265096203806836424750) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936103172250681444) (lf 1044951125180874820) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 6510092319) (lf 13826023502) (lf 9002893916859104002108) (lf 6510092319)) (node (lf 69823216672815) (lf 7600923336363444011038) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826971) (lf 13825441870) (lf 1826971) (lf 1826971)) (node (lf 140204578824383) (lf 8781496930589865377800) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597587) (lf 3162419) (lf 1099008059235991564) (lf 1597587)) (node (lf 8633913990596238000266) (lf 6715326495137909162008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120437257) (lf 9371864816135868874792) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 9371954901322555981888) (lf 1892455) (lf 1892455))) (node (node (lf 5301985295) (lf 3490145) (lf 9002839860469435924516) (lf 5301985295)) (node (lf 11289920815357227327522) (lf 819738703387082776) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912858300559) (lf 9371873825534146887724) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574767) (lf 134154579509260) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31337759285257) (lf 927848735823216664) (lf 8707800044979138199594) (lf 31337759285257)) (node (lf 34638576115755) (lf 6862963501421172195358) (lf 34638576115755) (lf 34638576115755)) (node (lf 974937) (lf 105565330604086) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 765686706262343688) (lf 17114783975) (lf 17114783975))) (node (node (lf 88255274378863047984037892) (lf 900827140072210486) (lf 9002893917958615629886) (lf 88255274378863047984037892)) (node (lf 140200551866551) (lf 918821193724297246) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101305037) (lf 17046683772) (lf 15101305037) (lf 15101305037)) (node (lf 70927023743041) (lf 9445669789237164769288) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13221666949) (lf 3277117) (lf 7010609502809062080526) (lf 13221666949)) (node (lf 130303739125925) (lf 7379454317788934766616) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 6862972516317008347180) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 109959485194312) (lf 1908841) (lf 1908841))) (node (node (lf 122893) (lf 3285391) (lf 9003074047650059616292) (lf 122893)) (node (lf 93696104730989123407855638) (lf 864774699660869656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436465229) (lf 11677859886) (lf 5436465229) (lf 5436465229)) (node (lf 1144045712696983726) (lf 950352991003951142) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3959676955) (lf 89620801880094) (lf 9003056040948131495986) (lf 3959676955)) (node (lf 9224218816401005428890) (lf 783713204634501150) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1630359) (lf 12483166266) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 6272631650169745866760) (lf 2056315) (lf 2056315))) (node (node (lf 100617059377319) (lf 954870336271843392) (lf 9445831951809099235396) (lf 100617059377319)) (node (lf 70922862583865) (lf 1144001175227400222) (lf 70922862583865) (lf 70922862583865)) (node (lf 9445746397716005191888) (lf 1008906379606097974) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 17248813248) (lf 828752495148040204) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1122313) (lf 3408201) (lf 9003083042754686468110) (lf 1122313)) (node (lf 61026049777679) (lf 774702706844860440) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893197963) (lf 11543740460) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 116556554960980) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 3424633) (lf 8707709970787567370278) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 927825094444171288) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7584096337) (lf 864786794288775214) (lf 7584096337) (lf 7584096337)) (node (lf 13577380161132323242088) (lf 950367285460631602) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14765490324) (lf 1144008874291871788) (lf 8707908139066776682552) (lf 14765490324)) (node (lf 35738356244535) (lf 7379517371482252951582) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564368537) (lf 123158724870216) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658288700) (lf 8560054936911655288840) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31338833158153) (lf 954875282128011340) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 116559507521576) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 7822338323837052616762) (lf 1925351) (lf 1925351)) (node (lf 3162383) (lf 855777391849848844) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 1098981670956531724) (lf 1138821)) (node (lf 90068884532267570048622626) (lf 1144037463741677664) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1630279) (lf 864783495753891880) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 918839885421969472) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885804043) (lf 3408215) (lf 6936741473815424745508) (lf 2885804043)) (node (lf 11745468585) (lf 113259898847256) (lf 11745468585) (lf 11745468585)) (node (lf 8707854109071898132676) (lf 900814491796176940) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630956) (lf 116008409006092) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10671562903) (lf 878288798956634136) (lf 7231970447087142141994) (lf 10671562903)) (node (lf 106115288719513) (lf 6862945487022662680606) (lf 106115288719513) (lf 106115288719513)) (node (lf 102762974726248130400632852) (lf 9371900848231422787630) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615636) (lf 1062977069569114216) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 794689) (lf 15033720928) (lf 8781587031169715273788) (lf 794689)) (node (lf 96114251527134608856891438) (lf 864777997927317534) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 2056395) (lf 14228062292) (lf 2056395) (lf 2056395)) (node (lf 9445881521099197104318) (lf 8707718961494147710984) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2483101701) (lf 3326259) (lf 6272631653468280750094) (lf 2483101701)) (node (lf 24741897609229) (lf 7526983234382605828120) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877768) (lf 954855488033030184) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986798631) (lf 105561438748736) (lf 7986798631) (lf 7986798631))) (node (node (lf 113810124955787) (lf 3309923) (lf 8560136017098110894116) (lf 113810124955787)) (node (lf 133602945163411) (lf 8264979098121896673304) (lf 133602945163411) (lf 133602945163411)) (node (lf 113813078204559) (lf 1144008871808729132) (lf 113813078204559) (lf 113813078204559)) (node (lf 110621361578709332567834702) (lf 950362884998135822) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 84122774184073) (lf 107212585238552) (lf 9445777894319919530026) (lf 84122774184073)) (node (lf 103916399648939) (lf 7600833264370896437278) (lf 103916399648939) (lf 103916399648939)) (node (lf 103367511432038938879508502) (lf 116560447045686) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528440393785) (lf 1044909887320064008) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 774711505958748292) (lf 100066497790006) (lf 8707908142365311565886) (lf 774711505958748292)) (node (lf 105015642808479) (lf 8265096195010743402526) (lf 105015642808479) (lf 105015642808479)) (node (lf 1810637) (lf 837769593765707830) (lf 1810637) (lf 1810637)) (node (lf 70926889590849) (lf 9445777875628221857800) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 8781496933888400261134) (lf 2617319431)) (node (lf 15906349229) (lf 756688307798474776) (lf 15906349229) (lf 15906349229)) (node (lf 8560262142083443769540) (lf 783720900679024684) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 1008918474234003532) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 106505) (lf 3441009) (lf 6936741474914936373286) (lf 106505)) (node (lf 101717107957911) (lf 900803495874592792) (lf 101717107957911) (lf 101717107957911)) (node (lf 62128917192783) (lf 6863008546213539004462) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372022478413690945710) (lf 950357389318963242) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1532059) (lf 11274838056) (lf 7674692312553558081592) (lf 1532059)) (node (lf 68723839311917) (lf 105563719991326) (lf 68723839311917) (lf 68723839311917)) (node (lf 6510288981) (lf 109964048269376) (lf 6510288981) (lf 6510288981)) (node (lf 17114816755) (lf 7674584199774221926408) (lf 17114816755) (lf 17114816755))) (node (node (lf 6715398561535624495238) (lf 107215269593152) (lf 9445795929609149972560) (lf 6715398561535624495238)) (node (lf 11806492703664705601592) (lf 774711502937882664) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564909264) (lf 100063880544310) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3285391) (lf 1044925280483049484) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926082057) (lf 3391821) (lf 9445498659048394145812) (lf 40134926082057)) (node (lf 11745452199) (lf 6715398552731947221016) (lf 11745452199) (lf 11745452199)) (node (lf 42336231399437) (lf 819749697698054188) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 123153356292192) (lf 16040960235) (lf 16040960235))) (node (node (lf 1243006692703223812) (lf 3539321) (lf 9002866883166711824422) (lf 1243006692703223812)) (node (lf 1515577) (lf 954846691940007960) (lf 1515577) (lf 1515577)) (node (lf 123709085556937) (lf 900815591039369262) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577380161132188991568) (lf 950362887816708152) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 105014032031887) (lf 918841538044854318) (lf 9003074058645175894072) (lf 105014032031887)) (node (lf 35738356211759) (lf 819742001116659742) (lf 35738356211759) (lf 35738356211759)) (node (lf 778333) (lf 139651399532616) (lf 778333) (lf 778333)) (node (lf 70927023726655) (lf 6936804508817045258248) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 11342766245) (lf 112163273179212) (lf 11342766245) (lf 11342766245)) (node (lf 46734412161093) (lf 11275305000) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 954865383906115642) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 1153014971685486604) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 1062957271447273484) (lf 1138823)) (node (lf 102816082665643) (lf 10939760760) (lf 102816082665643) (lf 102816082665643)) (node (lf 13490512007) (lf 8265042157312772997160) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 927847084676726848) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476885643) (lf 3359067) (lf 8707628904894762926116) (lf 11476885643)) (node (lf 105564794618024) (lf 10201530392) (lf 105564794618024) (lf 105564794618024)) (node (lf 1062970472097464516) (lf 8265060173910305767468) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307833233612) (lf 116010422517772) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 12282159251) (lf 10939990040) (lf 8781496949281563050026) (lf 12282159251)) (node (lf 105565532897432) (lf 7822176178857304195102) (lf 105565532897432) (lf 105565532897432)) (node (lf 134705007206597) (lf 9371954891426951331886) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706416615636) (lf 1099008059235991635) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 417827) (lf 983107) (lf 9003056046445689634876) (lf 417827)) (node (lf 140200686117051) (lf 7822320294045380313118) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810525) (lf 15033368672) (lf 1810525) (lf 1810525)) (node (lf 70927023841401) (lf 8707745983091911983112) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630618117) (lf 3211577) (lf 7010510423617259749390) (lf 4630618117)) (node (lf 59926403964941) (lf 711652311524687896) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035271) (lf 9371954888128416448552) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 8265060189303468556360) (lf 15638257863) (lf 15638257863))) (node (node (lf 113811198697607) (lf 3228009) (lf 8560145024297365651492) (lf 113811198697607)) (node (lf 1089971177395601554) (lf 9371783742546483036184) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191291231262545068174) (lf 100067235512366) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 950352990869733412) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119307280490633) (lf 13087522846) (lf 9445831937515448074282) (lf 119307280490633)) (node (lf 105015911211163) (lf 774706005648179230) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023641) (lf 12214829110) (lf 2023641) (lf 2023641)) (node (lf 66528305946681) (lf 6936615357632695353352) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1026915284114751620) (lf 918841538850160698) (lf 9445795919713545322558) (lf 1026915284114751620)) (node (lf 7084410014100092207262) (lf 1008893185466564638) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 778271) (lf 8265006136212335362102) (lf 778271) (lf 778271)) (node (lf 70926621089889) (lf 9445831918823750402056) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 9445588727742406836238) (lf 11208302727)) (node (lf 34637770743847) (lf 6420241640352802766872) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443769480) (lf 105564659515436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751456828358694338600) (lf 112158508449868) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1225023080049508360) (lf 3178869) (lf 7010591501604692099110) (lf 1225023080049508360)) (node (lf 105015642841255) (lf 8265060162915189489688) (lf 105015642841255) (lf 105015642841255)) (node (lf 62127843418185) (lf 819750798014988334) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084202601) (lf 950367284923760682) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12550627475) (lf 107213658980392) (lf 9002857885863061717048) (lf 12550627475)) (node (lf 1423205656064114732) (lf 116558836432926) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6510288969) (lf 123158187999296) (lf 6510288969) (lf 6510288969)) (node (lf 16846250171) (lf 6936723444023752441864) (lf 16846250171) (lf 16846250171))) (node (node (lf 8486322024707295297670) (lf 954873085252239432) (lf 9445831971600308535400) (lf 8486322024707295297670)) (node (lf 12953575609) (lf 783718701655769128) (lf 12953575609) (lf 12953575609)) (node (lf 876647) (lf 7379562422871689527354) (lf 876647) (lf 876647)) (node (lf 3514795) (lf 828753594659684364) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92919001325701) (lf 3408207) (lf 9445588731040941719572) (lf 92919001325701)) (node (lf 12819226791) (lf 7527055291976643887128) (lf 12819226791) (lf 12819226791)) (node (lf 51132458639373) (lf 7379535393577343860780) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846282987) (lf 1144037459111116896) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876947) (lf 3391869) (lf 8707908129171172032550) (lf 10268876947)) (node (lf 31339772715033) (lf 1008889887468552216) (lf 31339772715033) (lf 31339772715033)) (node (lf 123159329734856) (lf 8265060175009817395246) (lf 123159329734856) (lf 123159329734856)) (node (lf 16846332147) (lf 950367286131720252) (lf 16846332147) (lf 16846332147))) (node (node (lf 999903581552459918) (lf 13087752250) (lf 7231979464182001549372) (lf 999903581552459918)) (node (lf 69823350956063) (lf 7527109338470707314718) (lf 69823350956063) (lf 69823350956063)) (node (lf 614427) (lf 13691125836) (lf 614427) (lf 614427)) (node (lf 115457138711701987074490430) (lf 8707691939896383438856) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12416524453) (lf 954876383787122766) (lf 12416524453) (lf 12416524453)) (node (lf 97926681115943859833552900) (lf 8264961092519480180776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 9371954898024021098554) (lf 1990819) (lf 1990819)) (node (lf 3473689) (lf 846777889042399244) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204363) (lf 3244331) (lf 1062977062656868364) (lf 1204363)) (node (lf 129205167055019) (lf 6198817661073102192664) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729259987013) (lf 8265060171711282511912) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 9371900858127027437632) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797121270128132100) (lf 3375457) (lf 9445534696641506197540) (lf 9887797121270128132100)) (node (lf 12886327464) (lf 7527091320773662916632) (lf 12886327464) (lf 12886327464)) (node (lf 100948774286038799349235726) (lf 9371864818334892130348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1067481769849749676) (lf 116011630624780) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6715326495144419672198) (lf 864780748853870616) (lf 8781505956480817807402) (lf 6715326495144419672198)) (node (lf 1531963) (lf 756691607138664478) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834406036) (lf 95665834098734) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 1153051261945249900) (lf 8121147447) (lf 8121147447))) (node (node (lf 1466531) (lf 17046986878) (lf 9445795918614033694780) (lf 1466531)) (node (lf 106115691307167) (lf 9371846796239801221150) (lf 106115691307167) (lf 106115691307167)) (node (lf 6241820749) (lf 1015920) (lf 6241820749) (lf 6241820749)) (node (lf 70927023808625) (lf 8560226073697495678984) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10000343173) (lf 3391803) (lf 6936804512115580141582) (lf 10000343173)) (node (lf 59927477723149) (lf 6420223625954293252120) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035269) (lf 92367299215400) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 927851481917931592) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837190347636870) (lf 3244397) (lf 8707908128071660404772) (lf 927837190347636870)) (node (lf 34638441930803) (lf 7822284261949826400280) (lf 34638441930803) (lf 34638441930803)) (node (lf 1712209) (lf 112161863598126) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 1071972720797663268) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 972878684850667668) (lf 954870333990141982) (lf 8707718984583891894322) (lf 972878684850667668)) (node (lf 7010609527555859234970) (lf 6862972508620426952734) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728663) (lf 112162668904506) (lf 1728663) (lf 1728663)) (node (lf 113643749955258445950812216) (lf 6936642379230459625480) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 88859811120685952419553314) (lf 107214866939962) (lf 9445669822222513602628) (lf 88859811120685952419553314)) (node (lf 1581121) (lf 86869472575518) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 9371864823832450269238) (lf 1826975) (lf 1826975)) (node (lf 141304358772929) (lf 1153002877057400844) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 9003056021156922195982) (lf 13355835527)) (node (lf 61027123585067) (lf 7527046284777389129752) (lf 61027123585067) (lf 61027123585067)) (node (lf 7181295691) (lf 116559775957036) (lf 7181295691) (lf 7181295691)) (node (lf 1049465172316979368) (lf 1144027563506499662) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3422773267) (lf 3309941) (lf 7010609516003201613862) (lf 3422773267)) (node (lf 135801968418983) (lf 9371864807339775852568) (lf 135801968418983) (lf 135801968418983)) (node (lf 7583965261) (lf 8264979110216524578862) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695761) (lf 1071972721200316458) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14765211796) (lf 918828892922937388) (lf 9002866893062316474424) (lf 14765211796)) (node (lf 12685107373) (lf 10604216350) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 139650862661696) (lf 5973286937) (lf 5973286937)) (node (lf 70926889492541) (lf 6789167505832317108232) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 57727112241189) (lf 109964249989192) (lf 57727112241189) (lf 57727112241189)) (node (lf 17248559293) (lf 105564391079976) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 864793391090106426) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 1153012772662198284) (lf 3178765) (lf 3178765)))) (node (node (node (lf 756688309476966532) (lf 3539279) (lf 6789149506826970382372) (lf 756688309476966532)) (node (lf 16040583343) (lf 783709906099617816) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939109294114897932) (lf 837764097012875308) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15772246187) (lf 139646433460336) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235077) (lf 3506557) (lf 6936777505910978658346) (lf 117108257235077)) (node (lf 66524816023593) (lf 83571206127640) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728707) (lf 7822347324439237607470) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 1098994320172548156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4362330137) (lf 13423370312) (lf 9445588753031174275132) (lf 4362330137)) (node (lf 34638576082975) (lf 837756400431480862) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810635) (lf 116562057658446) (lf 1810635) (lf 1810635)) (node (lf 141304358985919) (lf 7231970428395444469768) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 128104447385737) (lf 1008922877850550356) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377247941) (lf 8264979106917989695528) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315726437) (lf 7822320312737077985344) (lf 7315726437) (lf 7315726437)) (node (lf 3473695) (lf 1098979471933243404) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 1044938474622779404) (lf 90119)) (node (lf 1400875) (lf 123158389456992) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 7600923341861002149928) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 8265060184905422045248) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3490133) (lf 8781397866791225835556) (lf 1138699)) (node (lf 131404458746023) (lf 105563317338136) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323589) (lf 7822320301741961707564) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930605) (lf 950373879711924232) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3691192343) (lf 3473791) (lf 8707691958588081111082) (lf 3691192343)) (node (lf 11511308765289750265880) (lf 6420223629252828135454) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 64327135043605) (lf 954858786031042606) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724918087124272316500) (lf 1062965523690389572) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 532505) (lf 14228414548) (lf 9445615774628938547260) (lf 532505)) (node (lf 69823216672799) (lf 7822284265248361283614) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 139651802185806) (lf 1728715) (lf 1728715)) (node (lf 140204310388927) (lf 9445579717244617195528) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 1153051255569743884) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 6862900447727854010392) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 57729259970569) (lf 927833890537193512) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 105561170247744) (lf 7449944167) (lf 7449944167))) (node (node (lf 43433863667727) (lf 3514795) (lf 9445561718239270469668) (lf 43433863667727)) (node (lf 11289920813158002606098) (lf 9371765728147973521432) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 131405666967751) (lf 954857686519414828) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856700463) (lf 140751649374220) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3825410057) (lf 954870333587488792) (lf 9445669807928862441514) (lf 3825410057)) (node (lf 94905178124558541550600218) (lf 7084324430306089467934) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 729111) (lf 109963377180726) (lf 729111) (lf 729111)) (node (lf 17114783927) (lf 828737101985054728) (lf 17114783927) (lf 17114783927))) (node (node (lf 10773348921001831055364) (lf 918841538581725238) (lf 9445615775728450175038) (lf 10773348921001831055364)) (node (lf 105015911243935) (lf 9371864810638310735902) (lf 105015911243935) (lf 105015911243935)) (node (lf 1843421) (lf 7527109351664846848054) (lf 1843421) (lf 1843421)) (node (lf 70927023611969) (lf 8707908112678497615880) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13221798021) (lf 3162431) (lf 7674692289463813898254) (lf 13221798021)) (node (lf 130304812884139) (lf 7600815246673852039192) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107668971721) (lf 7084333445201925619756) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129454243913) (lf 109959485259848) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5435940877) (lf 3342703) (lf 9445795905419894161444) (lf 5435940877)) (node (lf 93696104730989123407757334) (lf 7527172385566955733016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53331750412361) (lf 11677925422) (lf 53331750412361) (lf 53331750412361)) (node (lf 1076488969238724782) (lf 950362886608748582) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302683) (lf 107212987924510) (lf 9445795913116475555890) (lf 1302683)) (node (lf 1548349) (lf 783713204902936606) (lf 1548349) (lf 1548349)) (node (lf 2023575) (lf 12483231802) (lf 2023575) (lf 2023575)) (node (lf 8523849851) (lf 6789140484234552836104) (lf 8523849851) (lf 8523849851))) (node (node (lf 100616656707719) (lf 1008911880586788928) (lf 8707908152260916215888) (lf 100616656707719)) (node (lf 4362575929) (lf 1144001175227432990) (lf 4362575929) (lf 4362575929)) (node (lf 1013431976714764496) (lf 1008906380142968886) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3187075) (lf 846766893925957644) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2751668233) (lf 3424585) (lf 9445831922122285285390) (lf 2751668233)) (node (lf 61027123585039) (lf 774702707113295896) (lf 61027123585039) (lf 61027123585039)) (node (lf 8634004080183119200394) (lf 139649520484396) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 1144030862041284692) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013756563) (lf 3449251) (lf 8781496947082539794470) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 9371873814539030609944) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 114912858317001) (lf 7600959373956556062766) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488510992464) (lf 1062965522482430002) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1302559) (lf 11678277678) (lf 8781695115361749106744) (lf 1302559)) (node (lf 35738356244527) (lf 7527091324072197799966) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272265) (lf 13422690376) (lf 15101272265) (lf 15101272265)) (node (lf 114852675792889672121417788) (lf 8707628889501600137224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 57728185999397) (lf 954875284275494988) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 123156577386536) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 918836586887086138) (lf 1990887) (lf 1990887)) (node (lf 3293455) (lf 936842186350477324) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1153024867290284044) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 13087211632) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302198343) (lf 7527172394363048755240) (lf 5302198343) (lf 5302198343)) (node (lf 15906709733) (lf 9371864829330008408128) (lf 15906709733) (lf 15906709733))) (node (node (lf 10403045515) (lf 3424599) (lf 7010528450110397169700) (lf 10403045515)) (node (lf 12953444525) (lf 116558433779736) (lf 12953444525) (lf 12953444525)) (node (lf 990906280989769924) (lf 9371846803936382615596) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 110016382146554406048989228) (lf 122606552645644) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10268893319) (lf 878294296514854936) (lf 7674692304856976687146) (lf 10268893319)) (node (lf 101717107875993) (lf 7084306415907579953182) (lf 101717107875993) (lf 101717107875993)) (node (lf 102762974708232082422267924) (lf 1008901981559586862) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443654372) (lf 1071984268823871592) (lf 16443654372) (lf 16443654372))) (node (node (lf 303139) (lf 15033983072) (lf 9445669817824467091516) (lf 303139)) (node (lf 106115691405495) (lf 864777998195752990) (lf 106115691405495) (lf 106115691405495)) (node (lf 1663131) (lf 14228095060) (lf 1663131) (lf 1663131)) (node (lf 9445881518900173848766) (lf 9002866866674037407752) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 6936714440123032567822) (lf 4630585349)) (node (lf 59926403964965) (lf 7600770210677578252312) (lf 59926403964965) (lf 59926403964965)) (node (lf 99135754527527676485861384) (lf 1008898683024703528) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 6912794663) (lf 1144019866925072448) (lf 6912794663) (lf 6912794663))) (node (node (lf 113811198697611) (lf 3342691) (lf 8707709969688055742500) (lf 113811198697611)) (node (lf 133603213598867) (lf 837753101091291160) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405532717199) (lf 94566322470956) (lf 131405532717199) (lf 131405532717199)) (node (lf 110621361578709332567834670) (lf 1062965520066510862) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 101715094462613) (lf 107212585271320) (lf 9003074050948594499626) (lf 101715094462613)) (node (lf 103916399583387) (lf 7822194193255813709854) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777875) (lf 123157516910646) (lf 1777875) (lf 1777875)) (node (lf 70926621122665) (lf 1062924286097981448) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1026915284316102818) (lf 107214598438966) (lf 9003056047545201262654) (lf 1026915284316102818)) (node (lf 140200551833775) (lf 954849990474891294) (lf 140200551833775) (lf 140200551833775)) (node (lf 794719) (lf 837769594571014198) (lf 794719) (lf 794719)) (node (lf 70926889525345) (lf 8781713103371979554824) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 2617368583) (lf 3375425) (lf 9445579720543152078862) (lf 2617368583)) (node (lf 130304812884133) (lf 756688308335345688) (lf 130304812884133) (lf 130304812884133)) (node (lf 7969930299079227113608) (lf 9371729710346070769708) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 1008918475039309900) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435924489) (lf 3457393) (lf 8707628905994274553894) (lf 5435924489)) (node (lf 135802102669491) (lf 900803496411463704) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510223439) (lf 7822239238048180518958) (lf 6510223439) (lf 6510223439)) (node (lf 62129856946281) (lf 950360687853895722) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671579283) (lf 13087604776) (lf 8560136028093227171896) (lf 10671579283)) (node (lf 1423172670715281452) (lf 109961766567966) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 5973385289) (lf 112163071557696) (lf 5973385289) (lf 5973385289)) (node (lf 17114816747) (lf 8560027915313891016712) (lf 17114816747) (lf 17114816747))) (node (node (lf 8486322024707362447522) (lf 107215269625920) (lf 9003074085033454960744) (lf 8486322024707362447522)) (node (lf 106115691421881) (lf 95668786282536) (lf 106115691421881) (lf 106115691421881)) (node (lf 843877) (lf 1144014369366868022) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 1062939679260966924) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79791760605869319544422404) (lf 3457357) (lf 6936804515414115024916) (lf 79791760605869319544422404)) (node (lf 12819226795) (lf 6862972505321892069400) (lf 12819226795) (lf 12819226795)) (node (lf 59928820162629) (lf 819749698503360556) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 123153624727648) (lf 16846266603) (lf 16846266603))) (node (node (lf 10182981044251920580612) (lf 3187075) (lf 9445588740936546369574) (lf 10182981044251920580612)) (node (lf 35737953558569) (lf 954846692208443416) (lf 35737953558569) (lf 35737953558569)) (node (lf 114912791199944) (lf 900815591307804718) (lf 114912791199944) (lf 114912791199944)) (node (lf 1990771) (lf 950367285863284792) (lf 1990771) (lf 1990771))) (node (node (lf 105014031999119) (lf 107214061568046) (lf 9445795916415010439224) (lf 105014031999119)) (node (lf 35738356211743) (lf 819742001653530654) (lf 35738356211743) (lf 35738356211743)) (node (lf 761931) (lf 113263388508236) (lf 761931) (lf 761931)) (node (lf 115457138711704186634747998) (lf 7010591485112017682440) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 12416524455) (lf 112163273244748) (lf 12416524455) (lf 12416524455)) (node (lf 46734143692805) (lf 139649252048936) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925315) (lf 1008908578629353530) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 846774590507466764) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 1153029265336860684) (lf 1204359)) (node (lf 102815948431499) (lf 13087244408) (lf 102815948431499) (lf 102815948431499)) (node (lf 13893165191) (lf 900812291967615016) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 8265096213702441074752) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624500363) (lf 3391835) (lf 9445498667844487168036) (lf 13624500363)) (node (lf 105564794618024) (lf 10201563160) (lf 105564794618024) (lf 105564794618024)) (node (lf 1062970472298815684) (lf 918828889500385324) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307833233580) (lf 116010825220108) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10671546503) (lf 13087473688) (lf 9445579735936314867754) (lf 10671546503)) (node (lf 101717040758936) (lf 8264898036627138740254) (lf 101717040758936) (lf 101717040758936)) (node (lf 134704470204565) (lf 95665565597742) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443539668) (lf 1099008065611399276) (lf 16443539668) (lf 16443539668))) (node (node (lf 1351843) (lf 1597560) (lf 9445777904215524180028) (lf 1351843)) (node (lf 106115691372719) (lf 900806794409476126) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321749) (lf 15033401440) (lf 6510321749) (lf 6510321749)) (node (lf 70927023841393) (lf 8781532959386884407304) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2483200005) (lf 3277113) (lf 8781397854696597929998) (lf 2483200005)) (node (lf 33538124849165) (lf 711652312061558808) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614601) (lf 92367030714408) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257831) (lf 918844282663174216) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198828687) (lf 3260777) (lf 8707718976887310499876) (lf 113811198828687)) (node (lf 1089973376418857106) (lf 7379562404179991855128) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8781650092566125297806) (lf 102266258800686) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485231) (lf 1004406082002976804) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119309428007061) (lf 878301993499017246) (lf 8560118010396182773810) (lf 119309428007061)) (node (lf 138001528610987) (lf 9371720695450234617886) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777815) (lf 139650191573046) (lf 1777815) (lf 1777815)) (node (lf 70926621024313) (lf 7674485120582419595272) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1368103) (lf 954870335869190202) (lf 9445804926912800079934) (lf 1368103)) (node (lf 9371810785588751548590) (lf 1008893186003435550) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1843423) (lf 864791192335286326) (lf 1843423) (lf 1843423)) (node (lf 70926621089857) (lf 738668406630367244) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 9002947934765865107470) (lf 13355786375)) (node (lf 25841409253391) (lf 94568200896536) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560262142083443753096) (lf 109962706092076) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 112158508515404) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1204243) (lf 3195253) (lf 8560118003799113007142) (lf 1204243)) (node (lf 105015642841239) (lf 918817894384107544) (lf 105015642841239) (lf 105015642841239)) (node (lf 5436448841) (lf 9371765740242601426990) (lf 5436448841) (lf 5436448841)) (node (lf 62129856913489) (lf 950373881993625642) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550627467) (lf 11544059948) (lf 9445579743632896262200) (lf 12550627467)) (node (lf 1423205656265465900) (lf 123155906297886) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 8120967257) (lf 12885819456) (lf 8120967257) (lf 8120967257)) (node (lf 1144052310303654074) (lf 7674593206973476683784) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1384489) (lf 1008916280780783688) (lf 9003083094431732973676) (lf 1384489)) (node (lf 17248559295) (lf 9371729708147047514152) (lf 17248559295) (lf 17248559295)) (node (lf 942183) (lf 7527136375461634375738) (lf 942183) (lf 942183)) (node (lf 3547567) (lf 846767993437601804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110511187370117) (lf 3440975) (lf 9003074038853966594068) (lf 110511187370117)) (node (lf 11745419407) (lf 7822203197156533583896) (lf 11745419407) (lf 11745419407)) (node (lf 59928551661581) (lf 7527109346167288709164) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1144037459111149664) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408787) (lf 3416479) (lf 9003074048749571244070) (lf 14295408787)) (node (lf 66524279136297) (lf 1008889887736987672) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728595) (lf 918829989548884014) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1044951124644003900) (lf 16443662515) (lf 16443662515))) (node (node (lf 999903581552427150) (lf 12886237248) (lf 8560145037491505184828) (lf 999903581552427150)) (node (lf 34638576148527) (lf 7822257243650597011486) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608356753915930) (lf 13691191372) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457101795695841518534718) (lf 9002839845076273135624) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 11342749833) (lf 113262784806990) (lf 11342749833) (lf 11342749833)) (node (lf 117111747322053) (lf 819747499211669544) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 1144016568390123578) (lf 1597603) (lf 1597603)) (node (lf 3490073) (lf 855785088431357964) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335435) (lf 3309867) (lf 1099005860212703244) (lf 1335435)) (node (lf 6862972516324592599178) (lf 6346391613663047041048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 40136939708425) (lf 918826690477129768) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 1008911877164236864) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3408225) (lf 6936804524210208047140) (lf 1171471)) (node (lf 12886311080) (lf 7600878297068635340824) (lf 12886311080) (lf 12886311080)) (node (lf 100949364644900102929465358) (lf 927836088755142700) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307430383788) (lf 127557509644300) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1253401) (lf 878307490654584856) (lf 9002866885365735079978) (lf 1253401)) (node (lf 34638710399027) (lf 9371702681051725103134) (lf 34638710399027) (lf 34638710399027)) (node (lf 9003002017000365523092) (lf 1144009971320422446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 1099009165123027054) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351717) (lf 17047249022) (lf 9445804925813288452156) (lf 1351717)) (node (lf 140200686117039) (lf 8265060166213724373022) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389369941) (lf 17046683760) (lf 8389369941) (lf 8389369941)) (node (lf 70927023808609) (lf 8707800026287440527368) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074084997) (lf 3506491) (lf 7010591488410552565774) (lf 11074084997)) (node (lf 11611234469) (lf 92369177608216) (lf 11611234469) (lf 11611234469)) (node (lf 114912455598217) (lf 1144006672785539112) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 8265096218100487585864) (lf 16577781927) (lf 16577781927))) (node (node (lf 927837191354310794) (lf 3309933) (lf 9003056033251550101540) (lf 927837191354310794)) (node (lf 31339772796967) (lf 8265006119719660945432) (lf 31339772796967) (lf 31339772796967)) (node (lf 44535523156041) (lf 113261375242286) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407143362735) (lf 1098994318561935396) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7969822186296669536392) (lf 1008913529518686238) (lf 8560226096787239862322) (lf 7969822186296669536392)) (node (lf 9224227824150620029098) (lf 7379481342685233922078) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023647) (lf 113262180548666) (lf 2023647) (lf 2023647)) (node (lf 113643491687329514818043960) (lf 7674512142180183867400) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88859811084653856798556166) (lf 107214866972730) (lf 9003056050843736145988) (lf 88859811084653856798556166)) (node (lf 35738356260921) (lf 86869741010974) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843297) (lf 7822347328837284118582) (lf 1843297) (lf 1843297)) (node (lf 17249059040) (lf 747687700647411724) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 8781713106670514438158) (lf 11208417415)) (node (lf 61026049810447) (lf 7600833261072361553944) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 123156845821996) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 1008922872280514644) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10134659219) (lf 3252619) (lf 7231970444888118886438) (lf 10134659219)) (node (lf 105015642742935) (lf 7822347312344609701912) (lf 105015642742935) (lf 105015642742935)) (node (lf 62128917192777) (lf 9371783754641110941742) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186193) (lf 1098994318964588586) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 120958896783508) (lf 918841537910636588) (lf 9445588750832151019576) (lf 120958896783508)) (node (lf 12953559213) (lf 139648580960286) (lf 12953559213) (lf 12953559213)) (node (lf 8120901657) (lf 112163608428616) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366077) (lf 6936741458422261956616) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31338833174537) (lf 109964250021960) (lf 31338833174537) (lf 31338833174537)) (node (lf 17248559289) (lf 109962437656616) (lf 17248559289) (lf 17248559289)) (node (lf 1990885) (lf 9371810782835944980538) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 801734195516096524) (lf 3244301) (lf 3244301)))) (node (node (node (lf 900803497552822404) (lf 3375445) (lf 6936723459416915230756) (lf 900803497552822404)) (node (lf 16040452239) (lf 783709906368053272) (lf 16040452239) (lf 16040452239)) (node (lf 114912724082885) (lf 9371783753541599313964) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 139646433460344) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14295408773) (lf 3359103) (lf 8707664936990316838954) (lf 14295408773)) (node (lf 66524816023577) (lf 1143997876692451352) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990867) (lf 927837188803641390) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 1153037515701092412) (lf 2007157) (lf 2007157))) (node (node (lf 6509813785) (lf 13691543628) (lf 7674728343549600366652) (lf 6509813785)) (node (lf 69823216705583) (lf 9371783745845017919518) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056413) (lf 123159127523406) (lf 2056413) (lf 2056413)) (node (lf 141304358953151) (lf 7674692286165279014920) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12416524425) (lf 116561319690324) (lf 12416524425) (lf 12416524425)) (node (lf 117111747289221) (lf 837761897989619752) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852597349) (lf 900825486644019264) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 1153022668266995724) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p34111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa5a937c51524db065c30a81aea48723bc40c48d99efe18241f18f711f4a48cc3ad87310e16236446d87cb0f9a210c42f835707ea08f411884691f3e490c7b1526b8322499479f851512ba3dc406c86f1057e0a9c41287c710b22354935821d1f220f8c30480390a0e1c1c1f98733083619847ce526b8a2a25747b882bf03221bc49328f3f01b20a9c41287c71066075c0fc8f9d0e6649a68f28306a4cb14540cb804324ca3e7c30d81b4a4cf23c4413525f832a078415f925ea4cb3cac34080430a2a25740cb81b50c2a188430f8f91092211dc7d18f711f3a1ccc6bb525f88ae0024153524783a2320600a8222892f14dc1744491892e15f42484515832e08a41258249047e3e7c7bf8f2b1ec619a40458c81248e3e441f286210366075c0f681f503f20a4c7ab8f711f3a18a428a8f3f24be499420487e124b149962fe83e50a06145c7d1875f0e661c2c46b88d90f921f2c45988bd0caa1a4420d8469080d49661f292590815497e0c980d701c63dac19182bf0422207446f88290545496601385ad08c6124a3f0c017082a04042b584548a2b3e742fe83e50cd23cac7bf822901d600c492c925f1ed61f8423484070816158c28a8455082a48340b147e18dee022c3348193013a1f743f087c70f9e206445f82110d220c741a482b70e2a353c07385a902c5497e7d1875f1e7e00c4045866904523a1c92f869124c7027445f926191361f8292fc3e508d2101c205925d8ac6496e2d5851ca4b300c41f2808b03260c8c06c821110321f1c3ee87eb013a03c42348503081549069208818a4af1f7c42ec8df10b9491e795803504963e7c23b860507c609247bf823f1ec632040458669032608a40cb92570366177c30f8fa30ebe1a4445d88bd0f8e1f2c40c885d04220fd418e83230a0e3dac9238f3ea4af3cac01a824b1f3e11dc124823f1ec6022c114819703da07e47ab8f9d0c52495c920c7c72481495e7cf8f2b0c0a0f8c045866903263dfc40c88a90422176418e83230dde3dac15b925581c6039c0ad4c81811619a40c98229032e003c014804700863e4479f83e30c0a11dc04e87dd0fbe1f1c3e5881910ba08441fa831d0646141c7b58fa318d71bdc15b495d83ea065c10e8f9112ba06bc5e5c0431e7e3cac014800f001a0f8c0cb85dd0bbe17ec30a861b0c3e3e747cf8fa308ee141c1fa885910ba1f1c3e5880f11521f7c5e58f631893022c11a809c9797088c129827304e209b47d08f371eae199c313804f032217640e186f105760ad47b5495d83ea256e0cb81ac843b065c02386210361029e624895d04b209947b18f37014e024410f40a78cf23e843398f9f0cfa19ec3328e871d12087462480a71eae098c7c48331066a3dac2c9895b190231aa4adc95b057e06e47b88bcb03ea08047a68f9d0c0e1b3c34781a324a722f464ac8df100d32061c783a319022cac0c285a71929029e33c867d043a31240538fa10ce63e7c2f2895d00b607440f98f9d0d9e325a053cfa11d123cdc25b826719223e2435580a7193a0eac59552518c0e00dc0d4524f8cfa025c112524d8dee0cb415b524b865a3dfa924c6f7056e003c0da524781c60ada922c3d906c1490e339869ca4831f7404e523f9e6e3e840488679044548f619482b10566003c2ef81b48d3f168c2b085c68d371a6c2ee869ea477093434b52358326013c12b81be8ff7198431891f31f461cc41008f70818324043fd40bf817e00540604e3d8dee1c4a719d2351c6638dc2628e3c9c6713742688e3294830bf417982ff148148ce7bf8fa507923dc28ebd1d7246548e63d487950f5a38aa91bc19d0292053415b523589c6135c2658e4aa3af475c8e786d123a948ce8eb91d2a4632a540348d68a45f013431481be979b2f343268c8aa3af475c36d86cf23b5475e8eb86d523b148b632c81f90c1e0942915c0970b2548a637b8f978c221c325cbc0930b2521a60488673044d1f5647288e710a5198e3318b111732192c5cb47d391d223ac3e987d510d21fdc216852b02553d86468886896372d3c5ad864916b1108e58d82591f42108c7cb4b1b9ec6108c7b046638cc62c6c3248b188cc719343278bbc8cc3198c2ed8660a44f16dc27d85610a914896080815ca44716dc274845f096948860a38170897316e425c521f8322063c0c9907aa43b0a0490c521b888210c42a452198cf21b1a90bc331057217b411347558cf6088a3a9c7550ea617e290ad1f502f2484e0a8802688af18a40e0445188ae14cc2285211832e483e31081b48cef19dc33a8592a41b05240a58026a41715ac0a05209913e481e47b8880a40b23dc44f5203832e066410252018b7615243bc85928f0716ec2a487830b2521ee3ea887aa3ff16e4209845f09ce12d225cc413097147f620985b709d612d28fdc7510f1947e62db84ed0b4a1712365c7510df60ada364c679044d0cfe36585e50d91050e10f8223029a19ec33e85928273050c29b8138865f0cbc04a8224867b0cfc2c8833ca3ef19a434646b18c4e19ac35851f58226053c0bc51f38c2219628f8c15302e547be4cb89930bf147b62af82f90e7947ae36b86d3232115b62b6818d03022eda2b6cb8d03063882290c4f90a4215b428651e9828e05ca8f3ca951ab20bc469951e59e7e048c7b851e3808606d28f0c19304ba0c8410651df81c60ad28eec18f0349) (ReplayFast.packedGroup 6 0x1b1c0b3849901514ae60ce85e50bda075400b82b8a56f3e847c491e18cd6478295acf6b03494ace0538f4d031e4ac60d092a9814e3d347b5c0331e5520a60c7860b03451f2e333868c8ba72064407820d0416175400381be8883201c46f843190860d3a072c08b014e3d347c4818f01ca083c105866906423e7c1268f7e81cb200c0538f4d00663e240c78e871d1220743e5882925523d5c0d481a10ba617ec30386030c1a075c0ec8f9f1f3a3e447b8824d0cc2196c7bf84310882179c2f58633064215240728f6b05860a92072c2cd01ca0ad2957c61306260c6c16682cf026e18d690d85490c6a197a28ac6110a294ab62b185488f8f029c7a685fb0c161f1a955c637014e4aac7a652a9a5523e7431b8803014e3d3401992ab831e06a40d085fb03ae196a954c803014e3d34953c033254b063c30181a8a54701840e952a18dee477a45ac8df11694a7e336869682ab055c0aa8026a53b064c4078819037e001c10747c990221f2440d929ba52e083a94cc75f19914a5e0458f2aa52b14b439e888b12022382949c81d102648d2948c66b1f4131b68f28302989b31340e28c6ca51f0c741a7528d9e563e7c1f28f91092211dc4c0528b8c6249ba944c191057e0a92943c61b0d2d4a16076834f023e0ef418a52839f3e1d7c1aa528184a6064416081bd037618ac0278fa1050a3cda8f1c3e30c12141c1fa448b832e478a241c48b0906164a412c8ef10491fe6190834e8faf1f5c3fc527f8f020eda93cc46924f106ce0cb8615036549f630d927b832e06ca93cc5030a0e49de2058f90a4eb01742a4527387ca102a938c0610a9149be3c086c4a4d7231446d52699f22124423b8cbca4cb016c0e8524d8c6e3e72925c61f035f065c0d752499f4623060718c6a8fa31f44460524791de203a91fc197008e18840d9523d8c62196a907c1bf009e3cda5e5c4690139204e3e58812915f17643e888ae94b70f9c02e84b10c7610624b6d24b1ec52576334820c91bb1a5446bc66f0ce2164a0e5c5f9004e072c46b48d99e563e7c1f28f91092211dc4b648d78bf2009c39488b782360ba2413c01d042e0ada3e3cfa30a2b1bdc3874297902203be478881a814f029c0f680ee836b07b40cb826d036a06c42ed85dd248d06d6005800d03a2179411141ad84da0882077c515043a3e440cb81af179606b2053d2651e7e14544ae8f71032e3d5c0c880ef1f46187c14b8f890582029c7bf81af036a075c0fc800d001e011c7ce8f2b0c521f1c3f581bd10221f2440d8827116e3d8c46b924d1ed5235e06c82a2916f022c10986650cd21a5c7cf47eb84aa22dc7b147c79f223cac18e8c6b1ed60c947b182250ce619e47cf84911f4211dc3678d74814f0a5c7c480ef1f46187c28a8197014e0c7418f92491ed5029e0cb85151eae0a5c7c487eb1ec622dc4ae8f71077e0b040778fa30c3e064479588d7014e09cc1388fa11e6e18ac02781c3101e1f1c420834f047a3e7c339869691af14540778fa30c3e20ae0cb800d03691f363e6882a814f065c30f82230ce6029a45bc25304c6098491f47eb8a2a25747b882971f120efc7ab819104aa0c84795808b04620d3c105832ba486210214bc0ef1f46145414b8f9f06563dfc3f58f63046622dc0238f2b11ab3e44248847718b122de0778fa30c3e1454458c19703691fae0778fa3052e0cac7bf861f1eae14540cb826f014f06d47cf8197001a011c1118f2b1f22124433c8477047a029c7d0432b9f3e187c28a8197036a00340238f2b1f22124423b8c59046a3d8c137832b043d0a5e0778fa30c3e3d5c0c892651e7e14544ae8f71032e0a5c7bf83d1036a0d84014831d06523dac06c82bf054620943e387eb107347940764297852e03bc7d1861f0a2a065c7438e8910723d8c339826f0442088c19a8337012e164c2d6869c907308c4795470b904a23bc4194297a4ca14544ae91e50272295a077cf5724ca3cfc28a895d1ee2065c9358f6b01de0aec1608f890e160a5c7ce81f90c2a08740d88f910052141c79588d907ae0a7a3e7d2430fb90a5e28a926b1ed60aec4ae8f7105823e243858f7f24ca0a5c3af875b1f3e3e9430d83d70d2e19cc7b18f711e56479409c8231078e296a385c19724790a5e28a895d1ee21ccc2ff92651e7e078431482970caa106c41c870b11ba1f3c3f7851512ba499479f8f2b0062479407948398a06141c7c8842387ca011c3108408852f14544ae8f710e6617fc9328f3f032e22cc3e488d70e16141c21140ef9eae499479f851512ba3dc407781d703f23e742ff87330c520a5c28185071f220f9402386210812106c32a88b70f9a20dc41c42979eae14540cb829708473e44023920e852f499479f803907d60f8c07781f91f3a18a428a895d1ee21ccc2ff81d703220a5c3e3880f037a20e441a88370f921f3442d88d7116e0fcc38584230ca120e69348f70884714544ae8f710e66108c7cf868718c5108e30d86970cda19cc211429787c617fc42c88b111aa0fd432882970e1503be9328f3f0a2a25747b8821d1f220f8c30480390a0e49bc7ce87330c520784938870b01de203c3e3885911620fd4328829788d21a1434d8f9e81df3dc40f08629032206f422b825300123cfc7b88297077a0c148f2883901de1f3c3f7527183c218a40c888d511ae1f1c3e4880f106a06f41828253077a)) (q (ReplayFast.packedGroup 6 0x3e84046827f1e6d144e0ce863505963d5c1648457057625b47c487eb1886029c7a6803b0c1a063c13982711f423cdc315804f0386203c4778803034a075c14f440b8f8e3dfc31a82cb1eae0b247c4845705520b3c16682bb033a029c7a6818f1f3e08e496e8803100e23bc46f880f10321f7c9688f2b1ec6102c46a87eb014e3d3479580331efe3e7c11c82bb07ca011428992d90202086c18782948a273dfc0538f4d1f3e08e428b92f51f45102e0538f4d033a115c31a82cd05920aa41658f570f8e3e7c96e880311de203c7958033031e0aec7bf823910323e249688f631016226c4308607059e3a1c744821711b2098479b840b0a06483c7c883e5008a144c93a80268817029c7a6818f0c6a0aec3e38f7f04724b7440188ef10320b2c7ab82c91f12203c9688f6308ae085410b819d05523cac40388df0fbe49a423484771f220f94022840b080a009c30987e0a4d3029c7a68033031e027400392690382075c14e52698c523e74100829c91b3029c7a6818f0c6a0aec3e38f7f1f3e08e496e880311de20641658f5705923e2440792d11ec6115c10a8217033a0b341548f2b0066202c44d8861100e237c3ef82cf11b24a6493492d9814e3d340c78045004e012c96c81c30c2618a47ce5299814e3d340198f9f0c0e3dfc281920f1f22145c94c8fa2a5bb1f1c7bf80a71e9a08e4303818f1ed5483e1f1847707e91f1e31a82cb0592115c18e87c7065a3d8c92a920f1e550c6e308831aa41f029c7a68f891eae0954019920ea4ab115c4b6d2ef1e5518d622b80a71e9a4b747cf8635047208bc4b64635a5ba3e7c0538f4d0c6a4bcc7d1860b08ae0c740c78f2b00664b7c7bf832d07b23d8c334808b24aa084296fc0a71e9a3cac01992dd1f3e18d49798fa30c16115c18e818f0ebe4b7a97ac75f18c94bb69218802a5bb115c976814d25b94bce0ce86f705694bb631a92eb833a1bec15a52dd88ae06740538f4d1d0e3a2496e846909063e44795860d00764bac97792eca5e3226c43052ef814e3d34116823712d94bb60538f4d257f063c04e92bf0fbd4bae043808b01123d8c79b82430ce64ba61388222a5bb115c18e80a71e9a063c96e8229049a090c7bf83431ec63cac019808b25d24b9c10886650cd63e849758f9d25ca201c46f884306aa4b0e34a85db0c2e1b147d1878125854bae3078694a5d3029c7a6803307aa207446f880725ca3e74100829d04f6031479b52e7814e3d340c7825304fa4a4410652e5814e4a947a652e3831e06a2970c19d0bbe0ad296fc1a9100e237c4218354a5bb18d40ce82b50bbe17b434e463588ae029c7a6863525aa3dfc19692db9ec64b5e1168f2aa58f029c7a68e871d1218347c8928589061a6231ac0e31e7e115c15780d7063a18d47bf92c71f3e4a149228fa28fdf1fbc0d4889b10154a160538f4d006e063c30581a9100e202446f88c510861fb494252c781c63cfc06b819d258e047c18a831707aa07bc14882931f123d5c3f58c42a58f029c7a6818f24a2202446287ed006e03b231ac0a71e9a038c79f803708ae005c18e819d0f8e0cb41948f631f1218d49075255903a237c40381a503ae0c4a922c6170e1d483e0538f4d031e06a440188ef10322574106820b1f3e19ac046824d1f423cdc13f8c428c6b094c12a8f5703de073228ac66901160394921820e8637080418d4457a48a115c1de83d907be3dfc7d286351f3a080490782cd059e145492a8fa2a56b18443875255814e3d340c78e871d12182c3ad83571086237c40381a90076198490d8f90a41f067492a82b08c6b115c1ef8fa507b23dfc922819d0c6a0acc15886f701c63e8c79f872f258d18d60538f4d0c06115c1ec8f7f07aa3e24922819d031e0aec1658f570c52077495a880311de203c40c863503824b440278f6301223cda31ac0a71e9a063c4078819037a4b4412982631ec61b247d0431b8e260c6c2d585650c6a146a22bd2d705963d5c1648f89057649140ce80a71e9a063c90782b718d63e8c30584571ed73dac0d444578bda029c7a6818f100623bc40792db1f3a18a40ee8457037a013c12982551e6e3d8c0488226a5b7179c2ef82010cb5483e96b82cb1eae0b247c482cf059a0aec92280a71e9a063c007802501ae038c1568f3f006e4b6c7d1920f0e2a140c07887ed118a20243e381a8a41f029c7a6818f0bba17ec30881a91f3a200c31481dd11de203c90752db814e3d3401b818f0c1606a44018807101223bc46f88c5101e1f7c3f680f10a06141c7c892d90bba184c7ce862903ba483e90781bd04aa3d8a96cc0a71e9a063c7438e8908161024234921b1f3a077422b8007013a3caa96bd245033a029c7a6818f05660ac437b80d701c63e8c79f860b006e06a440488c50fda03b408f8314a48b08a496a92451efd4b560538f4d046e3caa969c2711f423cdc315804f03854b4612a8321041a082c2ea800703854b3e3348690a41f06740538f4d031e483c113801d01220ae479b82bb009e0702907c0a71e9a063c1298271241d4b361ea827b05394b2e3c08fa08f971b3c3e552c9882a009a963c6ef0bda177c0538f4d031e182c01b81a91012231446d880711be1f7c382875f1f3e1a5434b846904863cac7b192c581160272961c75b1f494b0640e92bf91be201c0d452b5814e3d340c792b4a57b067400b82b4a577) (ReplayFast.packedGroup 6 0x14560538f4d03b208a40c78f8904aa0b041598f7f11aa23bc40192b0856708a40538f4d031e09347cf85151e5505be0248f71014e3d340ec8229108e05bc1548f630f923e8400781b7108a0acc1268f9f0c0e063c7958033034a2014478883506523e940248f71014e3d340ec83cb10710ace7d2827b001e08a40248f71014e3d3491987ef1f3a18c436280a71e9a01247b882290fde3e7413d800f0552067479582510066183c159880511e220d418287311f461bdc2fc801b0042268c1d880b88f9301247b880a71e9a0764114818f0cd6096431587c90379211613d884882df09ec42381b7001e0124053816f108a3e84424d28b08af081422b484580923dc40538f4d03b20aa47b18229031e19ac12c851d11de200c4228a71078e3dfc0d1824d0c0e3e7a422c0491ee20bc465c4829817201642a4416f9f4a09ec42382bb066601247b880a71e9a076400782a91ec608a40ce83cb02de47943fd831d06523dfc41492a11f4520a6414875b10120d4446288448ff7038c258c19d056105be7b883cb04f6029c7a681d9036e3a1c7448a71148609641028fa1158218c436286c70f0e1e1425784b10b262124514816f0a921fec55f87af15891fee2b387fb158521260c185a7157d0cce199816d0769211e0248f71014e3d340ec83d7052628fc42485a7108d212674485cb108f01247b880a71e9a0764420c18917cd20e60248f71033a0c141818731249247923f7c18f0c061cdc0d18305100a23c441a400f801e3caa3f0c08d04ae083a3e3cfa30ebe0d5a3b6c0491ee20f1c1a7451d84b2147231ac0d701c600da28ec62b253900de0538f4d1e7e00dc41c445787ae0a72205c19d04ea0b540e7400f8cca0aa47b18229014e3d340c780330116003c7cf824d0cda3dfc7d082b3100623bc40c8211041e478418e825304b23e247ab82d525710ace11480491ee2029c7a6818f0352068430181d91f3a4aac7ab40f18e660c12007c0a705521a041288f4d0c0e00cc2f68229033a063c007850306ba0adc06b80e31e7e1fbc07842ab8b461472007c0a705523d343038f63011600cc33285ef0bda1774114819d031e0aac22b800f0352200c477881904220c7415b42ab814e3d343038033257d0aa611480491ee206740538f4d031e09041218f7f1f3e3cac30380330352200c477880f05520b2c1558f3f08160d4c159445788d211dc93b440b814e3d340c78607006606a440488c511b6201c46f87df033a177c2f685f30dde1bdc1138fa3001a021c3af870924f202721a9c19d104e0aec79582411efe01247b880a71e9a063c11482431f3e181c01981a9100623bc40782cb101223143f6880511e220d40ce82270d9217742f28fa106a63e241df840b03ae079c32d8f9c881701246368f7086a70aec79f80a71e9a00cc0248f71031e0b547ab81d90c56070400488388677486c32c4339833a0b5415c92170bce00540ea42cd831e076413181bc8597029c7a6826d04de3d5c7c481d925010aae071822904823dfc1218f9f1e560aa40538f4d031e181c01980491ee206a440488c511b6067415b8c6b0bbe179c2f686ef1f461d7c38487050a061ccc0808f9d001a089c146865a8553029c7a6818f0c0e00cc0248f710352201c46f8843063a0cc47c483bf069d012674484570c6a0b3416482cb05523e247ab87c700920c348f882ab06760a3c1a9825504c23d8c79b8339042e02e4005851286a7012419d828f0556495474486350592115c16691f107be3e9418683bd0f8e3dfc1658f571f120aa415d831d08163d8c19c8243042e3e7c3ae83531082144c477800b108e02e41c581691e6d144e08085ab02c1102e7c480a71e9a063c46a80e591de0394795433ba4aa3a2431a82c908ae0b3402491f107be3e9418683bd0f8e3dfc1658f571f120aec18e819d0fd60cec7b1840b0fc2206c478884907160e340b4876d1e6e09fc7d0440b94aa2c840bf8c4b0b4e172a19dc19d0c6a0b2c7ab82c91f121fac92a8e8908ae0b3402491f107be3e94167833b0f16144c0b48f3704e20c6c62786790815144e5908b3704e6102e3b68fa08637024497442aba4aa01241de87c71efe18d41658f5705923e2415d8457063a029c7a6818f1e7e00dc1a788431082237c477880711aa49440d48f631f3e17ec19c833b048619cc96340498f8e18d41658f5705923e2422b82a905560b3c16682bb033a102c4b688611ec6029c7bf831d1e9a063c2898803100e23bc46f880f108601247d1831b0fd6310c13992d28637090c9414049814e3d340c78e871d120c6c7ce81dd0c5206f40e087eb0096090c10b928d004e012430e870e8a27029c7a68f3f006e063c7438e890a2521860538f4d1e7e00dc7bf818f1d0e3a2411588d511de200c289c1a925ca182c7ce831b1f45102e3e38f7f0c6a0b2c7ab82c91f120aec0538f4d031e102c289822904863d8c795825511aa23bc072451388161f1c7bf8457014e3d347438e890a263e444308f6304563a2474384570f8e102c2898f9110c23d8c31a82cb1eae0b247c48f7f0576029c7a6818f11aa23bc40192a925ca3e7410092ae90c3186419c833b0ce64a12289c7c71efe18d41658f5705923e2415d80a71e9a063c306803b0a263d8c1158861100623bc46ac80f10324b42430c0a725c63d323f0c0a71e9a08ac0c791e10416))) (q (q (ReplayFast.packedGroup 6 0x12e007822900923dc40538f4d031e3dfc0258f6304863e7c7958607006606a4401880711de237c40788bd10860b2c0788fa10cce0d4c7d1875f0f961a343488f9d0da211a423b8fa51f220f2418e835700923dc47438e89077a0efc7c484410a3a174608682d70769147630983e52436100c2038565008a04fa220c6330df20b643bf872a8793029c7a6804b1ec6090c7cf8607031e08a40248f711efe3cac01981a9100e237c1a98fa30ebe210c1e3835086a71bdc0538f4d031e08a40248f711efe012c7b182431f3e181c79580330352202446287ed001e047c0ce844107920efc7c4833106a5110637b80a71e9a063c114804b1ec6090c7cf86071e5600cc0d48809118a1fb4007811f033a0c741a9c40b1e7e0d4c07680d70571102e0ce88c08793012c7b180a71e9a063c1148f7f04863e7c3038f2b006611040d443338d5a3cda078c04b1ec619e40248f71014e3d340c782291efe090c7cf86071e5600cc0d4880311de203c165880711be210c74480f11f4a0ccc7c483bf0f8e08a47bf804b1ec6090c7cf8f2b014e3d340c78607006606a440388df10864a3c37b80491ee2012c7b180a71e9a063c11482431f3e181c79580330352200c477880f059606744138226866719e40ce83310f02089c362833f0122025c31d84b481e3029c7a6818f00923dc430380330352201c46f884307921472072c7310e09012e0248f71014e3d34007811f04523a1c744804b1eae076428a85d125663cdc401880504f623bc478883501ca0a4c102840b1f4218c40788fa524660c0c18482bb0e620ccc7d186250cca19a436286c71f3e1e1425785d30b2518960258049014e039410282291eae3dc47a681d92566200c477840b1f4203c47d2800f023e2014478883524660c243988fa30c221bdc18182bb0c622064103819d031e3cac128808b0cda08442fc831d004a0ae22e9c6110d2a16a4914451d8eba0d5a205c66b0a3903c6072829300923dc40258f570a2a1e043e040e584523dfc0248f71014e3d340258f5703b24acc40288f1106a14542e88f37040e003c08f80e504b23e840788fa5108a0726336825081e30f2418487310e6e3e8c7ce8611247903961148f71014e3d340ec92b3100623bc40c818f2536029c7a6818f1ee2076411492b3100623bc2e9831d100a23c441a880f0a2a174479b827b0cca175433581bd1f420aec5ea80e5076e1b141de83d70c620c247d287371f3903961148f7f1ee24acc40388df1086201447888350f023e9491983090f520d5a025c0491ee2029c7a68f7f045206740c7804b01e2079c7ce86370d5a102c79b8f89011a096c07240f1801e047c11492b31006201447788f1103220d407881c904ea09e495b41c9833a029c7a6818f108e073c00b805b0bce18f415c8f371f420c74046866b04be084a025c0a71e9a3dfc114818f03ae0a34959880311de2064025863d03923e8479b82a98cd6097c0b7c08d041d012e007811f1efe075c11480a71e9a4acc40288f1106a03c440188ef0fca20641468293033a063c74481d5002e012c02d80611e6e02340b78f890552097c7d084b1063a084433286690d8a1b1c7cf8781096a3e9422f8848855302340538f4d031e082c107831d0cca19ac1da92bb1f4105be046836304b6206a078c0491ee20aec16a8303077e3e22007c229033a0aa47b1816f1eae003c02d827701e23dfc42382930c4a07240ea40f181e20aa47b192970f911896078816f1eae003c13b82a91ec601247b882d51f120acc7bf83bf197103c60ce816f1eae003c02d82770c4a0aa47b1822900923dc40788f7f2566201c46f88430392075416a8f89077e1fe20e4c05b108e189402492b3101223143f6880311de20642f381c90c7a3e843358635033a029c7a6818f05720c7494b8210908f1894959880311de20640ce81d1039a18f416a92b68d5b09dc31b81f324c918960248f71033a029c7a681d703ce49340e840f185523d8c795808b014e3d34019824d1f3e19a4303816f1eae003c13b805b045201247b8819d031e0694401880511de23c440c883504220c743128f8906ee09741b38fa10c7a075493282db03e63e743568c6b01e23e8a356ce89003a039c0b980b88c4b0aa47b1824d1f3e19a411480a71e9a063c795808b1032084418e88c302de3d5c007827700b6067416a83d1039a07541db81f30bce189431e876b1f3a0ae47d086cf003a1ab424c80bc801f05bc7ab800f05523d8c0ce8e891e6e211c129825b04be3e247d082d50c7a102c0ea81d7052607cc00b80610d8a1b1c7ce84b50f02117c4308f7f06520ac2430c0491ee23e941e488491f3e1d7436d8e28909308a40248f712566201c46f884307924b0c1ab484785523d8c046816f1eae003c114819d014e3d340c787c91efe211c40d827505aa4acc40188ef10321f94107820b0cd60c747d0863d0d8e102c0ea84990526012c05481670769206e11480a71e9a063c40d484780923dc40538f4d0f923dfc0b78f5705523d8c114818f03ae079c7ce86370816206e7c480e58642082c07288188f930aa47b18229014e3d340c7824d1f3e3cac303866900664b04107416f85523d8c11480491ee2029c7a681d90a2a05bc79b85d1809e095c0c785d1037e173c2ea81a325da1f822e8c18f101e204447788f11006206c0d185d10fc1) (ReplayFast.packedGroup 6 0x174631887888a3b481447a4515914e1ffa288c8a5114e23aa22bc1110e4e0b92220c79b08631d1c3b243cb821a47c21e4c5b70d3d0f160a88172834b00ec0d243c38ac616ac28d43bf8b520fdc28d43578c8218fc2a443538cf21b121a8c751069f1c9c3c543398bfe1cbc32843318332190495140e78bda17c407382b685bb23ac166c8a70fed0ace307865a835b08a434b41a98c2e1a5a0b7c18f064a08bc4ae40a78bce1c3a025c5ed0e1d0126160862b059900de30b869c801f029c7a68f2b006605bc025800f0092063c01b831d06620ca49778f630342022c401880711de237c40c87df10864b9c10886650cd219ac7cf8fa117963dfc961869906a2176c9379232806f05bc02482b31efe4b549598803100a23bc478880f106a0b747b181a91f4a48cc01b82bb107100de0b7819d05663dfc96a92b3100623bc40782dd1ec606a47d28809118a1fb40248f71035a1cc47d186f708160ae406b8036835b0acc7bf92d502de4acc40188ef100a23c440782dd1ec606a47d2883500921fec0d642dd82de012c007819d014e3d340c7826f043e088400e80910bda19e415c83391e6e3e8415d8f5704ca013c0dd41a9809605bc1598f7f25aa4acc40188ef103206a402583d7001e0a6a16dc63d0d890b2e04a85928567012c1e882dc835b3dc48f283cb061106a613e9291014e3d340c7825304f6083c0468f3682df012c0248f71014e3d340ec81e71eae0acc7ce404b809625b402581a902de0ef418e8f89001e01247b8819d014e3d34744835b029a3dfc1a7884311be201c95981d903ce3d5c7ce82db0d5a3cdc0bc8169164506a60b7804b0352075c1de831d2566201c1ad88df08623dfa0d4c00f179201247b8819d014e3d340ec81e71eae3e7431b81d3002e0ad42ef865a82df3e2400780491ee20f0c62a40f18c7a19e464081d480973e2400780491ee206740538e890096075c0b7820501e23dfc1df92d52566200c477880f035231cc4ac83211ec60b2c0d6821f188e4ae400a800d01220df416d9215164d06a60eb819d25aa4acc40388df108601247b883bf014e05bc102800f06a63e7c0d487f91ec50d4e0eb92d52566201c46f884306a63d8c190876c86a70a4402480a702de08147ce800f033a06b410f8679257202447d082bb1e6e1b3c1338c4c81e303c40258f8902de3e74024800f1ee2075c0538f4d0562314c7d283c50fde31541bb8291188503c60538f4d033a003c02580491f1205bc10280f11f3e4b6c0d4c673035905be0eb800f00923dc40ce80a71e9a07cc7ab82c10fd605bc0d48f7f06a63e941e2883886a7003c15841a9833a003c3f580491ee20b040538f4d031e4b54959880311de203c46a81bd1ec618ac9408fa10cf20882025cf89009601247b880a71e9a079c7ce800f1d0e3a240d48f9f0c1e1a5c34d85ed0ce219bc2d692370b25012e0538f4d00963d8c96b83528097003c0248f71033a029c7a6835300960b2c11086731e5608ec7cf404b833a003c927804b0092029c7a6881111e222ac51f91e501c6102c15b8fa30bda1bbc37d86f90c1608844a680a71e9a063c744826d04e209cc7ab8fa1096e18ac5f187910bb21aa45f74353801e2f22025c04b1f3e0124007819d0272038c15b83338bbe17b434b42dd801e0d8216ac60f0c6e07cc32d42b187ba0d820b7c18f106620dc47788c5101e20240de81bb0b9e00040d3404b9f12029c7a6818f0c0e012c7ce81a902de20dc462880901e2068a0d4c0a71e9a181c00780491ee206740c781d703b23d5c31b86ad1e6e03c40d48f630cd2023412d820f103a237c4038f6a835309b410f801503a105be0258f9d01e2029c7a68607023e3e240248f71033a063c0d1880311de203c40c82b11ec619a40d482bb05823d5c31b81f30d5a073c79b825302dd0ac608f8f89001e01247b8819d1d120b2c10f8221002a003400e8021012217b433c82b91e6e3e8415d811104ce0c0c90a8c4506d22c82078c0a701e23d320d4c3c30605012e0538f4d009603c611d8f2a809701247b880a71e9a079c303811f031e068c40288f1106a04e40248f71014e3d340f3819d01c6102c1588fa305761ccc183400f80923dc40538f4d031e08a4007811f009609041268f631f3e3cac30386690066022c0788f9d03ce0694401880511de23c440c8835041e08440d48f8906ee0d9c18141a9809609047b18f2b011608a40538f4d031e09347cf86690066181c0248f7101e23e740f381a5100623bc40c8211063a083c129880711be22f400783d103523e4416e87cb23ee3e8436d8fa50f020edc16a845685bb17440538f4d0066181c0c780491ee2079c0d2880711be1f7c40288f1116620d408f809d0d0a0b747d186f70c3a102c38a8511027d0b760538f4d03ce181c3998759060e19447d282bb0c4e4b2c1db41a9814e3d340198607031e01247b881e7034a201c46f87df066503c6078804b04823d8c795808b014e3d34019824d1f3e19a4303800f045201247b8818f1d0e3a240d4832907a20acc7ab81d9034a200c40388ef11be20643ef820f04a6174416e8f91066711dc04e42dd97961472159c19d05aa18dc0f98275039d06a602582411ec601247b8819d1f1214541598f5704b60cca078c04b04823d8c00780491ee2067429a85470df204fc07182b723be0ca416e85151ead)) (q (ReplayFast.packedGroup 6 0x146a478c11b11df015c2a448e78b461712472c115004d23460229258918f48b433048c58b36485245cc79d1e7d22063ce88808fa715743e941438336050a456c71f1e9922a63ce8c4a834b18340d247e183221f82158c24d056103c60cd80f0914f19bc91d42a783c648ba0ddc19103750a960ca82a685470654152420f832a0a8a0dfc191037d070e0c881c2837b06440de41938326083a105c193041508460c98210841b064c10642138326084a1f8c3e307e10fce1f183f287eb0f8c1fa450f89f2143a0d1c18f034512762d8849c8a1b13e4286450989f214222e0c5af0b811dc62d9877082d716d40b547738b661dca3b7c5b30edd1dde2d98776894716c425144a18b62128224dc5b10935127e2d8849e834f063c0d341a1831e0682449c8a7112521ae453886a90b723c442d480591e22012437c8d110dd223e473888e9137239c472489191ee2242436c8f710d9225648088949077240441d484d909a231a44cc84d1171218e42688628fcf226c3f3484b918a212a41bc8c5106d1fb646287ec8bb323bc45485d8912f22b42ec4577913215da44ac8950aed224644b85768a5b2244296488f911e14b2449c8930a592236446852ca53b18a40e0c191038121962d788648a33158c2d48518a537051c8f6c10d02e51dd62d98774a3c71c748f645d18b7617421e2c5bd07890f0e27d83c2807300e48f142a983260aa218dc19b063549960cc9264a44316f49104869833621a290ec63d24391d560cd8754a3f716ec8fd46cb833a1b2a364c19b0d91100e1f2840288130f9420446fd89fe1bf2197c19b065d03a628080e88363065c0d841d38332074a0eac19903a9087e0cd821e8b9716dc2e545c78b6e171a2e2c5b70b8907460cc81d0839f06640e741cd8332073228fc4fb0a3d146e27d851a88cf0fa4233440587ca1012203c3e5080d12d62dc84b48b9b16dc2e6441987ce1062113c19b044d08860cd8220844b066c11242238336088a25bc5b9096d12ce2dc84b2897716e425d47918b761e423c4c5bb0f111e362dd878c856f067415b42b9833a0ae215ac19d0569477e0ce91de82ef16f40bb41718b7a05c20b9c5bd02e51e2e2dd878a8f1f16ec3c74f898ace3e22356c1990d59493e0cd924e836b08fc0da51f98ace47e28fac5bd23e94a6601386a9021604ea94bc5a70b9316dc2b385c8a5230d1c0b0528f81d60572946c14702320eb40bcc5bd02f147a62de91e8a50b16b40ae5283802e0402940c45f092505d62de8174a4f3237c39e52698b7649a22bcc3b10af149de308870d24eb179c32d526982320ec48f445d18e4a174292ec547027949462dc84130a913e262db925090cf3e244334871914e21c292dc88711f9495630a865ca4a3169427685c6a49b151422a52158aae1eac90a524985ee1c7439e523385c61d9290dc5a5242f13a4246521591ea1d92907c8e30e711f563ea83cca40b10dc04151f791ce219a8f8c74111c223fe48085b311fe1dc241ec74b0b660dec38f87708c4b189441e51e585ee478638e8740869f16f41d8834e8a1713e42854fa38b6e17227d0c64b0c9e32227cfc40f08593e4637688e51f13239c46643518b760d427b8c139027604441894f6b8a8a04ea3facf610fe93cae3a086a31e5623a2443c8a7110d3d8e2db85690b913d5e02e80bc90e724044394f3f8b661c6c79f475983361d627a6c38518e53cfe35286eb0eea149e38288c8858f149c29282c68a3313ec28c43bf89f60efa79bc64f0ab601ac20784cb08593cae37588cf91a2233a1e5c3ab0b760f2a744c5bd07953a1e2de91f0990343942398fd698e706e4163482391a2208a47ac73d05c70b8c47a4c6d8d222142635cb270e79313e324842c989b15142a182e49897167c44042e391ee238a170c2e10a8e0b8a440c7470e3613e42a887031101211e4238738988f03ec088856502792f562bf858106812f2e27c87030a1918d62de863486a30e941a847c9895602fa2bcc5810af21f22440c50d1102221c47b88a711c6240c47e87390ede1b3c3b04b27a40e238a560d20d02b9268e38d844092db13ec92e495d8e8e1bba4acc5a7028e16f4086856923d217244a6c3d302c11bde2d586f68d6f1adc46d48df8e0a2382445c901111614b246dc7210e4a17e246cc5bb104e0e842a3878a90af13ec92d485590ae215246ac0eb02bd230e483887991a221e2460c6490d0a4642455c5bd075647c2452c55b0c921d02441c1470f9521962aa84df0b81218631b865c909f48340b048498156009a423c529085921162de88448a7f14fc2a38845872647c2155c4fb0555200642b8800858b0b14417c8e7105d1fce47387f290871a148ec483991fe240442783cc906716ec1d0878b0b2205ca413c5bb074247a240dc74f0e9a17e240cc5bb0ea20eac3c8451987ee1462407c60f0d2d201e22c84948fff13ec28c4085914e2292041c083001602123fcc6310fef183c32e47ef8d421baa3f5c6b70d7a17e23f2c74906921d923e5c5bd07321f2608c81728f8f051c0b0476d8c4a22023acc67304451c1648088fe8def03ec0af46ef8b661c7c1c387708d5303e407a80268d3f104c22a469191ee23d2346c8830eca239c47c442f885e220447b88648c83239c4414635874604648f844418b661d1c3cd84410ee218ce47a862591ee240a2e9c10d0279) (q (ReplayFast.packedGroup 6 0x36943a5837b107a23fc4818905097a481c44d87f3111e142c3a0812b08420fac322806508a235aa9f7c2ed01d60c2c18893cf0a424e2c38d93ef0b364eac0c48a8ea7df1c6c697883d120a226c39e93af8e06362208ed3af16a9037e06f811ca507002c94153ed80864fae30f88b0a7d34fa41c4837f16c14fa659d838119992226444837b070e2cf2476c79d0d4a46da444c38306ee0e145bf47f195f205ec5dd47d7801a007408045218aae4fa220ec4f9083a21fc444920711161f5c471812b08421cfa287c04524e5107e3ba88df0e81107627c85210a1e107c09587f10fae222c476841c883f107c213888b11c21cfa9f4c5510abe2ba29f3c59d0a1910d622384350a914f962cb850ca7c72bb42ac8e60a7c32a3c0bd8b54a7bf2d440bd8a8aa7bb2a240bd8b4ea7b72bcc0bd8bb4a7871e7c9e153d989ce123a9ebc18915294f5638f88ff91fe17029e9caa102f62daa9e8cb7902f62ab29e7d3cb279b1ed43cf8d9ea797364c3ce8d98a7932d5c9e3c17b15214f160bf8a92a787165c98353c1a7022a529dfca971e4305ec5ae4f1d9e3a1d7c79053bd8c92358a9d7c59f275d4eee1f6850aa4b7496c21853a3a7462bba9d7d3af0e361c745b953af8aa24eac5ae539d82f62bc21fdc3fb273a0c441ad814d01d60c2c17681610afe16542d393af17aa0d0c8ef80e30bda040400682930522088a9d7c39327524ebc9dccd8916aa05fc54752798e8e49e43b853af8aa24ee49dd93ab0e361c749d7817f16e54eee2a88d350e3a4ec40bf8b5ca77315449d693ab1b2d4ede04285c0a76b1cf49d9c5110b814ec69d58a96a75f1c6c38e8aa6a75b1c6c38e8dcaa7571c0c98343fb86b60c2c1ca875107f6477c37c83df0f154ea69d48a3703062bd29d4c189274b05ec5db539da73a0c441ad814d06160a4c14893a502c11d561a0875506794e960a6857f17aa0d0c8ef80e30bda04040068222a73b0c441c983952742169c9ce93a5274f1e543d58d98a74b4e945818bc502fe39d29d2c7991b294e769ce8d970f3e36929d1c17b17614e860a6939f86b605829cece73160205fc5e1539b842a0d0a9ccc5ad02c1086610c85f8a70b36841768a951a8e34cc6d18d8d020e16cc38f883d09f2154c2cf8903120a242490387f3111e142c095840d083e01946b4939702f64e140a38b5aa72f169c9cac1891b294e160428a9502f62d6c9c28a951b1a154c0b98537089e12f42e081611b2a4e4e1ed8fa2a723165c2e0538f8aa24e36381859f260d4e2e6c885510e06167c98393898e3a34da9c3c7a90f2a367a9c2c3cf02c14e0e9b887031b4a1e746ce538182f62d6a9bfcfa3079e14dc0b9537d8f2e366a9bdd1e326f3237c41e51a79a661c0c69a507587b60f3c83a8507234d4dde382883c858b1c7c1628904a6eb16442bf815ca6e7238c3488765068e057a83ac3db079e41d29b8cd8d1b221e546c7536380f60c3c088920a87f705349ac43c387f603fc1e1444da6c6113247fc8ff11394dbe381873ca6db003403f536b8d4a1dd29b4c6a50dd54d9e32286eca50f19cc94353658e960dfc3b85363808249ca9b0c3e90b25107620e873ea6bf0d1c3b2535d8a8e05e2974c37f25d14d6e1cf878a912f225c97883f0a6b31d441a0535785121b1a9aac2790d8d4d4e180864b0e854d462d68592a69f0e6c40d878aa69b002c0e9534b90c620329a4c56926811ad635d86b50bf14d1e30c8406a68b05440568170a68710642a453418b4e3e8a437c8f30ec111f6284886f08f94cfe5938738912b1d2444a533d912623aa99dc10912ba1c7c4478904a3e7184405391f2a673118c24a46f58dea1c3a99bc7510f214cd620984b2a66704440a0447b8ae611ea998c89b23ee3d32997c28524314cb629a854702754cae30e8408a653103c79f52bf8b2e153426983ed257d4c9e0228408a64b102430c8492a64702ac0588026a57716b495d484780d6193c42353218e3e4ac23f7c09f0fde12ea98fc45f09754c763109272a637043491053198af6057a98bc54702814c560868140a627043c94c531187d6142a987c6a10f214c361f586ff0ffd150e2a184baa6170ec40b9530990f2241c3ba442f87da1674217850aa60f31ac28653058df6477a981d25b0ec14b6e96d8906a60302cc91052ff8b4e058297ec54702e54bee2d385670b8d4be62c68494a5ef1c9c1d88790a5e7014403f52e58f521d1c38d92e4a5df0eac976c7510f154ba63528772a5cf1d1c3b752e58d461dba96fc04109214b762b9876e8a5b14b47b0842c91cf158447352db90f2127a96cc7470e361dba377c6ef11be478a96bc15302f14b5601e807e88cf19dc2578466a3c30be48f052d3882612d2968c463091d4b2e0208404a58f192442348e582362392904d2090a114b0e23c886f90de2212960c4a111861dca95fc50b240e227c2e052bb828e057243dc87b11a54ae62d38ac0989f103c62752b78226009a959c71b25631d1c3b852af8b1e12ea955c6850dd14aa630e8406a5472c9c284471788be12ca388c7170bbe1c42950c5a70b8d49662cb87ab0e061704904850ca477051c917c5ab02b948b63a58770a42b1c9c3c548b78c26101a0e2c1c505d1071e0e388b69e9b3d3439c5211808e48427a6c52908553cfe22d849a9897011420349018d4a0e143ba44038c26100a47bc03d0082) (ReplayFast.packedGroup 6 0x4f440c493b0a88f08ec8465445823a0c5aa21c37906ee2ce2a20c27328754ece9d98740a87f330c1048d42a87719e4110407580ea01c4013509b83ee256a7f8d43b213608bc1168ff0a137426c11a8fc2a87743fc844823b1fbd50c665a82f914d5506e30d81aea81f168c2b08fa2a7eb136c2728ad6a72f0f7c18894312836288c9fa8a991116506c18894311446503c9cb8a97152a0c2c541871d023a0bb4549859b0f56155ca1d889f114221b4348889b0e7a229437f8a890ac614643ff8a8b07d6136434284790ae650f63b383470f8d4fd61889431152a503c9cb8a970f560c2c541871d0e8e4fd444e87050ee20e141488a6aa7eb50c41888a97281e4e5c2cd8a950f56155c9fa543b89ca1702a1ccb5b0f562d72a1bcda10f32368aa1ac7b51b3950ce22d8d8690371e343c78725103550c6a078189272d48b638d922ca85f16642e0542d8bc617d4387542b8bc217cc38754298b3213642e05427816602b4013542596b61c745a454238086011c28d54218bd217bc363541f8bba1b1aa0ec1d50e4a18f43c8541ba81e060c9cb54198b561ffaa0bd4170d0e1a1462c54179af250563448c64a82716ac1fd5411833a066c19e8972a81f0474a06c5610b460f7c7d1540b829a0582986c5a1261950262b9849aa80f05dc2c7854509754c363a386850ac2168c7d18793079212f422d92e5120621b43488479261a1d82424c113247647a40a3817501fe045c42454058e1e187428d54038afe16041a153fd8f2a1d1c39e88df0edd0efe2b183bea72f0f641888a91023a05ec5ab93838b561f1a982c34b1b2d484e1a19305067923ae089817702ea045c90946ef91b61e3a08ec40311d64ff408e816582f62d5a0adc15b0b02059208ec40327fa04744758d951b120c2c6978d970dde36642cf8703272e478c9c188e31ae61a442d693f907f60d1c6a194018e921d929cbc1470f264e5a9c1c8270a8e051c8f188e30d224e0c3a285b107b6056a9c1c7610d0a364a377c59f0e061e543a391e30dde238c5ab869108621d841a393f927064ffe6b9868b18bd1ade40d878b0d6e1e3223dc761013611ea9fec18911d54fee44c880ca7f3051c9fbc5ad02bd23ae201831106160bb454a8a91151e2a0c54b85210b2e1c743d587030e7a23ac04293f58b82139454953f38e9623fa9f7c15302e94f0e29b854508a54ec60c18a268e2717b4389414f8e364f0a089c14f022605ca9cbc88b02b94e2e9a583f0a7070d7c0a3815aa6ff1cf41718768a6e3051c0af453f8ea214fc3c5533d895613c297ec45b093d4ade2c6878ca52b045c95b51a58d36476283ac5510ab62b2a419c7bd10653e3e149869a9067222c7d185350a6e20ca445c5810afe0e8497e85b187421e2a296c5b1081e14b239fcd9f0c9235b223ec7490d0a1d9a210c0b702e9100e08e85a727e60bb4188811d26fe4ec49f793f506164fdc94a87110b3a11a42d385c91f4614d423e83cf02ba16443c5933d07da10843818b5d06f24e5c9c183cf20ea100c8d844218aa213e438e850910fe481c471873f0e7a10845ae879516bd10862da810906f2222c8d28421080a01047c7533d969e35ac6b6870326e14a562d393f326fe169c176933d252a1c0c9df5295821216d42d385cb0aa213e438e937f05da4e2c0bd8a97151613a45498a8d0f52103c94a538b8b924f7299ec5c90b96154427c871d16ba288c5a78b510e06041c2748b1b16a64e2c2d8840f26794fde9bf85a707f62d2c0bd8a84a7eb04749bf8b5506224df29f9c3db02c94fbe188811d26fe4f029d8c30b1a6604749bf830b276234b29dcc5a702b94dfe2d3814702be0f6c9bf53b1823a169c1fd830b1a462d2423e83db079e3e8c3888d35234e14d40ae85910f1634dc9b8c795070246e223ec5a702c90fee0a6835b02bd05fe2ce83ed08f9047608e937106160fec5a4830b06220fec697817f15050fee18883fb26e203ac17693b127721c7418882ed27de4e3c9f8c7a90f56364a9f7cd9702fe2a5a9d8d3b116a94f860c48a38a7632d7438e938f0f562d5a08ec31126e204749df53978c92367208ec11d0f7a0c442d3937107f603ac18582ed1f46152c2e493e10b3e1c0c286920711c64e2c58d817b15121924549538b8e861cfc3d4871d1a614e1e5ac938582f62a4a9bec17b151d4dc646c811ca6231c749c74dcd86ee082489048d987be0f643f9c8d90afe1f1a2d7cc950fbd0fee18883fb27811076345876687f72a549cb83d90f8d04761fd8311061604746d08a951b1a34cc2cf8da326fa351c2a980eb107a240c903850b07d64e1208ec11d270e369408e830b0f3a373418583110b5e04742d380eb27062a5c3c98fa30a96159c9c593710b660bb4083841d1ad504762d7830b07f60c4407582ed023a363c6a4938b0aa213e46d28d35152e16cc41e810712062414903889b0fe6223c3a0812b081a191403284211ad63e242b38d7908a61674988538b8e3a1c6c6e9411d8b5e03ac188830b05da4e2c38d938f276204742af8a8e823b0bb4075938b0e364e3c2d38d2d151e20f408389050fe604ac0bd8069023a358c2b38fa307b61f1a9d8c2ed01d61c6c9c793b08b5f0c2c1fd831101d60bb429093cf0b5e348c38e8d49271a4ec61fd8d408b5f0c2c18880eb279e0bb429093ef1b1e365c27c85af0b2e34d438e93b1020e))))) (q (q (q (ReplayFast.packedGroup 6 0x27c40bd8f89125e27ec3de934893c7169c01081670036220405d896f0bde17a450989e113ee3e242e489e30f7a028c4f986c30d464192509c5a7124a0f941f4849513dd2816351905e93ef169c440892507ca0fa44f084950042059c00d80bb09de38cc4f180a320ad22064b789250bd217844fb865913ca28144f88a1313c22202502c9f70806266a4f2c3e507d2486a440c7a907ca535400980250042006c2da85a7238227944e9859f0aa219248ea91bf0f7a281438d88810e7203ac47083fb0e0a26d41c092b2a3830f941f4921694270f941f4921b13dd100e4cb89e1080527de2b384eb254127861f294d50e062622201c5e10bd219644b787a90d0a168423483e529aa24942da91d9239e47043de86490c9628144f089510e8e05ec07584030ec22484a2e88f302221c144ae89a492df24941f285f30bd217845078a1129a605ec2d3870d13fe24ac38185690b8e25bc27584e90cb2276c4f683ed238246fc345864f12c20a4c4a9496f8b4e05ec4958f630f7a284c5088a0f29a627fc38185e10be61c3449285ef004217a400d8167017627dc36180a320c24194355896f29ae27b47c4865913b64174327829112a5535e345828f12c153562b085a30ffd534e1f285f30bc215842d1935aa9a31c0c8ea54cf8f524762a66c3ed0d164052a65cfeb212953161f285f30bc215949adc70f0ffd27ee2f485ef0d8600840b3801b0176178432c89fa93eb1d5c2c949258bc217bc34b86950d020f941f485e906be16b40ad8161091e16440a694c71f1213a449287bd1f4614d49ad49258042059c00d80bb0bc217a432c80eb07ca17bc361817b124a3d8c841879313ea27ee50b8a11143627ec4ef864920b527d62f085e90cb216d44f094cb133e27d4a6294cd13fe192450054cd8bde17cc2f485e126061c0c8f749e193aa276c4f088a913b9532e2a7855b140127d62f485ef0d86267ca6289f5141e53244ff49f58042059c00d80bb0b6a416c4fc88a913e953263819302a98f060c4c754c58e961d1c4df54c387ca0fa424a54c180f652d27d0c64b1f4152fe36284baa97b07dc0d854bb830605ec49449258bd217bc361802102ce006c05d85e10cb224ac49894b9124a416e35180a320b54d6e9ad8788a97324b4324892093af275c50354b78b2e23faa5ac3e507ce15ac2295091a786482a7f3d0911fcd52ce0cf909504723faa19ac3350b2552c62dd84fd07ce52b639394aca107159484154afa95e1ee43d38a18a95f27343cf89d0a94b52943d785f92946285aa56c1110a9152ae08c82e88d33090c34c54a986520adaa53c8b1052649eaa52c5f91412528e3da87a9141528164f989e107da2812433c4c91f3e219c37654a1a8b61a543378788a93f15342e053038b3e4c0c28652ab89ba4aaa3b4c5a30a35145e28b84088ec71d8c2b88768a9131a1c37452598aae4962a32c0910cf251929bcc55f26f2478275bc34b27613a8e222848e96271a8c5894e9ba9123a6c688879d1a1d3a6e3cf87a31a2d3a3e75b8e9b1d1e08e4751549d9cda39e43cc8e7aa93706740cd8344a93319fc2fc42a783220a9aa4bc05500f93b8e0cd82250bde009a754cee3045a3aa2a4ac637039d3bee30a81fd007e06c275bceb7047608dc77d4ebb8bca1a6275bceb7047a3aeaa49c3212761524631b82b2a91f2e1c1f68b8086ab19a40c9432b84220cac1aa548d8d463402a45c63d039d522668f8d1b0f6a3452a43c05b0399199e333868ea90b00f40404f1d80aa073278cc63703a11d7678e875d0eb63c62a41d483163e0e0c5fc548387120e1458554818c7a0742a3fc7b90f5a39daa3ec66b0325189e3138652a8f3013c1329478a8f7145ca2c54798c5606faa3bc05b05d151d63cf8e6ea8e7024436454718ca6226440b4a1da8de2c5c0c48a1ca8df060c0bd8a4aa16b18f493241a1806606827a5cf4b03ce07947c54f4ba16a07ac7a540df825a037aa36c02d23b951ae030805b096951a633982430635494e303946724a61a3a9abc66d0c7a12ac9ab546780664772a32c2850445518e3558772a8c3103c263849c93cb279c4f28026a8bf1c6c3ce876ea8bb15a409e535b8bde50849ad86c2a8b719b434a52b38f2a4acaa2cc4450c260104204417f8a9e05faa2bc555098e1702070c0e1011e009aa2ac55528a7166c2e052e98e964ba2a28c119073205da998c55b0c924cc2a23c907121221e4042849b0a461702917c0fb245d443e3789288a1fb01043098445080d43ae0c18a24a1af0a3c362509984e6088a841c0fb0a353d3e7ac90a12106077c7a74f59a13207640f28f58a1333dcc0ed90d6921f0624487508997d219245ef4fa186ee06e48754bcd97923e845e68ca89fdf007415a4fdf896a1b1a7e1cfc31fde43f411b8fde9fdf08ac1168fee9f87422484c82311f85424684890ab045a4012848c23104563f2a7f3d10f1fce08dc8485095a12a511c7f1822f1f8d511e11a9446a12b4024857822d22253fae7f58231046e42527f5cfeb04563f3aa27c08f01715136a26944f223608c4809544f846608f47f2544da2f2442c11a900093af282432489d692ab191400d801307ca254c4aa807d08a619244a848db8032006c46d51779fea1cdc8075119a2320c9418f9110a23345dc1919118a8970a040e754499a662f643258d30a7a3403c1169116a763) (ReplayFast.packedGroup 6 0x1ef41cd9214aa7721b4ac995510b4254ec6fb95670e36367a5e6c11d0b4e11a41af939307b621b434d856723b219843458bcd23a95656ac295832b2a056aaa6c381195a5534653559586be11a434d886d152654ec83bd077024645b2ac9c5510abe2baaaa5c71d2a9556463a487471801563e85e81e51f4d563682080512b17459485181e91ee93d0609181271e8156260bd8a62a083456c0b49040ab0f092c34d555faabe2a4208ac2e105d2045415b51a586be4ebc8d255858e22560eac193c6956b05ec55a558385b2056a6fbc7490e8e37da16cc3dd281d0b5e16c82d70a915606393878e912b2ab417c8daa90df1d2444a886eaaff1d243a38df492df25bc95945318a62164aa37c167276251bc3a4864b2a521d82abcd57915420bdc525557d8c2e186428f557b8bbe17b434a557985f20c045fa5071a0e204847ba4a6194c20d2c556557788d2554434d83bd1a8a1a14ab9907902b61a14abb83d922dd55de0918a90aaeb0f6c0ad557387ba056aab8d3750f214df6381937c912b16d444a556f8aa2156c71f556da88e1dd2ab5c673044150be260942eaad3186c4585567aa361cf2ab2c2170685558e30f927aaac31db45e5555f86022f9aaaec6170e19556e20b84baaab316ac2c955578b72104c90d4dcf8702373aa02c5ab10af501442b55558e0605faaa9c39523f555461af815aaa9f2a145478a99028a1d241c0954d88d6240c95955498e0634b224bc535092d54f61ca83e09b9f4acc3a386331b9d5456a8a91289b9f0d2c20e447b8e0611ea6d6c39525d93516a9e95491aae0434a6d88271b5a364c38e929b06c616646cf84db0aae23fc3a58d449b5b043441394db11064a6c1b18dc51b5a373c2cc85570e361d2c26d88feaa971c6c6e755499b26062454949af910634c24d6c9ad135e009aaa3c74711fd54f66ab8d9d278a54f46c95545aa6e4e3aa9ec5572a8a54f447e80852a8d55162ab85a102b603ac07d95452a8f136ca175545913e481c5e58d8aaa870154040446b8d22481c2d085510e0614242358742a413134c1f692090b814f169e28b58aa8316aca9553c5a78a364a25bc4b70976104c27a553f91e60e0438292b2aa7b0d1c1ad835f1a8a16843a487672a771a2c6304c1780d2305a436c7031b1511ae235876088f71a4443685a10d1611eaa9cc0fb02b554de075815aaa6b1594a77553384120c9aa98ca9305f234c2a97c0fb255254b647b813aaa5705341ae8160aa530b8c29255278e064a8aa7fccc129fe32eaa92c3cd18da1d8aa91c4dd0d4e4bf443d92aaa5fb1a9c97e55218016003405c530f8d0a168446688f925564c3c3b0469f8ace13ac34f4f919f221d02a8fc0f701fe009aa8ec7392a370b8c3b05367a6ce0812a8cc3a90ea244f2a8bcd5b0e06354a9cdc34b08f944f60a6835d273544ee0a58160a1ff43fc88d913d064645e287fd13b22260c7c87f513b864a0c8489d5515a20e1ccc897551387ce13f42a452a99102159495494eea62714dc98940e9821603a2a88c52f0a7a04f292ec53524b9543e2f185eb0a1e196c9e1550d833a0664173550b8a7613fc15b82e69ed714cc7b55509831a3622a83c98f131a1aa2a82c56b027604f403d8312aa070604a80c18d16ad3cae2b5888101f610fc09d48918f823e8a3a1c4f90b3a224239dc71b1e55149639d85250e8553fe26a8649085d53f64ce86a8a9f71c6c35194f98eea230c97e52a38b3a154432483ed25461d0a44ac145112953262a894c8838b0ebc3938111061e0712a7bc945128e009aa7ac10f00e604eaa79c5270dd153c607d815ca9df03ec42b444186d60d2422054ed874e3a1a389c5dd0e2553ae39387210569110638d859d0e061102a74c56709d6171aa73c6850d162cc2a72c5a107da31aa987c745261d538e0c08a38a9c314cc2e354df82320eb48f453bb8b3a4eeaa6cc64b0c9229129fec181031a28ca929c23b24a54fa638d93fc829f155c0a7447d8b4211f29a9c55f26a5119e2be8466885f153c21746998ce61a62480c71f120114fe1d5853ea7c714849f14889a7d21dac44451e18abe4782a4fc7a129b1512e2cb949e8a2f187428b530b8c620aca968c63d2895037e02980dea13319e484c509b807e426a83ac55f20e90a062d692d0834b0464985418f831e0692078c28101e11bee37c85ed0bce1b1c37d8790a9bb16cc45454db821a21123b4c5610ed153663a5836b0ee1535e186811128b94d6e35194090ee51dc638d877089bf219426f935991464ab646786eca43713ec9564c6b8e0631ac2845217898e103c24d44678126119a47ac71b11ea10c2219c057086610628f7c15302e147061f285f30bc216ac9ad508388b65182832d0650f661eac4e65065939e1ee450b505f869211f282bc57f02c1258e4af896313e21a24508500d93121c0c4cd4a138bd2178432d4a058bc217cc2f785e923dd27ee2f785e10d2e27ca4fcd3b711f91a362a6859f0e061eac346850c93ef46148cd8477201925861a3815a92bf257c342868b12c1257e4f6868712bd27ce2d694c293c70d6c0a6839526b1278632c89d7239d25be48189258d221d82440c5ab2105100e2f985e10e1e22044b789250bde17a42d389e31336100c34285c90f7a1b0c3de802102ce006c05d89f313c227e450c80a3140927ce830816907ae46ca4f1c88113c6)) (q (ReplayFast.packedGroup 6 0xbb42d091a502b603ac6c48d2f0aa21c749d5446b8b6a05143a4846aa0c346943f782d9077a11a438893af1a8a1efc342939d029a0e543a8834327a646cc0b49061012209c466183831a5e04440ad872728ee541a9e9c2430d354e761de8d450d0a1fbc8d28d891a861d24a9b94c8a6fb014405c531da5661544ab051a587ba1fbc3888d97077a11a46a2868523494c3e17482e10e460ada3f7c2d92a720b641ec88810aca53bc30e85ab298a03ec09c813d0082043c2d587ee95830f6ca9c47ef8e1e17d4560474381f62204188813900f60104954445987da135432485510b6a05143a587711206241448389090e8647dc467851508b210ac206852b0fde05aa023c04726394ab6202804502b5223e0358fac8aef223c2bb521b85f234d28b3c71b0e960e048f851378bba179432d50f7808649ea83bc44b0cc141c60219568a08319248d64f8f8bba177c3ab4f4b81c60ada16cc2d919b13d0620b85489e2b192445c4da9839a073c02f835699b7028ca7d4407887e23dc2034cd982ce4efa082c55f020a04aa629c097044d105620a921a985746bc0b4905c97fb19cc1124bcd86be1a6a338cf4120e10b6616c867126f92f2e3de953c964f0e041c38da891f7192c60948b78b220582438d2ad11f519c616c8bcd0b564f1c9d0846901fe0f2437f94d510e2503c3de85ab270a1a143388bcb164e503c3de88b6964f192c55594e9164d2f2e91f846901fe0f24438940f0f7a03dc2d5869b2af618641af82b728b61a54203867329d210fc1ef83d7051e2c9c3258bcb06023d2c66c8a98979744dc8b39119220a456412e8cb6964f2fbc9868be29557192c844467188d203fc1e486ff29aa21c4a0787bd270a1a147c786710e6622de1eb91ad02f62a141c08a9890e310f445b467188d2059c9c285ab01fe503c9cb8f8f0d0a0a441eb9041017e53a49ee84070c92184c8b242d9979a0b643388871112b169c9d048718e222f2c2d3938510e21ef42e4866123aa05eca6c48718b4203ac9c2868510e20bb444a85b50e361d1c454896f0702559c2af8aaa90e31c445e585a7270a1a140758469164e21c48ec916d0f7a502c34285a10b6a2ff2438c469270a1a143888b271796169c0758c2b0f7a502c4384c2b8b4e17248b98661010647547da812729b121c6234869b0d0a1684147889512de0e044384bfd97fa22a44b7838115560c045fd4bcb8b4e4e1434280eb08d21c445938bcb23b21ef4a0586850b422ff44b78381052221c25fec68511292f2e2348f8e964f0d7c34d83dd23b129862a88bca912b2ad43a494c9273921c62da88a912de0e2466d4671a70a1a1444a867110e20f7c8ec48718b422f34075938505b221c43428c2b0e922c9c0a687450ce20bb4234869b06be29841ca824306852c9e2908de9155a2ff45e58b2726a530aea64876115d230ac47c889b26a52986a378a6106c60e3c4b793ad271e398a530c14d0d360d7c0b08243280519c644a8871270a1a14338955f22d919c644a8871270a1a142d0867114c20e6cabc83d722e529862d08bcd270a1a14234869b0ce20d7c43882d901d6090c5308c29829a1d441a14a618a421a142d0946f2af21c9c5308bcb0c824c3a530cae9060230aa338c1670f7e19c2438c2d9179a4e1434280eb0b4211a408e88952a9a1efc149869b22da30a4530839b072a21c2530d19b023a45b40b391b3052205a48308a61029a1d441a18091213202e43c8805b0e4e43dc16093d294c305ec5304c298a420d1c3b188fd110e2f2c6c4489585b21c42438c89510e21d24a648dc090e3225417c874929922ba2338d53f0fe10b665e693c7281e0f7c16c44a582f6294a23cc4a50b250b66a0780ff270a1a1416c84790ce253548b6923f218a0f5c8d9816920c24e4c7d8812703ca28fa338c4790b5603fca0787bd05b20f74a05956300964e14342867122760a3c11382508ce3558c02585a12b2a25bc1c0816102960894a658c5288f313ec2d580ff0b6e503c3de83c9097a0b649c286850b4211a434d907729aa0fac30c86710d2a101c33794e90b26053414795830d0a1684acb88fd11f621c446784790dda116c3258c2885b316ac16c940b1e2919c630c86710d293c5616c940f0f7a03fc2d593850d0a168423495851f1e3c54acc836312de55dc55a94e9286621baaccd40f0f7a059c8d9829102d2418405f94e92aee0e041c48cb6ab0b4e141eb9584ab2f1d843a48d4aab2b012c9f6816102960894a658c66ab0b102c025846920ee1a14149829127da0884a6590ff18a5560e4b78cd9a61a0e041c48cd8aaef535420386130e7e473aaa7c96f1b3155367c791d8aa7f059c4b7836307020f841ad93b0aa77183c32c8deb8bca1a526e7c043020131ee2d08c7b0e06329c6f58dcf1ccd37de29a853705c931ee2d085b51bee54ec3458cad18f60514aa6553b9bee53247338deb070225baa65c68b2995012e2ee804aa77b169c9cdc35f28151276051849ca0ef55ec9224bcdab0655dcac2907717994e4e028807ca0ef41dc0ad496f8e8e25ba83bc6850b4e0fec234835f0d3641dc08e939307b6159c8ec86610e064ef48e850778d0a41dc3de916f20f247640918703151d41de83b87031b2231746a0953f273541de34285b520ee553a5e6d5852aee560caca85a7179a057c2c8811d05da0fec18b953b2b27) (ReplayFast.packedGroup 6 0x15a41d280fb1102169c2e382ab0dfe0fac0c084bd05b2301ca78815b029a0d1c6ab8d391a9a4cc447c847d1ab5301e2b480fb08d222042d385c70556187420383e5078615a409d810f180d0e9616c8181074a354a603c70f180717d495c48fb91024aa407d80410271223614e9519053d21be32488fa874b0e9482c841d26920b643e045b58c9619246014417882e4b2223dc3ed25910e9628182d90302545c0c0841d20b2167427c85690b4e171c25e82d91ab6355c342846b074a34e46a6886f29d2116c6a843a5a0b210742b485a70b8e12f416c8181074a355c2358d5b0d0a16742a884f90b6a11ec4718d250e3a042494c87391a9a22345ee864529d2103403d84531aa20fac22d92c3259111ae2ce83ed0c923d321d2c181083a41642ce85510a0615a42d385b705b204443939517074a0bb409e814101d652fc286864111f2356c6ab868525221d8a1d2c2d90a06107482c81812a2e04442ce84f90ad2169c2e384bd1ab64d9c9518685074a34e4235874910de238ca64845b0a4a03ac325813d061e301a1d2c7270ea20e9423d879111961a84955536785b24c760c08d5688f705342a8920708f64f9c62a80eb2359301e60194e9180d10760c0841ca59315442ce8508a55f0c3c5f352998e3a192c17b8f90a457192c6a251ad86ba058a7a6c55b1e99450e2b580fb078653d444083e52285469e6c487031b2d31b663683cca34b1c749bf518587da46128bfc3470799450e906922e883b0b646aa434d8b420d3420e505985b241622e2c56709d617127a6c509110a481c7b088e31e9941660c09058a1eb192c29250d7a2fe11dc802505982f62a1a820c70319813e862b082aa90db21b46ce4ee38ace104c275844e9bdb0f9c9644ddf85f23492448c14d25fd1a7e2d38890889b13ac2098567089a1a7a6d8c3ed1bd931ee39383af0f21304e3a387491bbd2c9e915814295830bcc9c749ad8e3a0bcc39e48a98c1e19623f7c37506de372a39fc7030ec9195e392879088b31b24629814b0b25105e43c8884814f176c05343db91ca105216cc2d90fde4d242d3841707b6502c9a4841715820c4417690590b4e15a42e384bd0f7a16d44d680eb08b253a432b93dd164e192c2a8873f0d0a4e3ca6488a90e3a1d246d84657aa96362c9c78d9c88b316d422c8c130cae154439f9527115235b24d6d3492aea105a39fcda522ce352232bcd911ac635042ad916688b3552c6b3855b1b1653946ce44178b4e4e8482c85a70ad2171c9a487bd0b6e11a432b946f01d603d407d80f9082e11640968073086e112c66d83dd07ae41044d68c7b22760a3c39f802698f716d4234895b27ba505c32590f51e1a0d5c0e949ada27626b222cd3490cae51bc07d856901f2105c0a083dd08d2543c2b48141021e169c201913b2531105ea3780fb20b21fec07c80eb0cae4d243de85a70ad2171c2db816708d219841ee8ee3025a31ec89d8fa1051e13bc040937d082e01548208459294e176c2ee816121ae4aba22cc5b518264f7487a86851b4a35241c08458a08341040b0858b0a9111666d28d8f1a9211646b550f5a17a45940ec90f4a08355ec3958deb8bb637aa7d0c0fb01d6469263dc6610e2216d4234869b12b631ec60983d701024f74a0b958d208246b48e79143057a469a771d3490f7a195ca3780fb01f20f74330905901d6169c2b485c702ce11a40a0810f1dc644ec4d683d7051e02e4277945b0e7e1aa24d6c0f901f603d407589ad263a0e1c6cf4ee38cc216d4234869b12b631ec60993dd282e563cac5473f8332252c4b389731f4225c232bd05926921ef4a378657052601ec03280eb08d21d0c38885b50d3631ec1eb82910406505c39f94ff208246b48e78383234d336e2f485f30e56544a32bccdb20b251bc3fd80f901ea03ac23487430b4e15a42e384bd26921ef40b38141021e51dca7494b50cae0a4c77149f58be617bc1f489f49dc711a434d8c7b11620f5c0f99417164e4d9c2ce88cb02c2481c0a58a611dc643fc6a454b5821e03e490194b5109d51de2b48141021e03e42d3947729de213c2f5c5e30bd61962a77c5e10bd21962a3bd2030ad2050408780f926921ef42d385c7052251dc2774cdb87ba4d22232c3e908ca1aa2593cd911afa2c9c66d546faae64d22820cd91164e41046b150598b4e4e84a6b80f901ea03ac1868c47022215a40a085a70b8e4d243de85b508d20f74a3783d7261e0154040844b29de1a6c14c8c7b04ee4f74a0b864b20b153be0cc913b051e1aa42f481d0a9971c0c6c8531d9b3a362c6cf85a1263952fe0a5858b02225434a8988f10d5146966c58be9234a359aa37c5692692535c07a8111061a51bc0a0547782c2052c90680b928b551be1eb81f1261d516e2f483e70bde0fa4a5f53dd97da2f944548beea0b346b40b49058982719243258c13183222a460d473f8c921cfc6b188a91ad531ee63d8d9ca73b193c6b251a580d6135c327842ea0c3178c2f5865a8fdf41848d287ef05b24e746cb83bd1a8a1c4423493af0d0a55340ad80eb27ba0bb41868d89262234ba9eec3e122e60e6c9ee543385ee34ba9cec7ef20c2469416c8d97077a35142d093af0d0a50cc176830d275a4e740ad543387c20d8caa753078aa24c1a9eecd2f05ee2f9a830d0611b2d4eae04d9024a73b03ac9c78d88a0c31fbc16c9061061a))) (q (q (ReplayFast.packedGroup 6 0xcb619682b6ac2f181c11d9466a3df04348f752db8d56029496d876eabbf1a8caef92e4ac2b1a8c26887472556232479fc8730e0a3cfc294876e994f1a2c3428ca6ac271694951561187260f82adfc2f9114954ce29a8fa28c4b0dfc7ab862526c9457e31886c50bba196a7abc749069654ca2bcc3d107ba0f648af44a9869e16440d240e18ad20384adf43c58ad204642db8727076206942bc95bf078a162c2e3854909523d5ab07c06103a103860708172a54315a4950560daba222721d1c3a32535582e08c91e8ac13043c039920aac0f4674859822f222d4d769ae8790ac0b1d1c3cb876e912f0f8c44b560384460e4411243398db60ce2949d2930fc1526627e84ff0b0e1624a4c54fb8c2610222e6c5690b9910d621a8660a8ff2094afe4dc99b9251fca7d87b50f3a3892108c6690421419619881d300be1522672d0651392282c3d68a0899c733946718d110f5a3382671c7b30f56338a672cd1d1a261ee467252998f564a62b00caf915ee1e5457a5095802a003403e4feba12a3fac11e82331f811b4e3698666abff111c33055fd8de20a920d3c603034d57ee0ec81a6800f06fc0038192abf315ac6f6802700e6113aafbc35f0f8d10861ce84209187230ca3155f58ad616b435483cea51b02dc94655f38d520572af8d5351102187407d85ab0aca04e420383c8aa0703ec91d541381f6504a076cc55030e295a06cc0d901d94ff6a818b4d03063552514d3fd1452060c55f55a19f0e109c8c34dc99b9256843d287bb1ce9568673687a71cf553eea3f8e2b0f3e387aa3fc7a128fd3726ad08e208987130ca7d4be597da2fac5f48bef29ba2f926e2cdc51b9157be6f582b2abdb03e4aa84c37986e1ed43d58c38986f30dc3d78c3cabd72f143cc8bc2a767155c9d942278122089a6e2c7ab0f523712af4c7950f5239c2af3c5510aae36229c4c71b271121962ab864910ca144439c55e5821a209a070c141027a014401e80e0abc700fc0d953cba7964a6aa5bc091043d4f2e1d093cd07424f2a844caab2112193c6b34cc1998232dc3a594b6aa5b1e443df40fd8aca03f4a9655e19b421ecca1b83a11ab1577e46184a0abbb0514084837902d5576e26d8d5f89c2357a214c5fd0c5210a436e8652abb3180415383f110b620429b8c5a726e1575e33d8224ab2b04e40a080f90a7a15040879594abab16f40a390f4aba703e40ad55d190e61c1424f55cf8f7a503aae6c30d188d572e2d3939e879f4a6c9b883cf0ba509ae0dc826aab931e7c3ca8d96ab8f051c0ba534386ae4d0aae2c3bd05b2479aae1c67b04411c5627d84ff0e2931ce38e82f718e54e7e0a3939eab831c9c3c8449f8942127c29492dc89471dd446184a2ab7f04340bb55bd8ea21e22106c66b04ba0832addc14d0a2556e601585fd08ee56de21383f08417023410555b580b201742a48137062919f633e8222ab67050402a81f103a156c63de83e0ab5f046c172555b816a556aad6c019003e02e2ac5c59b0f5e5392a22d44506294bf626192fca0bf1ec482f44678b1e119a9f2c54d27c955be2a6958aaa97155cab753bb8a9e4eeaa7ac56b29e9314e33e8c52a6771344375495587ce2552423c55b108d16ce2d9933aa69f1c9c9a7505f8b42417a33fd54b091d150e2a1878e88c3118433f4cff8146028467f55ab8c7a0d4aad4c02500260402ad3c7470ecd569628084ff05694d6e3ba852926b5568e71687af1c4d568671787991c59567eacd8da52b3b1ebc6cf559b8f461e646ce555b88be556aaccc01b00420f9c05c84b4827f01ec09f4ddf9bbe2a1a216c649085904fe2b593c3027d4d8637f95352a2d43d627e936085fb0bf487a559781d646b2acad20d0b25563e24a849108be13ca478c8f1010156368f18a86a35b05348d65549aa9234d242fc7ed10bd562e2cb8508a9cb1d2434394e481ef03dc07f88e5261d146e1ff851aab0b216c45952c780d24b1aac1c7030e714cd622f84e7266943c6393839b0f1d09a610482689f3b3e7485c81db21e1137e32484dea67f4cfc28653178a6a4c5a8f2c64b23c9480e2f59202a4e71864939549b829a526a593cb27012a088a216c065085955ee17982ff1541145e3ea88a486e3011428b436f86de0dc295fcd7b257e3642abcc84d102d55de1558c1ca3e31c6c8f855758086256aab3c805034d547e1558ac692db547c4b65561833a066c19e554f8086558a639c109070631caaa6c6190c2e1ffa43dc6a710f51fd609587f51f3d552e30c8696aa3b1d1c38d951caa8b179434b553d829a54f2a9fc71d2a890cbe339832eaa7b0d6c9cc5527a5661db4530550f8b1e0582a83c5f10d2d53fe91f8494a9cb0d2c3b354e18f7e0f829b7c55126dd52d638183a490e3156ca72476390e21d8a6f0c02d034d36c66f08db11bcd4c96992848ea8ef1c0c3f2437186e23332a37c4e524b14f9e30692e2a65303ac9c744bf80b602e220bc3ed082e12fc99453dd81d629862cf8a60a76b0fdc44053a1a5064b529b3c7d50a494b262cf87e49c6f4b2471b864f183d4b263258649181d4b0e2d284e929c21c5a951c4e90b8d0ff61fe94d487b70f0c1ed951ea533166c948c557276921ee375887b0941416695c810f244d2b2626884e315912b8656684cb15c1301e46686ea883b129c2a443a589aa11aa16cc2f305fe2a0a155d059083a) (ReplayFast.packedGroup 6 0xbf49a487bd0f2615a45ba8de51c0a0f1414e8da7086e11e638e932888d70bf46bc44078302029a189c13b027a11e414e831302ba4dd42c58c7b295a1af420c43a98d0e219a194cb75174a2e845b38b9306ca0d24179864926cd0bf605393490f7a0bf407d856908d222042d392a12a6a1874203813b02220434af882ed0dfe4d243c985bf0556201c7b8815d02b605341a38361051a0da458d936685fb4d243c985bf055611a405392a10f7a15a42d382fd09d611ac3888329053a198470290410cc621b407c8405075121b682084691ee24b2c1d4d1bf169e0fb45aa43298e221e4c1d4829b065223a48d6843708f20444b19836920822c6c8d74479827607fc09e4437821a174c0ff813a86531c4423484bd0f2616ec07580f9080a0ca421b929b021a544c910877d08f2178c2f88695130e1c0c78b8f090d0a0fb44ec443790da10da194c0f501f216ec088872729620c3ca868141297e01c40f8802708ca0b9c174913b189a0ca427f82b690db0aec56043a988d212f4702828d038a10dca7382f3075213be0758ac087530a3434d86c11c0a23a427781ff265a21b47b584bb0b1a163c3c8815f07520d82436c6c104f62cf2277cb1b22c911ae17e93490f2616fc15585690b4e2664a898b5c85fb4d243c985bf055611a405387bd0b4e4a84277846b05fa0aec179871d10da2c3ca828d8f01d61e4c4b08ac11b0a4a6c702922106c623c404f92fd10fa051c42a917f02c12c3e9a492a10f7a029c3c9846b05fa21b438e82f3081a4d2495087bd014e1e4c2df82ab08d60bf4436846909de0aeca8280eb161e2b046be8e05244223c45b2c09f2a452c3e34282f316aa0f2c94d83632a4a0d246a0486d8e3a0bcc15d846909de1e4c436950501d6362c4b0c59d260d0bf617e8961028e0694698496185fa4d243c985bf05562d6217ed349014e11ac3c985bf05560bf44b08b55028e381491081a5199e027ca918dbe92c32ec49348dc285fb4d243c985bf05560bf45ae8147034a34d217ec55126921ef4053846b08d24a8427787930d0a1c0c17e83cb028e0694a8280eb26061d2469142fd8e064d243de80a708d24a8427787930b7e0aac5a49363111a2c245a582fd05c6417a235d3490f2616fc155810d02222d2408693490f2616fc1558b59021a4d243c985bf05562d5438e82f3021a0aac5ae840d8b3a1544206443796d22d945b88b6d0e0611aa206c6850e064e3c9bf80eb12c1029e95093490f7a16fc0538f8909d6103440384371ab1201ea7a856923820f0c6019404886f16fc2b4934925421ef40538f8909d6103421587930e22201c15584372a0a04345a644378f2616ec088872726c604ec14e9077086e38142a48b8b180a192c7884807814e4d243de8f891a9d10363c980eb01f635646a78d5b055610347098b851c221a141e594c90e923762206d571021a38149108cb9013e548c6ab40a78ad24d243de842b254212f43c985a70b7e103427789772a2635646ab8807014e03ec58740a7a6921e4c3de92a1097a35642df88070856029c587cb8708d6353a474c6610402080c09c48079bf60aac5c040a78ad2169c9a487930f7a4a8425e8d5908562204a9780a729e20fac0ad81111ee205341b0828d076a2cf43508d4d0c924cc4603440da6921ef42068d588b6b15a4704442b8dfe54d482c440d8ad24d243de92a109d225dc2d38dfd1aae1e4c4bb84bd0b764ae408887272962103414d829d2a560c3c0a0813d00e207c407a94bf0d52542c2318c4c881b07142da8d510e4e07141d7880705da38149b084bd0a4a23a446786eb0d4231ec2c494ad081a10ac6a6480782220ba40a0813d093b0154a42442b91c223a44398f61119e3cdc21586ed161e0fac340880709394ae69b08d5b0f264ae4692487b814a21ea95cc71d1a9a3544324873911d23d844678f370dda1bac5ee86870d4e31541468cb89bfb15a42a8855b138237f4704c88101f6029c1ff92b902752e2e70482ab171555c61558b4caa2716ec0a3929b021a05c4056877f0166544caf94c05961e302c1558c049c0b0ecc94d4b879c0a0aac5c34c4d8b76164c900877d0d9631325cbcd830d4e331a5b0d04116b92cf69969570967740344cb408f8176023c5cb4093812602f2560cb49284a2d745ad8ac116a90db60c0894286d30da41b68b6106ce2cea1b6c36506da2cf292bd257013952b62dd94ac886738641f68dfe86df38dc5f58e530c9a38e21b4c36906dd029e2d392a10ad203eca9a940511ee4aa405386f309d210cab1cc64d1ad158de0c08b5a811f023c0a380baaa8b176caa255178e2606a282cd5171ab1106621b8057083110ce2d3856911024704a0288f7086617d482c52b9821e4ae26f0c60b1bc141063818b549e5721b46cd48f1a082332207ec1111e56311c07d80fd061e23c409d42c3864a09541618cccac6b58cc91083b4ac67044408683b4ac631a943558c9e88f305b423c562f86a2570ca1d8788a3d758bc8f591890d9e462ab17d18d23261b748cc562da2ae42cc0ec90e8ac570aac67a5629ac521cdc3989194ac5346843999196ac4f07940ef907eac4b43840ec90aaac4707e493656218f52344aab2c02702aa5592b0fc39b0e4e115c365878aac3b16ec1cd87270a9216243c5470b860e1c2cafe561982665862b0dc2492135586601e81ff2725)) (q (ReplayFast.packedGroup 6 0x233c18780b1021a488405b88e9031a330c4ec8d930c924da24ecc4e31b25214e3508268861f18d494d8399016223a41b18d551a721d2c6ac879f0ee22424042830f0aca15ac6a98d4d09c2512a187c0b125360e644748d55021a4884056816f12f225dc3548d590f3e155c31a8d390e960d8c0a385d302760bb418782c923e22f74074864f004e01dc6a640b1961e02c46ae926913b102c6058856b021a488442980ad02de4a6c413899d0d522d961ea85d293b32c3c058810d2442214c056816f12ee2762587c0b1021a488442980ad02de23a41de818d131a366435492692a0902c642988e9253602c44ce898d074206344bb485391d24a6c4cf898f07421cf60c689788163043491080ad02de1aa40588b0f24d20f2c94d83a10e7a214c59ec18d1ab5214e94d83a1079649a439e885310cb06346ac4853a5360e841e592690e7a166c0c693611a9a349438e88651aad1cf6474929b06c635946aa8d431a5e36546cb855b06921c7417983cd10a6226c39e86ff2a6a4eba587d29b074223a45608d951b2e1eb46aa4ac1abc21eac6ad87b91b4102c64748d991ada3694ace929b11d236646d2859b031a35742aa814707a21bdc9fc8d911af64824a658da28157043491094df015602c44ecc6a92a09268e91085bd0036008466d94df017926563a58d4892c31c0c38d927891d325643f0488d8a1a11ec39e80eb1aca0bb42b485d290db515c355889d10e61c1496e921690a30bfc8ab4543a56e150a247c5a509d2123a403c03f02711f869a480a70f8104be09795348f9f0f5c88b473b8b5a57da379d31302811b2e3c993488d070dfc355874b0eed195e255833e8c8f16b4a9546438b5a543c24a40e1821a03822f5d40328151766a758dac8bab2f4c0c18189160e4a6c51e45b58b6a0dfc1c48385161a220c5f845b597ae30d4600818306ee2c7c4418bf889df06740cc82e088c71e743cf8c2e883f1e8c3cb8c3288331804adb43c582a61d441d5834286d3175c0e040078c5619ac12c80068653491c92192350baa1f82189d11121c6095c82442fd85fa42040f18f9c85fb067c0f48f9c85d70dcc35587a10e36107a16bc1cf2916195a158d19f222e09648744179876602dc3c8858d0b2212ec2a281788483167c38189a2838b01ec90541a3ab461eac3da8e2882df043c980412d89a21cea053c08f014e4d242d392a1025a265c4c981a309da16d46b48d8d0a9e05bc6d0859f0f26351c3f2818111fa2d6c4438147251e14320d1c08f014e35dcb1b808f0ad236844c993491b361ef43c985a707964a6c70283c52a2658d46638b651b0505be1e59636825b04b42b486ff2a6a4d24795808f0f26169c2038b5b021a3814910809f132635dc6d08cc72a26548c6c1412d811e029cb1b92a109d213b42b4808f0dfe54d44cb93491e561ef42d385bb0796051c94d810d1c0a48841e2815d0f021dfc3be829b053a1fec07c85eb0452075c0b082b10482092407e816f00e2017402d8549243e190ca4c85fb025a3a7c0668e8a82df03e437f9535132e1aa42318593092a10242ed85fb03aa487c0968b971e1d04b609686f102de26546b48da103462e5c32388031e261a0c2ec416f9d721b3c75e412d9dd21b3c77340fd8032007c05e408f880e03f40968147025e54d45b0808e825f4a8427685690e2250ac07d85b50bea5012047c569014e101c9a492a10b4e1ef407e84ed09d20714096814702de16442c585bb025e056418988e9021e023c58d901f018a4172097c15b01f204bc33094ef0bd505be5ae8349169504be58d9194825b15a49a492a10b4e1ef4053840701fa13b427481c505fa057407c80f501f61c4409685890b1a1de43be86cb25362d8409782530e220584158836104821254114828d049253ec331912b203e42fc8e79145235e022c019924102dd04be94d815d01f603e414d829d017e08a40eb816104920ac412094c3092a026420494fb025e178c27792010d520184175836923661064876412d8ad24d2495085a70f7a03f4274815d01f61c4407580a7080e13b40e282fd0f260ca40b08347025a3cac5b0929b078a0d8caa482f30e3a0f344288853240e226c4528d6b14c2358a096c15d01f216ec87a829d0bd60a6c0b08241056209240eb822909de04b418782d70de51066829911f0c5219a494942d78b761e043bf963505ae164cada846301790b5e78b8ea51d7e3b7c78f86690d9e494a096c15d01f216ec87a829d0bd60a6c0b082b1049203d4096814100e207c43e7872705d20b9ca8582d7056e179c20c47cf8b761bcc3c09635017a118c2c98ef31e2e3c7c17986cf1a611bce94d8b1a825b043c088812d2c66507410245eb8bd6080410181412b2a118c98944efa256407c85f91cf0116181c01991dd0b5e0272194c0fb0e22094c7028329053e1984331822902c20924158824116c2407c85f91cf225600cc334808b013a11ae3e7819286530a341b08160838b1e4c0a683cb2a56223414d81c5245e13bc0ae412f81f204bc0969203262503f620382fd01fa0f2c5a840fd8652101c17e80a70b7603f42354329880e0bf405382f316a234a470283c481fb4d243c985a7254215a427d80fb2a6a501440386ff02ba1bcc0a380fd065111ae235840705fa029c9a4879310da0d245a88d7125361c0c2cf836318da1f92436c46b080e) (q (ReplayFast.packedGroup 6 0x2ac07d80e91b1214a407e8d65021a03ac9348d2f069a4e3c6ca434d85da0bbc905807b17cd0b2607488e90156043491080fb1b1202c46bf80eb013e0d342508875240e0b246cb434d91d203a40869221016235fc4c780ab01ea03e44c69323198603ec07586ab1b3209a69348d2f069a365a07ec0e911d202ac4c7898d021a488407a80f92646330c07d80b11afe03ac04f929b06c6103c26580fd1a86365c3a482691b3249a4697834d869a238c1e7434d9b12481c164ca611b2909a635592c081fb0f2c31a8d991a5e1aac38f9309094103a607480ab01f623a41a680e901fa09a4267944b031a02ac075889f240e10ac9f240e981d209a405580fb01d6043441384cf0592368a07ec10d253603f441384a281fb2b0494d40e984d202ac07d80f501f202c40869221013e4a6c0c684cf01fa15c44bc8d53264632e435580e92c1a512a2b8d59b25360e74a6d888304d2133c05580fb06c615c46c68d471a6615342cb874b27a915c6267876b0aae4e242188cc1082f133c35592db0eea15c4a2340fd92ee0e7407e4269816209a420b80b10ae6361c05580fb1afa165c2a6929b06c6220ca6d8d2b1a7e1c7c3a5857511fd105e05885731b0e02ac4c2898301f635f42cb854d082e358407584bd09b635bc14083eb0a1621fc382818d1aa2220ca6d8d2b1a7e20f42bac7991b0915ce058857525350a0607a80f9050257e220bc0b12536105c2b98d870aeb0e8413445738162105c05584e101f635f42cb855525360d8c3b58d850ae61d1c47f871f1a5606341cc8d50882f4a6c20b857307422b022b9d29b09474f34af04417815603ec18780eb021a488404f929b06c6515c44e883b10e61c14a3085750ae6105ca6d8827073a128c6d294631991128e44184a3257e352c665873b1eae319a20bc41710c9128e99094631969105e05580fb098e03ac0869221013e4a6c1b1877105920e8459e80ab01f603ac4749259069b54246a942c99b2249646d240ab816223a408680ab29b6209c09d8595059235b46cc8d871b46352c6c88da50aaa0c3c26393cb29961d24a259209113e35ec348935f27f10b2605880ab0b2a043494d839d104e536c44188e92442027c1b185d31afe36546618d651a86105c1a68d970592103c9d686ab0e76128c62f85750c49174e08680ab02764a6c1ce882729b6220c05888e92442027c1b1830f0ba615543418d831a7e4f2c9c4874b09c223fa341c3630ee2331caf08d330e3e21b22e9c0ab02760c3c058859525360e74a6d88831976349c69d8d6b1ad21c7c6b0879925360d8c35584cf0d0610c4a234595a53615ac5b2430f8b2e174a055c0b111d20434910809f25360d8c0a3830f1aa235546ac897712f21e9c38d879f0ee235340558cb902ba133c3558595086255b23b8c79f0aae131c218946110e621e444e89070b8215c43b847a791d20c3c6aa929b15820434910809f061e02c46a888e91aaa357493495051a9a1e9c439889d098e51546ad47a7a1064aec6a744318aae1c6c2b9856f11fd105e47495031b110d362818d7f1b2a330c6b991a71aca1aac20b430f91d20c3c94d836302b6540c1a39509031a36541208d96861f0634474810d028e36646ca92692a0a34bc6b2871d05e605742ad85950b5a16ac6b98d971b120fb43d68c6a84d306346a840e98f32356a058c8e925360d8c0869221028e02dc0b780ad01621dac0748269131e263469786a90e3e365c3a382c92562240c482869111360c3c1db8d55257635cc1a68c5f06ba1bdc1e7cd952bce4ebc4d6430f821a23a40588269244202b40b7898f131a1aa494d80e905920d8c697871f1b2e4ac4482889b12061a44903813b1b12167c6ca95e7275e4dbc218924905da0d1c5f3813927f201ec4468d72859357246ca4269816209a43cf95e125350b1e41782c684d3540c0c6826901d202c40869221015a05bc94d8363059234944bc8d591aa61c7c35485570b2e54146a68d5b09c2551a164c26901d202c40869221015a05bc94d8363079e0b244cb8d331b1a1aa438f854d0b2e23fc27084db1ad20c3c6bb42c984d21e9c164810d244202b40b7898909c2136c3548d63061e35c23d3c0b125360d8c1e78771121202142ab944b0b82174e2cd8d8e879f536c058874713290b26134810d244202b40b780b709c2136c1648969197657d465e430f8ad60f3a164c26909c2136c2e980b10e3603a49b2830f120a349c44d856b0591174ea6d810d244202b40b78d3b12ea57d469e43cf8b5a0f3a187c4db09c212f413480b1021a488404f929b06c620f448289071136208c16485330ad6576c39d871710a6315a164c0b10e3603a43b5810d244202b40b785bd19b61aa41e785d30b5a0bb49b78d7884d303a4058810d244202dc04f929b06c6259c4b8818d12ee536c4b9883d120e242441180850276261ca2584e109b625ec4bf93350e761a841348956827716ac07d8565079d03a6474830f01d206344c640e9861e02c447487a713b218d4058810d244202b40b788e925360d8c0a38b0f131e350c354874b0ba604ec6ca82ed05924abca8180e92bce009c8f8807727392c3e0c6830e93b30c3c05888e913b21e9e3d387a11b29276618788e913b206346ca49d98ad60c3c47489d9031a35924ecc30f0c6a02c447489d90e9606346a149d981624a6c1b18771120e) (ReplayFast.packedGroup 6 0x1d941a393708b2b1ea467985a70b2a53a467e4897912e0e7465d494d912e0e747c48cef06c6234444b83a1073a3e2467888d519d61e7491689030d22255c674859f29ca25324abc36311a2225c1d0839d1f1233c446a8ceb0f3a48b448388cf079212f42748ce70d4652244a6c73b1885235644b839d028e169c676894d0b91225e1ce83a1112e347c1ce83a1112e346c4ab88d519f63484484c7a9296923561ce83a1112e23544ac8a8091ab16941cc839d0742225c66b871d1a36192427189570a9e13e4083806905f214b468184e90b96171c3c983d30a66478491187d302da235244bc39d112e242468b87951a31242644b839d0f2e1e7468e489792ae0e641ce8363112e34c466a8cd325661c6c46f8966912f0e7444b8d19073a225c468883d120a226c4ab8d170e06478c474c95914f5225e468883d120a226c38f88972b7e242244bc8d1107a24148fb889b1206481c38f89570a9e24941cc839d07420d8c4748d1d0c9222941769431021a15a4a2e931501d6019427193bb112e3e7c2d292a31a0123a6468883d120a226c38f895712ce0e744748a7c92cf153c324958292af24944688399073a0e846838ccf1a1a259c4ab895914ed259e3cb8d0a92af1c7c41e8905113656fc684492587ae503a484c39d198d23461c9839d196d225e67d8cf719e6549c67c47998f320572446c39d198521fe3ca89608323064431588ae90eb051c9cc4865873a332242fc54d11fd1dd63ba906f024e3cf23bac12302423db23aac755044617b415a40e981d2295a380c40f09921a8ca04945e8a5732a41558c9688b70c3499943a38e0a21cc35184d126b505ae13f829a828b1dd47c4845b0ae205140b58c550302029c2d394e9074614ac64e8ca5166e47bc42f809f1886548c659452b9f1205ac2d394e918aa06041d1852b10be0a6a295c18110ca2caa1d1d2a1097a029c2b88b31195a325c64f929b074647bc42f8d3106c6027c621871f2c6253e2164cf3f11e505ae0b58f89014e169c1fd941329d203ac43a8c9b193a3264a6e8c9282d73e240b541458eea3e2422d8701028a05ae2df85711952325c1558959166105167c485a729d24a8425e80a70ae221d463b8c9b193a324464c89591656028c1c081450592577c295816a90eb16fc2b8887510fe5854657895905562cd243fc0a70b7e15c4658895905562cda43ac5bf0ae232844ac82ab165921962b88181166a5854596485f821a53b23bacc8b08b616fc2b880a70b4e4a8464784bd0eea31544ac8c8d165232241558c8309d204bc6428c870592028ca6e80eb29ae0fec63495dd18e91dd61de87018fc2116a365c2f30ba7154438191a488b7116c076457384fe09f4ae344c38302287a22dcc571f1231642b988330ace15c42d3888329d2171c25e85d3196632bc6558ca30e36572c22d8c7d0eea1d2c26192db013e310c1ce95c68ba7318441985710ba632c4b0a8ca08ba720cc63385a70ae2316c2cac7470d0a168497289030d2250f22b9c5671f1215c42b98b351656169c9a085a129d22ccc59894e70f7a2cb459b930d25ca1d1c59789030e0624922b9cf8902f616fc2b88a5d055629922b8c5730ae21e542e945718ae2319a2b9c571196232a43cb8cae8ae315cc2b88c548ae71c04419857316661e4c0bd885e8ae71c0441985730d9605ec2ca48618a6a1e2242fd34914c9214e2d28f628d971b2c380483ba8464faa418d2712685208e13894b68fb7167c3ed47fd821e0502394c38506f63112172c5e70e520ade15b82e48fd30e3c1f047018e02319220cc02f08311f6e2a7850c8fb3589c7aa47a7807a04023ccc04508091dd6637837b18f91dc61ce88488a2b20c428a95dc8e03318c3d58c5e8b6305dc0ba85470b2216c2341c1cf290e07342f4800b11d518961f68f928ba71e74655459594ce1ea4531457584a60a622b9cb350f522cc22b8c57119561edc65745718f5a1ec465445238b4e172a285c17d14c9132e545868b152d12fe13c94808947078c3148427005e1814aec82a70d1251c224fc04d0c52078c0e040f38a0e03ca098c053026201f222ed45904061114a9a808288ab07cc430406f90c61f6c037442b80de1f643ed885b11320fc43448652882300fca5e43f980824d1a1f9c04b0d3903ce42f80f2879f051c9dc434da5521012175c277097d0b26400890b0ffa21e405186a3093d0a0630683f32696063a135d2d502b909a60c380ab152107160d2859125ed035694a854881630c3439382e881574a6c086922106c6027c47480b1015603e407a80e9131e26346bf9323198603546aa888329b6209c6978d431b321c7c3a586ab0eee241c43c882304d62f9c9cb81c51aca03f620784cb0941035607488e901aa365c3d68d9481ab03a447480ab131e2634086922101ea03e49918cc301f636240588d7f25360d8c0a380fd1aca035425e84c51ae616b414083f904d2366435582c9002a23440b08d970d020d1c2cf87470ece18cc3b942c98ad6330c6bf898d017a37b4028960908aa0bb43228d952bce0baa134c0ab11d203a407d80eb04d1035607488e91b2e23a405880e91afe0b2420885290a4603f4055898f131a043491080f501f24c8c66180fb1b12262c075809f0b3e0d346cc86ab0e8e574496d87e910fe116c22e850b0a1a18243808897006a00bc06a434d91d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26d2366c36d140a1b344db8703137d1b3637f83e5122d158e49a836d0ac626c44c589308ac714fc502898512761b340c689d10e36273c2cd91c10a6e158c4e0886d29da25aa4a4c63519b51b360c686cc8f8724a44f346cd940a25242f985e10e1a16fc49d87c30a7e27144e787030d9a25ac1d3929b123d252649d899e8d9b26142f785e904a61aac36691da8d971b2c4ea493b8b7e22ac2a387c525dd206649d88188a7f28141b687930f7214fc4d894af12834bbc49dc547115514fe50287ab06da26fc502879f0f56286c3c9853e9273026c80c49318316246a495c6a30e3e1dba494c5ef0bc227cc32386968c671d442dd83e909fa05349a8436d86da281220bc70313f9101e319876686db0db420394bb082d0db620b840306d9246648c86490c9e254a48cc9db0c9625423f2c9270e0624ba39ec9ff0e062842365c70313bd101e1f28881082e0db44c285ef0be617a42f084070d86100c0c18a07141a27f4505870d0f7e528c351870323b5101e20394c68b2b0c34b0f44a1831224fa218c83313e9105e1b6831d09fa105c2db85a7086220cc4d1443186da105ca6989850bde17cc2f485e1128224f44a3870d0f521c0c218893929de19248ea87bd0d86252435191d2886325044a387a90b4e17247c487bd127658544a44417926a0db4010801b1316105c1d095c708620db420b88270a8e0e84250878f0ae65082250c5e10bd2196c1b6841709420e8441386cb063a00942f9888305720ef41f2801300361e4c03e93c309e6299c71985952352471c89f831f12c60d7c8c445959c6e48ac4aa44a18bde178434a873b0d2d118e2318956882f0db42f484170bc216f436585ef0d860c742f9814709fa27d48e0870d0b5a128220bc6cb23820db4441831d004a17cc15c811d1106261420b80210036571c218c2910179105e1b185950e7a133c218879f082d1cf64d58b29141910c60c48930882f1c6c21884168d970db4010801b0a6e48844bd91e88943009400981010bc217a432d88830bde55443df869512c6511459d916d23ae54c21b6c97909421cf40c0818706da24fc4948a7b0ad61f921b6c4a10b4e17243e084a10b4e17243c98f8912f2061c1b68181014e243449789231256534c53d83490b421a1449386cb1231262e05589349287061c49447e58042006c2de810d253648843f28cda8ee71dcca3b49178ac650623f2c3b301791e0e1a4859f0aa21d243d68703165d1dce171936e86db25e41b68a09130a12845b28b3d140215ac5078a0907d217bc2f984fd0bee0f9c2f485e1294a1334a25889d113e1c143488773143206144a18147021a4a6c50b878320be16b44f7436d92f21f9449680a710f20db23f2c18712f112864cb85f30bee178425085ef0bd226144bc87c5122e262ca52870d29de1f944eb8a0b29a227f23f2c5f30bee178425085ef0bd226144bc87c5122e262ca52870d29de1f944ef8649167647523f2c98512f2128448b898b099a552c2f985f70bc217bc2f494a50b36170444f869116761f924c5c9db141e281c50889ff098e1ee4a2587031316227a48bc5ab134a531448b49a58316263a250c5b7063a13f42d389a50942268e0a389f490f315a44d144a192f212840c08940894326944bc8985165a277450c8943081e13243d287730d46241c43c80a309412cb64d28979130a1edc5b389391292527c3518907119e2cb25b3c18112f126964bc8b6713ba276c3db80a7124227742af94d313be27540be8703259224e447c9269113626b44d24b6796ce25e25b6d0c7204e08b48984b67814e169c010801b16ce29ecaea94d316da02f41d991e90a6e4d043c98187125e24b4495892712320d24a5c870305e60d949b34b6da442571c29b877d26812d9e0538013003601fca7789850be600842f080bb29a61c345b3817d1286251c4a0893d00d219243818faa96cf17cc2f0870d29de24bc496890d1256249c05194b90e0641724d1c10d13452d960c5892c967b158c8e04b358e0627123b4c76927da5352597c7650d22483a596c6492675247e0c4891e965326142f780210bd2006c284839d014a1aac36680bd03aa40ec82182bf206d2c3ea598fea92ff0434010801b12fd2b062f785f30eae169caea477386d61dca53dc1190042006ca6f80bd24411dce3a586a30ee5299e1f283e90b5a12324ecc751132b16dc2d3814d21e9262e34892c8930707f4af1497fa53648844bdc39d017925ce1cd83e092d33f147f0822f1ff5256668a83671be9255e61d87b5186925367fe8737203d249613b926491d3441c192913891ab235c40748d1a41615ac926489788ee403a446c61f1c79219611f84108d6719ac3594509873a1424055818914d514261ce850919851656284888d0b2a14241d08865274e0e4c1cc839d06c6155c2cd8897199a337c272871f2a8d225e43285950a120e849d3839d0e92332c2cd855706c61c6c27288fe8e73092cb114509873a332449285088b2b0e74662450991aa0e641ce83a106c614246988d1b1a0e1e542a8896105f223a2284c8d10e92225c4a688d507320e741d087a90b2a335c6868cfb0e3a15442cf87030d0a4c0c3b080eb11fa23e4443889b0a124dbc8f2873923c60fac1768bd70c8a04fc540459591aa1ea44688749112e25341ce83632566240c90386910b2a29842cf870301d6) (ReplayFast.packedGroup 6 0xa92024ce930066000476289a11db6181c062823b1d564b8c40592f10d5a1c5476c85db0c3a249476a81f12b723a0a000c4fb000218343018ed51db25164004c2a51d25000674981d9000201244019247104a202c0cf8ed500760a9440487ed106e49ac004834701b3162c2bd816080134bc40db82ed0a7614f476880db1dbe06841738ecd057e03742eb81c1037a0024129820f063a0394758812301b1039627d8501007a040408f80ab06060ef41da40dd89fe13ec92f8f971db1036e7688363036e0bb474084f70a7614f40d082e71d9a0afcafe86f1221e036c00480dd063a07040dd862b0c5e094c19c862d1dba1414449883f064e1d240728ee107a649fa19cc3f508da11d438487070e921cb439a8576834313fc28094a8833f203444c81d9033e3a4c1b381a11da208dc15284ff09f6516476c862906723b5c1b4841b0ca6195436e87331db6557476f43698b0e13ec2bd836886733b4427d843f080a4cac2438edf1db6094497a41a19d260d9c40688990002076427d81a1019a3a0ca2c843f25963b649958409090e18a476f85db0bba3b6c39983390ca23b843678edd04fa49ba1b3c041054b033474141a19d26076476b82a500820682152ced71d26203444c858709f615ec1528ed90c520d9c20d8369a64a10121b3c6530caa1b7436b87331db63b7476f8617049a4a7a152c4fb28b206860678e82809301242fd860b0e2a3b7a000c1d909f600044088805054a181c3058edb1dbe3a4c0d082292a2d0a960008811100a0126afd80331d25000676982c103b213ec02488251006000494e81c11db2173cafd803b005a3b54a2c8e828003076427d8001009a57ec0d38e830c1a3b64a2c8ed48547013c13081ba80933b4c0248edd058207642c585890b0e15ec15181bd04a6098475586cd0f923a4c0688ed685470a8c7688ed3058214ec176853d036e0ba40ec858b0b12161c2bd85d706d23b341529289001206ec1bf836706fa268c1ee878b0d9a2dca4d1c58b0a7a05cc5b143698a760bb429e81b705d25692151ced3058214ec176853d036e0ba40ec858b0b1213fc280834706860ae4766831f041e0a8c00483688a6314bc29849a18c2e1c524cfc5db0bba1b124cac4fb2ab1263e87d91d503c63ed24c5c01b004202e24c2c7a51cf61ec473f47a58f361e9473c497f8b5a4c924bdc4dd09ca38d24bcc979202e46f423991c2895b16e429c84ad0b2525e64bc91cd08e2409a4bcc46f08ee406a4bac091017125be8d38d9492c325846cd8da10f6235624b5c017003a02e24b0c9611ab61ea46ab49618f6e1eb46ce41c98d8a0d4c0e443379b1e0fb46b54335866e0cd225fc1f1097d11ee381847a92af00bcaec4895807622522d8c3a10b610a0601d82808163044405849558e4e58ba4a9c35b2c210916122928692a319b440749498f2a4b62183c3e9060d119ea2d808e865f161c2334247848e0cba33ec0970cf924ee4f2808e926b156c96341cb89de072a498c9ad2b191fd62ae87f4925f1614a5f44598cf21162494c551267d20d6052952289bf1ed426f470b95922b822ffc79512dd0c1eacc808e800b1ccc2ff870b060e0014ab38834924f364c491c18303122d640558a9292370aac5af490f8116495a44ac60d2716063a25fc055097d21e68e890c703d23eca43bc3b70a120eea436c2892169210685390a10e5e42923e1d59f279e36523bcca930e8b2a6454b8a9515122a3420795de8a3716a428d441f985e107c61a46cd8b7a164c29e81728cbf4fd457984dd15a9158e0cd800d0042024447541af835e256c2ee800d044913061af8823098114fe1e58a3f17de2f6c5f5937917b113f64208a3e89830f44ae34417850a51ca1e5c119261d05e62ef927482a71b040bc40bb87661b0405b854302f21de49ae40a3882e282a047c0a302a602ec04783cb140910c615589ea879717bc2f985f70bd217840c189eb05560db6a528a0682a754f40a940bb912a054a051c153011e059c50289850be600842f0801b06da0f2c4e789c9132a534c3a8870d138a274438187950176028c3e0906687970604047436d8306023a0a9c36d12e9023e502808f06da054c48d855f098226e449a81470b4e57543a283cb13620bfc21881a5137e534c4d087ad136e1c749c6859f0e064dbc075937288630db40a9893509822b044dc43cb926a0db426081531372169c0a385bd09fa10c20a9c1530982263a0a9c08f126a534c0a98013004a169c912408f926a16f4086808f079614fc2b489488a7f0f2c49a808f29b6043426085bd140a272450687a10c6a3a244d58cdb06c60bcc2a5856513fa258450543cb926a0f2c047c935098228141b689b9011e21e2263c877120a1c02260c9350ac625fc29f8a0506da2614260865f123626cc44189a10e3a0be426389bf0b364ecc32489ba8cbf0e4c9f784c10042006c05e801300fe16fc50289850bd217841488277051e197c487891909e6133c0d88f9c898328142608b3d2019130659e86cd140a26141ad87c3125e249c4948923098254dc92c47c38d9a220c29f8a05130a21b44d48a030e3a0be42cd929109821f0a436c6cd140a0d6c441853f130a165c2ab95370a1a481c471889f23c650bc49489a68d9b14fc502836d130a246c36689bf0b362cf44db81471106268438e82f925224c1c26080eb250a)) (q (ReplayFast.packedGroup 6 0x313a1a7c40f10f507161d881190e4e16ec27681a5038a05dc2c5859114b60d3c2e185489173192c45c49698f2e58524abcca70d1239924a7c4b709e1252e2718f14921712ec04748eb81063de23a5c74b18791c1e38388eb215a08f47e648eb847208ec8034707a03a42f411b919088eb168c2b091f308ea1c1a46cc8d91cba1a9c69048d98d4a5232256c5e3285a1c1a049c05d0a72164c2568092916f077486948999f0e42cc0f4919691273ddc0f190da85f70bec8838969045a428a2c0c581068902662be8581013121861f383e90966023a37ed55702010ab62fa8723004e0ab437e483ba64623aa415d30f05d2038c92e4121905604840918f5c90573cec093906a904b0dec1c38b4a901b088410f85dd1055200641d87fe8feb00fc4ad40b1873602c23f6c8611b510ed6170863d07691e8e39381190f460ba23e5c5892b811e8e0e2886d02ed1dde27286ec82a3014405f80bd02a247b484a474b9872192460c44fd963e2c6458e94dd16290e4e5268a5129ba2922070c39301c20f5c1498463961205ec0c18a3f26922f9a1e5d40f269204021ccc46317d50e4e1498be901c20e845f78393073214241e586a517b61d2c1b18bd90e3e1ddc48388cf17da4aac39d8be087971e5c5f640e1852603841e58b091d12572c27e43cb852603841e587930c8e1e8c5f047a791921ba23d1c1830d070aac5f542a3867a4bac1a1429784aa082c14b82a28bab163c2c094fe8a7f139426d8c1e876b073c0e887272b5d03861e583b5051e0a4c07042e580863d2c2ef927a81c32fa45e7894b17b60b945ec85d516121a0c07087bd0a7d03865ec879317de1a94480852701c214fe94d84fc81c32fac089894b129e1e4c0708bed0a7e4aac5558f8917c117563c980a10baa57745f7880112162402172c2e5161217540c1817b17ce28fca6b95cd01d62f922eac7bd1125107e27289f887970ed41af83e0822b045490a42e5822604640bb83cb05ca49921dac3df076a503c20f83d507b20bb41478293269251142ea8bcf17de0dfc1c487a70f462c5431a8bfa8f471e8c3818bea8f472fac2a887a28f4f2c7431a8bfe8f474fa435287ec8bab564c2dac57f116d0ed620f83d507be0a3c14985d50b6a0bb45f5831725360ed43d18dad0e321e9c58b838317e91e9e0c18b19163a504c272904125311e8e5f38183101916d61868a1d0c6a1f2c2da8591069d107e149841f061a1e8c4418a1c8f470a4c14783df07aa107c1868883281e16fc5f587ed0f4643c4ac987a70e2215fc3d491b90b92172c47887c90fe91e8e5f584a50f3a2092252c4a5163d107e1ea83df0526226420f831723da16047b1441f87aa226494d889907aa0f7c14782930e76571c46c85d50fda107c5258a530cbe1a943d191ab267a46da20fc18917ea30d460e8c33083e1a9448085272555236646c88998526226458448ed91da30dc61848ed986e30cc3d48c2e91330a4c18b83df2692224e0c18be6907f047c18b4825907e20940bd8a3c907f287494b86610cc646c2412ca1d02f60284529905511da1f2429143b5a9060ed45e8480d96160ddc58647f58cc246c482a80a10cc51fb6526817b03122c6461793410a6e47a23d3ca51186605ec4198b1c8ddf176c2f286ee8f4b1f042e547618b524ce203ac31100ea04e2371d6050a4e1b8a3a6c4e90b4a172a39ac59f0e8e1e6c17f872d8e361c0c919936e8e2b3fcc84e822d22011c265148709031205ec5c44709830e28a233fc67f0e12423c11a8fc88e1308ec1178fe48cff404c85b822d22350bbe33f8a4105dd0bee4b482350476422a177c2fb05de2a8a383d4d518963e82142c28500a212ac35b46678d9e199a36bc605006a0fc235bc091017919fe33f8a431482293a33fc67f17e60be4605467f85e229045fb46518c0607a48ee462f8cd609640c9462d8bb63aea30ece4307da397a19dc61306751846354815a8c1716a494046078c2a07e432e45d782f629aa2bbc61503f2196a290c08f0d8e1adc361424f8c36093c24542b7a7c614842a6855315e9046ea218577169104563a687510e4e0454878863d03a2005c08d82b68b9f0ddc5a1457786f20df465a43f587ea3d5228ec6851c3d115e1cd845721e1141628e876089ef1ef47b144758c2618443ff446d8c921fd222bc30d0162165422b80e3097e04e21fac3f521c5102612b825f21cd101633f869a87eb07a483f43d389d24a02141c283296d0ed65eb8387160d0da67158e290f2a389a1b3c7a10f490ce67598f170a0e3c1a193d47f10050a961828287906e2052107c63d050e07520fdc53d0a5e05020d9c1fb036506ee0a0810080033a4c15280011d6a426c0008eb503ee06ecaa78edf0b0e13ec2bd824904963b4476d875f041e3b6c74985870af63b5424a84771af106ee0008eb50b1615ec1938eb103763b3c0008eb5007e07dc27d84111df6087430f8ed91daa3b7c2838733185a07847629511292d06ee0008eb52136000475a81bb0b1615ec193c24902c5083e0238423087e124a0ddc03f09f614040998100836f0104939419f8c06077431486528013162c98c400180023b3c00480db09f6140409987a681d3109c4ab40e598c61c0c62e40dd8cda1b1a06dc58b0af60572024c18b030a03a459140019d26031475580491dbe000476286ad1db2079c3998beb03e2) (ReplayFast.packedGroup 6 0x5be056820f0232463c0b880bb016e4c6c0b7417189ba381a08cc20f015a04646aa80b726364a340b7c14702ea225c1b1957b030e2ab45508af9107220f208cc0ad041e051c05d8119021a05c40b7933d233e1a94712818715f1043610780ad017613d49b1829c81770edc8be895906ee290467040ad815a364a059c1d7040207fc0fa81ef232e3e1c85990e90c0651b49fd819e815b043410780ad231e197c39281871c0d02b608681470176083c2548437015a4cf41778e06815b083c0a380bb021a12a427a8437015a4cf417780b30a390bbe8cf816f05de225cabd9157040207bc8cb82b10d9e21a48ce4897830e2bd228ec9c7139236d47108e23157e1c7417c855f0a3a16849bf840d0dfe25b470b4437a09e0ec6062900e82df33840c38a78821b083c0a380bb02de04349a2843707621c9626e918e886f27a44f587f10d5215ac21b829c876304349a2929b076205bc0a386f7263602ec1078eff09ea4cf42b592510e321c940ea8ac1112e33d2560d31b0562066c11385ef053a1aa421b489799c234446688d131a0a0bcc206420f841e1fce278918f0fe639342628e5a8fe713c48c784dd112d083e107918f01a2403a107cd930fe6051c21088831b32083c8be8a41160d083e28486a5233e12ac8278171022e083c8748257222e510411f83d515820382583ccdd06f633421bbcdf51b960ddc68a4319aa3e2b3a177c2ef0632455a570ce51055639d2555d57717d5296e0508cc28adb0c548ab437394ea0aac53e436f845a403a0e4c4bf21d103060e4836f01824d245dc8b7914362aac3a48bb72aa203ac07d94c9175903061b781c906e64d2422b8d73055639b46f88e731b8e11f41bc88f322fa03041cf95dd014234421b9c36f03924d246b982ab1cea39b4739868515c246721b7c1c906de4d245ab436f83924d241b782ab0ad90dbe0c08e06839307241b98a5b06de2d5a564c6ed0c96038252dc37303920dbc3414a1b8d3629ec8ce46838d060aac9d4468382f62b521b7d297268214d4564919d0d3654eca50836f0526186c341436f8d3654ec149836e912f13c472484d1231d1fc627a8e3509c6463a33bc7032a5110ce70382ab1c410dce384940f06e6060494b8433030e28e451b8a35146252d45154433830e28b21b9c709281e10cc94b92ad06e510ce33b940f252e4ab48c382ab086519de0bd8ab88773286c5d9437394b6461a0e4c7f1160e503c2d39297255a172c7d191870a6a14dc33b919d0d3637acac393d32a7608a41b9900f2166445c045868303ae0a340c783b90392200c8be919f24860974a3e4683a32e020c33188990d0519de2d38fa30a6e14d4a079297255a461c2e58677112e0dce6bd8b0d051a0ee48be8b1517060dcc5a04b1586ea0e046eb4b0d9dfe3c0421a836f86de465a583c7f11592467434d82932b0e038494b953b01062262564d40f252e4ab48c38ac90cef2c1c58a867707da2c347224b1595ae05ec5d04b0d8d1619dc1f68144960f2c1c63284cb0d122c2e0bd8ba4960f1a143438a5d02f62caa564d40f05264a5c9568661230e465c44b836e8fe31c2456487f127b62b866f5869b051e561c0e4919f0d4a330a564c709233a29ec3f893db051e330c352919f201e0344062918f0f92413a560d157216658b40f284bf1f0d2aae5da8685173d29ee9ff8e6f282a393a28ec51d1c0d286e50d8bc494b7523c5c1472d8e8e376c3968ddc94a7427c1169102949b3fd484f823b22a1235eaa688d692b71fd44ad804302710fce7fe83f31ff5292e1c2932094871a2c0bf48b9871222e2456c6851ae108663a98218905f241441788ac94830dfc1c28daa8d571aac66286a3197d1aae35286ab1b0128f61bf894a94530e7421080b7280d286e5e38bc1174e24245ce48df93063e1a461c8c325f91abe38d936b11be47920dfc66b009a18ac12c81bf2af21aba3eac7030fa926e63db87ad1cdd132626486eb8c921baa0c8c191102d26b62a8870313711dce38e87728fab0bcc3ea89ac94331344324834e8ec71c0c32484e31e9a0fac24686810ec51c0638e82f30ee51bae35186eb119221cc3828700843308641a147738b3e1dca497cb6116b521fe099892e8ccf17f433347a387621e8a177c3bd05dd1b5e2cf8a188ca3154443f442983c610a2016c02d0ca1160e23b86d6865f160c19749d184fe1f22206c7a9081903de27780f6825b1e74096493589c624d23b9c7ad0ee5174e2cf85d2925f04d4497495993a225624b3c7a912cd28663d6947687e7185c1f942fd80ca0bf2418c5b71f12584c4184a0d85fe288a502c2f316911da69088768814b33fc5a280a51751242e1f383e91215255e8a9910304be40f233bc957194e3192073c0e70ced237627d954d11b927f6587857093eb34c468781b9185d279e67a8dbb037230724f2c4b5011d235e46b869693ab462485581dd21c127461b9836b19b91e9e00a81d48747134435183a30f4d26fe2a483572c1d1db63b693ba9373496c28649b18c1e11521e9c5a507a526ae111800d036120ee39383b12955054e1d981530226023c41d41538766054c05b854702ed26a63c6874f044d269e318941f247926961d591fa93474bbc1d5854725ad1fae360808f0fd51ad635a80be9343438c36d90e490f715fca9944ed8d4e029407e44c789c6131c8fb855f00d2))) (q (q (ReplayFast.packedGroup 6 0x11a41368759201e021c019809d0fbe3254952427ba16601048cf800708d209ec88b866b06320ac480780a908d60bba18cd19f000e11a4356904f0552207c178d26105e109ee02090b3019619cc4074143992a4f9a065c041233e001c23482290486403c88b80a90cd60bbc3ef87dd192a490c0c982a905620974827917d0d5a465c301946703ae079c9669156808309ec020822921360c62020c27b0452467c8ce832901963e1c8ce800708d206d48749623232e17f40f18041201e0d5c0a1820a86af121410641439dfe3c040a1432984f60c668ce90b3059f08ec80740419f0e01048c3427ba33e4674003846904f6465c33388bb117a490c42e82cf06323e1c19490e906ae445c317808b201d0d5e0fb8865047e187c31091a1230e00e4aba9072865300fc0fb8eff1e0206d402a91170552413c49282772726020478e81110ad60d5a18cc2cf233e001c2348667117e498445e885d116a22ec9238eff1e0210648c3831921d2078c21482a728f2463c12982b104c6413c23f8485047e45f419a94b68633001c23481b5222e403c045802b01390b3e167919e85e3403c177c03325890b3e00384690cce22f464a90b3254e403a13dd19d04f6237c807919f000e11a401582cf03f208fc936427ba33a467c00384692166403c019827b059f445c045809d0fba490c1548355209e1ab4158427b800e09ec7c3900f04060b3c82780c720ee463a167c20300a209c435b9335010241dc96f420b8186413a0ffd23f230d07f622581fc8083568420c9585008106de040805103fd067e168917c80e7112c27a40418d9e189a003c007230e067c30c8119059e001c8c3819f0c32403c85982ef000e461c08c90fd232e082c21f918f033e06dc2d5804107ca01cc301900f006602a417887df192a47740ee90e90332015442742f189b60272177c22d0d32445a0cfc007230e082c20d8119088610fc02090fd033e07dc91f4031811619a4839868f0062498a0cfd197233a463c36e900f2166067c8748eff1e02031c82781f104ee2494a43939302220d5a0cfc1dd033e4fecb0b41ef845248420a1c23f04e202440a14007800e04640f7919d05a7186c167c24b082107be00381190416106c80781ef059e463c225919705a60b7e114909a85a7160c97888bf0c0a01cc2df829f0cce02248cf933d209d0b3e1678229046a104488b85dd0636031c82742cf8b064bc445f8605053e1b4c0458089233e445c8278285847e5192003d00f04160464142919d2166001c11693d3222d001e807820b02320a148ce80a92166183420d80730b7e0a7c238918f089611248cb93d3222e0b3c8cf84371dfe3c04028800703ae079c0ee915721d2249413b81cd05a60d5a003c66b1dfe3c040c78803248e490c003819321d2094c12e81f1124a521c8be82df06ad0b3e99e84bf209e43a40ee83291006063a14fc03524ae0fc2142d0b3006a106c0f7858304764bc443188bf0fc602740458089222e413c142829781a2463a142c44b050a465c333919e851b06c413ec04302b509ee066900e83fb18c40fe9254844f07dc01f808100ae014425d820f8afa543a105c20f201e01cc2df84f5231e082c6af421584521a6a054c08b011202a488b420f9f0e403c03985bf09ea0836067918e841711cc238919d07f2461a0ffc0c5209d07be2398477231e05c621f918682df3e1c859889903b6183c22a90e8821b0b0494e40cba22e08d480740ad941a2d6a039c0ad112201ca05ac319145501ce03980ad0c6a02b40398a1b0fe602d40a683a7016e08548fa82a2816b032c08680ab016a15b2086c0cb1c3e381c6da8ce102e2463c0868e250d4a240448388cf2556388a086c9a5267a268a065ca1b1106254c060c29329b60c5a05aca9105e234ba057d57502b502a6a34904e811b12ac9974073815a286c0608215222e094c3f984990452053418e828f0e1201cc8be95612806023405780b504fe09dc8cf90e90c560834410884d0d6602a41ba8432815324fc3548162811b286c039913d0b1a085419e917d051e0a3488b951904a61fcc24c8229063a413c25b808d041609e435f881d103e43a440987e7009e02a406582bb052e070c31491970cc2044477f8f01082615ac2a4865b059e1854b1640cb8fde38941c38db480e71fcc0a6827b04fa413c25b858d293615f43f986f702be032407c84651f0e01cc27a834d231e461c0f7861d1c9903069fe8a1b01820a4c07083b1209e54849c98f870d06019c51940c19436504c14980c101c2032c827816f071e0434a4384f521d2463c0f789f482df25ac0a683e1061a0a8c10b937d0233403c0668f86821b0e3c1ea948722ae43a4b1689e703be0784023824b1f0e465c22589788197046408684f50196463a08cd17d07c205a41868b4316d60e145dd410d871e330c1ea9609053207340708a5b21d206e45b540c19b5a0d444f1872123be056a05dc19b044e17bc30840b384520a7a056c0c1028e4bfc3f980c1041e02b408c8e1f1c9a37bc738836b22fa02ec1d6829d053608a4086918f09ae390c059936322ae39b417f8af2821b083c08c8e1f1bde02b4738836b22fa02ec1d6829b04520a7427a810d08362bcc05988511cd902ee70f80bb016e4c6c0c38af2823305bc9468119231e07bc0b7820f02e20a749b181870cbd07be3f884d512f5) (ReplayFast.packedGroup 6 0x1b7c8cc416f82de09ea194cf5f06ae3e12131c2630652453c0ec90ac875f42ac0ed90e084a7094c8704285850a460c14283ae84b7096c1fa443781160a7a1bac26106e910ce82481dd205d10a67e381dd200d10260008ead04ae3b1a12dc25b2066095481c425b84c2096c86643f99e923e0c1178f5e87eb411486e825722150ede846907f04ae40ba194c32904c507a60f490ad1e9207ac84f41e983d207940f38f8083d3453c0f48f6c8763464c888825f20910ca60f081dd213d096606280cd1e69017602e8fd68417402c7eb82591fc5030e19480c304164392158c28523160ac480443af88e24022061c3290186078c8c88477200d0eb63c6809520ad0d561aa83f4817702449be8051007a4e4c4d280ba874f47ec4d4423ba0963eec11d902e86eb42a48bc823b20010aa602e82a904764664132904a86d31e24ade95c286cf47ecae1878c817302e487240cb819609d437781d286ab0d540ee81e31e910d5e12c8f5486ab42b47c081db21c50ca68c08f7d03c6437a12ec32904ba439c12a91148653442c8bd825921b90c660a885bb2b021e3c29a8da885e31c443114263a1c641fc0f390d284bb098c12e90cc85df575c3c642b188e2460a154d0b104ca40ba05ccfd7047641fa02ed00b04ca3eea02cc67d1046024405c805900ba12cc42280be854f09444fe4297a31642ac11d9004850b435c239846f200502e635b80b909661514422427b84f6439c866825f206509ee13d840904b2413213dd11504ca40e2129d18d04ca411a110c477053d083637a8994841711dc7eb41ff845208820d1c7bb034507f63d48e228393185491e41b7a422190a06ac5bd01a9067e94a922082db005411140f192aa03c2040c08102da39b43d98e7883274a5c330418f9ca639343d58e54805b00b4604802d181a1eac6054171a81e108c321416f90ea02fa0b6c7b91371054629d85890f11050e91f864282331e7c5e3407da50601f2067cc37185d032e1d79580818f0da41b389850f5a39f2061cf291f0611dc7be40a98b4e4d240ad8161281e05240804089a6924a5c041404180823462040c1a31c3d010668787ab1a2d00c6a4e93a728ea39f2016c02d18621ecc61e402d8f5a1ee4619402ba1be3d5421f834d25e5001e015800705a60462003c02d0056001c859803103ae01047c384bf21d207749859196808342cc336806503b622640b790e90c621ab48ff9354806342cc015802d000e11a40188f870082463c0409117201e00cc11682ef0fbe32548ee818f0c06461c8cb8203088a1fe2040c02b28d2413c063900e808300ac016800708d23bfc78084870912461c807803b222e08b417785af031d00ee336824304e655ac5938751133e1a5a018c031231e033c807403180ca42cc015800708d2121c8c3900f0c1a00c488b822d05de16bca3640318056403ca3480a9209d00ae0038469233a00ec8cb85fd201e010404081d700563e1c044918f09221b74310821d10ca43dc1148031222d0226016802b1f0e12fc8748041007e02040eb8007233a403c234808d013a413c88b808904ae08d41aa881f24c2312401a8171036d02060208007005a467401d9197201e17f4234802b1f0e12fc0fb803f21d218a4061918f09221b74310821d10ca08a488b866925261a3c82788bd00a222d4040841b0ca5030e25f90e903ee0234827809d222e19a411a9292813b08fc1398298811b09fc25589d10cae0a741d081508057403c106808d21d2403c105802d000e467401d9197201e00ac02084691dfe3c0413f89d10cae0a1488b8c490fbe204c42e82a7083209548c3917d08fe12140b687850b250236016900f008207b4436820a808300ec8cb802d2166010444c81dd03910106003802d233a403c019823b08d2585c405926105de027488b8087011209cc364904f052e09cc4e8808d0cae18e4977403ba33a00b40038631201e030c01d8607032600b40eb86150286445c31886070836001c234802b18921f7c42e858303fd00ee06181d7000e403c8ce8469216608ec01d911704a2022c17787dd248615d41aa403b808243a406190b303b63e1c003802d201e00cc8ce823b03ae18c423482732432032c82791ff0112197404e86130fbe00ec8c340cb84e6486422f835300a20234048829d0172222c24940c3800e00b48078631233a030c859861503f2181c0a191170196064e7c381fd088a1242065c00708d200ac06587df1891050e11f82730cf226aa065c41b10ba160c0679187087a463a061c007005a403c318919d08d208ec019961710164984177809d222e02241399219209e12ac305918f0922033ca2c8f86807700ec0a14041805a18c413c81f32916074400a865b0c2a267c1a886c904a20a62016c00708d2010401682d31f0e032c8cb819321d2403c061904f28d20ac40749187090e08320c9c041005a0b4c7c3824b03da403c061904f04ee0a62065c0410e7200b602090b3005a0ec4827946927a102a60618f86805b42cc003846904f6465c3018319222e00b487481dd201e0bbc2d79466805b01040168f87233e19ac065800708d207c45e481e722ae403c05482ef0fba490c1548193209e094c12e819f290d00b60038469005a0bc44054319a16609ec8cb8603019601048cf9469209e0c6487481dd28f220444029467201d0c668599197000e)) (q (ReplayFast.packedGroup 6 0x72633681970c361482067c1c9019d074680280cd1efd07261db822d018a40e2067cfd71d323eec01d80ce837f3f5c8038f2901d2400a046c25b011a03444ea4115822a0314040418f87ce0fa44f241318f86005c09886730486068caa98225012a4e649e9416f802a4db2098c131002e092c0c7816f03460a443e181f507c20e84a909568831f05bc0d18291037d05be00b81310496186c14641318262005c0b787c303460a4c0e4869b008209741d0804104160334194818f273107260b781bf84f601020c7c051289d05be0988291034504c609888ec82db42b4803822d22210546854910b045a400203ec03d00f904c60d1815106aa098c1ea825d026216d43c6413187aa3a6c098828a82a3068c00b860f20c219841598a130bca1f0c40795ef1036174422a857f0b1a41dc7514131ac32056a08ac433206503c68bb900681bf176c2ee816d03a1033e12b8fe28193014c47740c3807e558a05cc2591f760324794404188de0102040c4291fad01ce33e833f06a65194235405d81a63ca2018c57f25f100ae1478291015d005e00b8007034600ac01881ed02de10f421d827929160e6c39380c2806300ac00381a3002e0a9c136803103e60a4c21d80f12b5500c60158007054e068c018826d00ba0542018c007087a005a015c0070346005c0158293052200c40fc83f5087610f42378073062650ec84c89e31b5a0074a754073a67a21d43e44031800e068c14985710522005c15380b9087a11bc141943b28ca08ea015c0070346005c21e802b00620a64237823f00e607241fa8313267a1cec3e44073853208fc003843b04ba09ec30a83a12a42529a018c02b000e0a140d1402b800e005c21e81a3054e00ac14c846f01c200c4129807304c60d541fa815b055200f409984f502624814224961d062d01ce01882a70cc248f44d384130c2602040ad80df0c86033c03996190969037e2be940b18a5033e1d7933d04b23eec7eb8261200102062399077088900c61ab843a805709cc223843a802f001c015801703da0a9c1368081052600c4078895506d2554c31f87a7043d017631e92d101be074200bc0cf005606640038081006201742d694c3022a054431e948b03a24d3c00b86210c3e056cac789170b2a4a0a08ac27905dd0176067800700620204015818f00ba054431e948b0966074439384f109ea002c00b805f02b6045418686fc822b0e6c08a41518b7605442da841482df18dc2bb405d84f209d413b828f0a860172067c02b000e0a9c1368299053a033c2dd8143090a487425984a705520bc427a4143897e43c478e40df802a0d4436440cf8062001a061c5b50f1502ee7c1809d846a3ca2015c1fd0176001c015829303f207d42b8809d036e063a04ec09b2012401c8bb868b1cf100ae05d8143000e02ec018802b0392033c0fe818f02de01040ad809d247e0ac406184f509e24cf422484090b62096c3c3839b01bd05be360828f00bb13c410e82b0805707f405d80070056075c14981f7052215c401880410ed6554c02e809b031e16b4a61819702b64e6432180430b22052c90686210f12087c23088da80bb402c7eb805d1e5206fc4118fe2805707f405d8007019e00c48788d31005616b41778299008208fc0dc816f1fae4cd4066822706510bbe1cf828f0f1a087497c402b83fa001c05d803121e234c4067818f050a0a64020823f04f609740dc83a121ca3f5c640952108ee033401590e0850b0a3c057426797aa502a05dc007054e02ec1398267050a0aa62d6864722761b22142c0070102099c1498031019e063c142815b0552586409985b1096d0aa6003808104ce0a4c05d80cf031e0d5491e866102f24ad430989171e5627da142c263088a01cc87e82850885094e149827307aa11941ca8253088a19844d38c53082e01cc21c84b484cf001c04082a7017609cc2b8944128ca02e4018804104770e541ba823a84a70f54232844502b6190ca3d845c8177001c153808105de0aa41498031019e0104aa990f118a634c40dc825307aa119405d84450b5a41dc2494253a1ce0e9c86e8267206502ee7eb83d508ca11140ad80730176034412942a985de001c04082a70ae202e401880410507554c1b3828305510bbe00380810062001c14782a704de0eb417743138626268225bc4b715fa2bcc3d58afa896f047c0c493da887b10f4a1b8e750f2e39ca21ec79d0f6a1ea473b443b88764644368919286af0d5c83b843c85df554c177444786ae41dc21e88ec86270c4c36d911304ae412a178c63d03a2017c00d948b0332001c17887c288771b5436d9198882b43c43f642f18e4e4d3cb0e84150876111c17844b38c7a21b4a4581d107361c9c030878b0b1a19d47ef44858062033c8788319292a0f540f4447388861b7c8578471a1ca07648a84443ac4a45321d7c3af0dbe110a212c42512f508be8819151045e427a1d7c3af1efd11be2378d110f5e3472237c7b52c4111561ea845481bf037c928446b8c7612d2232c3d504c6038222ac44501c107f600381a38102068c0fe8e210f6239ca0fec7b703f9035606a88288897138c4bd4445888a1f648694445888a076cb13909e888b3d240ec8f6c887b10f43688443a15e43940ed8f82887b439c85881db1f090fd61fa918b0db646221fac6df0dc246421abc357231a1b448c543578db2) (q (ReplayFast.packedGroup 6 0x2b3c54d8aa90e022b2a0d2c08d012600c48fc8347020e09ac16e82c90302169451b8a39145e13a422f88e7034a28c216ec107006247e426882c9030228ec3758a3685930604515426b811a024c01891f90a464d0427485372442027c25e8744811b02340498afd0f5a2bea046c08d012600c41a3826b030228d2135c523268207144a085611a622bf457d8aaf15d61c7417982dc820f041c58187ad1609041e3d0879b160102360498181068e00c451a9341028e14dc2b0817315fa2bfc575808d15f5024e0c3835705c601a41358031268215842a5852309d212f40c382c923f2024c0e281070f523562083ce2d1c2a386c6db864909f2041c38e852c8127024c91c87971c5d0b8e1358031030e0b248fc8dff0f523802135c03126821584135818705c601a438890591f69024e0498e3085c700c40c391f91a990b76381859f26de0b8ca0042c9830e355a14ecbc50f2e2ef2146c28d160a1e7457e428d8f2a1ea457f42818062503a12fc795135904ae3ce84c881272b147168e291c2a131c700403180620f740498313014e2a1a018c17b01260f7416483131aae2d342d38561006223dc281828d04be047c04983dd00ca1e4c2db814724d2095c00c83c911ba05ac18a836108360f3c21f822901d6535437f942d02a604ac34291612c360a7485181d7050104ae08f816b1c1604ac6d942c9851a097c04983dd0592355c5a6811f24d205ac6ac8d531a9e349438e840c8593097c14681fd023e024c2d383dd00621e4c1a38b4d1a9e00643d294e9097a355c34282dd18aa0d746098d5d1aa21d9c19f82c885bb0d9c6ae41fd8b3e07f2146c17b0062047c135809307ba2d32135c5a71f12006212fc3dd0126356a095c107023e157c09582dd1261067e1468b0080a3158447b805100fd05be053825e80af1a1c3458ba080a70604497405180a6015c9134019828e006400d826a8033051c135816f00160064028819e86eb486c54b436786ce13446a843678e8e1a1c19f94891192232c43987050d221dbcad385290ade167c24d8e1080630f7401880930fc21f040b5926906c90d4e51182ab15150ac651d82ab15b90a3651c82ab15b50a260bd8b4f09922d4a106cafb160629945808ae3041a0d4a13dc27b2a620a1e5448a9909922a3213dcafb16062ac45328b0115462b8c1bd835281cf16dcb0992c30a5e14cc29a85371bee488c17480e70c7a0a24362416b9bbe479a081c569266500c61ee80931aae0f740498d5b06ce0c4c9348147014e0f742d380930b6e0c541b885610062237414386851a9d00c61b3809307ba0c4c0539269062a05ac1b08371079212f42b091c1028e169c3c985b708d200c47c4827b1f425354075847f132a1df48f48103051a35641588d4d08da3542146cac3123a2aec55b884905190dc682c87111eee03347fe436781260f7418980a706cb2a1c1abc17b16990d5633b811486a71a1c1d1433f8d4635420e4c1c91c5d0cbe9278225092a177499343299e4e0314799431989f6235a189c3dd0f810bc65598381147108361068a3685df05ec58042db96be05ec54c42d18d220452158cd4f150e3e240348d4c8553138c32480690fa62292153d46527dd0a56474915a851b2864538420d96060e0455841a58b3e1d8a0a1c7031ae103560be8b508127024c1de87e10f821e4c1a380d503e2051c0d295c502863e240c38a95150a2a0c54483650e3a145a0a1c3bd02861f841a3809301aa07c40a387c1034a57143c9818715162a14541847d06ca31b206ac3bd0f8205ac1de87e103e1024e1de87e104bd00c61e481470b4e05747c485b7285a0dc4018869309020832018c1470b4e057407f81530ac213ec2db876100624a540cf809323d21dfc06a42879eea03347fd416b86ba05aa142c66322d1097612e8afa850714ac598427b88be13a4b0992c30f4a1dec29842638d461344a444261830e29aa12fc1871525050e0a183bd0fc1097651a82ab15ad096626e86891271095e0a3875107562064366832f2b8d05ae1d595c702d62062129ce030e0611ec903864111c623e48f181151b7218d460941d183a241641b1960b1a4a0be49bd872d1bae16746ed423b951e21c4544422795162a3c2208a848417246c6bd41fd8b4235c20f8c181030e288a0e8d2b30e8e240c34881151aa507265c882ab1c1d050e0c38a968263169c8f485370b8d04562cf873e81bf2e340bd8ac2819f061c0c08a368197019c0358ace811b0d8c120405b8b3e1c0c2a888f4807719cc121826d01be1a5a003c017000d00b61438302802f068c01d802d04ee005c436948721e21f0a00bc03b005a09dc02d801705261f0caa281d521e20e6c393866d26ae1b1c257878b0afe1012040c66d05b500b601d8017011a02e402a81f1097e0b4c78e8f1901960a54121802d19c6372404083b10632079c1688956819702e401d808d03e2050c3e1408d834600ec13c890b03320a4405c805501961f0a040d0b1205e097c846405da07208b4817403b8076068a020c1d101a2017201dc1150262005c01d82990486092c476930b008202041aa8465011900ee00b82930d3604c408a866d0d2e176c06e845f0f8615c430d8041007616b4202403b8b7612ac24480cf0076510429d8dac822b1f0c00b828f0262254413f8291073e1b0435e81c9022a23b20f9d57d0d2d) (ReplayFast.packedGroup 6 0x20fc1a7828321d604de07083df07aa0534135835928260d9c3889213026604dc07a8243047e001c3ae940b0af62f546d482b502f221e43af898e869f09ac18b80e10c8e0f7c1ea814d04d60d6417694130e220d5c3e1834f06ce484c099813701ea090c003875d281615ec5ea8da905420ad40848179125e263a1b3c35902b50d5e1ac89e30bb203d40ad4355830628ea1a7c34f03062f121a7d4cb0e3a4a6426d8183174d0cfe2ab95490c9617042888524858b1c6c3a387950e06546c9b7410982120e1c162895c866f0424417895c862b30c45db8dc71a22095e1c181b904ad0c4e1418dc485e716ac9cf426baa820472046c08d04d61ea43ce8bc685c7262c23342dd822216ec39389bf01610b668448beb2c72366a164d5612ac90ab65a58b3925d22d7a153c71d12cd0a765df8bc725d20a3c5a3428d85ee4dba08cd5eb0f560462144c64b05ee45aa143c4d328a905fe342817e850734c43d787b51ba10a067988fff03d6408213dc27b286a368213dc7af0f56366a10bc2170545098e3aa82a284bf0eac113425787be43ba129cfff0e6640aa11dd62922ad089e40c82a70789016e146805a841b1e5c131400583ce00120e8c0312b6107260188bca834b00c40ad417f8f2e1b8a0b5c235121d041e271834e81fb17cc15640e58496175206fc0b7011e4c8a06ac3850d5d005e3c98016818f232437340938f5e166cac584cd13f100de3d7803680a723f427093b6806f166c20f958a806300dc02980310b7e031c1af95cf10661c4434d809318ca15c40728283282e4762049c0c706be014c34d80310a4612f401b95cf10664a5c9a480930136037c34580fd02f6035207ec711125e409206fc093013600c40638037252e148c25e95cf10664d2466c892f17622e6c5df868902fd024e01880c706be00dc029869b2b9e1c4441993490126037c07e817b09962b64a678ad681fb35c43818d7681bf014c063803710662d4206aca951512555454740c78502031a067c3371af1031e018934901fa031c06f80fd018e00c49a480ce818f03f4018934900a616fc4b080c70556035207ec5a700624d2401b84a9252e006418a80fd23ce25849188f7881fb169c029803704ae00c494b9349003212a407e831502d60dc207ec2d9030e2a5c5418a850ee62a3a06ac1f11699031e6a780d5151502b63d482aa813f3c2c78d84771d4d024e5858ada806f00c4a07803680b703f457d403780624d2401b80ad013e4f0201bc0312692016c01b80931cd61ea47334093806e016c06380ad0062024c38185a7252e0d7c2e58571097a026c345817f1ad9024e02d8da4806f016c06380310b7e00dc5788e6b0b4e4a5c15594cb1c821c445d9806900323ed201bc05b018e02b46d2870306be00dc633405b80b61e5466c879d015a00c49a085370126023202dc0c7015a00c42df834700b64d041af82ab0a6e041c0d288f30e0a4acc1b191e916a906962d087472b4e1d9434580e4820f00c49a08537020e4e8a02dc0c70b7e0aac063859d015a00c41a381a50e8e016c381825f0eca23cc47e8705110e4acc23d8363252e4d0429b812323d228aa0d2c031268214dc5ae8107910647a41ba81a4806f014c018809b006d031e02980ad013e4f7a01bc68b2056409c3898036815b00c49a48031281e089c02980ad1c16386401892971bfe0fb456180690b4e05ec5c6814700321e647cd820d1c4d02b61138a87020e089c05680c6820f00c4a0782270476014c01885bf068e4a5c08381c91c62094c70e4107820e089c0bd8053068e356c0e88b4c8477014c6a74227844e061c54a4227820e061c54c8031281e014c1138a96820f014c0188107281e09ec705835d0a464a5c7168c55097a37fc345809b047509ee018940f020e014c1ae8523252e315482c84bd04f62ae45628abd156e026c521427b8062169c083940f20b21c441ae8c55029a014c94b879902f609ec6a7809b0d162d3431a8ddf062a0fca13dce0d1c3638045c7806907da00647cc423ba0b205fc70c4107830e2a540838a97153200c4a078053252e1c6c0f886351516571411d4053806216947b18052841b38bc3cb8e2c815b1ea43ce8e3080a7169401880530b9613a48fc80ad041a2a4c54b8a950062503c38887a915122a34547864914321c0c8ea8a6b05221982106c83300620d7c106827b02f64f049a0854b0f522d3c5a98b1b164601a41d4427b90664efa106c833038b05ec5ac40ad8b4a00c402985cb09d24d0429b835f06b647e40568a9301fa0714143820c838b03f41af835b1106051c0b9827b034b0d8c2bc40fd851a2c043cb8b02815b169401885cb09d247e40bd80fd015a07140d2826b853a2f0a0d2c7a9034907165ad828916bd06965d58bc7098e2e6a07ec17b16b202b6029809f80624d0429b8093828e0f440b9408d977a2efc3ca8bc080a7024c543808d0126069404f80cf006247e4049808d034a027c16482dd0c92014ca718181013e0b7451380ad050228c2056c749068e02b41aa405380620d4414087112b8a0c540299172813f0b7401891f90a464d040a381c5128213a429b854b0ac205cc910826b06c60ecc04f80fc85bb1edc3d88b0081fb0d1c07e8a9f15c62b943ea8ade81fb0d1c16e8a7d0d4e03f443e88552b8a0f3216ec649143229bc53f8a7714da1c743c1426b95a2))))) (q (q (q (ReplayFast.packedGroup 6 0x191c12b811902a9003e069835f01820a3c070800f07c20e541d0804504320ea414183b0808b0d7c060800f07c20e84013400f85260a3c069835f02b64a0c0e6807d0fae038406083d7001e05e439d95c7104e044c3e380bd0a6e15142a381010afe1e4402180450d761b24255844f118e0b647ac8f9d2142576c10c4179801e0f5c14980d306be056c03e80e1051e030401383a3043204d67fb80cd1edd009e069830c801f0f5c149828f01a60d7c0ad9283039a01f4ad487d701c21c44060864713c61d44ab08c2923be038c013823f02f21be437d80450f2209ecae388ab09564f0c00795db043204d42258f2a84f71c449d4826b026a073c8d3426b86020bdc54141cf830624ba09ac89322d104b613d833e81a70a4c069835f01820a3c09687bf04d60f82096c0e1051e034c1af80c1026a073caf2812d04320ea46ca828384320e8c38891a722ba0f5c661917306264fc41878bb8825b5794060835f026a073c07083bd073205542ab83cd27e204b427285c11142226c8f28282826b038414780d306be030439d939902b6164407580fb026a08641ab8d971a5e36549888d88826b0eb408d839904f61c4409a83d705ae0abc0dc8d34826b060c09a42af8e220b5c0dc8d3128de34b20dcc2f722ba43540dc88f08507060c5a4426b81560eea0e7d53511f61bdca16942b0615034e14980d282ab060c5ae4119879a060c5af874702322dbc5d18baf0e3e136c42f41198e8e155c38d88ff09b62d42069c0c1051e536ca09864706be038406987c30f7e0f841b18135030604641ba41358e2224bc8b98b4905ee2d6a069c0e101820a3c0a686472bda0d7c2dd89e30ea20e540ce95a5039e0d0c1b3823f01ea477ca7585df0bce17cc0bc933702aa0b24b04813509ea003caed821901a2034c793400f85fa003a08cc283043209ac08c83aa843350cc6ca4157978e2e6c5df8b4712962f0a0aac1570ea605540138341055e0862204cb5112d22d4a038c0710ff90b261a183412ac2086490c82af0592043c7a043f59a2639dc3df8e6f0c961a948b5915f22e10dde1bb837b06fe33421d1c3a316f20e8c66e83831b550d6606083590fd10b1e35293690a4e581206ac1b912020e1406a82c712090cde1bb833706f6337216ec0b12c1215aca4087cb05b905fe35284dd02fd0fce81f903503b240c21f3cae117750f362cc85971ae10f1656c8aed159e193431243c395ae2bac566806b0c9e18921dbd601026d0c5e5e294c917650c460c18d96861f31cc0508514861b06240a7430b81f60f0c18842a1829e2a42060c35f018202ac441938328890306060830f061a4f020e2cbb90556393a096cd451ae9030618780c11e420c3454b40c1862e169c187830b018204b43c987a9281e3e8c2e5929701123cac38895ff038a019c60b41c585b23eaa096c0c1062e0c3c18582ed038a573c1e482a1097a157c0bd8b5916be192c38d812d1f222d4c34284e916a10716060830f06160714150c17b1611071606081c506be05ec5b0935311c6481c5aa859f2a6e0a82060c30f061a03043d48a9281830c3c1868a23062e503418b830f061a03045428a9306160c3451f85bf061a0d7c176864b151e0d4c2a8939922ce1644ac98a98874f0ecc0c483a687670dc457b4317861e0c5c0b2c18902c90c5e186814f061a2a42187d397061e0c5a1d8d3a515e90ebe0c193e0861f0d7ca9c830e862353d4906430f861e0c441abc79326920cfe6cb93f11b290c46187831101820bb419f8d2f1a4651245a48d331a5a029c2a891671a6d0cfe187833f1b2a0f7c9a4433f861e1c441af80c105da0cfc1ea83df051e4d24a2191a723710cfe6a083a9169635240538d4b070e1942187c31104f60c3c17683571a622f6419f8d3286af0e6413d82ed0e3a060c1878b6106ae2d621d6c18316950ea66f98def1be236ac6f487a92a7d0cfe272833e87470e8c5b5837d19a10e8e1bc85ce8733060c5ad435789ca4a421a7d5e91b290cde1c2837686270c4c6e340ad8b7e2c7c61f8c25015a30ea18ac71b0f2a4e3a158c2b1160503069de80c0842f35b46cf8d7b1212368a0abc157003a085a084cd871b46332c6cf8a191ad90306060828f02110a862a9850c82130f54084426b976e2eec5dc86511759046657083370629042608c8b57021204649cd85ad061a05ec57a8af7074604da12bc165026f2bd451982ab15a90426070826b02324e6c1ac8bd505420bb412b87c302120c5c09b8bb8821316b42d583ab15c20e241a78109062b371c3288dc084af4e6c2d685ab0afe046413582d704ae0d5c18b425785da1e4c18a825717722dac5cf8bad176a1c742a8864b0d0a13747c8425785560ea412b8cf485070e6414143ab9a223a6cb1543a99b8e36ec18982aa839f073c0e685e725790e9e0bd8bb887471e4c3ca835115f10dd65dc834f9c9e0aac739428395562c5a08cc28f0232030644180c08233062408c830d029f060c51141198232047c135831682330a0c1768119154a504c6e88dc32a920d3c6e9814f01d655421a7c3df06ad0466141834f06ea060c08c4375869e0bb40c18a39178e504c38f8bc30c8e2ec44978ba50b2e136c948434f93c60e541a7879325da1c848ef836686e3060c51c434f872a1d4413582d703062d1c51c8b1d178606e4a098b610e220f7c87d428384d6) (ReplayFast.packedGroup 6 0x2b4af680b112fe0bac25e80892896009a044d1a718562ee2022c067001e220c06080450f7e0384149864b0cc245ac1808089188e053caaf40898cc2192c38891d5039e4eba022c06706be4e642c885850b16191c2d6800f01820a3c4418727073603843c882930c9611643308045023e0352022c35f02b603ac060800f07364e642c887270f221a84070864b0526191c14783b505ca162c2d6858508b2094434086e51196481c53088cd1136234c43580850816019c277858f2276011462380ff246e17cc07e86fb01ee2394a3589bf097a152ca298a90808b003c441954b008a57b44bf84bd28a6469c4238e3e80cf003c060828f1106019c04482e301c20a4c07283b3060206241fa40e586be16b489d815b018258244cc86a88113019c1af815b273216442c2858b0c8e16b400780c1051e220c393839b011203843c882930c961a841da845905ca102c12885190d024c2c15b86e511a6021405680d5860245648a79493220902b657b8aef09ca4e42033c35f02b603ac9cc85850b5a44ec323800f01820a3c44180670f7e0b8c03e80e106c60a4c32580d5015a047c2af830122d6455c93b93b122e61d243af91f102f60c5a06ac15b0a320fdca16864307b61c8c92240ad8182003c1af815b00ce0a3c44182e301c203ac9cc80ad29ba01141af815b0b5a44ec0609609130e1aa2056c64b015a398c0c18bb2815b03ac2cf870312521c64044835515f10226088856b10fe0502033c35f02b603ac9cc85910b0a162c32385ad001e030414788830e4e0e6c07087910526192c35083b508b20b74172840b04a2146434086e51196234c90382cd14c201140c4830100ce04145d640459462060c574400f86be003c2d387c7008a02240bd8b488113011469a800f008a34c404487930f524d245514089808a34cc0078045018234c404485bf015a035408c95ed2be2043ca6e80eb01ca100c49b410f9ae20aac5b440e5a8ba043c0724119944a0aac54e40e5a77225c490640d596e60aac6de40ad801e0114698808906be169c89d8f890c8e02b414783bb01c20a4c32586611112404406680c51f164df482840ad801e01140448119154d022669880a70f7a2a8c94b80e10526022454d864b0cc2223a022c00f0b4e0d7c3e3804480cb2b7457f8a81106a2b9a022c0c1001e16dc02280650f264d242919341252e038414980890a5e14d429b828f086a05e402d8a39160229fc0e4830f1565019603280451e410196022835f001e169c89d80c1015a285450b8e79160257b42b480a72542039437984bd2be2395c0328e6901aa582408780711c8e517461e864d01d610ba06ac6a902a902b6022800f018203545df8945128e28e405380e5174a57c45d880ad173624bc1d240ad814e0d7c2d3913b018202b206ac045001e16fc1558d79001e16fc15580d50ed601140728a9681ab011400785bf01aa067c0538e5881ab011400780d501ca2c12056d60903721aa41fd40458182003c2db8045015a1e4c2919341252e038414980890a5e14d429b843502f30bd409ac0671ee602f60bd8662815b01149c080ad008a0d7c0ad82f90e3a03ac0bd8b4f05522d62056c00f008a02f42d394e9015a0a3c0bd8ba3177a2ea441a8b44815b003c02280bd0b4e53a4056811f02f610249c340ad808a003c05687bd017a16fc10540ad823e030494b80ac817b030405e87930a460384149808909d20a3c17a8067017e0ca205ed3811f1202f43de8647023e04d41af815b01d60be438e8f89017a1ef40bd8bc105522e7205ec11f018202b605e80e0808b003c0bc8219039a011454a8179001e16fc1a98045801e05e410c835f0b4e44ec06095ed2be202b410b825701d635dc0228d8d0eda35a212bd45d021e265c0aa42178b4e53a4b04808f02aa264c3544155a772264c90640ad82f2003c06095f1043216fc05681b9042e0554075871101c2075c17b826a82ab03040078179043202b40dc82172be25174087815512fa26044c489091321085eaf885bf07720aac10b8d7083734d2406095f12bda0d7c2d3913b29d25824047825702aa1aa43888199104a0a3c07083d70371055606095f10ad257b49dc9511241a50b4147815484af53f49dc899d241902b69a480c12be215a41af85a7227616fc14783fb05c603ac38882570d52582403880ad04d60bdc5f2426b8cc20c546b882ab20820a12056c71d03fa16fc1dc94cb015a0aac17b93071ae1095e1eb9560843303042df835f014e573c3de929701c20a4c04492ad0cc2095c135821915f509ae3d483c284af0974144821981960f120bcc00f01aa05e40e6c7932692016a0bcc00f01aa039454a8f890c8e2a6409ac28f01820eec444829301c2020c17b813481cb0d7c00793990b16056c32380c10b6e15a49a480fb2c261c4408c828f052603841eb8889017e05546d480e5014a0fca0aac5b701820eec444829301c236a40dc41198ad2584c1478f890211035632380a7051e038454a8a6b14460c3c54240d389b2512a05ec1d705ea019c475402783062ec2007c00f0b560d7c3e3802680fb0304a704027804e2d5c0698027278d01166d08b5b1a6625746d1400f81a60d7c060800f051e03843df87c307c201144a9850900fa4f5c388826b22e63cacaa4818901aa2a6203ecd95234e350c6978a9126f63662022c3630776)) (q (ReplayFast.packedGroup 6 0x3966ed8dd507da375a024c251161e00660248c5501ca319c00c818303122c8caf28a5681db26543eb40e7828e1084047877081cb00640c48a57009231540728c5d003204ec0c18b228093012400c40e58032039462a80e70316295a073c0ab1646039462a81850031039607280e711062c8a073c0ed113a1c14628857101fa039c07688a1113622743828c510e3e15c46328a4b16420a445e4828d1665039e63280e729b603b444e870518a21c7c2b88a4b25ce1a840878a551452297c3518a62821f062400c40fd92ba3192076c019031215c400c944b01ce00640c184e51662536c53140e798c23144632874701ce1c7c00c854d0b2e15c427281830b8203b4592889d0e52051c3828421125631e2073c71f003215342cb857106f613949f940e5830600662b88c5f18ca039462a814518c60064381859f021e03ac073871b2a4e5374494864f17920a446218389070a26bc59840e781fa32b462f8c630032319408780eb14c2481c47188851ec21c0c07380e518aa051407e857109c60a9c49a896718e229a42948569085a116a087c1a518bd039e62f81450a9e156c2ae8c5d01ce2992072c10f01ca0ef462f87e10a15043e0728b3301c2317a06fc11301be571a072c0fd01ca0bfc087811918fe05f40a68c5f003203f42d38c65006215c459b863502be11e46384119821e039462f801901fa169c632803102fa1b5c59b88fd028e221c9ee815e821f039417f8c5f18ca006439a83c10ca103960728c5f020f169c018940a81cb317c1de87e101fa317c6328a6914b20dac1a480e481fb317c07e8c5501c2029c0c384c2820b00c497f40fd98be029c4198b2302f6295a058c0b10f7d03b62cd954681cb3194120801998ba00c4a9c81450032573c076401998c2039463285610ae219242718019143e29a438d82c718861a7c48989110ee1006603486490836039463285a3281e1f0407e869b08ea041464e8b370d0a00647d3410598ca106c25685612382138c32480e50ae21c6c1638c430ee22c8a07ec5612c26023ca0787c10c9203942b88c5b098e041c4b28b370ee2310a072c5610b7e15c40c08c550556573c0a280e701ca584c07e817b14d204ac52f40fdab12039e018953881cb05ec52e40e18b4e00c43e340d5ac0e03548638233212d035611582392261033e7548ec281833f047f081e71fd102d6090867104661dd2056c66d03e50226908880080d709cc138890a80cf044441582e080cb576c0334027ab5a262c35a400f8182003c441802700d602b4032407d8c9a391a032c065001e220c5ae807d004e003c03288830b7e02240bd819e80fb009c3238f890182003c147806b00ca220c14980e100fa020c05a82ef02f62b4453f8afd05e2252a05ac661160a39fc180813480cb0304007802700d6220c03280ad8f2602349a480a182f6016a032c00f110601945ad800f1106009c060828f00d6019405080e1023e157c18093bd16be4e1c38d864b0e82238438282ac81430194060800f004e01ac1478883014203840448a37146a28ec5168a210c961c6c0bf40a18182003c013806b051e220c7c4864700fa28dc51a8a3b144e28ac51e8a2080cb05ec032406b87360742032c00f004e0a3c2df888305260384050808904ba019433080b5010619340358fad0f7a0f5c1588f8b07120dca032c5a70b7e4a5c2b394e90f7a171c03284bd0e8e02b415588b914e902b653e8cff15c62b641c488c281130d7c01385a72276003c060828f1106535c0889349014e040c07a83d705c613bc354805501110286007835f0182009c14785a71f12191c9cc85912b2601f405084e901ce0f5c29140a18e1629ac050877880fb0d7c01393990292191c7c48293001e030403e4089a8164c3a03ed5ed02224d24081954307ae4c3a022c56900e21aa2013c045004e003c4418b5a80db05341a140678896390c26b8e4c808b060c6ca8027804e1f0c013835f0182003c3c98972804f249c0078883004e01140e281890766019c3df800f06b2220c0138045038a155cae683cd09ca170444e870503060a745be4067801e220c0138045038a030407082930c96019c27a95db0cc2458c18083712bda0d34ae680cf2375019e007839b01820a4c4418027008a071414782dd075d0116013806709ea01143df80e10526192c330844b23950116013806709ea030407082930c96198403e8083008a0c048b18f7300da25ea03ec661001e13d444195ed069a573405887112a8601f48d391c9237e10947d5407d8e22576c0e791c880cf009c007835f0182220c03387bf00fa03841ac83630526192c04480ad0abe0c048b595ef276245bc3a4868523e22e9c0c18e50815b0edc32f855728a6227438292b306a9022644181110ad6573409e81fd01d602241f391a729ba22b42ff40898c96155c272945324b2228c6b888cf0d0a1dda033c00f01820a3c441839b05260b740b28045801e009c44181370cbe155ca2988a3119e2b2434281831459009e007835f051e220c0338045004e01f41b1831102ad009e033800f0182220c07082930cc2009c08f8301010604d2013c0c1001e01144418027188e0eca013c35f0182003c1cd93990b221c9c3c886a101c2192c0ad82930c8e0a3c1da82e50b1616b42c2845904a21a0437288d3010a102c0338661008a163c89d88832a96) (q (ReplayFast.packedGroup 6 0x17d41e881cb12e226640078019033a01a434b8687012646d2051c7ab1325024e8a382bd22dd023e047941100d2003c00c85f10336178c0ce89990d2e1a1c87f408f80d2003c00c85f10336065c2f189990d2e0f5c06a87a9132501ae1eb80d4802f005c0ad8017079e01ac2608069001e006434383d1002e0f3c4418147022612c40ae85ad179a003c00c83dd07b2222c33882952c3619fc7f881230f860c9483640178026220c0a380ab0b7a003c00c80690ff601fc00b95c7022647a408094270a6e038428985ab01120c6433f8ff107b20bec09482bd1a6a34bc0498d2a802f0f44007801911060e8443b82090b7a02ac0a3807f01c2005c1a5806a802f005c3e7407fa49e570c076821e80d706246cb406980d22d6449180e11b2501a698e938500d6367c4918d931b3615a41ab8d9d055635d47c49613025e359c6c08d8b0a9e103c27c85b31a62535c07580692a4d01ae4918d9300d62d64053938480d7248c6c9883302de355a034c9231b26366c1558d751f121c6c6ce8387071234c466280691b163cac148859f05b224a2034d5cd2709009e11b9092804b004c018810502b603e4906402186ba006200dc2ed1612191409f8b4e8027006c00983e51102534c0108943139100860c6801307ca220448f801b804a003c00d801329a600844fd813c804b008400983e5110216fc08c40218026470429b85ab0bde17cc17988270eae575200dc793029e503c009c06b0026006c3d887ad141d006e009806b142e1edc5084013811e009c01093490026006c2d385c500fe17842f48659004a057c087813100d2028c7d68165142d04c6010808f004e169c2e286cb13b9028e012810f02be138c03480a2821f008401393490fca24b2051c025011e009c01093490026006c2d385c500fe00c42f785e11f4a3e1c274875f0d2a3eca012c08f004e00849a480130036169c2e2807f0bc217a432c806b0be61c341f291d51f6a471421381448043008401385e10bde043c34a4021804e023c2f7802129de13ac0be830710c24a2c098402180d60ef43e08027127600c42f985e10e1a023c22680250042276c4ee89df0d0a1b2c4ec919b069226ca010c027127601ac1de87c1004a1e4c4ec802100d6009c01883e501460d2409a86851182460c1f68a00826b009c01885f30bc21c341f289ff02be4612051c9bb137a24244db40258bc2009c047844d00d600c42f9870d13e2050c4f789ed13a619248ca834913b226d2010c0270b7e004c01280210036285c4f882ab01c253da035c027011e0f942f785e100d6273c501800f0032028c34e89f11422258c04d8259202a13ac1f689de8147009c2f785e10d2e24ea035c06b014604d4007801902be1a1c2f785e10d2e009c49d8143001e0064018815701361d6c8044135804e003c2f785e10d2e24ec0a1815f0032023c3c9813502aa096427589dc826b009c2df87030556038449e40a380d62cd44e6406b8146009c01885e1002617bc09b817913861a54007806b026905e6013808f0bde17842d2893b09d21a5c00787a4826f009c08781370146009c2f985e10e1a17bc4e18695001e1ef44af91d8826f028c3c9813713de1ea44f64137826e009a051c469004e00c42f080130bde1a540bc817d0146003c035c06b052206c20bec027011e0fa427591fd04fe21820bcc5e108d2009c04783e5026a028c771844d0406284a09ac5e10bde1a5401380310be61c34010800f0032257c111919b225e08c481240a3939a27144e089091395009e01380a3139e27344e28703026a270c67285f30bc21c342f786950f8a210c4e54143828627ba051c18d014504d62f785e113e61a5c234801307d216b409a9325097a2cec4cb85f30bc21c342f48659004e1f1467291d52056028c0bc8557123217040eb889f240e1a440be89cb142227fc4ed86d70fb6565c4dd417d87ca471430082290c920a7c44a808b219608fc89a41798b2e166c50140a382f227cc0138ce51412028c2f985e10e1a1f140bc85ef0bd21a5c121824d026a231c4eb91d482f327ac50480a31416009c67285f30bc21c342f78a070d2a1f144214027804e05e450480a3001e17cc2f0870d011e17bc2f4817d0d2e299c27389e082fb009c0bc8a090146003c00c85f30bc21c342f789eb0d3a4eaa0bcca0b001e00643438a06804f003c2f785e10d2e266c0a780270f7e27ec4af815682cb1924365415f8e7a283a013c00f0bde178434b899b029e0064047802714ce18cc25e84e702be1a1c50789ff1376512c3a4834b05a2227a0afc59b02be283c4ff89bb0e7a512c3a4850482bf057c50080fd1379057e2cd85570b82227c348958b09be26ca013c00f0bde178434b899b029e00641f285f3004a17dc4af815702be063c43087eb004e51943c083df07ba0a64113806b289a07b40fb81f91076114415c95db2282449416190f282bf13d40a7800f0bde178434b80131336257c0ab83e50bd20f5c1ee806b036215dc20893c3298247a408c41578be617843868b3b23b105561f28a0102aa27ba0a7c5f30bc217bc2fb85e9294a053c50887ab141d055604d94cc829f17a42fb85f30bc217bc1b64145830e248209eca09086224fa09bc74d011d04d604783e507d216b49ec4119a9761284486406b8bde0084024806b0445043e04783e507d2123a07ec54d006d) (ReplayFast.packedGroup 6 0x2160c680ab03122a1a029c16701a5005e01180e7027603b40298017021d014e07f851a8043006c5a680312a01006e00d803116ae0d6c5a5800f16ba0a0cae68b5501fa01a200dc28300622d5ca1c803116ae0d1c0698b5d0b360d6c5a58021003654d49da86ff169e50042aa80528037034c5ae803116ae0d6c5a587490b362d241a38b550a9a2d6c497868d022a03ac47e88f9010a221c44d944b2ade50944628b2f051a13841f5801a81a700c49fe402180622d5c5a88599068e05d40078b4d00422d745a587b30316288c069889f0d22500437f9535125d034e0188b57001e2d345ae87b300460a1c5a7914316aa034c034417581da2d440ba8b4d169200c45ab834716b61ee45028b5d02fa0a0c2e9814d245e2d52141c031026105fe33c817e84ff1814967425f847e05720e7c1cf0921007e2c8857f003d02de05b808e845308a412f407f845201fa13dc229253d04de114813682ab08a40aa40898452022200cc22912b5003e007801884c708a4131426b8452551212ec229065d01ce114807284af08a41b440af845202ba02cc22900b109461148a7a849f08a4199424d84521da2125c2290fe90926114862c848f08a440642458452208a121c229080909061148bfc847f08a4aba422784521042112c2292c45088e114924a843f08a4b01421d8452570a10cc229296d085e114867c835308a40d4420b845241c20f9c2292ad50796114944083bf08a484c41dd845251920edc229282d073e114941a839b08a49f641cb8452122a0e4c22906350716114821c8373092c00c41b7845222c20d8c249003106be11f8018834f08a40d8419f84520a620cec229043d063e114829a830f08a4112417f8452088a0bec22906c101c603880248223176c2ef91df022256cc05841799f0e3da41188f30824319c4119812082eb1a2c5ae41578cf2055a022d57f1b3234bc1a78d931b12350c41e86870b3e101a009c013008905ce009942680eb004c03a416f80264a520b2c0132b2903de00980f682bf004c3544159802648320abc0130bf105560ad9071036d053e007801907be04be09791171fda08dc84b407d80fa1d2a0a2d4d9159e1934527414386020b1209fc07d1cf2193c722407d8c9601f209ec34b17b504de2f19506826b08f4851908503be3d4208fc239023e3dd40ec8f5a823f07940ed90d881e703cc11c8f2f03ca3fea079cf231f7e077c7e240d7801e02ba068c1e11f7d033e0f381dd1fa9030606081e7116d030683f81e1213d00ee0eb90071f9a3fe411581d9018200ec7ec40a7814e0a5a062c00f213502b6007869a814f029c11c823d1f95028e5d682ab1cc101ae11c823d1f8900e6007806b003100ce1ad80311a8636641c0837b16ae220c6974029806225ba002c00f01da006401880052ad20914a0d824f014600a414885ad06b605740a3814300710016056800f0666557406a800507ba51a4019902b018a419a019c24707a251a40ba8031039e25ba002c00f003203541ee8333015a557400280f301a2033c0188033023e035c853411f8066003c00c80d507ba0ccc056955d000a03cc06880cf006208b47ff80d781ae04dc3998a951b2a02ac0e740d7802603b42d6800f015a551401188d502b205240a5813500ea0aca019c0ed0b5a003c00c80d507ba0ccc056955d000a03cc06880cf01ae00cc0ac88d481e7432c116902a81af035c11690a7024641a206bcfff02463ef2068cea7045a3b02019c13700661ccc420822d1ffd00ce0189394800b0354007801907ba033c19980ad2aba0f44076800122123fb484b9121226a00cc01c8159000a047c0938f690b5a0d6c01e88d51e96040409b871501ae079c0d382bd064d0016007801901aa0f740678fed212e00cc01c8333015a557489a83d12242442400080ed02b216b41ad88d51e9604dc38a82bd000900e606a800f066602b4aae83dd226a3fb488480ed08d241b409180392246121c0689126807303cc01c4135951e2a5c3818a94815b0f441ee80d5001e551419980ed003213ec2d4813d2afa02b409a8697114e1e3424392110ce6033c241813f10ad050e186943e827f004c007921100320f7406780ed07fe0efc27d83d1004614cc29a85370aca1c5c19d813705b20a4408486ab06b648ec90691712266043c9e081c7041250c209ec0ed0b520f441ee80d5001e0064018824f02b204f429b856502e604c209ed54d06321a5c33980ce826f4084860822d225904d62d492450a3d04c618693c8825b0f5c1e8800f003204b4097c12f04560dba097d0b304623f42094c12921663f4411e90c6825304a4167919c825308e4094412d87ae0f4400780191fda425c11b87ce825308dc81340a7a17608dc80c405780ae029a049c00f012503b606a800f00d2505c0768bcd07ba586c81380cd1f6504661ad84c0821f00c454281891a8503b60078019179a01a4a0b83dd01da03545b640ed87ba003c0349417179a0354813835b07ba003c41180c520c50356018812c814f2efc3448ba48147093c40395688127203414881ae811f024c04784c5099e3932049c4d109ba1394724408f9cb6136c7254023802225dc011808f030a24ca047c0230156062c48a4023802225dc4c680e1030224ca00fc03102c1004604783dd011e00c44c689990146004c2f88023011e0f64008801f0bc6)))) (q (q (ReplayFast.packedGroup 6 0x6641ee800f042a03f62d680fc8197011408b804504da0a441ef83dd001e26c40658139004e054e30d8043034d045e16a856b04da0f7400780cb001e0a441ef826b0111032e1698026811307ec0a0931708b61504832404584ee09e4136829107ae0f7c1ee800f02a6064c034826b042a52447c492c3008a02f40c2811702ee02240b680cb1eca08c479640898b4a1584044802682ef07145f54117a8a205dc08b81d2838b12940e28a47025629120e2c12702f62c4c7d440bd828a21d405e41a98c96193443a817b1731064e098827707ae571a0a9c26d05220f5c1ef83dd001e1ef413581930332054c3d1934c83270e9c6148eb6832306447f4823d22510646119823120390616882914f04623fe20b6c00f06020bdc034816d28a20a847c492c3049e55740c28a3b145604ac51741859856061482d8a98830b2b943818ade82db0cc4553931f153e416cae38a24820f003c018810702da0f7c10a810282db041c0078031015a04a40248103281e05b408e870700d2067c36d86d504e606120c7c273033d06363c7887b0f1905b61008192820701ac526402782da009c11881028317422c7f082372205061e7e781d91fb5041e083829100d2003c10a80310b4e062ca05804902c209cc0a58185030e1a2434391371846192c383418b8b4e041c1488069001e0854018940b009205840a581870bba17b489b870f0e0e1ccc36781808127169c01885b72816024c0244185a046466411b90c2830343148128237233505560938f82812705842c5809280af015c0bd84ca827b502c0ff8048820f041c007813d033a0254082413d801e085406941219f723edc1158fba820708ac7e640f3842e0cd404940d380620122066c0cd203e3fe43989020819b094c397894c818f02bc063823d04625452064c24d001d01ae0358ffb046e428a063c0c71fc208cc7fd40c7818e08cc80e8737204d031e7f487371fd902ce7f0822b1f8902be11d9629229e1cbc8aa4093842e0874165819c80ff006414882150b4a0014049834b016601fc03487a900320a440098f89025a074404092c3015e1a9408440b3800a502c6a340af80320a4403487a9025a07440848949120e233c10681812911024e00c8291002608547c4868100d200146d08d6b0c92138c0498fe709d2361427686a710e6031a049c2150b4a001403fd40b03e5019e002807f00ce03347c1407f877a00147978fcf1ff63f6c81281271bc2202441b830306120b04398901307ae04a2033c237019a3d42025c26b1151009607087e103e20d9200cc025003241dc97d8660804b00641258005004a1c1c00c824b000a012416c85670046169c0b0940b02b6171c0a58187007a10fc02581590ffe58249414025803216dc0028023042a093c13585a51f1202cc04185691ec613dc1eb804502c2502c012858b00ce1cac06440458106015424e94d703a501067c482148033006400280b30082169c0b0940b029601fc0498241030e09b489b80448083006400285a72816091409e80b8807703cc2224019800a010408181390032012410a824f04d616947c491df1ec602cc7e182b307ae0b6488c833d00762f6a020c005008202bc10a8048804f009c7f44041800a05547c48005008202cc16c8661033e13a403480d30f7a00ec5ef8beb147e2f8c2638bee8077012401d81e9046e08c484940d3800a0f841ce82751e9e118a020c00501a6085402080190091034e002819f00d23e2406981211fce13440c0c4e31ac104862d283d32586117c35c8242808300140208069042a09640248a8b047e0482057c005015d04d6002815a8237004c08d8b4b0706348a08fc1cb0bbe477a079c0f3023e04d20bed3051a8505d6007820b02b504f609e8bec82af02ac5ae40858b7e02149fe4147877a09a49fe40138026003c65c81750026003c65c80ab04c1004e0098cc30312055a009c0e1167216fc0098cbd198e0aac3c993490bad004e0a38cc3033e063c2d29397000a008c0708b3902b605840a5817b002629aa0a3c147031d05d60c08b3880ff06740a58015048e07cc7478023004a169c03f816282af051c53580ab1972061459c4147800a003c0c18b390a12220c0558147199221d40898a6b197a156403487af2852227c348958b196e098c2b182a2828706440e140518b46014209fc59f028504ee18e837682330aec19b411583ea035a087c13f0e9504360f0810c806f066c01b40ff843e003a07ec15902c103b6120825c80b3016400740e78afe160206ac2a50379034e0e281ce81473dd41198f5c80a708bc029908b0472441a029c22b0466428a022cf4f0182011408f81e303d641f2022c11f1e9e3d1c0f08f42806f18c40ab4033809606a2014c5570e621ccc9ac9428804341640c68028803716e420e4017814635c2002c01b0062005c5ab80050302355200bc031003600141348d54800b0f74007835b003600c46a183d1000a2a4406a8d97068e04c4441811923d234bc29b85471b9a005c66180450ae61e3a002c0d50062006c0078d9700d21a1c1ee80210af20bb400283d1236900861ee801b006202ac5ab835b1a860de401984571a5d006e00d835b00a5006e0298021003602ac0874021806e060c0c4802101562a5201bc183004202ac01b8189152d00de0298557001e00dc034401b8306006a029c0530042) (ReplayFast.packedGroup 6 0x1dc035805500fa02d40f681f703ae003c01680b7046608c47ed800f046208cc234804d010602c412a80e9202902c6058806f234502de01683dd07be01f400780b722a208d47fa40b780fa003c1ee8077005a0f5c0358055016a07b40fb81f903ae02dc87282351fad02de0938469001e013403781ef001e460c8ba823504aa06fa016c3dd07be0f5c03b806b00aa11a403e80b503da003c0169103219a442c026810d102207bc42d8419221900b6007807d00ee0f7c0169107047a3f82016c00f00fa01dc1ee83d700d602d40eb8127016e00b4a26406f884e1064017806e816f003c03e807700d607b4867823d1fa500b61de804d005902d60fc800f016a064488840b5801e02d48c88235200d02d60c8800e813b29cc0bd8b3e810707bc007402d858200b4086405580aa01f61ee817480ab01ac0f681f703f2075c03b83d707be0f740078055016a073403e8083046608f47f081271e49020e0419149024e3dea041c08321a6453c7b6910304aa128c0f7914a8107049c04e8f5e80fb02c403e815522a101f6007808300fa049c7d840b1a2b6049c7c6407d801e0ef4041812700fa3d9c12a8f5a8107441c1188ffa80fb049c7d38f5b0e660b0431480d480ab55cc03581ed03ee0f5c1ef800f039a010c02a82e1092e038c22d81ef2832040202ac07707ae0f740078055023e0cf202ac00f00aa01dc1eb83dd0ff601f43de825121fe350a03ec3d700ee003c008805507ba01f4a2680e1027604646d5407d801e01ac021805500fa06dc00883a3111207dc0cb83df07ba1e4c7c785a70562083c2b4816480fb0f5c03b800f07ba513202ac5bf00ee065c1eb83dd001e09f403e81132b8e4a6c0b993f5099613c480c8055231501f62df806b00fa1d0c098407d801e0f740ad83d700ee17aca26827d0b7e01ac0f6801107be01f407187fb0202072c24b811080fb0b8408d4077836a00441eb83df07ba003c0cf81f702b601f403b80f5048e072c970826680ef056c03b8267048d00ce2d38033020901f600782e1092e116c03bc04301c656ec123406d9d0e158c0b7403b8b5a4e64019d40b02960672015c5352a59006625e808f09720192008c01907ae00ec00883dd2b8e21d405b4011807612f4148879300221ef403483c900561374271806d006601dc7c485a50b8e152c2b4807d02f62b3c5698acb028a1c0c2cf951c80fb2e545ce8a2b027e2e6203bc3c91ae207f403e8ba700ee2e8a03ec17b0b4e4a842e38567158d01de32585510e065472019c01100d200ec27184dd097a00cc97d8e3a80db003c34380332542015a019cf890b4a2e6c2e3817b0ad22b42015c29100222fac01d806909a21374271802b1f1201f4083402b9822303c588961302f615a4522401180760a441ef83dd005628740088033007a045c2718068806714fc03484dd183900ae03e8033007600ac1eb83df07ba003c09880b100da01a434384e51b2d01b6034806d08e208dc0c3810280db428c85b90850582139469740338262003c10a8137007612f41ef83dd007a00cca9a806c806700cc007406d82b6083c07c897e807b574c065403b8076003c1ee80cf042a21d4098803d07ba00ec007821510ea185c148807701a2033c340802b07be1e4c3de806900820ff4041806d017a3d3a036c4a517d61c6c83a806d0dda3e44466889b01722914524896714a102e6091817b09f901b6331817b028900f600783dd052200ec03b80d1019e1a0401583d707be1e4c01e810f026e093c10a81ad04f6037c2d6866f051601b49c9815b004e3f9c06b80eb018202e424387bd00d2170c02095910e1e2fac3ff94c910dd043e00780fd007500f601d800f007a03f633981ac807b003c1ee8291007601dc067802b07ae0f7c0ad85eb007a006406b40fb84fa069a06bc21510ea28741d393b106961112068c03b0522003c13582b2819f00ec00783df0522035c1ee815b01f6006407c820f00221a04015879304d6085405885ad019603f4a05932509e61fdc00a80692ab61b0412086a1004e1ba406088c917b22f6c9bb8bee80330a441ef8019001d0106020800e8183030406782370462062c0f0907a819f02cc06780d081af0b4c0a98138807701f401d40b9874e3e24087407d852201ae1ee80d6807701ac05c827104e600ac14883d707be0f74007807d00d200ec0cd85ad2b8e4e640ad940b143a025407c80fb019603b208bcc1503062c42031c5330a6e018a065d60901f900ee0538103019600ec383407d80d602e41ee827104e6003c053820f129d01ae05c827305220f74035807d022e170c1488f892c2619845f582910f7a01a4095800f02da192460d8c1125ca149c106416d801e0f74383412b9832309c61e812b188101f6034800f25f619848f581170b4a171c2b4816d04721a1c03e90b882db198405e91c6822f041c5f5406b87ba003c053800f00560f7c1ee8291017200ec034827300d61c1a01dd077007501ae060806b019707840f390850d9e421a05cc3dd009101167a282331ea100ae02283dd04da00ac02440558462449201fd543007e0122022c3dd0332011402a800f042a02260ad9399007a0562022c3dd008a09dc05c407782a6056a02ec05d0241011602280cb05220b62022c0cb0c8a011414883df001e15ac03b88d121220224243824880ef011403b83df2c12)) (q (ReplayFast.packedGroup 6 0x6e1e5814902090006000839f0bc617742ed8833001e15a427b85cd0afe1e2436389d1033e006c04c81ab02160f2c03a400d802e0054307861b015a20cc00780310a460024274839f001a04b200ac0230029006600c91d90e66474200cc7370e62473a00ac01523f200740078019006205c200ec017001e034c00cc1ad04f61d3c3c44015802a02b40188049002f36b400781e50f1e0e7c12b4015802a007c3c44015801e089c9a088330062169c2e5810501f609f44e8815903da018a009c14d000a4e62008c5352681002600183e0800314f4297802b000205042c5857b02ba13ec2808dce80030314000858b02090006004800109f6161c2bd8011084612546b887c5002213ec21181a3013d002600480da8003036c0008009841606e2000c4fb0a0200540048017002600ac27d8011084613fc280853b0a7a06c419681a1056a0004174823503da3a7474682230a0e3a9200bc01309f600442118017111a0ce200bc4fb0a020056021810101b200ac29e852f2c360502009c00500263b9c2bd858b1df200540008163036a3b2c010802b1de20afc0d7819509f600442118f0707c6073400c86090de2005c18e910f105a1f3440a88af003a19940e48eae804313fc31586291e263c3430a8036803b3b2c02781c103ae08fa00bc6f1057e07941228f131d5e18ac132804f0386050c408866524ce07fc887826f063e3c0a00acef91dce00ac77884fb0022108c78385870af612542c58589040e00741918345001e0f1c07240138b0e15ec27d8011084612542c58589002607b40da8001000a0d1400e80db2a9e00540458017007e008200bc6691dea3b9400b8323065500860f6954f036a000401a8477005a3a146bc8efd00221c0c01086370c0d008677b84271c71005627d801108460052009c0130042036a00ace9d1d323a5400a83231b610086021802b09f6140429e852f0375004e06d85870af613ec0088423092a07dc11f802b2c3607dc014954f09f60044211858b0b1206bc000834500260fbc1f68021005a3a5400a83231bcd0086aa784fb0022108c4c18020805b022c62487dd0fc6490c3e8821104fe0c8c3af8eea8053553c27d801108463bd44c18028805703640fa81b10af6162c12f401d803a3be411a8e9880333a9411e8f168023001400884fb008e162c9cc401380323bd40098e98803314ec29e82e7005600b43af803d00323a540198e90807b3b94764803386460afc6d7402d9e120064752402b9d2e006477740298a7614f41738f091dde3b947648f050ebe0afc3998dd080433bd477e8eed1dee3a6476384770e660784610401d846608c47504019806a11dc0b58582802f3c243af8ef4802b3a643af8ea48027181423b8436802315ec2c58011000a058a008c1970b12161c27d85010a7215ec29780430202004422981b302c9004628084fb0086040420d81970b1615ec03d8133047e030c93e927b02c2005c00785fb010e00447848ea504423c5a008c4fb0041003601380bf001a017405280f10e6e294a006c0bf00221cdc052812104620032008c0190462062a006c2372059002e05780cd046e210400590cb0e6e42fa005c7330e624302001c01107be003c0cf800d002a04dc001856900e1000e0068015008201a43de801100060f5c1ef83dd0f26002c00782150b4a012c13581370d02067c01985eb02b64e640a587c7004e03ac009820501ee125c044937d0b8e584c0e384bd01ba1c6400e809d0c9229f40bd8b44803b096c00e802b00521a94a79936a80570d2c10488d9223900a66fc86491bc5007600e802906fa2ad2014cbc706962dfa00ec37f07122dec5bb94dd16f9004e007804b0066009c10a85a50f8e0204961807f00262c6c084838902a1002e00680150082003c025826b049e08543de8011033e000c1ef83dd0e56056c10793990b16007410281d500c2017c00592271062170c4bf401d80a24e8200ac3dd001e00542d687c7003a00341ef8137007a04c200ec015001a000c1ee801d10ea00a4007804b004e060c58d4029801a003c1ee801d0006012c01380691aca19246ca401d8022003c1ee803b002900660598ff4802f58240af4015815a00360078011033e000c1eb83df07ba1e4c0818049042e006425e800d012600ec0ad84f109ea253c20982190392502c13385dd0cf616ac015850f003a114c91487bf045200549d483a7278a015c0c087031ae200a400b401d8122066c03c806d26f9005627a894f2c1225d2006c00f0006004404987bf07ba003c00180490cf2004409e85ab0afe0064049803b09ea0f5c0ad81df012a007400683df0a26003c024803b002a067c0eb807b26c61c44a0e806703b601a200cc00f00220f740018049042e029c00c81dd00e61ef401d806525a6023a00cc00307ba004400780a70092024c01d80590031000e1ef83dd001e01dc03581f700fa00b400180a31ed9000e00783dd002201dc03581f707ae015403e802d00063d9c7af823d1e49000e05a800f03ee07b40eb80bb001e020c31483bd04663e341608255064206f440a884b0716059c0b48f39017e16b424c845f03de0b0419082550c5206f440a884b071605a479c838d0ed6205c42688371022216c07784691f2a123430086571f5e19ac358821300060fc4324830481073d6c7aa82331ea500b61ee83df07ae) (q (ReplayFast.packedGroup 5 0x86c0ef95530f850026002800b000e000400787c3072a4bb48fd835113c61c847f7817e800b0034007801d0016004a000c005001a002400093490046038400b40098012004e0568013000d00260068018800b002400680050016003c00a87c300390016005800700120e4400a80ad001a003c3e180290009005e050808c802b00041ca8006801b002c001800f05be005411281ef000e053400b801b040e007c4f187c30019007e003801f004e002200dc0210036009e007838f023e04d2010c02700410016002812e8053001401d4027800a039a011c005029d0086002940a803700142f54019800a0122004c0050011005e002800f015a082c9fb4007800a000c00b800f02fa001a00bc003000a005c00780190696001a00cc183169602ac0c48a84802f06240c18157152d00560028006801b00340078015036a006a00ac005022a003c00a8019050208f400b8fb28033003c0108023047a088c00c400d801e075c0fc81ed03ea003400a8021004608f47d991c323a243e4026809b00dd008e80b902720423cc47ee8605084e00bc0268629085500860078021047a049c79840219f66006409281cd20f1003600780ad0c3611a407e800502f23fb4891910921a2008420c804d001a2164037924705f2127a010d12d0462408200fc005022900760028128803744c411e8fec80333ecc8e191d1204e43e400c800c802f07ac8e84011877a02140a3400b8062000c9a492970b4e01a4a07800b0002003c0ad940b0f8e072c3eb93c1020e03b4097879d05b5002e001800b034a010c00d400b8bba00042ed8017015a169430b860f07fa000c2e584e90d863e8c2a5800f10a647e40348681006200440059397288a007c0cf4011801e368c6d092311ad2360c3cb86a310ce004416c82910075005e001801d281e169c01880d90e22005c311401da81e169c2e48031255a100400e40178006503c2e48f630002003c01885b70cc204740048021040600e40298017024e016a00fc031000600040078617015a183c03485a507fa47e4429802302b6537ca0580eb0fae03b40a78027003e06a402d402380620e5c00440218bba03fc04a8097001e03cc19a8593073e3e3a00fc11d094a2fac27e817b07250036300800c80031ef4000400d884e18a40068654803b00c4054401787f2011411c822b1ecd00568b7823d1ffd00468649133045a40a2006c8b310b6026c20c40018002003c00680c9023a08fc0d2400d801a0004007803107aa0634a07811d031e0122006c0ad0b4a00047d1853507aa007c3c54001802207440188017001a01240068015002e20cc00780010062185430f80c72781) (ReplayFast.packedGroup 0 0xc0088001000602146aa4003804a00060018001001e002c00380050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34111 : (runProg 6 (evenMask 217) (s34111,get4 s34111 0) p34111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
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
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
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
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h70 h78 h88 h90 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R Z7001 u70 70),(R u1 Z3 1)⟩,⟨(R u88 Z1033 88),(R Z4684 u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1776,Z5372,Z1776,Z1776⟩,⟨(R u49 Z2525 49),(R Z5759 u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3708,Z7405,(R Z190 u72 72)⟩,⟨Z1187,Z4978,Z1187,Z1187⟩,⟨Z1972,Z5465,Z1972,Z1972⟩,⟨Z2734,Z5903,Z2734,Z2734⟩⟩,⟨⟨(R Z509 u90 90),Z3881,Z7587,(R Z509 u90 90)⟩,⟨Z1433,(R (R Z5054 u124 124) u126 126),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5570 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2952,Z6600,Z2952,Z2952⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z4440 u26 26) u90 90),Z7777,(R u16 (R u8 Z785 8) 16)⟩,⟨Z1588,Z5268,Z1588,Z1588⟩,⟨(R u109 Z2317 109),(R (R (R Z5634 u26 26) u90 90) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3246,Z6851,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3525,(R Z7030 u70 70),(R u65 Z30 65)⟩,⟨Z1090,Z4923,Z1090,Z1090⟩,⟨Z1847,(R Z5394 u124 124),Z1847,Z1847⟩,⟨(R u113 Z2558 113),(R Z5780 u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3760,Z7448,(R u8 Z308 8)⟩,⟨Z1254,Z4997,Z1254,Z1254⟩,⟨Z2021,(R Z5491 u124 124),Z2021,Z2021⟩,⟨Z2787,(R Z6086 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z576 16),Z4088,Z7611,(R u16 Z576 16)⟩,⟨Z1468,Z5208,Z1468,Z1468⟩,⟨(R u43 Z2211 43),(R Z5586 u126 126),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3037 107),Z6712,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z904 u26 26),Z4472,Z7796,(R Z904 u26 26)⟩,⟨Z1608,(R Z5288 u120 120),Z1608,Z1608⟩,⟨(R u45 Z2337 45),(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3271,Z6871,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,Z7133,(R u65 Z65 65)⟩,⟨(R u88 Z1123 88),Z4940,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1877,(R Z5417 u126 126),Z1877,Z1877⟩,⟨(R u113 Z2617 113),Z5806,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3817,Z7482,(R Z351 u72 72)⟩,⟨Z1365,(R Z5017 u120 120),Z1365,Z1365⟩,⟨Z2051,(R (R Z5515 u26 26) u90 90),Z2051,Z2051⟩,⟨Z2833,Z6346,Z2833,Z2833⟩⟩,⟨⟨(R Z616 u80 80),(R Z4240 u120 120),Z7719,(R Z616 u80 80)⟩,⟨Z1515,Z5227,Z1515,Z1515⟩,⟨(R u107 Z2237 107),(R (R Z5602 u26 26) u90 90),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3077,Z6760,Z3077,Z3077⟩⟩,⟨⟨Z960,Z4556,Z7828,Z960⟩,⟨(R u16 Z1628 16),(R Z5309 u120 120),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2456,Z5693,Z2456,Z2456⟩,⟨(R (R (R Z3312 u120 120) u124 124) u126 126),(R Z6933 u70 70),(R (R (R Z3312 u120 120) u124 124) u126 126),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,Z7168,(R u65 Z130 65)⟩,⟨Z1165,Z4961,Z1165,Z1165⟩,⟨(R u109 Z1924 109),(R (R (R Z5439 u26 26) u90 90) u120 120),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z5854 u124 124),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z3858,Z7533,(R u65 Z437 65)⟩,⟨Z1407,(R Z5038 u120 120),Z1407,Z1407⟩,⟨(R u8 Z2067 8),Z5546,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2857,Z6446,Z2857,Z2857⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z4356 u120 120),Z7750,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5247,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u107 Z2269 107),(R (R Z5618 u26 26) u90 90),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3179,Z6811,Z3179,Z3179⟩⟩,⟨⟨Z998,Z4620,Z998,Z998⟩,⟨(R Z1674 u80 80),(R (R Z5344 u26 26) u90 90),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2509 113),(R Z5723 u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3378,(R Z6961 u70 70),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R Z7005 u70 70),(R u1 Z9 1)⟩,⟨Z1044,(R Z4700 u124 124),Z1044,Z1044⟩,⟨Z1781,Z5377,Z1781,Z1781⟩,⟨(R u49 Z2530 49),(R Z5764 u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,Z7412,(R u1 Z195 1)⟩,⟨Z1193,(R (R Z4982 u26 26) u90 90),Z1193,Z1193⟩,⟨Z1983,(R Z5477 u120 120),Z1983,Z1983⟩,⟨Z2750,Z6008,Z2750,Z2750⟩⟩,⟨⟨(R u43 Z531 43),Z3885,Z7596,(R u43 Z531 43)⟩,⟨(R Z1439 u26 26),(R (R Z5195 u26 26) u90 90),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨Z2176,(R Z5574 u124 124),Z2176,Z2176⟩,⟨(R Z2971 u26 26),Z6646,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z4448 u26 26) u90 90),Z7782,(R u16 (R u8 Z795 8) 16)⟩,⟨Z1592,Z5272,Z1592,Z1592⟩,⟨(R u109 Z2323 109),(R (R Z5638 u26 26) u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3258,Z6857,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3557,(R Z7035 u70 70),Z35⟩,⟨Z1095,Z4927,Z1095,Z1095⟩,⟨Z1856,Z5402,Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R (R Z5784 u120 120) u126 126),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z326,Z3765,Z7453,Z326⟩,⟨Z1292,Z5003,Z1292,Z1292⟩,⟨Z2029,(R (R Z5503 u120 120) u124 124),Z2029,Z2029⟩,⟨Z2801,(R Z6100 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u16 Z584 16),Z4104,Z7623,(R u16 Z584 16)⟩,⟨Z1493,Z5213,Z1493,Z1493⟩,⟨(R u43 Z2222 43),(R (R Z5590 u26 26) u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3045 107),(R Z6722 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z908 u26 26),Z4492,Z7803,(R Z908 u26 26)⟩,⟨Z1613,(R Z5295 u124 124),Z1613,Z1613⟩,⟨(R u109 Z2360 109),Z5657,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3275,Z6875,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3608,Z7140,(R Z87 u70 70)⟩,⟨(R u88 Z1132 88),Z4946,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1881,Z5423,Z1881,Z1881⟩,⟨Z2645,Z5818,Z2645,Z2645⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3826,Z7487,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1387,Z5022,Z1387,Z1387⟩,⟨Z2055,(R (R (R Z5519 u26 26) u90 90) u126 126),Z2055,Z2055⟩,⟨(R Z2837 u120 120),Z6374,(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4252,Z7733,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1523,(R (R Z5235 u26 26) u90 90),Z1523,Z1523⟩,⟨(R u107 Z2241 107),(R (R (R Z5606 u26 26) u90 90) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3115 45),Z6784,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z971,Z4572,Z7835,Z971⟩,⟨Z1638,(R (R Z5314 u26 26) u90 90),Z1638,Z1638⟩,⟨(R Z2484 u80 80),(R Z5700 u126 126),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3320,(R Z6938 u70 70),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3656,Z7201,(R u8 Z159 8)⟩,⟨(R Z1172 u24 24),Z4965,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,Z5445,Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R (R Z5860 u124 124) u126 126),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z455,Z3862,Z7538,Z455⟩,⟨Z1411,Z5042,Z1411,Z1411⟩,⟨Z2077,Z5553,Z2077,Z2077⟩,⟨(R Z2864 u24 24),Z6522,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4372 u26 26) u90 90),Z7761,(R u16 Z732 16)⟩,⟨Z1575,Z5252,Z1575,Z1575⟩,⟨(R u107 Z2275 107),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3184,Z6817,Z3184,Z3184⟩⟩,⟨⟨Z1005,Z4630,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5348 u26 26) u90 90) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),Z5738,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3392,(R Z6966 u70 70),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R Z7011 u70 70),(R u65 Z22 65)⟩,⟨Z1067,(R (R Z4716 u120 120) u126 126),Z1067,Z1067⟩,⟨(R u43 Z1801 43),Z5383,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2550 113),Z5768,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,Z7417,(R u65 Z232 65)⟩,⟨(R u88 Z1232 88),(R (R Z4986 u26 26) u90 90),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z1992 u70 70),Z5481,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2759,(R Z6046 u70 70),Z2759,Z2759⟩⟩,⟨⟨(R u107 Z548 107),Z4062,Z7600,(R u107 Z548 107)⟩,⟨Z1456,Z5199,Z1456,Z1456⟩,⟨Z2195,(R Z5578 u124 124),Z2195,Z2195⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z6682,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4456 u26 26) u90 90) u120 120),Z7787,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1600,Z5276,Z1600,Z1600⟩,⟨(R u109 Z2327 109),(R (R Z5642 u26 26) u90 90),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3263,Z6863,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,Z7074,(R u1 Z40 1)⟩,⟨Z1103,Z4931,Z1103,Z1103⟩,⟨Z1866,(R Z5409 u124 124),Z1866,Z1866⟩,⟨(R u113 Z2602 113),(R Z5788 u126 126),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z343,Z3793,Z7458,Z343⟩,⟨(R Z1301 u90 90),(R Z5009 u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2041,(R Z5507 u124 124),Z2041,Z2041⟩,⟨Z2810,Z6182,Z2810,Z2810⟩⟩,⟨⟨Z599,Z4120,Z7629,Z599⟩,⟨Z1503,(R Z5218 u120 120),Z1503,Z1503⟩,⟨(R u107 Z2227 107),(R (R (R Z5594 u26 26) u90 90) u120 120),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3065,(R Z6730 u70 70),Z3065,Z3065⟩⟩,⟨⟨Z932,Z4516,Z7811,Z932⟩,⟨Z1617,(R Z5301 u126 126),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5662,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3279,Z6879,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7147,(R u65 Z115 65)⟩,⟨(R Z1146 u70 70),(R Z4950 u126 126),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1886,(R (R Z5431 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2650,Z5831,Z2650,Z2650⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3830,Z7500,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1391,(R Z5027 u126 126),Z1391,Z1391⟩,⟨(R u8 Z2059 8),Z5527,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2842,Z6414,Z2842,Z2842⟩⟩,⟨⟨(R u109 Z659 109),Z4280,Z7737,(R u109 Z659 109)⟩,⟨(R Z1541 u26 26),(R (R Z5239 u26 26) u90 90),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u43 Z2245 43),(R (R Z5610 u26 26) u90 90),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3147 109),Z6789,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z985,Z4588,Z7845,Z985⟩,⟨(R u88 Z1653 88),Z5328,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u49 Z2491 49),(R (R Z5705 u124 124) u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3328,(R Z6945 u70 70),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z175,Z3677,Z7253,Z175⟩,⟨(R u88 Z1177 88),Z4969,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1956,Z5453,Z1956,Z1956⟩,⟨(R u113 Z2713 113),(R Z5865 u120 120),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3868,Z7552,(R (R Z484 u14 14) u26 26)⟩,⟨Z1419,Z5046,Z1419,Z1419⟩,⟨(R (R Z2099 u72 72) u120 120),Z5558,(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u49 Z2902 49),Z6554,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4422 u26 26) u90 90),Z7767,(R Z772 u80 80)⟩,⟨Z1580,(R Z5256 u126 126),Z1580,Z1580⟩,⟨(R u45 Z2300 45),(R (R Z5626 u26 26) u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3234,Z6842,Z3234,Z3234⟩⟩,⟨⟨(R u88 Z1021 88),(R Z4644 u126 126),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1754,Z5352,Z1754,Z1754⟩,⟨(R u113 Z2517 113),(R Z5744 u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3432,(R Z6988 u70 70),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3517,(R Z7023 u70 70),(R u65 Z26 65)⟩,⟨Z1077,(R Z4728 u124 124),Z1077,Z1077⟩,⟨Z1833,(R Z5388 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R Z5776 u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3737,Z7435,(R Z244 u70 70)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R Z4990 u26 26) u90 90),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1996,(R Z5485 u124 124),Z1996,Z1996⟩,⟨(R Z2783 u120 120),(R Z6066 u70 70),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4076,Z7607,(R u107 Z557 107)⟩,⟨(R Z1464 u124 124),(R Z5204 u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2202,(R (R Z5582 u120 120) u126 126),Z2202,Z2202⟩,⟨Z2999,Z6696,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4462 u26 26) u90 90) u126 126),Z7791,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1604,(R Z5282 u124 124),Z1604,Z1604⟩,⟨(R u45 Z2331 45),(R (R Z5646 u26 26) u90 90),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3267,Z6867,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3586,Z7098,(R u1 Z44 1)⟩,⟨Z1113,(R Z4935 u126 126),Z1113,Z1113⟩,⟨Z1873,(R (R Z5413 u120 120) u126 126),Z1873,Z1873⟩,⟨(R u113 Z2612 113),(R Z5793 u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3800,Z7474,(R Z347 u72 72)⟩,⟨Z1306,Z5013,Z1306,Z1306⟩,⟨Z2047,(R (R Z5511 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2829,Z6334,Z2829,Z2829⟩⟩,⟨⟨(R Z612 u80 80),Z4220,Z7693,(R Z612 u80 80)⟩,⟨Z1509,(R (R Z5222 u26 26) u90 90),Z1509,Z1509⟩,⟨(R u107 Z2232 107),(R (R Z5598 u26 26) u90 90),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3073,Z6744,Z3073,Z3073⟩⟩,⟨⟨Z941,Z4536,Z7817,Z941⟩,⟨Z1622,(R Z5305 u126 126),Z1622,Z1622⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5671,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3283,(R Z6888 u70 70),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3632,Z7163,(R u65 Z125 65)⟩,⟨Z1161,Z4955,Z1161,Z1161⟩,⟨Z1890,(R (R Z5435 u26 26) u90 90),Z1890,Z1890⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z5837 u126 126),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3845,Z7527,(R u1 Z414 1)⟩,⟨Z1399,(R Z5033 u124 124),Z1399,Z1399⟩,⟨Z2063,Z5535,Z2063,Z2063⟩,⟨Z2848,Z6430,Z2848,Z2848⟩⟩,⟨⟨(R u78 Z703 78),Z4332,Z7743,(R u78 Z703 78)⟩,⟨Z1547,(R (R (R Z5243 u26 26) u90 90) u120 120),Z1547,Z1547⟩,⟨(R u43 Z2249 43),(R (R (R Z5614 u26 26) u90 90) u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3169,Z6801,Z3169,Z3169⟩⟩,⟨⟨Z991,(R Z4606 u120 120),Z7851,Z991⟩,⟨(R u88 Z1662 88),(R (R Z5340 u26 26) u90 90),(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2505 49),Z5710,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3352,(R Z6954 u70 70),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z183,Z3684,Z7289,Z183⟩,⟨(R u88 Z1181 88),Z4974,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1964,Z5457,Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3876,Z7563,(R u78 Z496 78)⟩,⟨Z1423,Z5050,Z1423,Z1423⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5564 u126 126),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2934 113),Z6586,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z776,(R (R Z4432 u26 26) u90 90),Z7772,Z776⟩,⟨Z1584,Z5263,Z1584,Z1584⟩,⟨(R u109 Z2313 109),(R (R (R Z5630 u26 26) u90 90) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3238,Z6847,Z3238,Z3238⟩⟩,⟨⟨(R u88 Z1028 88),(R Z4664 u124 124),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1769,Z5362,Z1769,Z1769⟩,⟨(R u113 Z2521 113),(R Z5751 u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3439,(R Z6996 u70 70),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R Z7002 u70 70),(R u1 Z4 1)⟩,⟨(R u88 Z1034 88),(R Z4688 u126 126),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1778,Z5373,Z1778,Z1778⟩,⟨(R u49 Z2526 49),Z5760,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3710,Z7406,(R Z192 u72 72)⟩,⟨Z1188,(R (R Z4979 u26 26) u90 90),Z1188,Z1188⟩,⟨Z1975,Z5473,Z1975,Z1975⟩,⟨Z2736,Z5978,Z2736,Z2736⟩⟩,⟨⟨Z512,Z3882,Z7588,Z512⟩,⟨(R Z1434 u26 26),(R Z5055 u124 124),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2155,Z5571,Z2155,Z2155⟩,⟨Z2958,Z6614,Z2958,Z2958⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z4442 u26 26) u90 90),Z7778,(R u16 (R u8 Z786 8) 16)⟩,⟨Z1589,Z5269,Z1589,Z1589⟩,⟨(R u109 Z2319 109),(R (R (R Z5635 u26 26) u90 90) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3250,Z6852,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3540,(R Z7031 u70 70),(R u65 Z31 65)⟩,⟨Z1091,(R (R Z4924 u26 26) u90 90),Z1091,Z1091⟩,⟨Z1849,(R Z5395 u126 126),Z1849,Z1849⟩,⟨Z2574,(R Z5781 u126 126),Z2574,Z2574⟩⟩,⟨⟨(R u8 Z309 8),Z3761,Z7449,(R u8 Z309 8)⟩,⟨(R Z1275 u26 26),(R Z4999 u124 124),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2022,(R Z5492 u126 126),Z2022,Z2022⟩,⟨Z2795,(R Z6088 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u16 Z577 16),Z4092,Z7617,(R u16 Z577 16)⟩,⟨Z1471,(R (R Z5209 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u43 Z2212 43),(R (R Z5587 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),(R Z6716 u70 70),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z905 u26 26),Z4476,Z7799,(R Z905 u26 26)⟩,⟨Z1610,(R Z5289 u124 124),Z1610,Z1610⟩,⟨(R u109 Z2356 109),(R (R (R Z5651 u26 26) u90 90) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3272,Z6872,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3601,Z7134,(R u65 Z69 65)⟩,⟨(R u88 Z1125 88),Z4942,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1878,(R (R Z5418 u26 26) u90 90),Z1878,Z1878⟩,⟨Z2626,(R Z5807 u120 120),Z2626,Z2626⟩⟩,⟨⟨(R u8 Z354 8),Z3818,Z7483,(R u8 Z354 8)⟩,⟨Z1371,(R Z5018 u124 124),Z1371,Z1371⟩,⟨Z2052,(R (R Z5516 u26 26) u90 90),Z2052,Z2052⟩,⟨(R Z2834 u120 120),Z6348,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4244 u124 124),Z7723,(R Z617 u80 80)⟩,⟨Z1516,Z5230,Z1516,Z1516⟩,⟨(R u107 Z2238 107),(R (R Z5603 u26 26) u90 90),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3078,Z6779,Z3078,Z3078⟩⟩,⟨⟨Z962,Z4560,Z7829,Z962⟩,⟨(R u16 Z1631 16),(R (R Z5310 u124 124) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2478,(R Z5696 u126 126),Z2478,Z2478⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z6935 u70 70),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z139,Z3641,Z7169,Z139⟩,⟨Z1166,(R Z4962 u120 120),Z1166,Z1166⟩,⟨(R u109 Z1925 109),(R (R (R Z5440 u26 26) u90 90) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2680 u120 120) u124 124),Z5856,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3859,Z7534,(R u65 Z440 65)⟩,⟨Z1408,(R Z5039 u124 124),Z1408,Z1408⟩,⟨(R u8 Z2068 8),(R Z5548 u124 124),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2861,Z6448,Z2861,Z2861⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4364 u126 126),Z7754,(R u78 (R Z722 u70 70) 78)⟩,⟨Z1572,Z5248,Z1572,Z1572⟩,⟨(R u107 Z2270 107),(R (R Z5619 u26 26) u90 90),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3180,Z6812,Z3180,Z3180⟩⟩,⟨⟨Z999,Z4624,Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5345 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z5724,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3380,(R Z6962 u70 70),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R Z7006 u70 70),(R u65 Z19 65)⟩,⟨Z1063,(R Z4704 u126 126),Z1063,Z1063⟩,⟨Z1782,(R Z5379 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2531 49),(R Z5765 u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,Z7413,(R u1 Z200 1)⟩,⟨Z1200,(R (R Z4983 u26 26) u90 90),Z1200,Z1200⟩,⟨Z1986,(R Z5478 u124 124),Z1986,Z1986⟩,⟨Z2754,Z6010,Z2754,Z2754⟩⟩,⟨⟨(R u107 Z542 107),Z3886,Z7597,(R u107 Z542 107)⟩,⟨Z1444,Z5196,Z1444,Z1444⟩,⟨Z2177,(R Z5575 u126 126),Z2177,Z2177⟩,⟨(R Z2972 u26 26),Z6650,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4449 u26 26) u90 90),Z7783,(R u16 Z796 16)⟩,⟨Z1593,(R Z5273 u120 120),Z1593,Z1593⟩,⟨(R u109 Z2324 109),(R (R (R Z5639 u26 26) u90 90) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3260,Z6858,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R Z7036 u70 70),(R u1 Z36 1)⟩,⟨Z1100,Z4928,Z1100,Z1100⟩,⟨Z1858,Z5403,Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R Z5785 u120 120),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z3767,Z7455,Z340⟩,⟨Z1293,Z5006,Z1293,Z1293⟩,⟨Z2032,(R (R Z5504 u120 120) u126 126),Z2032,Z2032⟩,⟨Z2807,Z6118,Z2807,Z2807⟩⟩,⟨⟨Z589,(R Z4108 u120 120),Z7625,Z589⟩,⟨Z1494,Z5214,Z1494,Z1494⟩,⟨(R u43 Z2223 43),(R (R Z5591 u26 26) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3047 u124 124),(R Z6725 u70 70),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z925,Z4496,Z7807,Z925⟩,⟨Z1614,(R Z5296 u126 126),Z1614,Z1614⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5658,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3276,Z6876,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z88,Z3610,Z7141,Z88⟩,⟨(R u88 Z1134 88),Z4947,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1882,Z5426,Z1882,Z1882⟩,⟨Z2646,(R Z5819 u120 120),Z2646,Z2646⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3827,Z7488,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1388,Z5023,Z1388,Z1388⟩,⟨(R u8 Z2056 8),(R (R Z5520 u26 26) u90 90),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2838 u120 120),Z6386,(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4262 u26 26) u90 90),Z7734,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1528,(R (R Z5236 u26 26) u90 90),Z1528,Z1528⟩,⟨Z2242,(R (R Z5607 u26 26) u90 90),Z2242,Z2242⟩,⟨(R u45 Z3121 45),Z6785,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z982,(R Z4576 u120 120),Z7836,Z982⟩,⟨(R u16 Z1644 16),Z5319,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2485 u80 80),Z5701,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3322,(R Z6940 u70 70),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3658,Z7217,(R u8 Z160 8)⟩,⟨(R Z1173 u24 24),(R (R Z4966 u26 26) u90 90),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1949,Z5446,Z1949,Z1949⟩,⟨(R u49 Z2694 49),(R Z5862 u126 126),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z459,Z3863,Z7541,Z459⟩,⟨Z1412,(R Z5043 u120 120),Z1412,Z1412⟩,⟨Z2080,(R Z5555 u120 120),Z2080,Z2080⟩,⟨(R Z2865 u24 24),Z6526,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z750,Z4384,Z7762,Z750⟩,⟨Z1576,Z5253,Z1576,Z1576⟩,⟨(R u107 Z2277 107),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3211,Z6833,Z3211,Z3211⟩⟩,⟨⟨Z1009,Z4632,Z1009,Z1009⟩,⟨Z1731,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1731,Z1731⟩,⟨(R u113 Z2514 113),(R Z5739 u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3412,(R Z6967 u70 70),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R Z7012 u70 70),(R u65 Z23 65)⟩,⟨Z1068,(R Z4720 u120 120),Z1068,Z1068⟩,⟨(R u107 Z1815 107),Z5384,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2551 113),(R Z5770 u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,Z7418,(R u65 Z233 65)⟩,⟨(R u88 Z1238 88),(R (R (R Z4987 u26 26) u90 90) u120 120),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R Z1993 u70 70),Z5482,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2779,(R Z6050 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R u107 Z551 107),Z4064,Z7601,(R u107 Z551 107)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5201,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2196,(R Z5579 u126 126),Z2196,Z2196⟩,⟨(R (R Z2996 u90 90) u124 124),Z6690,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4458 u26 26) u90 90) u124 124),Z7788,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1601,Z5277,Z1601,Z1601⟩,⟨(R u109 Z2328 109),(R (R (R Z5643 u26 26) u90 90) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3264,Z6864,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3581,Z7086,(R u1 Z41 1)⟩,⟨Z1104,Z4932,Z1104,Z1104⟩,⟨Z1867,(R Z5410 u126 126),Z1867,Z1867⟩,⟨(R u113 Z2603 113),Z5789,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z344,Z3794,Z7460,Z344⟩,⟨(R Z1302 u90 90),(R Z5010 u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2043,(R Z5508 u126 126),Z2043,Z2043⟩,⟨Z2813,Z6218,Z2813,Z2813⟩⟩,⟨⟨Z605,(R (R Z4202 u26 26) u90 90),Z7631,Z605⟩,⟨Z1504,(R Z5219 u124 124),Z1504,Z1504⟩,⟨(R u107 Z2228 107),(R (R (R Z5595 u26 26) u90 90) u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3067,Z6738,Z3067,Z3067⟩⟩,⟨⟨(R Z933 u90 90),Z4520,Z7813,(R Z933 u90 90)⟩,⟨Z1618,Z5302,Z1618,Z1618⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5664,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3280,Z6880,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7150,(R u65 Z116 65)⟩,⟨Z1148,Z4951,Z1148,Z1148⟩,⟨Z1887,(R (R Z5432 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2651,(R (R Z5832 u120 120) u124 124),Z2651,Z2651⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3831,Z7522,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1394,Z5028,Z1394,Z1394⟩,⟨Z2060,(R Z5529 u124 124),Z2060,Z2060⟩,⟨Z2843,Z6418,Z2843,Z2843⟩⟩,⟨⟨(R u109 Z660 109),(R Z4300 u120 120),Z7738,(R u109 Z660 109)⟩,⟨(R Z1543 u14 14),(R (R Z5240 u26 26) u90 90),(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u43 Z2246 43),(R (R Z5611 u26 26) u90 90),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3150 109),Z6793,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z986,Z4592,Z7846,Z986⟩,⟨Z1655,Z5335,Z1655,Z1655⟩,⟨(R u49 Z2492 49),(R Z5707 u126 126),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3335,(R Z6946 u70 70),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z176,Z3680,Z7264,Z176⟩,⟨(R u88 Z1178 88),Z4970,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1959,Z5454,Z1959,Z1959⟩,⟨(R u113 Z2714 113),(R (R Z5866 u124 124) u126 126),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3873,Z7553,(R (R Z485 u14 14) u26 26)⟩,⟨Z1420,(R Z5047 u120 120),Z1420,Z1420⟩,⟨(R (R Z2100 u72 72) u120 120),Z5560,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u113 Z2921 113),Z6562,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4426 u26 26) u90 90),Z7768,(R Z773 u80 80)⟩,⟨Z1581,Z5257,Z1581,Z1581⟩,⟨(R u45 Z2309 45),(R (R Z5627 u26 26) u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3235,Z6843,Z3235,Z3235⟩⟩,⟨⟨(R u88 Z1022 88),Z4648,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1755,Z5353,Z1755,Z1755⟩,⟨(R u113 Z2518 113),(R Z5745 u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,(R Z6991 u70 70),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3519,(R Z7026 u70 70),(R u65 Z27 65)⟩,⟨Z1082,(R Z4732 u126 126),Z1082,Z1082⟩,⟨Z1837,Z5389,Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R Z5777 u126 126),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3756,Z7440,(R u8 Z263 8)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z4993,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z2017,(R Z5486 u126 126),Z2017,Z2017⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6068 u70 70),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4080,Z7608,(R u107 Z558 107)⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5205 u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2203,(R Z5583 u120 120),Z2203,Z2203⟩,⟨(R u43 Z3005 43),Z6698,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4464 u26 26) u90 90) u126 126),Z7792,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1605,(R Z5283 u126 126),Z1605,Z1605⟩,⟨(R u45 Z2332 45),(R (R (R (R Z5647 u26 26) u90 90) u120 120) u124 124),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3268,Z6868,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7125,(R u1 Z45 1)⟩,⟨Z1114,Z4936,Z1114,Z1114⟩,⟨Z1874,(R Z5414 u120 120),Z1874,Z1874⟩,⟨(R u113 Z2613 113),(R Z5794 u126 126),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3810,Z7475,(R Z348 u72 72)⟩,⟨Z1360,Z5014,Z1360,Z1360⟩,⟨Z2048,(R (R Z5512 u26 26) u90 90),Z2048,Z2048⟩,⟨Z2830,Z6336,Z2830,Z2830⟩⟩,⟨⟨(R Z613 u80 80),Z4224,Z7701,(R Z613 u80 80)⟩,⟨Z1510,Z5223,Z1510,Z1510⟩,⟨(R u107 Z2233 107),(R (R Z5599 u26 26) u90 90),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3074,Z6751,Z3074,Z3074⟩⟩,⟨⟨Z957,(R Z4540 u120 120),Z7818,Z957⟩,⟨Z1624,Z5306,Z1624,Z1624⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5682,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3284,(R Z6892 u70 70),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,Z7164,(R u65 Z126 65)⟩,⟨Z1162,Z4956,Z1162,Z1162⟩,⟨(R u45 Z1892 45),(R (R Z5436 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z5843 u120 120),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z3847,Z7529,(R u1 Z420 1)⟩,⟨Z1400,(R Z5034 u126 126),Z1400,Z1400⟩,⟨(R u8 Z2064 8),Z5536,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2851,Z6434,Z2851,Z2851⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4337,Z7744,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u78 Z1548 78),(R (R (R Z5244 u26 26) u90 90) u124 124),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2250 43),(R (R (R Z5615 u26 26) u90 90) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3171,Z6802,Z3171,Z3171⟩⟩,⟨⟨Z992,(R Z4608 u120 120),Z7852,Z992⟩,⟨Z1664,(R (R Z5341 u26 26) u90 90),Z1664,Z1664⟩,⟨(R u113 Z2506 113),Z5711,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R Z6955 u70 70),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z187,Z3686,Z7398,Z187⟩,⟨(R u88 Z1182 88),(R Z4975 u120 120),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1967,(R Z5460 u120 120),Z1967,Z1967⟩,⟨(R u113 Z2725 113),(R (R Z5870 u120 120) u124 124),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3877,Z7566,(R u78 Z498 78)⟩,⟨Z1430,(R (R Z5051 u120 120) u124 124),Z1430,Z1430⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5565,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2937 113),Z6588,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4434 u26 26) u90 90),Z7773,(R u16 (R u8 Z782 8) 16)⟩,⟨Z1585,(R Z5265 u124 124),Z1585,Z1585⟩,⟨(R u109 Z2314 109),(R (R Z5631 u26 26) u90 90),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3239,Z6848,Z3239,Z3239⟩⟩,⟨⟨Z1030,(R Z4668 u126 126),Z1030,Z1030⟩,⟨Z1772,Z5367,Z1772,Z1772⟩,⟨Z2522,Z5753,Z2522,Z2522⟩,⟨Z3460,(R Z6997 u70 70),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7003 u70 70),(R u1 Z5 1)⟩,⟨Z1039,Z4692,Z1039,Z1039⟩,⟨Z1779,Z5374,Z1779,Z1779⟩,⟨(R u49 Z2528 49),Z5762,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3712,Z7407,(R Z193 u72 72)⟩,⟨Z1190,(R (R Z4980 u26 26) u90 90),Z1190,Z1190⟩,⟨Z1980,Z5474,Z1980,Z1980⟩,⟨Z2748,Z5994,Z2748,Z2748⟩⟩,⟨⟨(R u43 Z519 43),Z3883,Z7592,(R u43 Z519 43)⟩,⟨(R Z1435 u26 26),(R Z5056 u126 126),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨Z2169,Z5572,Z2169,Z2169⟩,⟨(R Z2968 u26 26),Z6634,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4444 u26 26) u90 90),Z7780,(R u16 Z787 16)⟩,⟨Z1590,Z5270,Z1590,Z1590⟩,⟨(R u109 Z2321 109),(R (R (R Z5636 u26 26) u90 90) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3252,Z6853,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R Z7032 u70 70),(R u65 Z32 65)⟩,⟨Z1093,Z4925,Z1093,Z1093⟩,⟨Z1850,Z5396,Z1850,Z1850⟩,⟨Z2575,Z5782,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z310 8),Z3762,Z7451,(R u8 Z310 8)⟩,⟨(R Z1276 u26 26),(R Z5000 u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2026,Z5493,Z2026,Z2026⟩,⟨Z2796,(R Z6094 u70 70),Z2796,Z2796⟩⟩,⟨⟨Z579,Z4096,Z7619,Z579⟩,⟨Z1477,Z5211,Z1477,Z1477⟩,⟨(R u43 Z2213 43),(R (R Z5588 u26 26) u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),(R Z6718 u70 70),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z906,Z4480,Z7801,Z906⟩,⟨Z1611,(R Z5290 u126 126),Z1611,Z1611⟩,⟨(R u109 Z2357 109),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3273,Z6873,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3602,Z7137,(R u65 Z70 65)⟩,⟨Z1128,Z4943,Z1128,Z1128⟩,⟨Z1879,Z5420,Z1879,Z1879⟩,⟨Z2628,(R (R Z5812 u120 120) u126 126),Z2628,Z2628⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3823,Z7484,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1383,(R Z5019 u126 126),Z1383,Z1383⟩,⟨(R u8 Z2053 8),(R (R (R Z5517 u26 26) u90 90) u120 120),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2835 u120 120),Z6350,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4246 u126 126),Z7725,(R u45 Z634 45)⟩,⟨Z1517,(R Z5232 u124 124),Z1517,Z1517⟩,⟨(R u107 Z2239 107),(R (R (R Z5604 u26 26) u90 90) u120 120),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,Z6780,Z3105,Z3105⟩⟩,⟨⟨Z967,Z4568,Z7832,Z967⟩,⟨Z1632,(R Z5311 u124 124),Z1632,Z1632⟩,⟨Z2482,(R Z5698 u120 120),Z2482,Z2482⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z6936 u70 70),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3653,Z7170,Z141⟩,⟨Z1167,(R Z4963 u124 124),Z1167,Z1167⟩,⟨(R u109 Z1931 109),(R (R (R Z5441 u26 26) u90 90) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R (R Z5858 u120 120) u126 126),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z446 65),Z3860,Z7535,(R u65 Z446 65)⟩,⟨Z1409,(R Z5040 u126 126),Z1409,Z1409⟩,⟨(R u8 Z2069 8),(R Z5549 u126 126),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2862 u24 24),Z6506,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4366,Z7759,(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1573,Z5249,Z1573,Z1573⟩,⟨(R u107 Z2272 107),(R (R Z5620 u26 26) u90 90),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3181,Z6813,Z3181,Z3181⟩⟩,⟨⟨Z1003,Z4626,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5346 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),Z5726,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3382,(R Z6963 u70 70),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z7007 u70 70),(R u65 Z20 65)⟩,⟨Z1064,Z4708,Z1064,Z1064⟩,⟨Z1784,(R Z5380 u126 126),Z1784,Z1784⟩,⟨(R u49 Z2532 49),(R Z5766 u126 126),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3718,Z7414,(R u1 Z206 1)⟩,⟨(R u88 Z1228 88),(R (R Z4984 u26 26) u90 90),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1990,(R Z5479 u126 126),Z1990,Z1990⟩,⟨Z2756,(R Z6034 u70 70),Z2756,Z2756⟩⟩,⟨⟨(R u107 Z545 107),Z4056,Z7598,(R u107 Z545 107)⟩,⟨Z1445,Z5197,Z1445,Z1445⟩,⟨Z2178,Z5576,Z2178,Z2178⟩,⟨(R (R Z2993 u124 124) u126 126),Z6674,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z4450 u26 26) u90 90),Z7784,(R u16 (R u8 Z797 8) 16)⟩,⟨Z1594,(R Z5274 u124 124),Z1594,Z1594⟩,⟨(R u109 Z2325 109),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3261,Z6859,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3561,Z7069,(R u1 Z38 1)⟩,⟨Z1101,Z4929,Z1101,Z1101⟩,⟨Z1862,(R Z5405 u124 124),Z1862,Z1862⟩,⟨(R u49 Z2590 49),(R (R Z5786 u124 124) u126 126),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z341,Z3773,Z7456,Z341⟩,⟨Z1296,Z5007,Z1296,Z1296⟩,⟨Z2035,(R Z5505 u120 120),Z2035,Z2035⟩,⟨Z2808,Z6134,Z2808,Z2808⟩⟩,⟨⟨Z593,(R Z4112 u124 124),Z7626,Z593⟩,⟨Z1497,Z5215,Z1497,Z1497⟩,⟨(R u43 Z2225 43),(R (R Z5592 u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3056,(R Z6726 u70 70),Z3056,Z3056⟩⟩,⟨⟨(R Z930 u90 90),(R Z4498 u120 120),Z7808,(R Z930 u90 90)⟩,⟨Z1615,Z5298,Z1615,Z1615⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5659 u120 120),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3277,Z6877,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,Z7142,(R u1 Z91 1)⟩,⟨(R u88 Z1136 88),(R Z4948 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1884,(R Z5427 u120 120),Z1884,Z1884⟩,⟨Z2647,(R Z5828 u120 120),Z2647,Z2647⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3828,Z7492,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1389,(R Z5025 u120 120),Z1389,Z1389⟩,⟨Z2057,Z5521,Z2057,Z2057⟩,⟨Z2839,Z6406,Z2839,Z2839⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4263 u26 26) u90 90),Z7735,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1534,(R (R Z5237 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u43 Z2243 43),(R (R Z5608 u26 26) u90 90),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3143 109),Z6787,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z983,(R Z4580 u124 124),Z7839,Z983⟩,⟨(R Z1647 u24 24),(R Z5324 u124 124),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R Z2486 u80 80),(R (R Z5703 u120 120) u126 126),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3324,(R Z6941 u70 70),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z161,Z3672,Z7226,Z161⟩,⟨(R u88 Z1175 88),Z4967,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1950,(R Z5450 u120 120),Z1950,Z1950⟩,⟨(R u113 Z2708 113),(R (R Z5863 u120 120) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3864,Z7544,(R (R Z480 u14 14) u26 26)⟩,⟨Z1413,(R Z5044 u124 124),Z1413,Z1413⟩,⟨Z2086,(R Z5556 u124 124),Z2086,Z2086⟩,⟨(R Z2866 u24 24),Z6534,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z764,Z4392,Z7764,Z764⟩,⟨Z1577,(R Z5254 u120 120),Z1577,Z1577⟩,⟨(R u45 Z2297 45),(R (R Z5624 u26 26) u90 90),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3220,Z6839,Z3220,Z3220⟩⟩,⟨⟨(R u88 Z1016 88),(R Z4636 u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1742,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1742,Z1742⟩,⟨(R u113 Z2515 113),(R Z5741 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3417,(R Z6970 u70 70),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R Z7018 u70 70),(R u65 Z24 65)⟩,⟨Z1070,(R (R Z4722 u124 124) u126 126),Z1070,Z1070⟩,⟨(R u107 Z1819 107),Z5385,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),(R Z5772 u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3733,Z7419,(R u65 Z237 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),(R (R (R Z4988 u26 26) u90 90) u124 124),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R Z1994 u70 70),Z5483,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6058 u70 70),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4070 u26 26) u90 90),Z7602,(R u107 Z554 107)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5202,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2198,Z5580,Z2198,Z2198⟩,⟨(R (R Z2997 u90 90) u126 126),Z6693,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4459 u26 26) u90 90) u124 124),Z7789,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1602,Z5279,Z1602,Z1602⟩,⟨Z2329,(R (R (R Z5644 u26 26) u90 90) u124 124),Z2329,Z2329⟩,⟨Z3265,Z6865,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3582,Z7087,(R u1 Z42 1)⟩,⟨Z1105,(R Z4933 u120 120),Z1105,Z1105⟩,⟨Z1869,Z5411,Z1869,Z1869⟩,⟨(R u113 Z2604 113),Z5791,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z345,Z3795,Z7463,Z345⟩,⟨(R Z1304 u90 90),Z5011,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2044,(R (R Z5509 u26 26) u90 90),Z2044,Z2044⟩,⟨Z2827,Z6298,Z2827,Z2827⟩⟩,⟨⟨Z606,(R (R Z4204 u26 26) u90 90),Z7632,Z606⟩,⟨Z1506,(R Z5220 u126 126),Z1506,Z1506⟩,⟨(R u107 Z2229 107),(R (R (R Z5596 u26 26) u90 90) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3068,Z6739,Z3068,Z3068⟩⟩,⟨⟨(R Z934 u90 90),Z4524,Z7814,(R Z934 u90 90)⟩,⟨Z1619,(R Z5303 u120 120),Z1619,Z1619⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5667,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3281,Z6883,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,Z7151,(R u65 Z117 65)⟩,⟨Z1159,Z4952,Z1159,Z1159⟩,⟨Z1888,(R (R Z5433 u26 26) u90 90),Z1888,Z1888⟩,⟨Z2652,(R (R Z5833 u120 120) u126 126),Z2652,Z2652⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3842,Z7523,(R (R u8 Z376 8) u24 24)⟩,⟨Z1397,Z5031,Z1397,Z1397⟩,⟨Z2061,(R Z5530 u126 126),Z2061,Z2061⟩,⟨Z2845,Z6422,Z2845,Z2845⟩⟩,⟨⟨(R u109 Z663 109),(R Z4304 u124 124),Z7739,(R u109 Z663 109)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5241 u26 26) u90 90),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u43 Z2247 43),(R (R Z5612 u26 26) u90 90),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3151 109),Z6797,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z988,Z4600,Z7848,Z988⟩,⟨(R u88 Z1656 88),(R Z5336 u120 120),(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2495 49),Z5708,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3337,(R Z6949 u70 70),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z181,Z3682,Z7271,Z181⟩,⟨(R u88 Z1179 88),Z4971,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1961,Z5455,Z1961,Z1961⟩,⟨(R u113 Z2718 113),(R Z5867 u124 124),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3874,Z7557,(R u78 Z486 78)⟩,⟨Z1421,(R Z5048 u124 124),Z1421,Z1421⟩,⟨(R (R Z2101 u72 72) u120 120),Z5561,(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u113 Z2924 113),Z6574,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4428 u26 26) u90 90),Z7769,(R Z774 u80 80)⟩,⟨Z1582,Z5260,Z1582,Z1582⟩,⟨(R u45 Z2310 45),(R (R (R Z5628 u26 26) u90 90) u120 120),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3236,Z6844,Z3236,Z3236⟩⟩,⟨⟨(R u88 Z1026 88),Z4652,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1756,Z5358,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z5746,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3436,(R Z6992 u70 70),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3521,(R Z7027 u70 70),(R u65 Z28 65)⟩,⟨Z1083,Z4921,Z1083,Z1083⟩,⟨Z1840,Z5392,Z1840,Z1840⟩,⟨(R u113 Z2556 113),Z5778,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3758,Z7443,(R Z272 u14 14)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z4994,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z2018,Z5487,Z2018,Z2018⟩,⟨(R Z2785 u126 126),(R Z6074 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z559,Z4082,Z7609,Z559⟩,⟨Z1466,(R Z5206 u126 126),Z1466,Z1466⟩,⟨Z2204,(R (R Z5584 u124 124) u126 126),Z2204,Z2204⟩,⟨(R u43 Z3009 43),Z6700,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4466 u26 26) u90 90),Z7793,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,Z5284,Z1606,Z1606⟩,⟨(R u45 Z2334 45),(R (R (R (R Z5648 u26 26) u90 90) u120 120) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3269,Z6869,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,Z7128,(R u65 Z63 65)⟩,⟨Z1115,Z4938,Z1115,Z1115⟩,⟨Z1875,(R (R Z5415 u124 124) u126 126),Z1875,Z1875⟩,⟨(R u113 Z2614 113),(R Z5798 u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3813,Z7479,(R Z349 u72 72)⟩,⟨Z1361,Z5015,Z1361,Z1361⟩,⟨Z2049,(R (R Z5513 u26 26) u90 90),Z2049,Z2049⟩,⟨Z2831,Z6338,Z2831,Z2831⟩⟩,⟨⟨(R Z614 u80 80),Z4232,Z7708,(R Z614 u80 80)⟩,⟨Z1513,Z5224,Z1513,Z1513⟩,⟨(R u107 Z2234 107),(R (R Z5600 u26 26) u90 90),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3075,Z6755,Z3075,Z3075⟩⟩,⟨⟨Z958,(R Z4544 u124 124),Z7822,Z958⟩,⟨Z1625,(R (R Z5307 u120 120) u124 124),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5686,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3300,(R Z6916 u70 70),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,Z7165,(R u65 Z127 65)⟩,⟨Z1163,Z4958,Z1163,Z1163⟩,⟨(R u45 Z1904 45),(R (R Z5437 u26 26) u90 90),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2677 u120 120),(R Z5852 u126 126),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u1 Z423 1),Z3848,Z7531,(R u1 Z423 1)⟩,⟨Z1401,Z5035,Z1401,Z1401⟩,⟨(R u8 Z2065 8),Z5537,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2852,Z6438,Z2852,Z2852⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4338,Z7746,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u78 Z1553 78),(R (R (R Z5245 u26 26) u90 90) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2251 43),(R (R Z5616 u26 26) u90 90),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3173,Z6808,Z3173,Z3173⟩⟩,⟨⟨Z993,(R Z4612 u124 124),Z993,Z993⟩,⟨(R u88 Z1666 88),(R (R Z5342 u26 26) u90 90),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2507 113),(R Z5714 u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,(R Z6958 u70 70),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3688,Z7401,(R Z188 u72 72)⟩,⟨(R u88 Z1183 88),(R Z4976 u124 124),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1969,(R Z5462 u126 126),Z1969,Z1969⟩,⟨(R u113 Z2726 113),(R (R Z5871 u120 120) u126 126),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z500,Z3878,Z7579,Z500⟩,⟨Z1431,(R (R Z5052 u120 120) u126 126),Z1431,Z1431⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5566,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2942,Z6594,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4436 u26 26) u90 90),Z7775,(R u16 Z783 16)⟩,⟨Z1586,(R Z5266 u126 126),Z1586,Z1586⟩,⟨(R u109 Z2315 109),(R (R Z5632 u26 26) u90 90),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3241,Z6849,Z3241,Z3241⟩⟩,⟨⟨Z1031,Z4676,Z1031,Z1031⟩,⟨Z1774,Z5368,Z1774,Z1774⟩,⟨(R u49 Z2523 49),Z5755,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3464,(R Z6999 u70 70),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R Z7004 u70 70),(R u1 Z8 1)⟩,⟨Z1042,(R Z4696 u120 120),Z1042,Z1042⟩,⟨Z1780,Z5375,Z1780,Z1780⟩,⟨(R u49 Z2529 49),Z5763,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3713,Z7408,Z194⟩,⟨Z1192,(R (R Z4981 u26 26) u90 90),Z1192,Z1192⟩,⟨Z1981,Z5475,Z1981,Z1981⟩,⟨Z2749,Z6006,Z2749,Z2749⟩⟩,⟨⟨(R u43 Z522 43),Z3884,Z7593,(R u43 Z522 43)⟩,⟨(R Z1437 u26 26),Z5194,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2175,(R Z5573 u120 120),Z2175,Z2175⟩,⟨(R Z2970 u26 26),Z6638,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z4446 u26 26) u90 90),Z7781,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1591,Z5271,Z1591,Z1591⟩,⟨(R u109 Z2322 109),(R (R Z5637 u26 26) u90 90),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3255,Z6855,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R Z7033 u70 70),(R u65 Z34 65)⟩,⟨Z1094,Z4926,Z1094,Z1094⟩,⟨Z1853,(R Z5401 u126 126),Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R (R Z5783 u120 120) u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z320,Z3763,Z7452,Z320⟩,⟨(R Z1278 u26 26),Z5001,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2028,(R Z5495 u120 120),Z2028,Z2028⟩,⟨Z2797,(R Z6098 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u16 Z582 16),Z4100,Z7622,(R u16 Z582 16)⟩,⟨Z1490,Z5212,Z1490,Z1490⟩,⟨(R u43 Z2214 43),(R (R Z5589 u26 26) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3044 107),(R Z6721 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z907 u26 26),Z4484,Z7802,(R Z907 u26 26)⟩,⟨Z1612,Z5291,Z1612,Z1612⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5655,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3274,Z6874,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3606,Z7139,(R u65 Z71 65)⟩,⟨Z1130,Z4945,Z1130,Z1130⟩,⟨Z1880,Z5421,Z1880,Z1880⟩,⟨Z2634,(R (R Z5814 u124 124) u126 126),Z2634,Z2634⟩⟩,⟨⟨(R u8 Z357 8),Z3825,Z7485,(R u8 Z357 8)⟩,⟨Z1385,Z5021,Z1385,Z1385⟩,⟨Z2054,(R (R (R Z5518 u26 26) u90 90) u124 124),Z2054,Z2054⟩,⟨(R Z2836 u120 120),Z6366,(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4248 u126 126),Z7729,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1519,(R Z5233 u126 126),Z1519,Z1519⟩,⟨(R u107 Z2240 107),(R (R (R Z5605 u26 26) u90 90) u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3108 45),Z6783,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z970,Z4570,Z7833,Z970⟩,⟨(R u16 Z1637 16),(R Z5312 u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R Z2483 u80 80),(R Z5699 u124 124),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3318,(R Z6937 u70 70),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3654,Z7172,(R u8 Z158 8)⟩,⟨Z1168,(R Z4964 u126 126),Z1168,Z1168⟩,⟨Z1939,(R (R Z5442 u26 26) u90 90),Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R Z5859 u120 120),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3861,Z7536,(R u65 Z449 65)⟩,⟨Z1410,Z5041,Z1410,Z1410⟩,⟨Z2076,Z5552,Z2076,Z2076⟩,⟨(R Z2863 u24 24),Z6518,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z724,(R (R Z4370 u26 26) u90 90),Z7760,Z724⟩,⟨Z1574,Z5250,Z1574,Z1574⟩,⟨(R u107 Z2273 107),(R (R (R Z5621 u26 26) u90 90) u120 120),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3182,Z6814,Z3182,Z3182⟩⟩,⟨⟨Z1004,Z4628,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5347 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),(R Z5730 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3388,(R Z6965 u70 70),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z7008 u70 70),(R u65 Z21 65)⟩,⟨Z1065,(R (R Z4712 u120 120) u124 124),Z1065,Z1065⟩,⟨(R u43 Z1789 43),Z5382,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2549 113),Z5767,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3719,Z7415,(R u65 Z231 65)⟩,⟨(R u88 Z1229 88),(R (R Z4985 u26 26) u90 90),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R Z1991 u70 70),Z5480,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2757,(R Z6044 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u107 Z547 107),Z4060,Z7599,(R u107 Z547 107)⟩,⟨Z1447,Z5198,Z1447,Z1447⟩,⟨Z2179,(R Z5577 u120 120),Z2179,Z2179⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z6678,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4452 u26 26) u90 90),Z7786,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1599,(R Z5275 u126 126),Z1599,Z1599⟩,⟨(R u109 Z2326 109),(R (R (R Z5641 u26 26) u90 90) u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3262,Z6861,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7073,(R u1 Z39 1)⟩,⟨Z1102,Z4930,Z1102,Z1102⟩,⟨Z1863,(R Z5408 u120 120),Z1863,Z1863⟩,⟨(R u49 Z2591 49),(R Z5787 u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z342,Z3774,Z7457,Z342⟩,⟨Z1299,(R Z5008 u120 120),Z1299,Z1299⟩,⟨Z2038,(R (R Z5506 u124 124) u126 126),Z2038,Z2038⟩,⟨Z2809,Z6154,Z2809,Z2809⟩⟩,⟨⟨Z594,(R Z4116 u126 126),Z7628,Z594⟩,⟨Z1500,Z5216,Z1500,Z1500⟩,⟨(R u107 Z2226 107),(R (R Z5593 u26 26) u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3063,(R Z6727 u70 70),Z3063,Z3063⟩⟩,⟨⟨(R Z931 u90 90),(R Z4500 u120 120),Z7810,(R Z931 u90 90)⟩,⟨Z1616,(R Z5300 u124 124),Z1616,Z1616⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5661 u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3278,Z6878,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,Z7144,(R u1 Z100 1)⟩,⟨Z1139,(R Z4949 u124 124),Z1139,Z1139⟩,⟨Z1885,Z5430,Z1885,Z1885⟩,⟨Z2648,(R Z5830 u126 126),Z2648,Z2648⟩⟩,⟨⟨(R u8 Z366 8),Z3829,Z7497,(R u8 Z366 8)⟩,⟨Z1390,(R Z5026 u124 124),Z1390,Z1390⟩,⟨(R u8 Z2058 8),Z5526,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2841,Z6410,Z2841,Z2841⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4264 u26 26) u90 90),Z7736,(R u109 Z657 109)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5238 u26 26) u90 90),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u43 Z2244 43),(R (R Z5609 u26 26) u90 90),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3145 109),Z6788,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z984,(R Z4584 u126 126),Z7844,Z984⟩,⟨Z1652,(R (R Z5327 u26 26) u90 90),Z1652,Z1652⟩,⟨(R u49 Z2490 49),(R Z5704 u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,(R Z6942 u70 70),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z165,Z3675,Z7248,Z165⟩,⟨(R u88 Z1176 88),Z4968,(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1955,(R Z5452 u126 126),Z1955,Z1955⟩,⟨(R u113 Z2712 113),(R (R Z5864 u120 120) u126 126),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3866,Z7545,(R Z483 u26 26)⟩,⟨Z1418,(R Z5045 u126 126),Z1418,Z1418⟩,⟨(R (R Z2098 u72 72) u120 120),(R Z5557 u126 126),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨Z2893,Z6542,Z2893,Z2893⟩⟩,⟨⟨Z767,(R Z4408 u120 120),Z7765,Z767⟩,⟨Z1578,(R Z5255 u124 124),Z1578,Z1578⟩,⟨(R u45 Z2299 45),(R (R Z5625 u26 26) u90 90),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3232,Z6840,Z3232,Z3232⟩⟩,⟨⟨(R u88 Z1020 88),(R Z4640 u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1746,(R (R Z5351 u26 26) u90 90),Z1746,Z1746⟩,⟨(R u113 Z2516 113),(R Z5743 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3418,(R Z6983 u70 70),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R Z7021 u70 70),(R u65 Z25 65)⟩,⟨Z1076,(R (R Z4724 u124 124) u126 126),Z1076,Z1076⟩,⟨(R u107 Z1828 107),(R Z5386 u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),Z5774,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,Z7422,(R u65 Z239 65)⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R (R Z4989 u26 26) u90 90) u126 126),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R Z1995 u70 70),(R Z5484 u120 120),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6062 u70 70),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4072 u26 26) u90 90),Z7604,(R u107 Z556 107)⟩,⟨(R (R Z1463 u90 90) u124 124),Z5203,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2201,(R (R Z5581 u120 120) u124 124),Z2201,Z2201⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z6694,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4460 u26 26) u90 90) u124 124),Z7790,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1603,(R Z5281 u120 120),Z1603,Z1603⟩,⟨(R u45 Z2330 45),(R (R (R Z5645 u26 26) u90 90) u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3266,Z6866,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3585,Z7092,(R u1 Z43 1)⟩,⟨Z1112,(R Z4934 u124 124),Z1112,Z1112⟩,⟨Z1870,(R (R Z5412 u120 120) u124 124),Z1870,Z1870⟩,⟨(R u113 Z2605 113),(R Z5792 u120 120),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z346,Z3797,Z7464,Z346⟩,⟨(R Z1305 u90 90),Z5012,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2046,(R (R Z5510 u26 26) u90 90),Z2046,Z2046⟩,⟨Z2828,Z6316,Z2828,Z2828⟩⟩,⟨⟨Z607,Z4208,Z7692,Z607⟩,⟨Z1507,Z5221,Z1507,Z1507⟩,⟨(R u107 Z2230 107),(R (R Z5597 u26 26) u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3070,Z6742,Z3070,Z3070⟩⟩,⟨⟨Z936,Z4532,Z7816,Z936⟩,⟨Z1620,(R Z5304 u124 124),Z1620,Z1620⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5670 u126 126),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3282,(R Z6886 u70 70),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,Z7161,(R u65 Z118 65)⟩,⟨Z1160,(R (R Z4953 u26 26) u90 90),Z1160,Z1160⟩,⟨Z1889,(R (R Z5434 u26 26) u90 90),Z1889,Z1889⟩,⟨Z2670,(R (R Z5835 u124 124) u126 126),Z2670,Z2670⟩⟩,⟨⟨Z406,Z3843,Z7526,Z406⟩,⟨Z1398,(R Z5032 u120 120),Z1398,Z1398⟩,⟨(R u8 Z2062 8),Z5531,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2846,Z6426,Z2846,Z2846⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4318 u26 26) u90 90),Z7740,(R u109 Z664 109)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5242 u26 26) u90 90),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u43 Z2248 43),(R (R (R Z5613 u26 26) u90 90) u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3153 u126 126),Z6800,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z989,Z4604,Z7849,Z989⟩,⟨(R u88 Z1660 88),Z5339,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u49 Z2496 49),Z5709,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3339,(R Z6950 u70 70),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z182,Z3683,Z7288,Z182⟩,⟨(R u88 Z1180 88),Z4973,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1962,Z5456,Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R Z5868 u126 126),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3875,Z7562,(R u78 Z492 78)⟩,⟨Z1422,(R Z5049 u126 126),Z1422,Z1422⟩,⟨Z2102,(R Z5563 u124 124),Z2102,Z2102⟩,⟨(R u113 Z2928 113),Z6582,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4430 u26 26) u90 90),Z7771,(R Z775 u80 80)⟩,⟨Z1583,Z5262,Z1583,Z1583⟩,⟨(R u45 Z2312 45),(R (R (R Z5629 u26 26) u90 90) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3237,Z6846,Z3237,Z3237⟩⟩,⟨⟨(R u88 Z1027 88),(R Z4660 u120 120),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1768,(R Z5360 u124 124),Z1768,Z1768⟩,⟨(R u113 Z2520 113),(R Z5749 u120 120),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3437,(R Z6993 u70 70),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3524,(R Z7029 u70 70),(R u65 Z29 65)⟩,⟨Z1089,Z4922,Z1089,Z1089⟩,⟨Z1841,(R Z5393 u120 120),Z1841,Z1841⟩,⟨(R u113 Z2557 113),(R Z5779 u120 120),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3759,Z7444,Z300⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z4995,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z2020,(R Z5490 u120 120),Z2020,Z2020⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6082 u70 70),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z565,Z4084,Z7610,Z565⟩,⟨Z1467,Z5207,Z1467,Z1467⟩,⟨Z2206,(R Z5585 u124 124),Z2206,Z2206⟩,⟨(R u43 Z3018 43),Z6702,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z883,(R (R Z4468 u26 26) u90 90),Z7795,Z883⟩,⟨Z1607,Z5287,Z1607,Z1607⟩,⟨(R u45 Z2335 45),(R (R (R Z5649 u26 26) u90 90) u120 120),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3270,Z6870,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3595,Z7129,(R u65 Z64 65)⟩,⟨(R u88 Z1122 88),(R (R Z4939 u26 26) u90 90),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1876,(R Z5416 u124 124),Z1876,Z1876⟩,⟨(R u113 Z2616 113),Z5802,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3816,Z7481,(R Z350 u72 72)⟩,⟨Z1362,Z5016,Z1362,Z1362⟩,⟨Z2050,(R (R Z5514 u26 26) u90 90),Z2050,Z2050⟩,⟨Z2832,Z6342,Z2832,Z2832⟩⟩,⟨⟨Z615,Z4236,Z7718,Z615⟩,⟨Z1514,Z5226,Z1514,Z1514⟩,⟨(R u107 Z2236 107),(R (R Z5601 u26 26) u90 90),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3076,Z6758,Z3076,Z3076⟩⟩,⟨⟨Z959,(R Z4548 u126 126),Z7825,Z959⟩,⟨Z1626,(R (R Z5308 u120 120) u126 126),Z1626,Z1626⟩,⟨Z2435,Z5687,Z2435,Z2435⟩,⟨(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z6932 u70 70),(R (R (R Z3311 u120 120) u124 124) u126 126),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,Z7167,(R u65 Z128 65)⟩,⟨Z1164,Z4959,Z1164,Z1164⟩,⟨(R u109 Z1918 109),(R (R Z5438 u26 26) u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2678 u124 124),(R Z5853 u120 120),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,Z7532,(R u65 Z434 65)⟩,⟨Z1403,Z5036,Z1403,Z1403⟩,⟨Z2066,Z5541,Z2066,Z2066⟩,⟨Z2854,Z6442,Z2854,Z2854⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4340,Z7747,(R (R u78 Z720 78) u80 80)⟩,⟨(R u78 Z1559 78),(R (R Z5246 u26 26) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2252 43),(R (R Z5617 u26 26) u90 90),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3176,Z6809,Z3176,Z3176⟩⟩,⟨⟨Z997,(R Z4616 u126 126),Z997,Z997⟩,⟨(R u88 Z1669 88),(R (R Z5343 u26 26) u90 90),(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2508 113),Z5716,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R Z6960 u70 70),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3707,Z7402,(R Z189 u72 72)⟩,⟨(R u88 Z1184 88),(R Z4977 u126 126),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1970,Z5463,Z1970,Z1970⟩,⟨Z2731,(R (R Z5872 u124 124) u126 126),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z503 78),Z3880,Z7584,(R u78 Z503 78)⟩,⟨Z1432,(R Z5053 u120 120),Z1432,Z1432⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5569 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,Z6598,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4438 u26 26) u90 90),Z7776,(R u16 Z784 16)⟩,⟨Z1587,Z5267,Z1587,Z1587⟩,⟨(R u109 Z2316 109),(R (R Z5633 u26 26) u90 90),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3244,Z6850,Z3244,Z3244⟩⟩,⟨⟨(R u88 Z1032 88),(R Z4680 u120 120),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1775,(R Z5371 u126 126),Z1775,Z1775⟩,⟨(R u49 Z2524 49),(R Z5758 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z7000 u70 70),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34111 ok34111)
