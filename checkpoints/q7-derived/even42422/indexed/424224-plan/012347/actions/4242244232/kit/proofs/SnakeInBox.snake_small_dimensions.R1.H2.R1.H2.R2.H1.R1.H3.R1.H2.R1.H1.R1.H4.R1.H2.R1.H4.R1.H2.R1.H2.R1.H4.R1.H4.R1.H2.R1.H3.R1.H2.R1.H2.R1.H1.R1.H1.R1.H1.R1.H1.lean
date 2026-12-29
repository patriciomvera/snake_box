import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29940 : Store4 := (node (node (node (node (node (node (lf 9735) (lf 203659) (lf 9735) (lf 9735)) (node (lf 15481371) (lf 11976528377872) (lf 15481371) (lf 15481371)) (node (lf 8471209515) (lf 12392623794220) (lf 8471209515) (lf 8471209515)) (node (lf 47643) (lf 5005819820644360) (lf 47643) (lf 47643))) (node (node (lf 9808654857) (lf 202035) (lf 9808654857) (lf 9808654857)) (node (lf 24607805063) (lf 20433621016) (lf 24607805063) (lf 24607805063)) (node (lf 5840189336398889988) (lf 17066620911668) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 117411) (lf 19901458446) (lf 117411) (lf 117411))) (node (node (lf 21378702987) (lf 211297) (lf 21378702987) (lf 21378702987)) (node (lf 89647) (lf 13767268129820) (lf 89647) (lf 89647)) (node (lf 31864494795) (lf 14595394670656) (lf 31864494795) (lf 31864494795)) (node (lf 29152811) (lf 16240655521834) (lf 29152811) (lf 29152811))) (node (node (lf 47003283) (lf 15419376713758) (lf 47003283) (lf 47003283)) (node (lf 23802239120) (lf 7894102402167838) (lf 23802239120) (lf 23802239120)) (node (lf 15421267873936) (lf 15348101308424) (lf 15421267873936) (lf 15421267873936)) (node (lf 17075377121460) (lf 31990012976) (lf 17075377121460) (lf 17075377121460)))) (node (node (node (lf 6836920372497540) (lf 211217) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 10069198377858062) (lf 11976548834320) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8809174868251802) (lf 45152300) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 128715) (lf 5851894024521736) (lf 128715) (lf 128715))) (node (node (lf 11279883) (lf 220475) (lf 11279883) (lf 11279883)) (node (lf 14103628297) (lf 8738526533284888) (lf 14103628297) (lf 14103628297)) (node (lf 19172871) (lf 25012237366) (lf 19172871) (lf 19172871)) (node (lf 30726757) (lf 27954552846) (lf 30726757) (lf 30726757))) (node (node (lf 7259959083209862) (lf 207213) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 14910510607) (lf 26862452764) (lf 14910510607) (lf 14910510607)) (node (lf 8318658068973708) (lf 30097326144) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 12815647313020972) (lf 16795511613520) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 28635900549) (lf 24201953332) (lf 28635900549) (lf 28635900549)) (node (lf 8527149196461202) (lf 28495620126) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8599858840176788) (lf 14521860114452) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 8953906156129462) (lf 31995255876) (lf 8953906156129462) (lf 8953906156129462)))) (node (node (node (lf 39131781) (lf 217373) (lf 39131781) (lf 39131781)) (node (lf 30241275545) (lf 19359891472) (lf 30241275545) (lf 30241275545)) (node (lf 17062196767) (lf 8738529486074926) (lf 17062196767) (lf 17062196767)) (node (lf 58043085) (lf 31979527176) (lf 58043085) (lf 58043085))) (node (node (lf 10346568203) (lf 214345) (lf 10346568203) (lf 10346568203)) (node (lf 6556273527833738) (lf 30104666136) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 31325523653) (lf 7895892329801782) (lf 31325523653) (lf 31325523653)) (node (lf 8601235784829092) (lf 22050523156) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 19499129481) (lf 211325) (lf 19499129481) (lf 19499129481)) (node (lf 23533014671) (lf 55617564) (lf 23533014671) (lf 23533014671)) (node (lf 27836386959) (lf 28507678796) (lf 27836386959) (lf 27836386959)) (node (lf 34288293551) (lf 31181557796) (lf 34288293551) (lf 34288293551))) (node (node (lf 40185479) (lf 30115938368) (lf 40185479) (lf 40185479)) (node (lf 47532693) (lf 15417615608872) (lf 47532693) (lf 47532693)) (node (lf 108231) (lf 15348108648484) (lf 108231) (lf 108231)) (lf 66975419))) (node (node (node (lf 39657095) (lf 200999) (lf 39657095) (lf 39657095)) (node (lf 5262036981152760836) (lf 12802238986264) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 17480431529134) (lf 8952247060316206) (lf 17480431529134) (lf 17480431529134)) (node (lf 15491736383648) (lf 8314800625960972) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 27560057477) (lf 212309) (lf 27560057477) (lf 27560057477)) (node (lf 23801976485) (lf 41434140) (lf 23801976485) (lf 23801976485)) (node (lf 104011) (lf 13768892387386) (lf 104011) (lf 104011)) (node (lf 16267907625) (lf 43073572) (lf 16267907625) (lf 16267907625))) (node (node (lf 23798817417) (lf 51195928) (lf 23798817417) (lf 23798817417)) (node (lf 8737021485) (lf 23395327006) (lf 8737021485) (lf 8737021485)) (node (lf 13040392721) (lf 15421649502292) (lf 13040392721) (lf 13040392721)) (node (lf 125557) (lf 32792700966) (lf 125557) (lf 125557))) (node (node (lf 21649239689) (lf 30115952736) (lf 21649239689) (lf 21649239689)) (node (lf 64847543) (lf 27681397800) (lf 64847543) (lf 64847543)) (node (lf 31765065) (lf 49849918) (lf 31765065) (lf 31765065)) (lf 17557083503806)))) (node (node (node (node (lf 75397) (lf 207763) (lf 75397) (lf 75397)) (node (lf 49102491) (lf 6555170228419600) (lf 49102491) (lf 49102491)) (node (lf 11056284949042202) (lf 7471891813004332) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 38427) (lf 11014210853896) (lf 38427) (lf 38427))) (node (node (lf 27017941639) (lf 211253) (lf 27017941639) (lf 27017941639)) (node (lf 15829952974498) (lf 23125317656) (lf 15829952974498) (lf 15829952974498)) (node (lf 30791799493) (lf 27696077876) (lf 30791799493) (lf 30791799493)) (node (lf 118435) (lf 13078212672526) (lf 118435) (lf 118435))) (node (node (lf 27821153927) (lf 218465) (lf 27821153927) (lf 27821153927)) (node (lf 14911036971) (lf 45636636) (lf 14911036971) (lf 14911036971)) (node (lf 31864494789) (lf 17482160576576) (lf 31864494789) (lf 31864494789)) (node (lf 62248651) (lf 49889342) (lf 62248651) (lf 62248651))) (node (node (lf 11416121877) (lf 51199006) (lf 11416121877) (lf 11416121877)) (node (lf 7933291059) (lf 8949633572697118) (lf 7933291059) (lf 7933291059)) (node (lf 108227) (lf 58527752) (lf 108227) (lf 108227)) (node (lf 31780407) (lf 31722100786) (lf 31780407) (lf 31780407)))) (node (node (node (lf 9703941) (lf 220433) (lf 9703941) (lf 9703941)) (node (lf 25677872795) (lf 6556819495873552) (lf 25677872795) (lf 25677872795)) (node (lf 8740697631) (lf 24204830766) (lf 8740697631) (lf 8740697631)) (node (lf 113245) (lf 6203875186985992) (lf 113245) (lf 113245))) (node (node (lf 44898955) (lf 215361) (lf 44898955) (lf 44898955)) (node (lf 5370334616419582986) (lf 14588952215576) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 60661447) (lf 13768341880886) (lf 60661447) (lf 60661447)) (node (lf 30722597) (lf 32786409486) (lf 30722597) (lf 30722597))) (node (node (lf 10876100109) (lf 209263) (lf 10876100109) (lf 10876100109)) (node (lf 14914706959) (lf 32796) (lf 14914706959) (lf 14914706959)) (node (lf 14919441935) (lf 33318563904) (lf 14919441935) (lf 14919441935)) (node (lf 31869737645) (lf 22323153956) (lf 31869737645) (lf 31869737645))) (node (node (lf 14592727393412) (lf 24470388790) (lf 14592727393412) (lf 14592727393412)) (node (lf 7126927893) (lf 8741138678726686) (lf 7126927893) (lf 7126927893)) (node (lf 61017) (lf 28364587050) (lf 61017) (lf 61017)) (node (lf 65400565) (lf 31736256616) (lf 65400565) (lf 65400565)))) (node (node (node (lf 51718789) (lf 213279) (lf 51718789) (lf 51718789)) (node (lf 30107057304) (lf 14175572106256) (lf 30107057304) (lf 30107057304)) (node (lf 17062190623) (lf 14179586572334) (lf 17062190623) (lf 17062190623)) (node (lf 65119) (lf 19095624716) (lf 65119) (lf 65119))) (node (node (lf 10346570253) (lf 212301) (lf 10346570253) (lf 10346570253)) (node (lf 8245948290253962) (lf 39909400) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31327621829) (lf 8741141899952182) (lf 31327621829) (lf 31327621829)) (node (lf 29150759) (lf 23661142036) (lf 29150759) (lf 29150759))) (node (node (lf 21647138441) (lf 221565) (lf 21647138441) (lf 21647138441)) (node (lf 32123999887) (lf 65073180) (lf 32123999887) (lf 32123999887)) (node (lf 7825252091006094) (lf 53540940) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17486886587598) (lf 6204154091426854) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 41758343) (lf 34134096960) (lf 41758343) (lf 41758343)) (node (lf 16791892478100) (lf 48788520) (lf 16791892478100) (lf 16791892478100)) (node (lf 126687) (lf 15972892200996) (lf 126687) (lf 126687)) (lf 16809519725))) (node (node (node (lf 52252295) (lf 208167) (lf 52252295) (lf 52252295)) (node (lf 24338844293) (lf 6132958833949720) (lf 24338844293) (lf 24338844293)) (node (lf 8949980942916766) (lf 17065816682542) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 54885) (lf 8315212942824460) (lf 54885) (lf 54885))) (node (node (lf 14041895736452) (lf 221525) (lf 14041895736452) (lf 14041895736452)) (node (lf 31855040165) (lf 26862440476) (lf 31855040165) (lf 31855040165)) (node (lf 53843595) (lf 7895892866672698) (lf 53843595) (lf 53843595)) (node (lf 12674634408300584) (lf 16239850215460) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 6203464102779016) (lf 27423184924) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 8737021457) (lf 7893690085304350) (lf 8737021457) (lf 8737021457)) (node (lf 30253883085) (lf 17070916956244) (lf 30253883085) (lf 30253883085)) (node (lf 16807930421) (lf 25545964586) (lf 16807930421) (lf 16807930421))) (node (node (lf 42283669) (lf 99964) (lf 42283669) (lf 42283669)) (node (lf 33201942183) (lf 30097326120) (lf 33201942183) (lf 33201942183)) (node (lf 56994505) (lf 58564688) (lf 56994505) (lf 56994505)) (lf 33356385)))) (node (node (node (node (lf 75399) (lf 222127) (lf 75399) (lf 75399)) (node (lf 19520230533132) (lf 12801165250576) (lf 19520230533132) (lf 19520230533132)) (node (lf 33738815147) (lf 26888671276) (lf 33738815147) (lf 33738815147)) (node (lf 113363) (lf 19899885576) (lf 113363) (lf 113363))) (node (node (lf 7047339141565572) (lf 220469) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6587436581) (lf 7893689279997976) (lf 6587436581) (lf 6587436581)) (node (lf 28642216581) (lf 15417354534964) (lf 28642216581) (lf 28642216581)) (node (lf 124611) (lf 6203875992292366) (lf 124611) (lf 124611))) (node (node (lf 23529856651) (lf 207203) (lf 23529856651) (lf 23529856651)) (node (lf 8468585999) (lf 15417615608860) (lf 8468585999) (lf 8468585999)) (node (lf 31867640517) (lf 17070110579776) (lf 31867640517) (lf 31867640517)) (node (lf 62772907) (lf 61948012) (lf 62772907) (lf 62772907))) (node (node (lf 4974933052512019460) (lf 23371471912) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5516420955041973266) (lf 41451550) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 15725791765) (lf 15348102881294) (lf 15725791765) (lf 15725791765)) (node (lf 65400563) (lf 27967135806) (lf 65400563) (lf 65400563)))) (node (node (node (lf 18094597) (lf 211225) (lf 18094597) (lf 18094597)) (node (lf 25677346447) (lf 8949356815739920) (lf 25677346447) (lf 25677346447)) (node (lf 17062723127) (lf 24473267246) (lf 17062723127) (lf 17062723127)) (node (lf 24422989) (lf 23657996296) (lf 24422989) (lf 24422989))) (node (node (lf 53288587) (lf 198981) (lf 53288587) (lf 53288587)) (node (lf 5372024291182003210) (lf 26883428376) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14114132549) (lf 15417615614006) (lf 14114132549) (lf 14114132549)) (node (lf 61196997) (lf 11703824700436) (lf 61196997) (lf 61196997))) (node (node (lf 6581131785) (lf 205173) (lf 6581131785) (lf 6581131785)) (node (lf 32124526251) (lf 14595394670620) (lf 32124526251) (lf 32124526251)) (node (lf 6020685853485732878) (lf 28506630216) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 31871047852) (lf 8315216164049956) (lf 31871047852) (lf 31871047852))) (node (node (lf 6565383) (lf 51211318) (lf 6565383) (lf 6565383)) (node (lf 21172725499924) (lf 34132786206) (lf 21172725499924) (lf 21172725499924)) (node (lf 48663) (lf 82015) (lf 48663) (lf 48663)) (node (lf 65393369) (lf 32811051116) (lf 65393369) (lf 65393369)))) (node (node (node (lf 3936775) (lf 220447) (lf 3936775) (lf 3936775)) (node (lf 20003) (lf 15412522696720) (lf 20003) (lf 20003)) (node (lf 25684696735) (lf 23386423342) (lf 25684696735) (lf 25684696735)) (node (lf 130783) (lf 11428944694284) (lf 130783) (lf 130783))) (node (node (lf 4830535838627795972) (lf 210255) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 14642600491) (lf 21216902172) (lf 14642600491) (lf 14642600491)) (node (lf 31329723081) (lf 34139077686) (lf 31329723081) (lf 31329723081)) (node (lf 61197991) (lf 26345506836) (lf 61197991) (lf 61197991))) (node (node (lf 28093784719) (lf 42803216) (lf 28093784719) (lf 28093784719)) (node (lf 32128196239) (lf 21223198750) (lf 32128196239) (lf 32128196239)) (node (lf 107089) (lf 17482160601164) (lf 107089) (lf 107089)) (node (lf 17486885526702) (lf 8174891259944998) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 78361) (lf 54085198) (lf 78361) (lf 78361)) (node (lf 10915272581735462) (lf 28476211240) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 8670640303869078) (lf 15349988228134) (lf 8670640303869078) (lf 8670640303869078)) (lf 33353327))) (node (node (node (lf 9802355207) (lf 207147) (lf 9802355207) (lf 9802355207)) (node (lf 15691169481860) (lf 7892177451498520) (lf 15691169481860) (lf 15691169481860)) (node (lf 38467) (lf 12805998670900) (lf 38467) (lf 38467)) (node (lf 58987) (lf 25538100236) (lf 58987) (lf 58987))) (node (node (lf 10607664647) (lf 221527) (lf 10607664647) (lf 10607664647)) (node (lf 31856089741) (lf 20508) (lf 31856089741) (lf 31856089741)) (node (lf 14649955909) (lf 8741142436823098) (lf 14649955909) (lf 14649955909)) (node (lf 33347194084) (lf 13491339560998) (lf 33347194084) (lf 33347194084))) (node (node (lf 7330465535301768) (lf 99868) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 8737018385) (lf 6556821374921758) (lf 8737018385) (lf 8737018385)) (node (lf 30253883025) (lf 17484844955744) (lf 30253883025) (lf 30253883025)) (node (lf 33484564181) (lf 31720003626) (lf 33484564181) (lf 33484564181))) (node (node (lf 29167530633) (lf 34134097020) (lf 29167530633) (lf 29167530633)) (node (lf 65367705) (lf 66649128) (lf 65367705) (lf 65367705)) (node (lf 65389273) (lf 61980268) (lf 65389273) (lf 65389273)) (lf 33342017)))) (node (node (node (node (lf 83595) (lf 206093) (lf 83595) (lf 83595)) (node (lf 19528687036428) (lf 23123220496) (lf 19528687036428) (lf 19528687036428)) (node (lf 17205419664554) (lf 28499290156) (lf 17205419664554) (lf 17205419664554)) (node (lf 128735) (lf 42012680) (lf 128735) (lf 128735))) (node (node (lf 13764334260868) (lf 210235) (lf 13764334260868) (lf 13764334260868)) (node (lf 14105727527) (lf 24467500056) (lf 14105727527) (lf 14105727527)) (node (lf 8036632260609156) (lf 17478939375668) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28627557) (lf 23659569166) (lf 28627557) (lf 28627557))) (node (node (lf 7258857692533894) (lf 209257) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 6319525391) (lf 14593515615260) (lf 6319525391) (lf 6319525391)) (node (lf 7754883078391948) (lf 17070915889216) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 121453) (lf 16793095694398) (lf 121453) (lf 121453))) (node (node (lf 28635900563) (lf 12805194150958) (lf 28635900563) (lf 28635900563)) (node (lf 25146779283) (lf 26885001246) (lf 25146779283) (lf 25146779283)) (node (lf 6128983214008076308) (lf 15349981936654) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 66973427) (lf 32798992446) (lf 66973427) (lf 66973427)))) (node (node (node (lf 37032581) (lf 220441) (lf 37032581) (lf 37032581)) (node (lf 7824008820896910) (lf 14038120562704) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8471211567) (lf 7190417102631982) (lf 8471211567) (lf 8471211567)) (node (lf 24418845) (lf 26342361096) (lf 24418845) (lf 24418845))) (node (node (lf 72205) (lf 206149) (lf 72205) (lf 72205)) (node (lf 31590275755) (lf 14176645848088) (lf 31590275755) (lf 31590275755)) (node (lf 5912387943877872708) (lf 27428165686) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62245541) (lf 14315164835860) (lf 62245541) (lf 62245541))) (node (node (lf 9575649051678728) (lf 214393) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 25682075279) (lf 53516316) (lf 25682075279) (lf 25682075279)) (node (lf 32132931271) (lf 52492360) (lf 32132931271) (lf 32132931271)) (node (lf 12886153764588590) (lf 23933772836) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 14433815) (lf 26886312000) (lf 14433815) (lf 14433815)) (node (lf 47539861) (lf 23370685480) (lf 47539861) (lf 47539861)) (node (lf 111315) (lf 31730778220) (lf 111315) (lf 111315)) (lf 32831035))) (node (node (node (lf 37556871) (lf 204069) (lf 37556871) (lf 37556871)) (node (lf 85667) (lf 17061790150672) (lf 85667) (lf 85667)) (node (lf 34275684015) (lf 14591915501614) (lf 34275684015) (lf 34275684015)) (node (lf 30257029793) (lf 16239308101644) (lf 30257029793) (lf 30257029793))) (node (node (lf 27560057483) (lf 218447) (lf 27560057483) (lf 27560057483)) (node (lf 6588484109) (lf 14039999593500) (lf 6588484109) (lf 6588484109)) (node (lf 8177645701663940) (lf 48791610) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 64868007) (lf 31982672916) (lf 64868007) (lf 64868007))) (node (node (lf 28089588361) (lf 12803740038168) (lf 28089588361) (lf 28089588361)) (node (lf 8386960926004366) (lf 11840988928030) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 13040393801) (lf 54065230) (lf 13040393801) (lf 13040393801)) (node (lf 64349875) (lf 27960844326) (lf 64349875) (lf 64349875))) (node (node (lf 19253271211016) (lf 28505339988) (lf 19253271211016) (lf 19253271211016)) (node (lf 48064167) (lf 32538664) (lf 48064167) (lf 48064167)) (node (lf 31765077) (lf 15349990849584) (lf 31765077) (lf 31765077)) (lf 34291441343))) (node (node (node (lf 9802355205) (lf 201009) (lf 9802355205) (lf 9802355205)) (node (lf 7394316839) (lf 20417892376) (lf 7394316839) (lf 7394316839)) (node (lf 100933) (lf 14180391878708) (lf 100933) (lf 100933)) (node (lf 118501) (lf 31712139276) (lf 118501) (lf 118501))) (node (node (lf 10611334663) (lf 217435) (lf 10611334663) (lf 10611334663)) (node (lf 8315629705185420) (lf 12804923349020) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 14649952781) (lf 34140126266) (lf 14649952781) (lf 14649952781)) (node (lf 33347193032) (lf 16789874468902) (lf 33347193032) (lf 33347193032))) (node (node (lf 39660179) (lf 12803741611038) (lf 39660179) (lf 39660179)) (node (lf 10700453749739536) (lf 12528183700510) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 30253879953) (lf 17488066181240) (lf 30253879953) (lf 30253879953)) (node (lf 33484548789) (lf 26352846896) (lf 33484548789) (lf 33484548789))) (node (node (lf 79387) (lf 20438855696) (lf 79387) (lf 79387)) (node (lf 33333799064) (lf 7049267027929132) (lf 33333799064) (lf 33333799064)) (node (lf 65385113) (lf 14527776727102) (lf 65385113) (lf 65385113)) (lf 31769153))))) (node (node (node (node (node (lf 4650039322884967428) (lf 204035) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 15482395) (lf 19344144400) (lf 15482395) (lf 15482395)) (node (lf 11052161375425562) (lf 24472742956) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 42571) (lf 11013942417416) (lf 42571) (lf 42571))) (node (node (lf 4757210232804084740) (lf 205107) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31052357287) (lf 6133920906631192) (lf 31052357287) (lf 31052357287)) (node (lf 5840189336935760900) (lf 24191729716) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120551) (lf 11291506264078) (lf 120551) (lf 120551))) (node (node (lf 23526186635) (lf 213345) (lf 23526186635) (lf 23526186635)) (node (lf 6589011495) (lf 14042147085340) (lf 6589011495) (lf 6589011495)) (node (lf 28105348749) (lf 52465728) (lf 28105348749) (lf 28105348749)) (node (lf 28087851) (lf 16790411339818) (lf 28087851) (lf 28087851))) (node (node (lf 7400970914441363) (lf 41436702) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 46488720) (lf 25005945886) (lf 46488720) (lf 46488720)) (node (lf 108115) (lf 35694088) (lf 108115) (lf 108115)) (node (lf 16868812368052) (lf 32795322416) (lf 16868812368052) (lf 16868812368052)))) (node (node (node (lf 68101) (lf 213265) (lf 68101) (lf 68101)) (node (lf 10069198377856014) (lf 24196966416) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 97855) (lf 34136456236) (lf 97855) (lf 97855)) (node (lf 104091) (lf 6203737748031496) (lf 104091) (lf 104091))) (node (node (lf 19682827) (lf 209815) (lf 19682827) (lf 19682827)) (node (lf 14105727497) (lf 12802256303128) (lf 14105727497) (lf 14105727497)) (node (lf 54366919) (lf 8738530559816758) (lf 54366919) (lf 54366919)) (node (lf 28625477) (lf 31175790606) (lf 28625477) (lf 28625477))) (node (node (lf 74257) (lf 209261) (lf 74257) (lf 74257)) (node (lf 8468057615) (lf 27400372252) (lf 8468057615) (lf 8468057615)) (node (lf 106063) (lf 65073216) (lf 106063) (lf 106063)) (node (lf 12814616116631596) (lf 16386952846444) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 12389946041476) (lf 14594748753972) (lf 12389946041476) (lf 12389946041476)) (node (lf 8527424074368146) (lf 8740314044999710) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 8600133718083732) (lf 55388180) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 127609) (lf 32800565316) (lf 127609) (lf 127609)))) (node (node (node (lf 43326085) (lf 218397) (lf 43326085) (lf 43326085)) (node (lf 30241275537) (lf 26881331216) (lf 30241275537) (lf 30241275537)) (node (lf 8470158879) (lf 12805209093166) (lf 8470158879) (lf 8470158879)) (node (lf 30122813644) (lf 32784836616) (lf 30122813644) (lf 30122813644))) (node (node (lf 3896777221) (lf 216393) (lf 3896777221) (lf 3896777221)) (node (lf 8245948290520738) (lf 8741137873420312) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 31327621831) (lf 28501911606) (lf 31327621831) (lf 31327621831)) (node (lf 118375) (lf 22318959636) (lf 118375) (lf 118375))) (node (node (lf 21647138445) (lf 212349) (lf 21647138445) (lf 21647138445)) (node (lf 32123999911) (lf 17070915889180) (lf 32123999911) (lf 32123999911)) (node (lf 32132404879) (lf 30118297676) (lf 32132404879) (lf 32132404879)) (node (lf 34288291535) (lf 31718430756) (lf 34288291535) (lf 34288291535))) (node (node (lf 48050839) (lf 83520) (lf 48050839) (lf 48050839)) (node (lf 64318117) (lf 47737896) (lf 64318117) (lf 64318117)) (node (lf 126675) (lf 55396388) (lf 126675) (lf 126675)) (lf 65922747))) (node (node (node (lf 43851399) (lf 202023) (lf 43851399) (lf 43851399)) (node (lf 5263725831013024772) (lf 20417886232) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17480431529118) (lf 33331671086) (lf 17480431529118) (lf 17480431529118)) (node (lf 15491736379552) (lf 22316862476) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 11839114384516) (lf 214357) (lf 11839114384516) (lf 11839114384516)) (node (lf 23801976461) (lf 17063668104220) (lf 23801976461) (lf 23801976461)) (node (lf 20748875) (lf 27429214266) (lf 20748875) (lf 20748875)) (node (lf 12674634408839240) (lf 13078754262052) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 28093784713) (lf 21918923804) (lf 28093784713) (lf 28093784713)) (node (lf 6589012497) (lf 11978427882526) (lf 6589012497) (lf 6589012497)) (node (lf 13040390673) (lf 33341632596) (lf 13040390673) (lf 13040390673)) (node (lf 16808995413) (lf 23666909226) (lf 16808995413) (lf 16808995413))) (node (node (lf 42283671) (lf 65095288) (lf 42283671) (lf 42283671)) (node (lf 48058007) (lf 55617576) (lf 48058007) (lf 48058007)) (node (lf 23368217) (lf 55409726) (lf 23368217) (lf 23368217)) (lf 17556546632894)))) (node (node (node (node (lf 83589) (lf 208131) (lf 83589) (lf 83589)) (node (lf 49100435) (lf 10877021469712) (lf 49100435) (lf 49100435)) (node (lf 25684698795) (lf 25009615916) (lf 25684698795) (lf 25684698795)) (node (lf 63003) (lf 6202225919532040) (lf 63003) (lf 63003))) (node (node (lf 20573393541) (lf 212277) (lf 20573393541) (lf 20573393541)) (node (lf 15828877395078) (lf 6556270813797400) (lf 15828877395078) (lf 15828877395078)) (node (lf 28641168005) (lf 28501387316) (lf 28641168005) (lf 28641168005)) (node (lf 124651) (lf 16239308625934) (lf 124651) (lf 124651))) (node (node (lf 23529857679) (lf 220075) (lf 23529857679) (lf 23529857679)) (node (lf 8468586023) (lf 23386414108) (lf 8468586023) (lf 8468586023)) (node (lf 28105345677) (lf 14596199980096) (lf 28105345677) (lf 28105345677)) (node (lf 62248619) (lf 51462212) (lf 62248619) (lf 62248619))) (node (node (lf 11422413333) (lf 21918971934) (lf 11422413333) (lf 11422413333)) (node (lf 15450533427) (lf 13765120655390) (lf 15450533427) (lf 15450533427)) (node (lf 124627) (lf 15972884860936) (lf 124627) (lf 124627)) (node (lf 31254071) (lf 31990537266) (lf 31254071) (lf 31254071)))) (node (node (node (lf 18092549) (lf 198933) (lf 18092549) (lf 18092549)) (node (lf 21650812559) (lf 12526288923664) (lf 21650812559) (lf 21650812559)) (node (lf 17062723131) (lf 12392892229678) (lf 17062723131) (lf 17062723131)) (node (lf 25475669) (lf 22315813896) (lf 25475669) (lf 25475669))) (node (node (lf 53287563) (lf 217409) (lf 53287563) (lf 53287563)) (node (lf 5372024291182269986) (lf 39878680) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 54365831) (lf 14043220836406) (lf 54365831) (lf 54365831)) (node (lf 26511909) (lf 8386956345506830) (lf 26511909) (lf 26511909))) (node (node (lf 6581132809) (lf 218023) (lf 6581132809) (lf 6581132809)) (node (lf 5444222897855679502) (lf 32538652) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 14918915599) (lf 17488066179136) (lf 14918915599) (lf 14918915599)) (node (lf 31871060172) (lf 8174203796737060) (lf 31871060172) (lf 31871060172))) (node (node (lf 14592728181380) (lf 47737891) (lf 14592728181380) (lf 14592728181380)) (node (lf 15717393957) (lf 15414401744926) (lf 15717393957) (lf 15717393957)) (node (lf 45591) (lf 29975199786) (lf 45591) (lf 45591)) (node (lf 65400553) (lf 32004693096) (lf 65400553) (lf 65400553)))) (node (node (node (lf 51726981) (lf 215327) (lf 51726981) (lf 51726981)) (node (lf 30107057296) (lf 28491950096) (lf 30107057296) (lf 30107057296)) (node (lf 25684700847) (lf 15416541872174) (lf 25684700847) (lf 25684700847)) (node (lf 48671) (lf 7328126371634188) (lf 48671) (lf 48671))) (node (node (lf 10342373893) (lf 215373) (lf 10342373893) (lf 10342373893)) (node (lf 88621) (lf 34131213336) (lf 88621) (lf 88621)) (node (lf 28104297097) (lf 15417622970422) (lf 28104297097) (lf 28104297097)) (node (lf 62771943) (lf 6908251439390740) (lf 62771943) (lf 62771943))) (node (node (lf 23794622089) (lf 210303) (lf 23794622089) (lf 23794622089)) (node (lf 25681546895) (lf 63516) (lf 25681546895) (lf 25681546895)) (node (lf 8389164252632206) (lf 34144844876) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17486886587566) (lf 22860551206) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 48053911) (lf 52512328) (lf 48053911) (lf 48053911)) (node (lf 93751) (lf 17067426214952) (lf 93751) (lf 93751)) (node (lf 126663) (lf 15348109172774) (lf 126663) (lf 126663)) (lf 32828013))) (node (node (node (lf 6977933276680327) (lf 197931) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 30783396517) (lf 6555171302161432) (lf 30783396517) (lf 30783396517)) (node (lf 17071665) (lf 17478134069294) (lf 17071665) (lf 17071665)) (node (lf 58981) (lf 23659044876) (lf 58981) (lf 58981))) (node (node (lf 14041896524420) (lf 210263) (lf 14041896524420) (lf 14041896524420)) (node (lf 31855040141) (lf 27669319708) (lf 31855040141) (lf 31855040141)) (node (lf 54367883) (lf 28502960186) (lf 54367883) (lf 54367883)) (node (lf 33481412297) (lf 16789606033444) (lf 33481412297) (lf 33481412297))) (node (node (lf 7329364009621640) (lf 28496930844) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 8737020457) (lf 24200636446) (lf 8737020457) (lf 8737020457)) (node (lf 28105874065) (lf 33344778336) (lf 28105874065) (lf 28105874065)) (node (lf 6705727369736931380) (lf 26351274026) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 40184457) (lf 66649123) (lf 40184457) (lf 40184457)) (node (lf 8668436843023510) (lf 17484844941352) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 65385173) (lf 60925544) (lf 65385173) (lf 65385173)) (lf 33356353)))) (node (node (node (node (lf 83591) (lf 216327) (lf 83591) (lf 83591)) (node (lf 9998687764228108) (lf 37769232) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 25145726619) (lf 7473128763594796) (lf 25145726619) (lf 25145726619)) (node (lf 113355) (lf 11291504691208) (lf 113355) (lf 113355))) (node (node (lf 13763258682500) (lf 210231) (lf 13763258682500) (lf 13763258682500)) (node (lf 5513169417) (lf 24199063576) (lf 5513169417) (lf 5513169417)) (node (lf 8036632798268098) (lf 33333243956) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 124579) (lf 22317386766) (lf 124579) (lf 124579))) (node (node (lf 23529856647) (lf 209251) (lf 23529856647) (lf 23529856647)) (node (lf 14914708015) (lf 47737884) (lf 14914708015) (lf 14914708015)) (node (lf 31863442061) (lf 17482429013056) (lf 31863442061) (lf 31863442061)) (node (lf 65918635) (lf 62472302) (lf 65918635) (lf 65918635))) (node (node (lf 4974933053048890372) (lf 26221245480) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25146780339) (lf 17063668121630) (lf 25146780339) (lf 25146780339)) (node (lf 6128983214411523140) (lf 37266958) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66974455) (lf 31188373566) (lf 66974455) (lf 66974455)))) (node (node (node (lf 9710085) (lf 213273) (lf 9710085) (lf 9710085)) (node (lf 25677344399) (lf 25002275856) (lf 25677344399) (lf 25677344399)) (node (lf 8740691487) (lf 8738254608165934) (lf 8740691487) (lf 8740691487)) (node (lf 32815701) (lf 8174887233413128) (lf 32815701) (lf 32815701))) (node (node (lf 44906123) (lf 200005) (lf 44906123) (lf 44906123)) (node (lf 25144679083) (lf 27420301336) (lf 25144679083) (lf 25144679083)) (node (lf 10890807817) (lf 47743030) (lf 10890807817) (lf 10890807817)) (node (lf 61196965) (lf 42018836) (lf 61196965) (lf 61196965))) (node (node (lf 10876099081) (lf 207221) (lf 10876099081) (lf 10876099081)) (node (lf 25682075303) (lf 52465692) (lf 25682075303) (lf 25682075303)) (node (lf 6020685853485730830) (lf 30117249096) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 31869474988) (lf 23665336356) (lf 31869474988) (lf 31869474988))) (node (node (lf 14430743) (lf 25007259706) (lf 14430743) (lf 14430743)) (node (lf 21181182010388) (lf 17063669198878) (lf 21181182010388) (lf 21181182010388)) (node (lf 36375) (lf 28369829950) (lf 36375) (lf 36375)) (lf 17144231350488))) (node (node (node (lf 10228231) (lf 198949) (lf 10228231) (lf 10228231)) (node (lf 22051) (lf 33323806736) (lf 22051) (lf 22051)) (node (lf 34275686063) (lf 17478134038574) (lf 34275686063) (lf 34275686063)) (node (lf 114335) (lf 11703822603276) (lf 114335) (lf 114335))) (node (node (lf 4830535840238408708) (lf 213327) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 6051088909) (lf 11978407427100) (lf 6051088909) (lf 6051088909)) (node (lf 29180138121) (lf 17066890424374) (lf 29180138121) (lf 29180138121)) (node (lf 64872167) (lf 27956125716) (lf 64872167) (lf 64872167))) (node (node (lf 28097979023) (lf 11222520970264) (lf 28097979023) (lf 28097979023)) (node (lf 6697148857535630) (lf 41439262) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 10892384841) (lf 28508203086) (lf 10892384841) (lf 10892384841)) (node (lf 8953285932850350) (lf 23934297126) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 19244814706696) (lf 54101582) (lf 19244814706696) (lf 19244814706696)) (node (lf 10915272581735446) (lf 30089969704) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 111193) (lf 55399466) (lf 111193) (lf 111193)) (lf 33349183))) (node (node (node (lf 9804452359) (lf 208171) (lf 9804452359) (lf 9804452359)) (node (lf 15692243223684) (lf 21246262296) (lf 15692243223684) (lf 15692243223684)) (node (lf 101059) (lf 7894105354957876) (lf 101059) (lf 101059)) (node (lf 54851) (lf 26343409676) (lf 54851) (lf 54851))) (node (node (lf 6316368399) (lf 210267) (lf 6316368399) (lf 6316368399)) (node (lf 31855037069) (lf 32526364) (lf 31855037069) (lf 31855037069)) (node (lf 14651005509) (lf 15418159841338) (lf 14651005509) (lf 14651005509)) (node (lf 31333140680) (lf 15965240741926) (lf 31333140680) (lf 31333140680))) (node (node (lf 75283) (lf 42792988) (lf 75283) (lf 75283)) (node (lf 10700453750265896) (lf 12528167971870) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 30253882057) (lf 65075320) (lf 30253882057) (lf 30253882057)) (node (lf 33484564149) (lf 31988440106) (lf 33484564149) (lf 33484564149))) (node (node (lf 56967833) (lf 34142485628) (lf 56967833) (lf 56967833)) (node (lf 65366681) (lf 33318563880) (lf 65366681) (lf 65366681)) (node (lf 59093657) (lf 62498414) (lf 59093657) (lf 59093657)) (lf 32830049)))) (node (node (node (node (lf 99979) (lf 208141) (lf 99979) (lf 99979)) (node (lf 81439) (lf 11976533105680) (lf 81439) (lf 81439)) (node (lf 17205419664538) (lf 14591647066156) (lf 17205419664538) (lf 17205419664538)) (node (lf 108235) (lf 15964429144072) (lf 108235) (lf 108235))) (node (node (lf 71179) (lf 212283) (lf 71179) (lf 71179)) (node (lf 14103629321) (lf 7471889128649752) (lf 14103629321) (lf 14103629321)) (node (lf 8036632797480068) (lf 12806267106358) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30724709) (lf 7330463102296078) (lf 30724709) (lf 30724709))) (node (node (lf 7259957204161670) (lf 199021) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 14910510631) (lf 15418152481820) (lf 14910510631) (lf 14910510631)) (node (lf 8317833031813260) (lf 28486707264) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 16805844557) (lf 16244145182788) (lf 16805844557) (lf 16805844557))) (node (node (lf 24333593221) (lf 23396646958) (lf 24333593221) (lf 24333593221)) (node (lf 32664022707) (lf 13765134290974) (lf 32664022707) (lf 32664022707)) (node (lf 8600134121530564) (lf 16385203297294) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66973415) (lf 27968708676) (lf 66973415) (lf 66973415)))) (node (node (node (lf 39129733) (lf 211229) (lf 39129733) (lf 39129733)) (node (lf 7824008820894862) (lf 14175560040464) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8471211551) (lf 7471892081439790) (lf 8471211551) (lf 8471211551)) (node (lf 32815645) (lf 27952979976) (lf 32815645) (lf 32815645))) (node (node (lf 3896777227) (lf 209221) (lf 3896777227) (lf 3896777227)) (node (lf 31586604683) (lf 28494047256) (lf 31586604683) (lf 31586604683)) (node (lf 5911824443228325896) (lf 14043233425462) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 64342725) (lf 16239310198804) (lf 64342725) (lf 64342725))) (node (node (lf 9575653213215756) (lf 215971) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 32128197295) (lf 27412961308) (lf 32128197295) (lf 32128197295)) (node (lf 28105870991) (lf 34143796296) (lf 28105870991) (lf 28105870991)) (node (lf 12886153764576302) (lf 25544391716) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 14429703) (lf 27423184960) (lf 14429703) (lf 14429703)) (node (lf 64318131) (lf 45636648) (lf 64318131) (lf 64318131)) (node (lf 111303) (lf 31733923948) (lf 111303) (lf 111303)) (lf 33355323))) (node (node (node (lf 39654023) (lf 207141) (lf 39654023) (lf 39654023)) (node (lf 87715) (lf 17474107537424) (lf 87715) (lf 87715)) (node (lf 34275683999) (lf 30110433326) (lf 34275683999) (lf 34275683999)) (node (lf 30255981217) (lf 5992632050796556) (lf 30255981217) (lf 30255981217))) (node (node (lf 23257750149) (lf 221519) (lf 23257750149) (lf 23257750149)) (node (lf 14642600485) (lf 14177439071260) (lf 14642600485) (lf 14642600485)) (node (lf 7614145052117128) (lf 17479744651322) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 60657319) (lf 32787982356) (lf 60657319) (lf 60657319))) (node (node (lf 23798817421) (lf 13425302336536) (lf 23798817421) (lf 23798817421)) (node (lf 8386960926002318) (lf 6415534129699870) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 10892382737) (lf 34145369166) (lf 10892382737) (lf 10892382737)) (node (lf 64874163) (lf 31182082086) (lf 64874163) (lf 64874163))) (node (node (lf 19253271209992) (lf 17483252431956) (lf 19253271209992) (lf 19253271209992)) (node (lf 48064151) (lf 34124365864) (lf 48064151) (lf 48064151)) (node (lf 23374361) (lf 15972895346736) (lf 23374361) (lf 23374361)) (lf 34290392767))) (node (node (node (lf 5509489161) (lf 208177) (lf 5509489161) (lf 5509489161)) (node (lf 7394315783) (lf 14588952203288) (lf 7394315783) (lf 7394315783)) (node (lf 11428729413) (lf 14592710311988) (lf 11428729413) (lf 11428729413)) (node (lf 120549) (lf 31980575756) (lf 120549) (lf 120549))) (node (node (lf 10615537167) (lf 218459) (lf 10615537167) (lf 10615537167)) (node (lf 16241464267916) (lf 14591636559900) (lf 16241464267916) (lf 16241464267916)) (node (lf 5984586550283113540) (lf 17067427295290) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 29153899) (lf 44646442) (lf 29153899) (lf 29153899))) (node (node (lf 40708755) (lf 13425303909406) (lf 40708755) (lf 40708755)) (node (lf 23802501777) (lf 8949358694788126) (lf 23802501777) (lf 23802501777)) (node (lf 14390073069712) (lf 14518635730952) (lf 14390073069712) (lf 14390073069712)) (node (lf 32943483573) (lf 27963465776) (lf 32943483573) (lf 32943483573))) (node (node (lf 8141339) (lf 10464720334864) (lf 8141339) (lf 8141339)) (node (lf 65105048) (lf 7190004517333036) (lf 65105048) (lf 65105048)) (node (lf 47699) (lf 15971288404030) (lf 47699) (lf 47699)) (lf 197891))))) (node (node (node (node (node (lf 69253) (lf 205711) (lf 69253) (lf 69253)) (node (lf 41760403) (lf 37763088) (lf 41760403) (lf 41760403)) (node (lf 11056284949046314) (lf 12530062748716) (lf 11056284949046314) (lf 11056284949046314)) (node (lf 42523) (lf 6202088480577544) (lf 42523) (lf 42523))) (node (node (lf 4758337232222555140) (lf 207155) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 31050256007) (lf 6345027140737048) (lf 31050256007) (lf 31050256007)) (node (lf 28642218693) (lf 26890768436) (lf 28642218693) (lf 28642218693)) (node (lf 124647) (lf 12116139991054) (lf 124647) (lf 124647))) (node (node (lf 21378702983) (lf 215393) (lf 21378702983) (lf 21378702983)) (node (lf 8468586027) (lf 14591904996380) (lf 8468586027) (lf 8468586027)) (node (lf 31863445189) (lf 53516352) (lf 31863445189) (lf 31863445189)) (node (lf 62773995) (lf 46219312) (lf 62773995) (lf 62773995))) (node (node (lf 76309) (lf 42810398) (lf 76309) (lf 76309)) (node (lf 46487696) (lf 8738527338591262) (lf 46487696) (lf 46487696)) (node (lf 43603) (lf 55382024) (lf 43603) (lf 43603)) (node (lf 17075373451444) (lf 25548061746) (lf 17075373451444) (lf 17075373451444)))) (node (node (node (lf 3412485) (lf 215313) (lf 3412485) (lf 3412485)) (node (lf 5155429569463331854) (lf 8738113142679568) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740697655) (lf 6556686083450926) (lf 8740697655) (lf 8740697655)) (node (lf 128667) (lf 22047377416) (lf 128667) (lf 128667))) (node (node (lf 37558923) (lf 211265) (lf 37558923) (lf 37558923)) (node (lf 87595) (lf 13764315349016) (lf 87595) (lf 87595)) (node (lf 60658375) (lf 12806282834998) (lf 60658375) (lf 60658375)) (node (lf 28625445) (lf 31712663566) (lf 28625445) (lf 28625445))) (node (node (lf 2285640201) (lf 197999) (lf 2285640201) (lf 2285640201)) (node (lf 14914706983) (lf 27669331996) (lf 14914706983) (lf 14914706983)) (node (lf 14919441995) (lf 63552) (lf 14919441995) (lf 14919441995)) (node (lf 12815647311435820) (lf 16799269709932) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 14592728181394) (lf 51210292) (lf 14592728181394) (lf 14592728181394)) (node (lf 8527424342803602) (lf 14589768017950) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 45651) (lf 28363014180) (lf 45651) (lf 45651)) (node (lf 31779433) (lf 31193092176) (lf 31779433) (lf 31779433)))) (node (node (node (lf 51714693) (lf 220445) (lf 51714693) (lf 51714693)) (node (lf 30241272465) (lf 27418204176) (lf 30241272465) (lf 30241272465)) (node (lf 17062194735) (lf 8949635720180782) (lf 17062194735) (lf 17062194735)) (node (lf 49759) (lf 11014211902476) (lf 49759) (lf 49759))) (node (node (lf 6047408653) (lf 221513) (lf 6047408653) (lf 6047408653)) (node (lf 8245123388097674) (lf 15413596438552) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 28104298121) (lf 14592989243446) (lf 28104298121) (lf 28104298121)) (node (lf 29151847) (lf 6907564244618260) (lf 29151847) (lf 29151847))) (node (node (lf 23794622093) (lf 213919) (lf 23794622093) (lf 23794622093)) (node (lf 25681548943) (lf 58769436) (lf 25681548943) (lf 25681548943)) (node (lf 32132402831) (lf 15420575760460) (lf 32132402831) (lf 32132402831)) (node (lf 34288291503) (lf 31986867236) (lf 34288291503) (lf 34288291503))) (node (node (lf 41758355) (lf 99904) (lf 41758355) (lf 41758355)) (node (lf 64318101) (lf 24460160040) (lf 64318101) (lf 64318101)) (node (lf 108183) (lf 58542116) (lf 108183) (lf 108183)) (lf 65918651))) (node (node (node (lf 52240007) (lf 204071) (lf 52240007) (lf 52240007)) (node (lf 5263726380768838660) (lf 15413589063704) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17480431525022) (lf 45676590) (lf 17480431525022) (lf 17480431525022)) (node (lf 15491735330976) (lf 6204150601765900) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 14038137640068) (lf 217429) (lf 14038137640068) (lf 14038137640068)) (node (lf 31856089771) (lf 21238922268) (lf 31856089771) (lf 31856089771)) (node (lf 54368971) (lf 14043770296378) (lf 54368971) (lf 54368971)) (node (lf 12674634408839208) (lf 13491071125540) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 28097979017) (lf 26213891100) (lf 28097979017) (lf 28097979017)) (node (lf 8737021481) (lf 6556683935967262) (lf 8737021481) (lf 8737021481)) (node (lf 11827525788405776) (lf 55638100) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 16808995381) (lf 8315629286219818) (lf 16808995381) (lf 16808995381))) (node (node (lf 40185481) (lf 65111672) (lf 40185481) (lf 40185481)) (node (lf 64843431) (lf 28486707240) (lf 64843431) (lf 64843431)) (node (lf 31765017) (lf 55412804) (lf 31765017) (lf 31765017)) (lf 8989227831901374)))) (node (node (node (node (lf 99973) (lf 209815) (lf 99973) (lf 99973)) (node (lf 49100427) (lf 21244165136) (lf 49100427) (lf 49100427)) (node (lf 25684698779) (lf 8949635451745324) (lf 25684698779) (lf 25684698779)) (node (lf 6237280849675981850) (lf 19094576136) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 27017945737) (lf 214325) (lf 27017945737) (lf 27017945737)) (node (lf 15829951136902) (lf 23393754136) (lf 15829951136902) (lf 15829951136902)) (node (lf 30788651653) (lf 30112006196) (lf 30788651653) (lf 30788651653)) (node (lf 120515) (lf 16789064443918) (lf 120515) (lf 120515))) (node (node (lf 27824824975) (lf 221537) (lf 27824824975) (lf 27824824975)) (node (lf 6589009423) (lf 17478134029340) (lf 6589009423) (lf 6589009423)) (node (lf 31867642573) (lf 15420836846656) (lf 31867642573) (lf 31867642573)) (node (lf 65920747) (lf 54607952) (lf 65920747) (lf 65920747))) (node (node (lf 11422415381) (lf 26213939230) (lf 11422415381) (lf 11422415381)) (node (lf 5514450355327091730) (lf 14177439088670) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 108179) (lf 28361955340) (lf 108179) (lf 108179)) (node (lf 33353271) (lf 32795846706) (lf 33353271) (lf 33353271)))) (node (node (node (lf 5511685) (lf 205077) (lf 5511685) (lf 5511685)) (node (lf 25677872791) (lf 24465402896) (lf 25677872791) (lf 25677872791)) (node (lf 8740695599) (lf 6556823522405422) (lf 8740695599) (lf 8740695599)) (node (lf 25475661) (lf 8174200038640648) (lf 25475661) (lf 25475661))) (node (node (lf 40705675) (lf 219457) (lf 40705675) (lf 40705675)) (node (lf 5372023466279846922) (lf 20433633304) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8106588688450694) (lf 14180660314166) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62247653) (lf 11291507836948) (lf 62247653) (lf 62247653))) (node (node (lf 10876100105) (lf 199029) (lf 10876100105) (lf 10876100105)) (node (lf 23802500775) (lf 34124365852) (lf 23802500775) (lf 23802500775)) (node (lf 6020685853485732934) (lf 27432884296) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 31871060140) (lf 6204153822991396) (lf 31871060140) (lf 31871060140))) (node (node (lf 77335) (lf 47793718) (lf 77335) (lf 77335)) (node (lf 15717393941) (lf 33327476766) (lf 15717393941) (lf 15717393941)) (node (lf 42567) (lf 82003) (lf 42567) (lf 42567)) (node (lf 65399529) (lf 32810002536) (lf 65399529) (lf 65399529)))) (node (node (node (lf 6907426824589445) (lf 217375) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 30107054224) (lf 8740312165951504) (lf 30107054224) (lf 30107054224)) (node (lf 25684700831) (lf 45645870) (lf 25684700831) (lf 25684700831)) (node (lf 115423) (lf 19900934156) (lf 115423) (lf 115423))) (node (node (lf 10346576397) (lf 216397) (lf 10346576397) (lf 10346576397)) (node (lf 6588487205) (lf 17062863892504) (lf 6588487205) (lf 6588487205)) (node (lf 31329718981) (lf 33333768246) (lf 31329718981) (lf 31329718981)) (node (lf 64869095) (lf 23929578516) (lf 64869095) (lf 64869095))) (node (node (lf 28089589385) (lf 211867) (lf 28089589385) (lf 28089589385)) (node (lf 32128196263) (lf 66649116) (lf 32128196263) (lf 32128196263)) (node (lf 8389164252630158) (lf 17069843214412) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16455422287022) (lf 23665860646) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 48049799) (lf 53560908) (lf 48049799) (lf 48049799)) (node (lf 8470160935) (lf 24997033000) (lf 8470160935) (lf 8470160935)) (node (lf 102039) (lf 55397414) (lf 102039) (lf 102039)) (lf 13378667733375068))) (node (node (node (lf 70153) (lf 203051) (lf 70153) (lf 70153)) (node (lf 12392634598532) (lf 10878095211544) (lf 12392634598532) (lf 12392634598532)) (node (lf 42966744112) (lf 24474840116) (lf 42966744112) (lf 42966744112)) (node (lf 54887) (lf 7330462833860620) (lf 54887) (lf 54887))) (node (node (lf 73231) (lf 214359) (lf 73231) (lf 73231)) (node (lf 23801973389) (lf 28476198940) (lf 23801973389) (lf 23801973389)) (node (lf 8247326714725514) (lf 8740317803096122) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33481411273) (lf 12116950016038) (lf 33481411273) (lf 33481411273))) (node (node (lf 7330463521249416) (lf 28505319452) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 6588486161) (lf 8738115021727774) (lf 6588486161) (lf 6588486161)) (node (lf 30253883081) (lf 58783840) (lf 30253883081) (lf 30253883081)) (node (lf 6705586425683814452) (lf 27961892906) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 56963733) (lf 66649155) (lf 56963733) (lf 56963733)) (node (lf 48065177) (lf 65073192) (lf 48065177) (lf 48065177)) (node (lf 56994457) (lf 60931688) (lf 56994457) (lf 56994457)) (lf 33354337)))) (node (node (node (node (lf 99975) (lf 206089) (lf 99975) (lf 99975)) (node (lf 19528687039508) (lf 17061789061136) (lf 19528687039508) (lf 19528687039508)) (node (lf 33737762475) (lf 27425544236) (lf 33737762475) (lf 33737762475)) (node (lf 128733) (lf 11428943645704) (lf 128733) (lf 128733))) (node (node (lf 13764332424324) (lf 213303) (lf 13764332424324) (lf 13764332424324)) (node (lf 14103629349) (lf 7471614250740760) (lf 14103629349) (lf 14103629349)) (node (lf 7473132551373956) (lf 47249460) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 8530729332999330) (lf 6696457205206030) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 27829026447) (lf 201065) (lf 27829026447) (lf 27829026447)) (node (lf 14911036943) (lf 24460160028) (lf 14911036943) (lf 14911036943)) (node (lf 31867640461) (lf 15421642156096) (lf 31867640461) (lf 31867640461)) (node (lf 61707947) (lf 64045172) (lf 61707947) (lf 61707947))) (node (node (lf 24333593235) (lf 30107549736) (lf 24333593235) (lf 24333593235)) (node (lf 25146254995) (lf 21238939678) (lf 25146254995) (lf 25146254995)) (node (lf 6128138514200037396) (lf 55385102) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65400551) (lf 31725246526) (lf 65400551) (lf 65400551)))) (node (node (node (lf 18098693) (lf 214297) (lf 18098693) (lf 18098693)) (node (lf 7821947101064334) (lf 12801182561296) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17062723119) (lf 12530331184174) (lf 17062723119) (lf 17062723119)) (node (lf 24422941) (lf 23926432776) (lf 24422941) (lf 24422941))) (node (node (lf 53302923) (lf 202053) (lf 53302923) (lf 53302923)) (node (lf 23533541003) (lf 14039206893592) (lf 23533541003) (lf 23533541003)) (node (lf 14112033289) (lf 17479207780406) (lf 14112033289) (lf 14112033289)) (node (lf 64346853) (lf 13078214245396) (lf 64346853) (lf 64346853))) (node (node (lf 10884489741) (lf 209269) (lf 10884489741) (lf 10884489741)) (node (lf 23802498703) (lf 17481623703580) (lf 23802498703) (lf 23802498703)) (node (lf 6020685853350202382) (lf 15420038889544) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 122479) (lf 8174890991509540) (lf 122479) (lf 122479))) (node (node (lf 8138259) (lf 48842298) (lf 8138259) (lf 8138259)) (node (lf 21181182003220) (lf 17475986585630) (lf 21181182003220) (lf 21181182003220)) (node (lf 60951) (lf 29980442686) (lf 60951) (lf 60951)) (lf 128635))) (node (node (node (lf 10231303) (lf 199973) (lf 10231303) (lf 10231303)) (node (lf 26147) (lf 37812240) (lf 26147) (lf 26147)) (node (lf 34275686047) (lf 14179598638126) (lf 34275686047) (lf 34275686047)) (node (lf 115297) (lf 12116139466764) (lf 115297) (lf 115297))) (node (node (lf 23257750155) (lf 215375) (lf 23257750155) (lf 23257750155)) (node (lf 14641550885) (lf 12803044293660) (lf 14641550885) (lf 14641550885)) (node (lf 31327621769) (lf 17479207811126) (lf 31327621769) (lf 31327621769)) (node (lf 62770887) (lf 31177363476) (lf 62770887) (lf 62770887))) (node (node (lf 21647137417) (lf 13421544225816) (lf 21647137417) (lf 21647137417)) (node (lf 8386960926004390) (lf 21238927390) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 13040393805) (lf 30118821966) (lf 13040393805) (lf 13040393805)) (node (lf 30729779) (lf 25544916006) (lf 30729779) (lf 30729779))) (node (node (lf 9857674860046344) (lf 55658068) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 10915272581729302) (lf 32808) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 25473621) (lf 55402544) (lf 25473621) (lf 25473621)) (lf 6885977045520137278))) (node (node (node (lf 9808646663) (lf 216367) (lf 9808646663) (lf 9808646663)) (node (lf 8034429470852228) (lf 8736602387921944) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 102083) (lf 25011713076) (lf 102083) (lf 102083)) (node (lf 58947) (lf 27954028556) (lf 58947) (lf 58947))) (node (node (lf 10611335695) (lf 212315) (lf 10611335695) (lf 10611335695)) (node (lf 12117892221068) (lf 11980286482460) (lf 12117892221068) (lf 12117892221068)) (node (lf 10891856397) (lf 33334816826) (lf 10891856397) (lf 10891856397)) (node (lf 17073763371208) (lf 16240118650918) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 6040083) (lf 51181596) (lf 6040083) (lf 6040083)) (node (lf 10699422554935312) (lf 24469072926) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 28105347729) (lf 34156379256) (lf 28105347729) (lf 28105347729)) (node (lf 33484557013) (lf 23936918576) (lf 33484557013) (lf 33484557013))) (node (node (lf 56963721) (lf 10464695169040) (lf 56963721) (lf 56963721)) (node (lf 47802520) (lf 34124396584) (lf 47802520) (lf 47802520)) (node (lf 65385161) (lf 64071284) (lf 65385161) (lf 65385161)) (lf 32830017)))) (node (node (node (node (lf 83603) (lf 206095) (lf 83603) (lf 83603)) (node (lf 10069194215795726) (lf 23391656976) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17205419660442) (lf 30109909036) (lf 17205419660442) (lf 17205419660442)) (node (lf 128723) (lf 16239307053064) (lf 128723) (lf 128723))) (node (node (lf 3938827) (lf 215355) (lf 3938827) (lf 3938827)) (node (lf 6587435529) (lf 7894101596861464) (lf 6587435529) (lf 6587435529)) (node (lf 101959) (lf 7190418176373814) (lf 101959) (lf 101959)) (node (lf 27576901) (lf 23928005646) (lf 27576901) (lf 27576901))) (node (node (lf 7259959083474570) (lf 200045) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 8468059663) (lf 48788508) (lf 8468059663) (lf 8468059663)) (node (lf 8318658068976780) (lf 58769472) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 16805841485) (lf 16381584137284) (lf 16805841485) (lf 16805841485))) (node (node (lf 28628560517) (lf 14591905007150) (lf 28628560517) (lf 28628560517)) (node (lf 6556824359486610) (lf 27421874206) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 7755433910044820) (lf 28361959444) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 66973367) (lf 31189946436) (lf 66973367) (lf 66973367)))) (node (node (node (lf 43324037) (lf 212253) (lf 43324037) (lf 43324037)) (node (lf 7824008685366414) (lf 37781520) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062196791) (lf 7894104549651502) (lf 17062196791) (lf 17062196791)) (node (lf 59095765) (lf 31174217736) (lf 59095765) (lf 59095765))) (node (node (lf 6047406603) (lf 211273) (lf 6047406603) (lf 6047406603)) (node (lf 25144678027) (lf 8740313239693336) (lf 25144678027) (lf 25144678027)) (node (lf 5912387943877872648) (lf 27696602166) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64342693) (lf 16376749153300) (lf 64342693) (lf 64342693))) (node (node (lf 9575653213215752) (lf 199555) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 32124526223) (lf 14596199980060) (lf 32124526223) (lf 32124526223)) (node (lf 32132931215) (lf 17069306343496) (lf 32132931215) (lf 32132931215)) (node (lf 12886153763527726) (lf 26349701156) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 40185491) (lf 28505319488) (lf 40185491) (lf 40185491)) (node (lf 24340417173) (lf 23386414120) (lf 24340417173) (lf 24340417173)) (node (lf 126681) (lf 32804520052) (lf 126681) (lf 126681)) (lf 66975475))) (node (node (node (lf 43848327) (lf 208165) (lf 43848327) (lf 43848327)) (node (lf 91811) (lf 10878086297624) (lf 91811) (lf 91811)) (node (lf 34275679903) (lf 8741140826210350) (lf 34275679903) (lf 34275679903)) (node (lf 15491736383696) (lf 6203738284902412) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 27552717445) (lf 203089) (lf 27552717445) (lf 27552717445)) (node (lf 14642600461) (lf 14589757504540) (lf 14642600461) (lf 14642600461)) (node (lf 8177644761352328) (lf 7895068232945722) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8671741968485542) (lf 11429486808100) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 28093784717) (lf 21917368344) (lf 28093784717) (lf 28093784717)) (node (lf 8386960790473870) (lf 6556271619103774) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 13040393745) (lf 30120394836) (lf 13040393745) (lf 13040393745)) (node (lf 65922739) (lf 31718955046) (lf 65922739) (lf 65922739))) (node (node (lf 20574972553) (lf 58803808) (lf 20574972553) (lf 20574972553)) (node (lf 50163367) (lf 53516328) (lf 50163367) (lf 50163367)) (node (lf 25473609) (lf 16385212210224) (lf 25473609) (lf 25473609)) (lf 17557085609182))) (node (node (node (lf 9804456457) (lf 197939) (lf 9804456457) (lf 9804456457)) (node (lf 5299825684777029154) (lf 15413589069848) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 10353936901) (lf 15417347178548) (lf 10353936901) (lf 10353936901)) (node (lf 124645) (lf 32785885196) (lf 124645) (lf 124645))) (node (node (lf 4865508142411944966) (lf 221531) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 16241060825228) (lf 45111324) (lf 16241060825228) (lf 16241060825228)) (node (lf 5984022775292528652) (lf 17479744682042) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 28628523) (lf 13491876431914) (lf 28628523) (lf 28628523))) (node (node (lf 47000211) (lf 21918941214) (lf 47000211) (lf 47000211)) (node (lf 23802239120) (lf 12803045880862) (lf 23802239120) (lf 23802239120)) (node (lf 15421268400272) (lf 15346490689544) (lf 15421268400272) (lf 15421268400272)) (node (lf 17075377129684) (lf 31184703536) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 7616019) (lf 10877012555792) (lf 7616019) (lf 7616019)) (node (lf 65104024) (lf 7471479496140844) (lf 65104024) (lf 65104024)) (node (lf 47691) (lf 16385215880254) (lf 47691) (lf 47691)) (lf 199939))))) (node (node (node (node (node (lf 71301) (lf 206083) (lf 71301) (lf 71301)) (node (lf 41760395) (lf 17474107488272) (lf 41760395) (lf 41760395)) (node (lf 11056284949046298) (lf 7049679344792620) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 63051) (lf 18826139656) (lf 63051) (lf 63051))) (node (node (lf 20573393543) (lf 208179) (lf 20573393543) (lf 20573393543)) (node (lf 12530342511750) (lf 6556133374842904) (lf 12530342511750) (lf 12530342511750)) (node (lf 30789702341) (lf 27427641396) (lf 30789702341) (lf 30789702341)) (node (lf 118467) (lf 42015758) (lf 118467) (lf 118467))) (node (node (lf 23526186631) (lf 217441) (lf 23526186631) (lf 23526186631)) (node (lf 6589011471) (lf 15416541862940) (lf 6589011471) (lf 6589011471)) (node (lf 31863445133) (lf 27412961344) (lf 31863445133) (lf 31863445133)) (node (lf 65919723) (lf 46743602) (lf 65919723) (lf 65919723))) (node (node (lf 7121154581) (lf 41453086) (lf 7121154581) (lf 7121154581)) (node (lf 91699) (lf 12803061609502) (lf 91699) (lf 91699)) (node (lf 109267) (lf 35700232) (lf 109267) (lf 109267)) (node (lf 126583) (lf 31185227826) (lf 126583) (lf 126583)))) (node (node (node (lf 5509637) (lf 216337) (lf 5509637) (lf 5509637)) (node (lf 21650814607) (lf 12388865697808) (lf 21650814607) (lf 21650814607)) (node (lf 8740697647) (lf 7893692232788014) (lf 8740697647) (lf 8740697647)) (node (lf 8811378329097370) (lf 8174062599686152) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 40704651) (lf 213313) (lf 40704651) (lf 40704651)) (node (lf 7931189803) (lf 14176633782296) (lf 7931189803) (lf 7931189803)) (node (lf 52792967) (lf 8949636793922614) (lf 52792967) (lf 52792967)) (node (lf 30722629) (lf 31981100046) (lf 30722629) (lf 30722629))) (node (node (lf 6581132813) (lf 205711) (lf 6581132813) (lf 6581132813)) (node (lf 14910508559) (lf 28476211228) (lf 14910508559) (lf 14910508559)) (node (lf 10892383759) (lf 66649152) (lf 10892383759) (lf 10892383759)) (node (lf 31871310509) (lf 6203878945082404) (lf 31871310509) (lf 31871310509))) (node (node (lf 7471476828873860) (lf 26219706420) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 92725) (lf 30106239006) (lf 92725) (lf 92725)) (node (lf 45639) (lf 29973626916) (lf 45639) (lf 45639)) (node (lf 13237654830239832) (lf 31729965136) (lf 13237654830239832) (lf 13237654830239832)))) (node (node (node (lf 43330181) (lf 210207) (lf 43330181) (lf 43330181)) (node (lf 21650550928) (lf 27686640656) (lf 21650550928) (lf 21650550928)) (node (lf 17062194719) (lf 13767268139054) (lf 17062194719) (lf 17062194719)) (node (lf 48719) (lf 6202226456402956) (lf 48719) (lf 48719))) (node (node (lf 10342375949) (lf 211277) (lf 10342375949) (lf 10342375949)) (node (lf 8245948021818506) (lf 33325903896) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 31325523593) (lf 30112530486) (lf 31325523593) (lf 31325523593)) (node (lf 27577895) (lf 22855832596) (lf 27577895) (lf 27577895))) (node (node (lf 28089589389) (lf 215421) (lf 28089589389) (lf 28089589389)) (node (lf 32128196267) (lf 17072526508060) (lf 32128196267) (lf 32128196267)) (node (lf 8389164252632262) (lf 33339535436) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288279215) (lf 32792176676) (lf 34288279215) (lf 34288279215))) (node (node (lf 48049811) (lf 42793024) (lf 48049811) (lf 48049811)) (node (lf 32930876053) (lf 15418152481832) (lf 32930876053) (lf 32930876053)) (node (lf 114375) (lf 15971281588260) (lf 114375) (lf 114375)) (lf 32831085))) (node (node (node (lf 43855495) (lf 207143) (lf 43855495) (lf 43855495)) (node (lf 5263726381305709572) (lf 39860248) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17480430476446) (lf 34136980526) (lf 17480430476446) (lf 17480430476446)) (node (lf 52837) (lf 22853735436) (lf 52837) (lf 52837))) (node (node (lf 14041896524426) (lf 218453) (lf 14041896524426) (lf 14041896524426)) (node (lf 23264578189) (lf 16797724) (lf 23264578189) (lf 23264578189)) (node (lf 61709003) (lf 27697650746) (lf 61709003) (lf 61709003)) (node (lf 12674634408824872) (lf 15964972306468) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 28097987217) (lf 42762268) (lf 28097987217) (lf 28097987217)) (node (lf 6589010449) (lf 12390729017374) (lf 6589010449) (lf 6589010449)) (node (lf 28105874121) (lf 34146942036) (lf 28105874121) (lf 28105874121)) (node (lf 16271059509) (lf 23935345706) (lf 16271059509) (lf 16271059509))) (node (node (lf 21649238665) (lf 83580) (lf 21649238665) (lf 21649238665)) (node (lf 25683644055) (lf 58769448) (lf 25683644055) (lf 25683644055)) (node (lf 59093717) (lf 55418960) (lf 59093717) (lf 59093717)) (lf 33356409)))) (node (node (node (node (lf 71303) (lf 220075) (lf 71303) (lf 71303)) (node (lf 3899402765) (lf 10877037198352) (lf 3899402765) (lf 3899402765)) (node (lf 25684694683) (lf 45121580) (lf 25684694683) (lf 25684694683)) (node (lf 114397) (lf 11015016163336) (lf 114397) (lf 114397))) (node (node (lf 10464723799172) (lf 219445) (lf 10464723799172) (lf 10464723799172)) (node (lf 8104935922943110) (lf 11977622576152) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 30791801541) (lf 8741141631516724) (lf 30791801541) (lf 30791801541)) (node (lf 120483) (lf 22048950286) (lf 120483) (lf 120483))) (node (node (lf 27829019279) (lf 202083) (lf 27829019279) (lf 27829019279)) (node (lf 14911036967) (lf 47212572) (lf 14911036967) (lf 14911036967)) (node (lf 31864494733) (lf 54041664) (lf 31864494733) (lf 31864494733)) (node (lf 62772939) (lf 60899432) (lf 62772939) (lf 62772939))) (node (node (lf 4974931403244577796) (lf 17480961031198) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 5516420680164066322) (lf 15414394388510) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 109141) (lf 55384076) (lf 109141) (lf 109141)) (node (lf 31247927) (lf 26356516926) (lf 31247927) (lf 31247927)))) (node (node (node (lf 9705989) (lf 206101) (lf 9705989) (lf 9705989)) (node (lf 25677872783) (lf 12526304652304) (lf 25677872783) (lf 25677872783)) (node (lf 8740695583) (lf 7893829671742510) (lf 8740695583) (lf 8740695583)) (node (lf 25475613) (lf 22852686856) (lf 25475613) (lf 25475613))) (node (node (lf 44899979) (lf 222127) (lf 44899979) (lf 44899979)) (node (lf 5372024290913567754) (lf 17475181248536) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 102985) (lf 14592978747446) (lf 102985) (lf 102985)) (node (lf 64344805) (lf 11428946791444) (lf 64344805) (lf 64344805))) (node (node (lf 10884489743) (lf 202101) (lf 10884489743) (lf 10884489743)) (node (lf 25682075307) (lf 14183076237340) (lf 25682075307) (lf 25682075307)) (node (lf 6020121941324106766) (lf 14045649344584) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16317982808236) (lf 22860026916) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 8139287) (lf 47744566) (lf 8139287) (lf 8139287)) (node (lf 15717386773) (lf 41482270) (lf 15717386773) (lf 15717386773)) (node (lf 42519) (lf 108192) (lf 42519) (lf 42519)) (node (lf 65399513) (lf 32005741676) (lf 65399513) (lf 65399513)))) (node (node (node (lf 69127) (lf 218399) (lf 69127) (lf 69127)) (node (lf 18979) (lf 30102568976) (lf 18979) (lf 18979)) (node (lf 34275686071) (lf 17065815605294) (lf 34275686071) (lf 34275686071)) (node (lf 114383) (lf 11291505739788) (lf 114383) (lf 114383))) (node (node (lf 4829408839209325572) (lf 218445) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 6588487181) (lf 17475181279256) (lf 6588487181) (lf 6588487181)) (node (lf 31325522569) (lf 47773750) (lf 31325522569) (lf 31325522569)) (node (lf 61198023) (lf 25540197396) (lf 61198023) (lf 61198023))) (node (node (lf 23798817423) (lf 21915271184) (lf 23798817423) (lf 23798817423)) (node (lf 32123997839) (lf 33318563868) (lf 32123997839) (lf 32123997839)) (node (lf 8389164117101710) (lf 8953900354302028) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17486886575278) (lf 6697147621204006) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 6414433838244998) (lf 27431598156) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 10911423350197270) (lf 17479744648232) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 126615) (lf 58543142) (lf 126615) (lf 126615)) (lf 130687))) (node (node (node (lf 3359904263) (lf 204075) (lf 3359904263) (lf 3359904263)) (node (lf 15692245060258) (lf 7469964983286808) (lf 15692245060258) (lf 15692245060258)) (node (lf 35395) (lf 8738255413472308) (lf 35395) (lf 35395)) (node (lf 58983) (lf 8315625259687948) (lf 58983) (lf 58983))) (node (node (lf 4165213703) (lf 217431) (lf 4165213703) (lf 4165213703)) (node (lf 31856089765) (lf 30089957404) (lf 31856089765) (lf 31856089765)) (node (lf 105037) (lf 30113579066) (lf 105037) (lf 105037)) (node (lf 17073763371208) (lf 43597862) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 7330465535302796) (lf 83484) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 8737020433) (lf 12390744746014) (lf 8737020433) (lf 8737020433)) (node (lf 28105872017) (lf 34150087776) (lf 28105872017) (lf 28105872017)) (node (lf 6705727163172169780) (lf 31183130666) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 42283657) (lf 66684542) (lf 42283657) (lf 42283657)) (node (lf 65367733) (lf 63528) (lf 65367733) (lf 65367733)) (node (lf 59093705) (lf 61974124) (lf 59093705) (lf 59093705)) (lf 33354305)))) (node (node (node (node (lf 75403) (lf 203021) (lf 75403) (lf 75403)) (node (lf 19528687039500) (lf 19359879184) (lf 19528687039500) (lf 19528687039500)) (node (lf 13081846043802) (lf 27693980716) (lf 13081846043802) (lf 13081846043802)) (node (lf 113307) (lf 12116138418184) (lf 113307) (lf 113307))) (node (node (lf 13764334260870) (lf 214327) (lf 13764334260870) (lf 13764334260870)) (node (lf 6587436553) (lf 7893826718952472) (lf 6587436553) (lf 6587436553)) (node (lf 8036082504795268) (lf 34138553396) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 117349) (lf 22854259726) (lf 117349) (lf 117349))) (node (node (lf 6132957785691270) (lf 207209) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8468059687) (lf 14181197181980) (lf 8468059687) (lf 8468059687)) (node (lf 8318658068976836) (lf 55617600) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 8812479994762410) (lf 16243339876414) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 28628560531) (lf 30115938344) (lf 28628560531) (lf 28628560531)) (node (lf 32664021683) (lf 17475986554910) (lf 32664021683) (lf 32664021683)) (node (lf 6128983214411523092) (lf 58530830) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65400503) (lf 31993683006) (lf 65400503) (lf 65400503)))) (node (node (node (lf 18106885) (lf 217369) (lf 18106885) (lf 18106885)) (node (lf 7824008820896918) (lf 8949631693648912) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 17062723103) (lf 8949360842271790) (lf 17062723103) (lf 17062723103)) (node (lf 32815693) (lf 25537051656) (lf 32815693) (lf 32815693))) (node (node (lf 7118946179815563) (lf 204101) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 25144153739) (lf 27688737816) (lf 25144153739) (lf 25144153739)) (node (lf 14114132489) (lf 26891292726) (lf 14114132489) (lf 14114132489)) (node (lf 62245573) (lf 13490531108884) (lf 62245573) (lf 62245573))) (node (node (lf 10884489737) (lf 203659) (lf 10884489737) (lf 10884489737)) (node (lf 32124526247) (lf 14183613110300) (lf 32124526247) (lf 32124526247)) (node (lf 32132931275) (lf 33338486856) (lf 32132931275) (lf 32132931275)) (node (lf 17074789935) (lf 8315628480913444) (lf 17074789935) (lf 17074789935))) (node (node (lf 8138247) (lf 51213370) (lf 8138247) (lf 8138247)) (node (lf 47539877) (lf 45111336) (lf 47539877) (lf 47539877)) (node (lf 6165082517612825622) (lf 28371402820) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 33356411))) (node (node (node (lf 4722237929827078151) (lf 202021) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 84643) (lf 34129116176) (lf 84643) (lf 84643)) (node (lf 25683648159) (lf 28499814446) (lf 25683648159) (lf 25683648159)) (node (lf 12391577405141072) (lf 42014732) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 27552717451) (lf 216399) (lf 27552717451) (lf 27552717451)) (node (lf 14641550861) (lf 13765120637980) (lf 14641550861) (lf 14641550861)) (node (lf 31329718921) (lf 14181197185082) (lf 31329718921) (lf 31329718921)) (node (lf 62770855) (lf 31714236436) (lf 62770855) (lf 62770855))) (node (node (lf 23794621065) (lf 11977607633944) (lf 23794621065) (lf 23794621065)) (node (lf 8385998717799566) (lf 23126890526) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 10892384785) (lf 33340059726) (lf 10892384785) (lf 10892384785)) (node (lf 64875251) (lf 26350225446) (lf 64875251) (lf 64875251))) (node (node (lf 19253271211028) (lf 55674452) (lf 19253271211028) (lf 19253271211028)) (node (lf 50163379) (lf 33317486632) (lf 50163379) (lf 50163379)) (node (lf 23374409) (lf 58548272) (lf 23374409) (lf 23374409)) (lf 34291445439))) (node (node (node (lf 3359904261) (lf 198961) (lf 3359904261) (lf 3359904261)) (node (lf 85543) (lf 10878110940184) (lf 85543) (lf 85543)) (node (lf 104131) (lf 8949636525487156) (lf 104131) (lf 104131)) (node (lf 6381115388755739682) (lf 31175266316) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 10615529999) (lf 215387) (lf 10615529999) (lf 10615529999)) (node (lf 16241464267940) (lf 12392604915740) (lf 16241464267940) (lf 16241464267940)) (node (lf 14651005453) (lf 48822330) (lf 14651005453) (lf 14651005453)) (node (lf 33347194056) (lf 16377557605414) (lf 33347194056) (lf 33347194056))) (node (node (lf 13380115) (lf 34134096924) (lf 13380115) (lf 13380115)) (node (lf 10700453750265872) (lf 8738252460682270) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 30253882001) (lf 66649212) (lf 30253882001) (lf 30253882001)) (node (lf 33484556981) (lf 25547537456) (lf 33484556981) (lf 33484556981))) (node (node (lf 7610840062175368) (lf 10464704606224) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 65105076) (lf 23398997036) (lf 65105076) (lf 65105076)) (node (lf 56988313) (lf 14526166108222) (lf 56988313) (lf 56988313)) (lf 32817729)))) (node (node (node (node (lf 99987) (lf 208143) (lf 99987) (lf 99987)) (node (lf 10069198377858070) (lf 8737700825816080) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17205014647962) (lf 33331146796) (lf 17205014647962) (lf 17205014647962)) (node (lf 108187) (lf 16789062871048) (lf 108187) (lf 108187))) (node (node (lf 11278859) (lf 219451) (lf 11278859) (lf 11278859)) (node (lf 14105727525) (lf 25004373016) (lf 14105727525) (lf 14105727525)) (node (lf 20746823) (lf 7471893155181622) (lf 20746823) (lf 20746823)) (node (lf 27576869) (lf 25538624526) (lf 27576869) (lf 27576869))) (node (node (lf 7259959083474566) (lf 203117) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 14914706987) (lf 17067426214940) (lf 14914706987) (lf 14914706987)) (node (lf 8318657665534092) (lf 17072526508096) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 16805829165) (lf 16793901000772) (lf 16805829165) (lf 16805829165))) (node (node (lf 28635902613) (lf 51207214) (lf 28635902613) (lf 28635902613)) (node (lf 8527424343074466) (lf 27690310686) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 8600134121530516) (lf 29972572180) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64868023) (lf 31726819396) (lf 64868023) (lf 64868023)))) (node (node (node (lf 51712645) (lf 215325) (lf 51712645) (lf 51712645)) (node (lf 21650813585) (lf 17061789073424) (lf 21650813585) (lf 21650813585)) (node (lf 8471207455) (lf 25010140206) (lf 8471207455) (lf 8471207455)) (node (lf 59095757) (lf 31711090696) (lf 59095757) (lf 59095757))) (node (node (lf 10342373899) (lf 213321) (lf 10342373899) (lf 10342373899)) (node (lf 31590276779) (lf 14588962711576) (lf 31590276779) (lf 31590276779)) (node (lf 28104298181) (lf 14180672379958) (lf 28104298181) (lf 28104298181)) (node (lf 60132005) (lf 16789066016788) (lf 60132005) (lf 60132005))) (node (node (lf 9575653213214728) (lf 201607) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 25681548967) (lf 54041628) (lf 25681548967) (lf 25681548967)) (node (lf 32132404935) (lf 17481623730248) (lf 32132404935) (lf 32132404935)) (node (lf 34288293583) (lf 27960320036) (lf 34288293583) (lf 34288293583))) (node (node (lf 41759383) (lf 30107549760) (lf 41759383) (lf 41759383)) (node (lf 32930883237) (lf 47212584) (lf 32930883237) (lf 32930883237)) (node (lf 111255) (lf 32807665780) (lf 111255) (lf 111255)) (lf 66975467))) (node (node (node (lf 52236935) (lf 197927) (lf 52236935) (lf 52236935)) (node (lf 84517) (lf 20411594776) (lf 84517) (lf 84517)) (node (lf 13150432353438) (lf 15416549228590) (lf 13150432353438) (lf 13150432353438)) (node (lf 7931769028452512) (lf 22048425996) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 27560059533) (lf 211285) (lf 27560059533) (lf 27560059533)) (node (lf 14641547789) (lf 15414394371100) (lf 14641547789) (lf 14641547789)) (node (lf 8177645701663880) (lf 26892341306) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 119401) (lf 11704364717092) (lf 119401) (lf 119401))) (node (node (lf 28097979021) (lf 42807320) (lf 28097979021) (lf 28097979021)) (node (lf 90673) (lf 11978412153886) (lf 90673) (lf 90673)) (node (lf 10891858449) (lf 8741145926484052) (lf 10891858449) (lf 10891858449)) (node (lf 8813030826419378) (lf 31987391526) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 40185493) (lf 58820192) (lf 40185493) (lf 40185493)) (node (lf 50163351) (lf 27412961320) (lf 50163351) (lf 50163351)) (node (lf 25473561) (lf 55403570) (lf 25473561) (lf 25473561)) (lf 17557085600958))) (node (node (node (lf 9808650761) (lf 199987) (lf 9808650761) (lf 9808650761)) (node (lf 5299825134215644166) (lf 39866392) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 5840188786643076100) (lf 47218740) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117443) (lf 11015017736206) (lf 117443) (lf 117443))) (node (node (lf 4866635141830415366) (lf 207763) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 16241464264844) (lf 23117977628) (lf 16241464264844) (lf 16241464264844)) (node (lf 5984586550283113484) (lf 14183076237376) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 29152843) (lf 14316510158890) (lf 29152843) (lf 29152843))) (node (node (lf 47001235) (lf 14594742986782) (lf 47001235) (lf 47001235)) (node (lf 46488748) (lf 7471889933956126) (lf 46488748) (lf 46488748)) (node (lf 15421268398224) (lf 14523467587592) (lf 15421268398224) (lf 15421268398224)) (node (lf 17075377129652) (lf 31721576496) (lf 17075377129652) (lf 17075377129652))) (node (node (lf 7616011) (lf 19337852944) (lf 7616011) (lf 7616011)) (node (lf 95803) (lf 24204306476) (lf 95803) (lf 95803)) (node (lf 63069) (lf 16795922131006) (lf 63069) (lf 63069)) (lf 201987))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x326a1fd855ca7a08e4c1f30b8c1e855620f045810e010620b203a20744a91374a29135880cb0a23d8b25449d29a44961ff2f98cc187ece8287d51d74a691d62db61f73cc8f3634a51af49591ad87cc3123b1a12187bc0fa0ec61eb0c483ad879cf127e061e31c488317e2cca622a9f892cfc33e2cf613b3e1889620d883a1cda139877c30e10a61db03e83a9875cd661374bbb2ee8ac632b609f2c3a09d428d15e42861d331f8aee32f61cf42587a644bd27644b61cb482906b49d9069871ced284861c33ca8f2234a615b2db90624a691d5497d26e497508f856908d86fcbbe3228406860843d86ecf7e3de8d2986dcb163de8ebd86cc6427c061af3288f8222a8fc986ac21a2a461a72c38c822cf61a32c38b3d2cdc90a2cd610f456a10e110619f3568e59866cb0e2cd52134859211865c2fa1ce61931008429863c42a862d07a41961870fd835e840843d860df9e0eb41330d7a12904bc12e002813185fcd9685ecd5a37961773a08e8a34a617303e897585bcee63bb8d2985ac312846cb0a84661673578f05858c7124278832485913d857c7127c2615b4a69201855c39611b440f103820211a61232ed8b0a84861538478b2d853d216456614b2c28bb60d783160eb9062419929a4a2908e470843e3008b2d851c37a0e08041850ce1616252974a6929584fc24a109613b15f8d2984dc89a0e59f89837c89e83761331018f7232583721c4887620391364a2909210f612f25189bd4a1d28a4a1612b3258852101843d849d1c24a2917d471d27647161232cb83ae847d1c24a29065846cb2e471927641f8429845cd963ee61132c38eea3868d29843d216427507b4a29079842d08e4a69149841c3f67e3a10310aa0ff423929a41d60fb0df9f8983dc93e25d60f32ef8cad131c06e13160ef320890a2ce60eb2759fb148dc1521a19235839cdb636c8ba1838ce223a560df3e0a09b3ce8fbd81ec4b236da07949ac4b249a87ca2e88db6826526b12c85121fb8f2a49a60db3478d0602e8515835d0fa42960d33568de1333ccce3348e71833cd622608de9832cf622e860c71658e59155c49e20085aa15560c33e98e7182fc28a07141d73578de1073c1ce00381d582ecbea2e860b7356a0b33688de182bcd763bf60ab38086420508559829c66a368a039206c81a11888bd828cd9239c609f31e8b3d826c0d2145609723789f2241609343590a545cd1fe45c608f0f4848d822cd5a39550bf42f90a5283ca0e28a8c4d821c6721c1494f2538041820c8de2c88901067c13a093819d81fcbd22e8607b034851949acdb62e8501b406926981dce0a396607310684160104ff73fd80051b9c6261b9606f10588353fecffa001606b35c8e59289c46608b49372398a2624d4a232378d4e2c88905282ca222828c4d43ed27a43e60670ec90234089071818cc4228e605f3b78326816d0124996057440926e43660532398935813c0d22e8604b3658de5811cd96378604323789063b7926345b924e498603f27781c9399cdfa129813e27c8e6580ec0c6145603714385120078d061644e67399855980cc0220d45247406924542fd27a42f50c712b809635f84e5400d002431522733b901a489602f3858e5980ac8ea0328a8a36a8959155cdfa1554e133838e123134a4312b865a80a84e233c8cf6290602b002800e1458d0616251070bb8719402d00a4416027239809635f892d417c8e60258d7e24c5013404905d435d27a43560233858e5d43fd0c249f90fd000c4aa000809e1c787961464a43145801e1624a372908c2628d503347f903140bd02e45ad26e45a601f12b809635f84e1806d23e42bd26e42b60173528066133601338a816a163521f400921e33b600f05792373888589399ce46435927a48d4e633988cf6399600b12980aa18c84fd801d042800d29a423423f2db909649d91d908ec23a007823d52cd75a52981ea6ab549b3f38fea693544b512949a3b494b17ffc0a636384fd7fed7de5f68ec65f15ff73578ef97fcc15e3858591461d2564614df33268bde2bc8cbd37bcdf233c8ded7fbc6d25465feb3268b0e2f38ba1713c5321489c4d7f9cc9a2f88cc17f8cc9a2b489ca2a45fb73279fb57f7c15217181c5266c6867f6498326689822e85fdb3888e997f5ce261625fd31ab86a622c8f8b3868e913e1cf8a3e18d29386ce1e3868c4d374d28a4704dcf3748cce3735fcf103816d7f2cc6a2ca84267f1d1c649d907d7f0d07a4a2920546cc9c627e501f40791b17efcbde3268ada7ec8c2632e5fbb32789462728ace2a45fb72518a997ecc9467ebcc9a2b68a917eacf823f05fa73268ae631f8cb97e8cca23ce8f823f2869220e4ebb3e08eba1d14ea338885913a7cea23418e9d7e7d08e4a6906120cc402203482f20c8c4a20b5f9b0e2840a11e5f971a7851d7e4cd5e3775f8f32583f67de5f8b104846d7e1c84a7e0c7121e95f7f1c487657dec85e7ddc37210f5f7305381563135f6f0be87417dac49e1315f6702081c9) (ReplayFast.packedGroup 6 0x2718a59891cc5e8ca623b866a1a20d0892d877c09224b61cb2728a91861e11e8a9616b23da2a6474902287a614b2808c4d846cc7e32e61130d9a1e9830d06a87a609725189b1810cc7a330603701d807e2ce60170e69fff02f8ba17f2c91e866438f0e380417e5c9f629691a24635c4f3b8a11150ccc8e872529b31aa1194a2cc96861527f31aa16949ecd4e810400312c800149dcb0a7f252733c6a23949bcc96852525731da1dd494cd8a8304e6716b8e65493c6d650c4bbb3228bb9492c6d689144c735584c548ec4b680d5233351a095488c52e713510712a9105485c5367ff51ff127a015110cc96110515f12c9f951c7c4aa1c7472312a87211c6c4aa1c644ff12884fd13ec4a213e455b1298559154c4a6154455f129855d158c4a615848ff23788fd240c8de24049072378905133c49e1334a5f3238a5d2cbcb0a2cb4b272c28b252cccb0a2cc444b325844910ecc9610e444732584453eacc923ea4a6b3238a69299cc8e2994a5b3238a59298cc8e29844cb12784c9130c49e13051434579141448d15e44851e348591e1421d2164214fff49b8ffd3fed27e3fe516749f916542ad27e42a51fb49f923902bd25602b519b4959199413d256413501749d901547dd27649c511b49d9119476d28a47651934a29191445d28a44551df4a691dd44cd29a44c5147451925147cd14648c5177451917540ed1fe40e502b47f9029416d24e4164ff749e8ff547bd27a4924cef4888ced306d1fa30651eb47c8c19479d1ee30651e347d8c19477d1e630651db47a8c192dbd1de2db50274788b6d405d1da2db40af40980ad001d016001500740180053ffcffe001632f0dc843f325843d8cacbbe32bcc8a32b4b372f48c822cd63270df846d7decc967de6117328a115874cc9a874619712ea195288c06a28860ab129a0a980ec4b280e523712d92357fcc4b67fc499b36b89997f5c4b67f55fab3289fa93aec4ba3ae4ea312d8ea113ac4ae13a44e712b84e5249c8e6249493323989313afcb163af43072c68305137c4ae13744e312b84e1136c4ae136451b12c8519147c4b2147458312d8581331cc9a3314cc33268cc132fcc9a32f4cbb3268cb9145c4b2145451312c8511143c4b21434b472c38b452cecb0e2ce4b432c38b41276c8ee276492b239892924bc8e624b4a933278a91332cc9a332495b23a8959164c4b6164458712d8585163c4b6163458b12d85892a5cc9e2a54a8f3278a8d2a6cc9e2a64a9f3278a9d3f2cca23f24fbb3288fb93f0cca23f0474712e87451d2c4ba1d2474312e87411cec4ba1ce473f12e873d7dbc4ba7db4477329847511acca611a446f329846d11ccca611c4fbf3288fbd3f1cca23f162fb2f7a2f988ac89a88a61b73cca1b5829c4b2829601312da011290c5c22905fa72f79fa57e6cca67e663230e588ae11ecca611e631f2528ba1872c43a3048a5d83ccbbe32283b2872a0f18c6c9ca28e61bf0d7a1bd8c5c07204763130b1812d8c3c8b6307630b0d987a9845cf36845630732789462e8630344d9091103cca610362ff2638ba18becc9a31f8ae632f62f731da19189bc93e89b51c3470928a41983a58bbced28bb519f485919d8bccd663794203080820a01062ef31da1198bac37e7e262e786383a58b8cc7e2b48a2d8b7c48284d60fb326848283e62db2bb848d8b5cc960d7843d8b4cc6a0c4a1918b3d5120c49831875c4ae87562cb13c9e998b1c30a0e9518349d91812cacb0a0c4a1927f18b29853c10271b509f427a14e23662c38a688d9843c6ca323a10d41cd07225d915e462508b45790898afcc6a0c483a6862a1918aed14a236610f07da10d440d26e44062b7889830e8acd07e41a83a58abcf7621ea1e18aac7e223061ab32989462b7a1a9826cca622da09906ec1ba01062a72c28b298a8c18e10b629f31a8312848629b41e914d843e10e236629724f89798a4d1a2410622331ca2218a3c48a37c611b0c6a1198a2c31a10a6287425912e1ea500f00191fe40362830d783ad89fc0f60ec627b0c284297ddcc962239f75837cca2837627732588867dd627341e904589bc3a625e918641b51cf48591cd414d15e414626b0e9a26741a9049468d29a46854331b89431850c07207143b712da1410e9c3b62d583a5854cb0a31a8bb685483b588ec88a88e61ff326848287f4bff3058bfe10a626341a9151483caba3178c8a271a256410904e4a69256468920e2978b4e32b625f2d58b521ea625b2c28bb20c68ece31a8b2d2cdcb0e2cd62570638aae09d60ef2c3a0ed894cdc22f080fe24f8ab625e624f1b2885a236624b3288f263ef5fa33ce9fa286b62471b297ed890c2161265e9f13c9e9d87acbb687a623f7ae89ee731623b13c87a943ad25643a4b3f2c38b3d88dc24a10b623331d830e877a00f86283ad7e8cf82227841288a883a7e8a00d88bc3420cc804188acca60e5841211e6227100a1dd888c18e109621f2728c4d886c7b21e46137329a135885cc762f28ec685a6213)) (q (ReplayFast.packedGroup 6 0x98acbea2fc8129989c15e1a08589988c0527da661f03480c62a4661b0179f69985c692162661304f860615661d32f9848a874660f24f8ab2297660b08aa229964c0720a0a591981ce0a39543bb02d83ba97d66032678d6201f893197fcb2e7f1a22197ecd5a35a8f653d3cf123708f4d045cbda045833a0fb5e4f7359e6616f9efd779c586164815217f492f01f8d62267892d714c5ce02181d1711c01600c81c5696c9626965c43711853e14c85467105c47711854214a9c51711de4e7115dcf388a4a970ddc36779852677365f701d812997cde7e1699ce9972e5f29729cce16a9cbd972c5ae97265f373c9e861699ee197bc52a14c9e6597ac02600aa1f5979c07a978cd7213865df09186f1976c68614465d7063827d974cad232e65cf35e84dd896cece89665cb16f9e5d971c08613664c79319091970df728e665bf7f0842d896e25a0c691d2448876996ece221615e4f14d9e4d96dc42e89ce27209d591f64799e21c4999196cc366803cbbe80365af00b835196adf7295681c5969c03a00fa1f5457cd72137443336b915d108c4223008431968cd9a3d0659f2988bfa32b659b3f08fc63cda1b9965c08a964c14a072658f05481c9962c08e0258b39961cd0e3468e99960ccf63a6657f42691ae4258c9607a893e4058c073018a5d901e406424657b2f283ad7dbcbce31ea5723ac9f6e95d656f866a56e86865773bf8d762ce6573868a19a0bea56f024834595acc2a30b8839959c00a0726563839851d275c9d6010655f311847983bcbd283b655b020808a2ce655787d8fc5081c2060838041954c14a08d654f86ea1fb3efa1fa3f0654b47c90b9951cd7634a6543104847194fd20a891421325582122a4653b7839d661d49dc18d1c40a8d165371018f7287964bb061a4b994cd02a48b600f0c38c5e803a22594bc072072652b2718a61848c3168486527159882d945cc423f0635b0e4a359882cc7e94558df6698ed263761830c48bb60fda181879c71221da20a8796523085847526fcbde2bc89bd947cbde2bc8cc9946c3f68b565172bb8cc5944cbca03ea379879c37287961c70c5a1c5943c9da313650b07da4b392c8449879c8768796123319a121860c372860a32d941cf7e3f2511f2cb911e1d9650330a8fbd93fcb7e33064f393ca50293f9ec5940c59a16c9ccd93fc5a673564f3799a4f279764fb16685b67b864f716a9efd93cc59e72f44eb0238d7a13a434f003802e0d364ef0d7a1828b564eb0dc836653a64e73188b2d938c9a22618ba1937cd9e3668ba1933e4ce78a48d33298ca223464db0d983ad935c8f68a964d33b3944d871cc6687164cf783875677043b717583b58abc56620e51cf15c8d29447d1ce447620748990b91e9c3661c4887a3c6a2ae88187a5722c40231d842d704dc8a7048262742605381489b1932c30e0eb64c741e842d930d08644f435703d83a50d2c3560048349871c366871613f0d783f62ed831231aa3ea2cb91be474a002422a13e10e64bf4779075926e49a41d64bb063817623f917600164b702181c581ace1681a64b38ea8a6592bcc2632e64ab0548589814c07e81464a723b8c4d928c0fe09e649f3158cad926e0029036497365a1b9924cb9e11e648f1408041922c406921c87e110648302184e991fcd6a91ece0a34a640b07aa40a298647707a843991cd17642e646f3a18e7e34a646b35b892d46dcfba3ef8e6a21191b62995f770fd9f75919c3f610f64632568ba1917cf7247751b746d90a2110645b3b4831a76d645741da002468a4179058439914e002110644f3428efd912cd7624964473e08fc9910c9462a3643f0fd842990ec6927f664372de8b9e0fb6433022892990bcc4628e642b24f8a59909c47a908c2220898041457c0c6457508f4238cad907cf263ee641b35fa051905cb66297641323c89b9903c876101a32d902cc1210e60432f3a041901d07a109640303e83a58ffcb962a763fb063a3a18fdc8b611b63f3022892d8fbd06a50c63e724f81ea8f994318fae3362cb63e746089798f8cbde33063df31983163b48b2d8f6c8f20c28b390eccbc63b08b4623c83b225d63d73108a3d8f4cbd23ba891286663cf05c8a3d8f2cf3a22d8fc98f1d19a42063c302c81218efc8aa8ec63bb048a3b700883458eccf823ef63af3ef8fba2118e6a1118a628ead1ae42663a70c5a1218e8cc7241e9192109a39f30489f98e6c08207163972738d298e4c41211e638f01d81218e2c02e0d163873428ef9849e1262c9543342591aa50c43b32d983b18e0cb6625d4a873868a86276637f2518a918dec3660ec637724f8a5d8dcc07e24a636f35a8e598dac9ce313438f0e6838d8d9cbe232e63630d783f610e635f83f84398d6c38a010635711a8412230635335d892d3c2c9ca2a34f033c28cfa3c0634f2f88cc98d2cc1229763470e2830585acc720c4a1698d0d00e33b633f2f78cb98cecd6224b633784783a98cccc7a2f38cb9415cff6415632b0258d7e13a4a5b) (ReplayFast.packedGroup 6 0x9f7c56695a67db0fd92999f5c85263a67d3217994164dc88e64d631f271a7ad3cfcf3e8c767cf1b897cd9f2cf3a227a4459f1cd6e24967c3271893e2a981f629767bf315976d9e3cbde9e367bb38a89d99edcaae46c67b31b482757cddf3627c9ce99ebcaae29767772e18fb9827cbce82766e79dda6e664a67ab2f789462b689b59e9c4d617b494f23a894d9e8d04209d61732afa1719e7cbce956a74d814cada2518bde814a12d9e6cd6e35689b19e5cf3a22c8fc99e4e00609d4b5b3258b599b5cf3a3ee4b5b27181ea2aba6d610e8b5a4769091084cae2084678f2b68cb99e2c9c64b6678762d86ca5f34adf2b79fb547ad1ae47a678327191a24778b5a296677f021a70d913ccf2913677b33f8d223bf67779b98ece6b2677383985199caccf29ca676f02c822d906c09690651e740591e5899e26609e676b1e0a76702384e59d8c9aa37b675f1a29ff19d6c14a08b67570be87459d4c50e14480ce839674f2f3a09e8d4a68d9d2c38e2e8674705a85919d0ce16163673f12b84b617a633b264a3399cec5021f567370be88359cccd72139672f3858e559cacd06395546307a8a5d514d462220888e514672702c811d9c8ccf63458ef999fcd7a176a67d9c7cf3a3f16013328a0120548c4e3df858d9c6ceb29bc67171a98e998ebc9c68eb645f325a45d9c4c56e20e670f35e84e59c2c21e2a5607f327894681f670715986a99c0c87e8b5648f44c88111adc6b692386b19bfce3e06489fd9bed35a4d880419bdc43a0768a9d9bccd7a3bf66ef2a58a9e2518b019bac0fa0ec66e73b18eca64566e307984415ede0360fb5713217885265356f75ed96f65c466df002800e08b612f2f78ada84b66db49386de5db66d727181ea10ea6d38ea8a5d68dcf3e2549fe963dda363b28ec663d5a376418ece68d66cf7ca9ee22009f119b2c8ea2c48ba106dc1aa06d80417c8c72a0de83057c7df2a7c789e67c856f721496f5849c0b201c81254b6cb0a31891d94b5d2d64b6804125ccbc231b88f63b1a12625c645f101a45d9b1c8a295064ff11c847630ba4fd8dfcade8df66c33ce8f321d066bf0e588ae11d66bb2b88cbe2dd8b7e2a48c4611a64d7318a4d55bdc84a21596f5848ced284861e7101a1e58a8cc728a864cb0d9a4c989fcbca89f5b8312c9b819adc2ca1c2487b2188879984c59e98464f7166a4f58decbca8de643f317a43d7d1cca27d166b3365a0d1976cdae97665d331fa5d1714c15271466af01e84d98fdc3968fd63df2eda3dd131c49e131523301892319a3cbce9a344eb1e384e99a8dfea8cc8a76983cdaa3a661f331da1f1275ca9a2a58956275607f2c3a07d29fdfea36a8a7e3a665f38008c963dca12a1018b5e4774a8731381622a15f972719f9596fc41211a62e3271a60d7d1cb1223a8bf23c98ba1795df467d889f273e5c5b23988ee8b85c432f38c7a86652232398d2233f8bda2cea19a0cf8efd315dc423159222795853a7165ea397c9ed93d4cb1223a8f5e3d48ba1207c81e3135e6b77985ed719cf3a9a84c577109c6679a85267a84bab315a5be2ea66ab2f58b399a9cbf22c488ea3cba6a30e18ba17f0e2467f0a2259a7c39e2e8669b0c68c6a84166978b0a2d1383e6063958e0e3ee669341e92862ff8f999a3cc7a2ce668b15984d617a480b229a3b1201c80a305880549fcbb649f66170578e2298549370228d6e24d57b33f49a515ebd7ae5e88ec65ec546351b887651843b705483b53afcebe34a4e2f38b8d29485c4a248560d783587216c0c0ba0475afb6be9b019a1e54a37265e3021a5e19a0cd6699fc086138667b1eea65336885114cbceaa1c8532b4cb932a88362d7101a2d56eecd6601e84e1397cde63418e5d6e4e6523288c9a6ee9b176bb8fe26b65b136c4853a6e25afb6be9b1614e9b916bec53e6be667736b85196edc9aa0495b83343850a0105b036e09b021509bb599ccda2146666f02e80b21ab648f15aa48d6c8c402885572f6c8972d64dc88264d662f98b84cd399cd46399666b36880ba146666737e85596bec5466be665b39b9ab1991cdae1445bfb031850d6eecca23269bba9948fee6b75bbb3f5a651624d89207a94356eccdf639158c33fb8fd663058a76258fd26295b9f6e29bae1489b9d6cdc0ba1455b3302e850d42fcda214547a309386f1041c3a2041462742fa659188c6226cc86261e85b336cc9bb1188db366fe86226ee5ba33548eaa3b557b721b886221596e121ec88e21e96f95e9d7b25ed8fd25e95b97029a6456c8c87666d47a318086521929b221e89b956ccc60218a861e6cc87a26e8666336b85156b8cfde3fc8fea6b866373278ca6052a635997ce0215666370a0a635996c0aa193a645995c0ba01066533288c9a993da4e6928fd268e664b3658c9e3288e0a3a4664736484fd990cc9e3288e9d98fce4e34a663b0578ea1927c7e61244bab2eaa49d47cd1f2434663702c823198ccdae80e662f82485591e8cc9e329815e03182411e7c7a22da879d))) (q (q (ReplayFast.packedGroup 6 0x19849d401cf563668de1127dd961489d89060c07218087c20c98f5636682ae06087f61fb83a20f5874e3ad8596176849e37b8de23d0895e2678d2e3578f9e22987921d2802e0b9a03e401505b01aa959401d006416806601b9da1416dd8201a9e79401d05a1339e8e760900679e505b42990b647b917223f9f427b59eae380a0a1401cb22a564eb70ab8709127ceae3ad87910c9c7ca99a41830ab80727f7417b0fa89ae04b40071d78b221278d4e23790b2133817a001900645d905a288819a0c9417b05e818245b832542ccb2223790a642c90b63fd905a45c832605f8a210c8c2ee0c8698f3d889a237b471f3aa871da62cd521d780661326987050a0aa07f903a4386983007800e145856a138697f0e5a8dea5ecc4a11e697721b9289a5cc4869474deb3588de98cfcaf28cf696f122a21187bcbc687b696b2fb894e010811226d51eb1008f7247a67a307aa40a9e86967470a4d5a58c316470a3dda22d1a280083f6a2263c731ca09e710830a23ca3c61085fcb2b89fc9a57c38211f820a11a605b0bb8b223aa83228168edda56c32245bd16e241527b2c88eaa49e69532fa8be22c0658750e86e26265af3008802e08d5ae31a7843236b823a9618e9e3a6a09a33da1b95ecd7b26bc9ad53f6dae26938fda68e57b35ec9a3d865e9525f3473b1cea1960bf83eda55e72a83469535f68fe65f7694f81e851a36889b9a52cc7231d9a896bee7521448da26be6947057859137cc48637c694322a84128ec9faa2e7a61611e693f9cc85f6136693b01ea93735984e577bce6e77b69330578581a4bcb1a2c383515edcbda0ce97b59d9e5ca17e976d485c78e9d9516734e921623f9166430692b0f7811da34c26270c64930038235793de4ea344a872a1a4912cfcbda2cf69271f6848da48cc66a3e65772f68c8295da1a5195c4f2195691f3c1a6aa3bf691b1e1a70da45c0aa18684fd793e91679385b273c691716f85b673568d37a1a8d279364177759d5a2c89dc98a4e0e691862573c687a9389ce2616150570c392890c7d0560c76097468a0029054acf2b3a095298c9c62ab81ee298a29289542f70bd8345a43cb0ea4369138c1a07ea43cb163c16357120837e8d5a909a37cf3a3f266bb8378f3a1648e263ee5fcb086a6ba1218c2630b8a922e68469111cabaa379fca4808445a42c37e1208475a41cf823ee69033d68d5e9138de9a3fc8163a84e2b38a8589a3ec3124a268f7101885211066f70d68b9a9bd68f31f89351967cf3a3a388b23f14c033768dd686e444711184422d58c01902d1a2800a409928c6e29285fcb426a59e46b8b4e2995af33fb9af15c4ceea2f59fc95bdd7125bd66bb121a6b93d3cbc23d364d72eba4d5849c282849674738aa74597fcc6a97f65ab2c3a5a99a4cc769a4657f2ada57da3bc36688c616b2eda1698facbb68fa6843a108a318ffe3fe3f140f303c8975a3ac77e3ac8f05a39ced26765867217886661968e33e0a41da37cabaa2e5af36948fe26bc6447229a445a36cd7a3c168d717da73217a68d316e9cbda33cd6a3c15d3716d976d725dc960989d35a32d97a07d9861a2cc1f6a2c68c76939a573f49a495ecd7b269568c32b582d9a2fcbd686968bb468a00207aa34b11184422d9a349a2dc6d251667b3079a7b1a2cc86611168af274816da2ac6d261f64a72c4a4a5a29c21e2b5a8a32728a9545bd05a45b689f1b79805a26caba65e68971b786e25db621f327a21d248c9222ce549307d9491902c1ea9028b662996487101a485a24c9ca2b3a441a23c8a687e4c033008cada22c9c6905c1ea905659f426a00246b92029676487079a485a21c6f6607432b0de832a0fb68830c48b2da1fc01600e8345a1ee1a22d18bd2809687716a9df50bec2faa1cc08e0d4585b2179859a1bc30a86463532cea3528685f230ca9f21a0cc6f6a0c686b89ea1a1a19c4ba12c87d59e5c67a9e5571321b9711225c726225686331c9289a17c3f60c3a4ed6e5c52e6e5673b0e6a739a16e00284a685712e84b620b67f32baa7f1a14ce8e910684f3ce889e91187d62668841a12c93e2a98975a11c8a67ea6287031851989dcd6e35aa199221c372221a27613ca285a10cd6e396683f1af82e1872cad68724dc337097a9a0ecd0639663038c08811a0dc0b2010683315985e9a0bc18e23d92757c8c4167c8682b63286d252a68272fe842da08cc72066842da07d7de1b5984162ad8aa07a94419e4e79211067df229a7dda06c6d209e68173ce88b23ef585b2199859478d1e244f68132728ad628e66db493a6da509680f38f9805a02c8a69494cd71c88cd61336807062842da00c66e1bf4897225a5259ffe55a07267fb1b295e190acaa690a67f785da7957fbdfee4fc63c7271a3c627e67f306f82e132fcbe632f491f2479c419fbc8662179869914e452452673b3cea7399faca722e860af2cea0ae868645707a89c6915842d904c93a90467e731595e19f8c3f60d78bca88c501f40791599f6cbb23b3a7d9) (ReplayFast.packedGroup 6 0x120a2123088c2a30b8ba2907a02a11a51431208475435cc5e84150bb0f983c62e850a39d487c649a502724f8bca409902287b501b3c48885401c93e9424fdb3dc8831306e36a34a42eb2b4a8a107cc0d2145417f21489c631c83f632591de30691da41d90a245091a610ba192a3da12a204a42a016817e0ba81f282a900e4384edf2f88f263d94ed7427a32d38bcc7a80da74d34bc1b20708041334c3962e4c46e89084792b2e8de3cea6321f549873c98fc51d5ccd2338a0d6133471b1a08da280e45572c48b1630d8c3a38b44df279896623f44772f98cc90c9cd5a83141d33458e59013cb2282092623b640070c99e0a13780066cf9b3a7569d5e368a0a642c9cfe0139d76356a0b63d88de62e88c868c1898603487ba75c8cca145866e75e8fc604dca523f6404f8299cfe6ce9b3e36890b235281361ee81d214580ba0349c1e2e880523d8804e8339d7275b896609689e623f916a46e806675e8de233d8e963a68a923108fbd074c1361ee9d6a3529b3a6cf8da242c8602196866e7589d7a16a855643690e649792460748f463d69d7e3aa87563b541d36ce9b3e013a0ce75c9d6e2799bb104de0a673f9b3a6cf8da242ca66a144a6723219c1e180865a19b809e3d89d6275e804e16a9d720968a52a6140070c99e0a1379dde11d80061c68da207540672948ac9001c4761c6a0a636882ee12a90ba0019b7a7759d1a6df90b283380663529e3e237804e79089e60749c3e028896623f916245c90fa3fd90b604d814247f9e06165865a16085121ff85631e59105074cda299a80ba1ee8516180865a401404f9388ded001d0ba11d871a8298da20bb8d420018512145a67a1e587c6002801e02e871e44290fa45c90a6158804e47f85961628cf6378404f6d39b4a709a0ce013a416772890648c89de72785c607445633aa90ba0bb9df62e49d06771863a15840073508eaa1c6a0a636882ee1808666196856234b9b566d490b28339dfa2c880061e5871e442910e43e917240690a62888ede38f91fd001db526d58da242ca0ce77e80660bba672002801e02780067298f9649e89de2799dfe0af81c942ccb7e1f18c8534bcb9237e85aa42990d6155855a0509d11158dd067719dbe37e85611c6cda23d18f5a3d890ba42c8602199865a4018d2e1e5a07a99c80ce1c6500742e9dd678c9e062e4a0921554d2f0bb8eaa496871d1c6d0ba0bb8d2e45b8eaa496871a2008f964019dbd496cd42443901a3b5cf963b5516f6de9b7e2e850b33d88f5a3688512145a67a1f187de03490b142ec7521d69dd542ccd2e42e8ba232890b26df50bb30e9b7a3ef90b33e59932641886a6154d2f6da9b662e84477368870e94e90ba144851699e87c603484766da9b6678b8ba23d8a0b511de67a34b82ee82c90b242b847542cd0b217286fd11de0a699e8da214487c611d870e20b916e1f796ca6128866638516f34ba0b142ec70e94e8666196866e20b9e2282d8f5a1e48fc642b98ee7848fa678950af42b9e111c6c7221c68eaa1e59b7a6df8c8542bc80277d4cd743690ae4408cd534be0a636882ee34b8d623578d5a78d9e4a7749d161d78eaa42e8602199865a19b9e2e7809e4638085630508802158a0561c850bb1d78b2201a82ee14485161e580ba1c79c3a44290fa45c901242989020c88102a6250b38299d166dd9b723688f5a3d89e4a32187961f787c61ee871e49a9e2e4028602196866e4379e027918e02050880215850077819b566d49ba2321925a1e590fa1c74fdb6879aaa3f89ab53ebd8426078fee60e4f433f697b1137ddde3d08f621379b927779b5e3688c85137cd661f784e643184de002808617085de7778da21458602399de167889df63999cad3d0cd6682c4c8781e851a0338ba10c9cb7a2e78f5632187ca0c983ee1fd4c877579dda3219c2a0138d9a3d5a0d277a8b962de8dee378895e34b8d663588d5e76e9de226d9df21d78b22240917242d91fe16585be7288deb0af8709321cf563668c86778a0d277a9d5e2de8de23578b4277c8f962c89ac933fe01a133418319c86760604c872678de9189c62632198ba3fa9895321cfee3f9989d189d8d262f8ff262844cb18984c92e4c5aa47f47c3007800e04941833d58d9a83481811d2de0a1489ddd127c3027609e8e1d69e710c0c302766875676d43031d787527c642e7007800e04741831f08f561fd8f5637b899e26a83de0f581821f08f5636687ee0b9a5a233e8de10b9cb962a68a363668b922e18b7a3cc88a63eb8cca3788cf63598d5e1e48b421d28302321802e94341831f08f562de87f60f583de45b818226a8cca86541831f08f5645b899e1fd818245b89aa0c986ae05484b601c87c23d58d9a4018cf633e8cfe3d0a96a1fb88a60b9874e163859601c81820c986ae45b90063578d6634b811a0f783a2257815207289de42c90ba01b849d42ec4ce42d90ba45c924623f9e366ec9e3942cd0b27609dca905a95942cd0b2772516f3d58ded42cc06a756449f)) (q (ReplayFast.packedGroup 6 0x666842241d907e42091c6466a4d665b9fb265e8c8e2ab89c627f8f9247784026508a5a758cf268ef4a5b31f9972309962603895320c4818e108907e471a4d665b9fb265e8aae29699a14d5c36a661996651693566668be232e8aa258980e254c831273f99a2758996e03ea2be0e9a966650906e65c904e2b4997a615835a8e488a261881eea065d632f88cba2a8962603895320c49fa62b6997265e818e2719d5e6508422296c0e254c962641d907e468906a87a835a2d9a39229688a239b9861757cc9231a8b0a100a2d23dda4bd73fc0e254c96263c9a3be650a2be5e1c0f65e153576618ec6667436b4d59986516998e203836a650962603895323178bbe32b920a41a849a96f835a87a436b58980e254c83123178bbe32b836a4815b4f65b83b303ea2c60ec53574d59965518c35a2df96260389532866a1a223c830a0eaa3fa03e935f65c8b3665b5357663945a203962603895323178bbe32b920a41a9182481907a1269356650841211c88aa75853573b096260389532100a1928a8830a65c8b36320a6ea65b40e303899a22fe996537fe0029194c0f3f599a1203c80e2b1996d11dc48a11d4bfb3f5999d23ec1e60db48933bc8b3d203cac2a269fba65c436f22484410dadcfe58941df0c2a221038d9660389d7e663417f9378de503ccc222e840e358980f251680e20df84827e2994266784768848aa230b8c7e11b846a65c88ba076818e6d9a27272240f358980e20df84827e29942100999e3dc84762a8a1d265c9fca65e89c632384820dfa96e810a51e30b998665b846a4b6893e07691a629740e3589935e4d596ea75e998e6599d5e65080e2516a1d2122997231c999e3dc8fea666a34e7f9a0429478aa22b88c2a661996e65ea41e2c2893e05f88f639a8e3e7e540e35ba9d5e6509d7a6638be658980e22a88cba3098c7e66799720638aae2af9d8265e996ea149861038d6266599d5e5ba9b4e75e998e2f983f603880f2618a11a65c8c72063842e75a907665ea0023a38442076a4ae2a541770768e8e0ba40f358983f6765818e76f40e309196266599d5e5ba9b4e75e998e0fd80e218081e676588be06399722b4823a74f40e3589996675799425ba9b4e75e998e0fd8f9e4d7935603c8186062818e05d99722b98ad265b997a24f81eaa2ea8f641d9092426913646b8a665188dfe3038bfa204880e864855a0bb90da4398ffe45180e20dba0a202b40f36599d5e65096ea6d39d7a6639d8a66796260fd935e4d58c763dc9c8a41d907e8009132a2ea5f2460844284a881265e814638181de2d58b660da855a2b48ada436997265b8ffe23e80f1762c24658999665ba9d7a6638be60fd85966678c7676281ea65ea5d265c81ce398a80e73c5dc78b0842d757dd5e6675d9775ba0069ec5d5f76596ea6599d7a6638be67575d8b5899806a27818a96d5d6b0fd818e2aba455757d62631d945a3e083f6757997a9749972063842e41da00275b9d6a7629861757d45a7578aa22ab9dbf32e8c7e65c5d5f757945a07a8f8258983f63c9a41e20291b639a98626d9893e298996e76edfa665c5d973e096265ba996675e998e0fd848a6678fea6668f2620284769478aa22b8996e65ea8ca24f91b5762ce8e3f05d83921a0fe7225d7f3fb999d75ed99e75dcfee6595d733b88eea85d5d6f219a6e175ad6260fd884622984420799861758cfe26685d5f3fa9999276ce1e2765d5b085a6c5746cd623d95d1733c8d963c18f65278c9e23e65d1331a9b4ea3e5d07830907d73fd07a729e2f6667521735e9215728cf269409fe5727c4123e088aa20e4b9b2e38b762e68b82937898e3795c677b79eb618c9d4547cc4fe47c8dc970fcc822428a2d70ec8ba08a8fca3108c4a2a78b9a11e5c2f81083d282746571b3865570ae4f217a981d709da463f99a49707cafa2cd8afd053c14e072594721788526515ba3a3999f56dfc4ba12d88416ddc37e11a5b733c4837221d8bc207a8406112e57e1125b6b63186d25295b67a2d98616d5d3d23fa93c96d4d6d65c187125ba585b9b6981e5ea86da51e56db5b896d9058c16208d56e35b897663b497455b8ceca3b397495aedcaa0929c2d5add85a5ae96e221396b55aec84a21696b96d3c8529f45b4b3289c650e0c3827ff585b2149859694c51a0f2a0e568cc5ae796590333ca839638e7228db544b51298e252558f763d9a5268c8ed26405b3f26280be2565aab12c84b61ab59079b99ae66498ed26b158ef2e88e1a98358e33b1a4d1627cbc6936585724f8c8e2f18b0a0c48c6a8fa83aa3b0906241b91d64618f0e8a58dbe3d94bf70d9a4ca0c3906241991d641e8c0a2fd8429612e0de389a5ba3ee583b2359e11366cd9a937898224c8bd637b57b33798de23cba0b95b2d6ca93ea4f67b156cb7999e861689e5d49ee0fe496526b010a0729c4526324f8ab607aa4b1043c10e04683ca918525f0fda2ee4968b56a169075496cc6a8a252472a2823947fc47e8ba516f2fc8f260df8ca6) (ReplayFast.packedGroup 6 0x3c6888e1124a6724f8ab6299517f30ea41d3abd1a646a8dd244b8c0f8978b2d21dc9c69bf436b228a0f90bcc85e21d99b1077c3128a940e366782f2667917e659999e0da99863ab8c2a31f99724868c0e58980e254c8312077a41e947a34e39a996e2b8a4d665e927746f91a290a521b58980e254c836a66183126678c76077848665996eaa489d12a5d884648199a1482c846481cf268ec4eaf6678eae45fd99a3fa99653abc1de8cf996e0da998603895325898be23308cba1218aee5ba99720d7a1690dad99e07780e254c96260da8c7a8cfa332810996e2bb84862f199665ba8fd63fa835e0fd99a26668f262daa2326364b6b31e8bce3bc9c42746a2392b3c35e272c3f688c480f0c284250bcdd7666341df4d693625168b6a2a881de8cc998e2038ac62b0a89a4d5996e65c89ca251a8922428bd283b8c8270f8ace26d8a3235a8e0a365a03602c814a34aa6fa88b8eae0bca911077d9860da999e03895322ed81de5898c6a0c48b2e471928e474908a2da8aa25168bfe1088f9a05c818e38c997231f9fa628e996e2728ab665e4bfb31aa8812dad62603895325168bfa65c818e2da98da0c3842241f906a5e183a52dad462666945a5898bfa65c818e0da81de03895324818b6a6618bb693991d242284212dac36a518999a2f8945a5898bfa65c818e45f81de31e8ef28668b6a9659cf9481cbe20389532589830a0c4998631e8ef286851c38ac84212fed9664708bfa66651c30da9fa665b91c26618bce974997a24f945a038953203e8c7e45f99665899072636830e0e9906641e999e3f5a2f66689d6265050732f18ef2109a19a0c288f241c51c351680e254c836a7e9996e03e8bc6077962631a8312470a88145fc36a077945a038953258996ea123a13e8109985414e5168ff4f930c48bb697f49ff0638c7a2f3a2a241f906a0ea830a38ba79e70349073fd916224144273bca8bd0dadd7a663427300781c9077d626038953251682725ba835e0fd81de109836a6638c5e8919202481a00241ea23610e436b51680e254c842603e996e03681de09c96ea3b09dba58983f6038953206389fe66183122ed92760da88f241da7aaa22997927fd6260638c720fd80e254c835e710a09e23c830a8fea22242490823e4843a466997a07689fa2709fb1109c1de58982725ba83f603895320d78ec2516842666189fe65c8c720639052710a09e23c830a8fea222424917e41990823e4843a0ea919a65e81da2f189fa75f996e2709fad414d62627f997231c81de09c96ea03895320d7a0f266349ff51682725ba81de109998603895320d78ec25898b3665b8bc627f83aa0c2a09e618998e460a53d27fd45a09c96ea07784266618ec22cd96260fd80e254c835e418906a800920a91d843a891997a076998e7f88ad282789568e39c75109d6260fd80e254c835e31a83122ed83aa418906641aa00241e8dd2482a4760daa2228a9a24665e817265c88f266389ca31f8ad228c41df58982725ba83f603895320d78ec251681de10999860c48bb60ea9062419a00241e843a0948369109d45a3b08aa24d5a33266341df58983f603895320d780fa099825a65b843a424907a0da99864d58b366639972077a09d0dacc6a0c4842509cd96609c9986516999e3b1999a73f8c0d09cc36a0768ec258980e254c945a27f998e09c822a4d5a246482921a659918241a90526d9986209d818e65c53572b18ac24d7427303895326638ec2589945a65ea89a707a246482906a6d3830a09c99722cd935509cc0e254c9626891921a41492064649202468818e2718a5a9eba2e209c88f224e996e0368bd226d5b4f0389532589a89a891920a41a9182481919248091a265e8ec26189972296a2e223c996e2f48b41618cec203895322cd8c826d349ff3b09c42827830a23c8c7a2f3836a076962651689fe10890823e4904e65e822a6599b6609d8aa232e49ff3b0a09e0c296260389532516818e65c8b3665b80fa8ac8ec2589a09e0c2999e31d842a30499665168ec2827962606399722cd996e0c2836a51680e254c80fa07683a6418906e468904e27f822a65e8ab68dd49ff5169862762a8190dacec20da8b6a27f507341c83a5518d9662fecfea6674b6b5168b6a6509c42827830a23c8c7a2f38bfa41f8f9241a997a038953232e8ada4d5e40265b4bfb589a09e0c29ca52dae09e0c29c4223c8c7a58980e254c945a4d693621048bfa1088bfe06399722cd935665b997a2f180fa2ad893e25d917a45f918a4a5902251883aa8e48b6a21188aa22899a26188e6e3ea4bfb104996671088f231e8b0e329945a4d69362420919a3e4997a4d599722fe9d8b2a8a3312fed6260638c7227e89c23138f822fe99a175fc0e254c893a251996e2f1a1714d5cc7a2c3891e0baa21e7f88daa3e14f93420919a41f918203895325898a5a65c8b3665b8bc603e8ab683d4a5b31c818e9ed49ff0da9626038953251699862c28c6a0c493563098c7e66799723b1818e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce520346a92e1316c3a24c68c5a2cb92ea46a93b1316c1328009202214835e4e993c22ef8aaa4e792ea46a8c5e57b93b2415830a109934d2aacaaa316603f3f5931a3f583a280c8b2e4ba9c3e4ec60333f58fe24f04b2f239801a00fa68e2cb9c41806c3f6805e18e8a0600b3cb9fe1801c6d22365fff3298412929522331e92210cfcbda0cf5fe33268be29b25fdf3cb9fd332983969b24e7b2eba2ed30ccc3a30c8ba139dce763368e797f0cc5e7f05faf21499f16d3c66a80e525349491464394d3734d896a6d35f8735ea8e97e0c45e1a2a76d7decad23315f432eba3369355c070939c057b5e91a3d9560b052a5669545603580960623d9609796c352002a491792d19a27e5e47431a4cd790dc4a14b9e5178fd1ae90a5e3b805a0360475e371c3883178cc8b60e58b92312a815781c3667e0433f0cf8b4177ec33e109501719e8701112c1ea1124c0b95f9016302a475741c3168a05ca72f1a1d970fc86e76e5a5b22da71d60fc1ea2ad893e0d7a3ee87b583331b9d69605cae211d580731c818e0fda4c67de56b307b96b15ffc45e08e57f3813a2915abc3f649f55ff005a87e9d355f78cc9c423589c3d57bc3f690fa0fe10f4503319850149cc36649c55134499f85542c0768ee524f741a2d13ebcb3a2cbcef20d1473b00a803e0e7a6c9140cbae2cb43bf2ba8a390d3cf26261a4963ef410f3eb983e57d834e49385022f88f263e7981e04387e61ce83bd043c10e607983e57d834e49385021fa95128109509544c48a1c2410f60f95f63c9834e607924e1408be2328976e04383be1f9950a2c3a04270b90ba0f78f5a81e8cad542d83e57d8f260d3880a57f97fe57e98165ab925e60c43bf607983e57d834e49385023e7848e728a0420ef410f607983e57d834e49385022f88f263e7810e1f9873b1cea33232e8c2a0ef8fbd1ced83e1f995f60d3924e1408f262bc8aee2da95fa54498065ab921a60c43bf6969ca660c410f60f95f63c9834e202924e1408be2328976e1faa96e12284763088c2a31e9ca29478ae29079dfa3a286a204382d21ce8cae9a08f5a54283be12797fd542cba20fb895a020a031140cbe23c98ca21f888b22618fbe7288e8e30a8c3a1238cba8cf8aee0b182ce0a8950a1f18501542c8b23c98fbe3128c3a30a89863a08e8a3a387e21f78be22028ca25db8cae7f48f5a379858e3598d62007800e00b9c4225683463ae8ba2127835a54297f257b524f60f8be257d8f260d38ca25db88ba60789863ef9ca23a38e8a30a8c3a312848632e924e1c29e061f783969b2a8662e8847a6cfa02a6b88c0232b5e0760f95f63c9834e2029806605884a7bb434f60f834e3eb9e0657d5e2f236a10a7e35e075db97ee60786ca2f8917e1bfa2ca6015e0341ea2a1491de9a74c86327b14caf3d9a5ce315434f60f87e2544983e60795f68378fae5fb834e21398151bee02a11e434f5db97ee60786ca3c9984a1f887de32886fa78087be1ee86fe5fb8be27a69ec66ea863218d8ba274c9f022a2a02a03292468cf824231e834e764a2ce32b5e031bf9eed1bec8b67bb9ca212186f977fdc4e3d9517f328a64645fa75177ec69a991492b024892977cc36687b5deb03da2bd57dd5f66074caf32b95ed778cc764155dd744e912e1e757fb0fda2ed5fdc0f68b957f35fc97fa85a97f5774e4522365dcb317a2b576fc76e1f55dbb31aa8f9765cc7275a5d7f0c39d9d738c84a85758430639ce160ed83a7825837862a4d9602e112862a2d1600c3f693b502732390255acc0fa899a1ed57fd6b260d9802602a69a57f55f76108fd6611501f40788d932bc3160c395f5316cc5a32b5d7b1b48e6e2985d772f1893e2fd5d132b8848d73fcc724155ca7544980648695f9696d6ae22e984560fd8426078fea60f4dcf028896a042a53237350cf27a9a5907ec63202aa00a07e903a4335c3f2648de5707d89a62d9b673fb98c9666ca168ce526710d81f948bcd628fc501319ba661013c04ea1d8596770a01e7854f4b2e887ca9dc4edb12981420288ff5371cb2235182ee8168e3ea564cdf16586fd136c7ba6fe43231eea645013ce32a1d9dc2650808677d85a27828d4616584da9a0a67e1d39e1e78a999a759806a1db9e0e3aa83222578f4a01343233d28eaa01a8b223518cde3b6896a4999c3240482ae0c883a204b4cdf01a8d466d3804e45c8cde48b8dc5666c59602199996d3c06a82059a3165a01d667c08e666c782136598f02d83ca047598700781c54cbc2ee4cb597b052a0bd650d94272b5973a1d9e2165bddf61699dc1650de2216b9df5636c59e77d586316581cd5e1cb2201a96eb0bb8eaa1d6a05d1b7c1ea0fd818a1b782764109046825907aa094503140a291589cfea6a85357121935554cc48684d546389888d9516cbde2b6a4ae910536346990928d24d57355890291c84c549dd276935535f8fd8c4a826535b8fd8c4a8f25357085a6bd486c85e86051ab31a83122149289223c852427a40d112c372) (ReplayFast.packedGroup 6 0x1db8841250c7ba1a59bf9230c5f6043400300084be210c54a1af81721d5c5ea8a2472336b869a147460b2c58b1291f41fb1178c222dca10a12540af1178491000c59e04f81fa6e180ae380a28243690e240c859e04f854a12986be05c874e2c387866d19bea01682ee0009bca906a01e27785f60688a1209a9bcd000ceaa44088de353900e4878d8600040af02b88026f183226f9455f380a28236290e64518e71154cc3a9dd41fb07e9b8513ec5326e341fb02b88021ff859e04f874e1e19b466e69bea0bb860607e87961f7871e40290ca437a6668a0a6126f79be6336a6b213e85326f541fb6e686066f1859e04f854a1af81fa39aa28243690e2400903a6e59b0a6d7807a0f7a2461ab9b2a22f824e02a926507ec6066f184ae15286be05c8b162c49be68a284d617d8e0a8638d2a6f58d8614c81fa85d977507ec13e23088c61a884366ca824e07e4377135810d02bc59e04f80ae0dd9b861e19b466e69bea181932e81585510ddc59e04f874e01783760bb9b4502bc0ae167813e1d39b4601682ee6e183771d58cd615740af6d1859e04f84a601682ee02b910a40290de15785523398602182900e027850e1ee9bc502bc2ee016870e167813e15284a605c874e4cb87224418cea3388f1615790da3ff809e8a481da1528796027a6760dd84b21678c3e30e8b122c68b8699c850e1a58fca21080ae081a4222509b0a2c1979e51b86e266d494309889425084b0721ea0b26ff4943098854650494526fd40af02784ee2c18b0e2dc8096134807aa53976e604981a6038c9203a8bae25080ae2db629312c8c3e30d8b122c6816e01084d2043628b167810d8a0c612997626701ea929898c9de906625f1eea671891c2929c96243023a8d6667623b2c38b1aa1c622f257905d888cd8ea45620318686e96e5c61e6e5618f365a18d609cb2227c9825132c526132516725a9165876c2ce32e61672c58b0e85961975878312645618f2c58b12356a479860c5ea0435e633828e99746c0722c48b1a052a835734c25a2799d19730defe73585ae7b15cb772d85b216e859e7985cb772d9cc21669cd172dc5a216d9cb56a7e026485a199684da9e684617333c8cf63a5615f2eba201855daea84fcfd66b961370fda7912a0cc9e2e08a823135a9f5899a9d5a7c29e82156875a78ed25a1592764998fe3fa9929842e15632e60f722fa6d6232482331fa605207c8222075d1b137896645a91ba01958ab52786d262d549362a81e65244927249a44a746490325a890142ccb9e42c60f33e0a88d459c0564595ae312c9ae1835cbca936487731b88757e0c15e7e057873539785355c06e35541df2ed81dd38bcbce38b584b3ce9849137cd4613760cf0b0a929111c1ea111606b174a0690c8c69a0c8532f1d6932d830ce0a8674bfb2ed8bf982fc68ea3f60bb317a94982dc8b29ce60b301ea919828c5da9a05c5b179a5e105ac16a9ee4e2b05a8e295c4cc825c4581f71688891b1c6d21b1981d6aac68280e8d0698946b76aa86b5825c8de92e60932f2a4ed820cf82a13605f323a781816cbbe8a0604f31ea79d64dc86e64d603f83fa2a1234c8d214780ce813508f317908d7dac3f6a015d2b7939c3b17f810d1b9c8d61b9501302e90116d5c69e98c53e73529f69248cc8224853c316c810d21dcaae21d53a71a4a6394dbc0e213c97dd4cfddde782861e78953277e28b9e86b53033a39c394bfc8ba3a3822a414494f8d6804225380d5110c1f62198441222c88a4f093890cfcec23b1833e52551d72f9848d3a9cb9e8ef4d1b3c48366475478f866878e2ce4c5b793976d107e42a469919231c89c632388f649d92da10789f9222e03e4c4938a316936e4bf888a83793dd222c01a00f803600aa6fa316936e22293ca7a49301222d33e00a8d0e147803680f82422178c5a4e981f622288be74a84f24c9488b4e981f62228fd64f793ca3468d0e6d5488b4f2a03e3468d0e6d5803600a82424e98d1a3438ea6233888a4f9603f4e293ca316936e4bf9d624f75fe331f84867f9436f07d836d7a4cf262025b7742e84916d5cf823a6a41d222ce6e2229d5557bcaa2463c9c646353b711f837e4ed53c33fa93d12fbcbee6d253b722ea521316cc5a6d593894ecc2166dd4a5f2a989c624fa42a297864e18a86427a444eb9a384ea71053af22da97d4e7c8b68268396a5e534f3bc8b354d2e5ca043508f423a4654c7caa646351bf2cb93792d6c35e2d64c5b4e293d231692c24b58c9a9a980e24c7931284c87e64d2518f31b8b0a23d8bae917918e46f89f63e58b254d1c6e2236531f31692c248093034f792ff3f593d14bad07a86452030df9f45316cc5a48092d74ef8fee4f452030e88b2e48093ae49392e1480cbe27f783660384c5b0e8a03e3168fee480931e4c08f267f8835a4b28b2e49392fd480cc5a3fb92024ef4faf239801a00f8bd63208fae866520380f8be23268132424907a10183a2006803e00d802a2cb92024b593b64958f264d187de)) (q (ReplayFast.packedGroup 6 0x33f8d6e3df88b6312839611ea9463ce8c3a32887d61538dcf4288be21fe454f7b4958a679849a0c3854e0a1829e767810e89085e935bc8b60e58f3a30e8ca2120847e52886d235b87d60f990a135bcf826798f6a1c3883244d914e2364d4320188b6312839611e8f3a33696963e08f6a1588d4212099e652897d21b888da7bb914a19a913278d87d5350cc4a20188b60e5847a5a58f823de8d329d59d9e0c3959134ccf3a1f5869f1a7a71d33fc80622d83963ce8cda5a58f823de8c3a32898be120951e0c39d9e9d5834a1f58bce428480733696963e08f7a3da873e33f88463ec88ba0388d32201988662fa1e2120913a547906a44b8d379328b52781480720199e61208486551946a0d9830e1b488da453915241e906a108a1ee06399c27e999c934ccf825a58cda33f8fb222e80e23de873e34c847e34d880667b4d37621a5b25474d335a58c5e32a8f823368cfe2118fb222e80e21178f7a1cf8f6a1268d32621944210087128789d3a44f83de421a23671a4d333e08d3251a88071c488067c54d333e08f6a1b488da452913287899ed33fcce63e08f7a1cf8cef73880e133acbd63c98c4a30a8ca236a9dfd339cf8267b4cdb312a3f63368cea339846d33acc4a8fd8f7e3e08fb222e9886338de26338846a339c37e1fa4ce3a519df618d9bfa7774cdb3e08f7a312a3f61cf9e0e1c480e1335c64e18d9d3aa519ecd201c84a1c49f0a1179d3a18a86422368806233d13245248431849dd11ffc39611e47a371885367be475f3de9e6697b875e7be9f06a408c023578efd1bcc67a9c746eb1509e511b9deaa13ea0ce71b852614d9e76a4d9f25158c396085847913edeaa7bb852214c852e79d9f26a4e9c6d130c8a290941fb3528cfe391410b3dc8402478881102ac45e0a88495027c85a21898cd000c10a07e86be05c9c3a0278c3a2e18fba1d380aa042884207e84fa13090aa43c90a643e80026e986e62359b466f99bc66d785621ba9b29158c68a7fc845e1ff881623385626ef46e71d380aa042884207e84fa13090aa43c809e0009ba61e89be66ca86e61bc9bc609182626c29f826d74b136939a4a3f39a451bac24e18a86e92c1cfde84f471f3f5969913ec10a6e141fb2c1810b2c484fa02a809e0009ba6042976e1748b0e6f79be66f58df63628d32372922a47e81fa391a2626f2410b2e08b86165871e8079b466f58d720429bca01684e236e807a6aa9b0a6ca82623734b1302a87866fa8f462c39ff91c7c5ba6f744fb13e80aa05c8c2230d819e28f9bde6f289f25ee44fb00084a381a9ba502ac0026e984fa128856a02a85226e144a302a85226e180aa14c84a202781726d19bde6f99bd61db878637d8d920679bbe6fa9bca3aa8d422c888de33b917248c44fb16e9bde16580aa14b80026e9861613e8d5a80b46179799b0902ac0aa6e6456b174810d07ecdf627c8e4502ac0aa07e8da2090db8614f9bd507ec0aa07e851a02e82426e141fb02aa21a1f781f9090c53a6c241fb2c58b0e6e1853e7fd9bd502adb460009ba612d817230d8b0e30880aa04282426cd81fa15aa9828078d7a28f9bde6fa9bca16e9825090db0a1e180026e980aa0429b46151805a05c9bde6fa9bd61db871a0679bbe6ca9bca12a82ee04e80a22378b223fd916248c41fb2c48b1a01ea655067cc362c38c22906905e2648a39042c4b62c58b123858d7234a40ab36880aa1519bd502adb0a33c80026e9807a13885d26f780026e9807a2c48b1a12d80ba010815e6ca8da26f580026e98cf201e84e22c48b1a12d80ba010856e15a923a1658d866d1809e34c8796016874e2c3876e1e187da6f99bbe6fa8df618a84aa0bb8eaa1c7910a4439032489819e4cc92ae8af9339027db4602a88420009ba612d86be05c874e335815e98593a61a485961ff85fe8639b566e69b866f584fa13090a642d90aa43e902a43c86162359bc6336881633c9bbe44187966d78b162c4845e233a46e07e824209182920a8809e6c29bce25b8109185c4b61afa61605c85fe8639b9a13e9b5e1a48ce26f186165dc4ce398585961a4a5de07e44fb14884f9336c0026e984b61afa61602a817217fa18e1a4815e3888b162c48b822dc8d2a1828e5235b9fda1e48a7a82fa79a6fc9bf64339bed335c0aa2108cd63369b86165874e14884c242a90f26ca824e8804cdb33580aa0009ba61af817212d9b9a17f8dae1a1860a1e487b21444cd702a93c26e140ab0009ba638884b6335876e1e18cda1a383226ef9bea6d19bd66e684aa0bb805a14c8d8e3389b2a04e861a02aa91643093223fe4ce301684b63888cd66f58b122c38b1a057a6164e984d21ff80424cb809e02c910a6c2917240a826234d810a88b9bc9336c7861db80026e984b63888cd61d38c3e30e88364e98ce26ef9bea6d19bd66f19b2a3369b99338ce2212d8b162c48dae1a18d2a135a5b9336c2ee1e6853288890fe1c74cd72c58b123658b6f3598d292c1c5b26e14843017805a6d040030009bbe) (ReplayFast.packedGroup 6 0x2e995aa5bf8c760c68ed26d4911d1d7cb7e2118bda2f58bce1d7970a3f997011d7cb92189454f21780e10fae33e12343db153875e0f684921238ce62f88c2a32e8aee8cf96963e08dce67b83ea56443db0f68f8242a88b23739e1221499ed42ac75e1fa50a7214885e652475f3398f82429875e373885221787e265250a73de8f82336475f33996961538f823da875e1f8978a5aa90a65e6475f3398bf23c983da3de8f7e30e8c2a32887e202383d20f183de42ea6ca81e88061d79eb671585423d98b6e794475f5a58ce630a90aa14d853214a9c627089c4a1d7831a43183f63b5a6aa66250ab3c98f7a30a9c7a1498f667a08b6f4318d7aa4748073d6a4de12784ae2db408f3c98c3a7848fb278990aa782866677790c27878f5a201a4ce023a935430cdbe14d852a3d99c3282c9dc142ac6023288f9e1b590aa777869619f8c867439df636881421579e1d42ac52e14c852270c9e1ea4e9dc1373c54e5d74ce71538dce339975d40ede0e782865a42b4ce72148ce5373c3da15396963e08f6a5d7903a67d8dce22c99a6429e1627e34dcf3e0903a67d9696153975e3de8c2a7848dce429873e73899a5429cf7a30a83d21bc9d9e0c69ad1373d59a124848e0c38dce600503b5a5854e0f6975e0fd8b3a564a7da3fc8f7a3e08f6a30a903a6799ac28798bda82b999622c83d2784503b9f69aca4278be63de8c2a40e509f30aa21140ec3d282b4dcf2f1a33e69e4b3b0c3a09120cc64220443db5a58f820f686be2ce903a20c98865518866427a51920cd03a1fa8f3a5a58b3a0fd83da1af854e3da8c3a328885277488da452a00244c813284a8832204951e0d6870e3738fb21ee903140ed6962ce83f60f686be1538f823da8c3a328903a1f88bf222f96b69d49eaa7748ed6236994a61a914a18ca48d40ed6962ce83f60f686be3e08c2a40e988667d88663fc9dd267981e6a5b946940ec7ee0e18f3a5a58b3a0fd83da1af854e3de8f6a30e8c2a328885277488da452914e44c907a20c8812496870e3738fb21ee903263498b23fc86f22f68cc262f503318c86427af4dcf1f5869e7844b3b0f686be15396963e08f7a30a970e5b1884e1d78b3a37387e25d98ff28849755373d70e1cf96f222f9ce12cecf825c38c2a1fe94ee7f9830e5d588da31792ea453475f5a5854e3e0970e10086be3de8f6a30a88da452914e44c907a878925a5bc974a1bc849212382ce8cc46f30f983d21f8a0ad0f6c54e5a58f823de8c3a32886f20f68b3a0f983de0f4903237393164c696c65aa884e1b284fa7649e9a3fd9eea22f875e1d687e29bc9f05373d0321008f7a3e08c2a2148dce40e87e21cf88be738978940ed7e69f6a0ae5f24dcf3de8f8230a84fa3ec88be1f88dce634a7da82b98b1373c6ca7748dce7a650333e098865e6970e21986ca0fd84fa7749e9a3ec8dcf1939f012cec3da15396963e08c2a124848e1fe8be232ea33e2b88aee0b197de2ce988655199ca5c3886673f4b3b1008b3a53b951e55c88528434b3b0fa96c65cd86ca0409c610fac30e21490566008c722f19a5d0f6cca230e8f825a5854e1bc8c2a0f687fa7f99e0a77783ea5e696aa54097d2214830e86f43eb1b2852e62f9886772951d0f6c3da3de8f8230a9e0a77783ea0f59c3214b979a5aa977a214933e3ec9e110fadd660c683ea2cea1a24318d7694e8efe336c7e21cf43eb5f286ca62c43db0fa8bda0f69e0a70c9d66777831a14b97c91bcd0a21a786f22fc8bda0f687ee3c087b2201de0e759875a78a46f31a787ea1ee98391a7d0a20f98dce124454f3e08f7a3df8c4a33688063ce839622d847a1538caa1a7a9461bc849a0a1829e3ffa93e402c0121d190031f59b569c74fff17a8cff93c810d1bcc80622d8c4a0e5847a1a78cda11f8f3a30e8ca20f990ba42887d63ae9af22a2a71d1a7c80622d8c4a0e5847a1bc8f8233688061538caa0e588b63128b9233f8f7a9d592fe222847a15881da3cea8665a5869e0f787e23ff8ff6764942e5f0831a48397ca95d97bd3ffd7de1b894a93aac5ee5b2810d33fcc4a22d839634c8479153c80622d8c4a0e5847a33696961538cfe3aa8ffb22d839634c4eab312969633688061538cfe4bf888a22d839611e85623cea8661ec8eaa2e494a20f797d21b886f23fdceba0048f823dea7567649c627a685361d7a9367be4eab3ae801231292fe222880622d839611e82221588f3aa198cda3e08f7a30a84821fe8be230c8cba9c7a02a2b993a685d867a072a5faa35a93e35bde4e0434d43a108e6133fc8b60e58f7a3e098be1208486547830e33fa756a0a87067644cff3ce8c3a3288d41153c54e20188b6312839611e8f3a33696963e08f7a3df8c3a3288602213a9466798482551830e33f8d4337387d533fe756763862e1ec9d85153c80622d8c4a0e5847a3cea86633696963e08f7a3df8c2a3508cfe35b854e3aea75600f9d9e0c3831a562957e1218bce7fa8b3a8689af2254a545153cf825a58cda2018d42))) (q (q (ReplayFast.packedGroup 6 0x7848fb222e8fee33898791bac6ea7ad45630f983da15886b73e08f7a312a3f61cf8c2a7f98f7e3fb9e127838fb222e8712338985d158c3da30a9fe640e43e70f68f823de8c4a30a83e61ad85628fd8ff6402a756a1f90aa7f9801a42b8ace40ecfee5d34acf30a9fe62118f8221988522b38fee54e4acf31d830a0fd842a41f906a30a9fe63e08ace8168bc661e99ba40ea3d29daa4cd42bd0ae21490cb3fb963542bcfee56f50ab1ad87f9402cff631283e6158a3f61ad83da3e090ae759900a0c390aa43294ea3f994e1432c8523fa954142ac8463e08c2a2f5801a86890aa219885254592b240e50ab2118f8253592a6213903a534500b31283e6158a3f63fd90ae21183da3e08c2a40295aa21395a656f90aa3f9a1a22f595c542bcf7a30a9fe634c50ab312a3f64b192ca3de8c2a40ea0ae5718bce3f995bd40edd729c7500b3e0885258e4ff731283e6158a3f61ad83da3e08c2a0d2900a3fd8f027f99d663fb831a0c594c9402d03a3fe94de21495353fec30e7594ff73b49db60c68316530885252e4d773fb8fea6b54d332f3a0ad33bcf026419db63fa96920c69ac52e4e71e0e58c4a11e8f3a3de8f7e3e0a7560d28d329a845631ad83e62118c2a2e48b1e0d287fa1588ce6124848e3fe83160c694cd158c3e63ce86b61fe884630a8eba00882fe15884921238be230ca71e32ea33e29c8daa25645632e48eba0bf803e004802e12e8f820f98f3a1ad8b1e1fe88463129f9a33b8cd21588be230ca71e19e93a680a8c027e98ede0729f86a358cfd33bc3da2e48c663b4870e35d8eba0bf801200b86b60f988463e08f7e1648ff60a7828633b4ff7402849935dc3162ed911d2e4c6b60f988463e08f7a3df8c4a2e490aa12e8eba9d5802e004803e0bf8d767e68ff6334849a164829e0a1a93ea35a4f257c884e57a4ff71ad90aa3ae801221183e62e484ba3e08f7a9d5803e0bf8d767e6a246121900a4bf87fa21183e63ae803e3e08f7a9d584ba9c79ae285d867a373949657686e23fd4d773ce88463de8f7e3e0849240ea09e9a39fea35d8d2a36aa71d42acb920f988463e08ce658e8852570503b58c885256e4dcf3baa09d33ae0b63ce8c2a1f587fa1418be230ca71e32ea33e29c8959339cc4a0e58cea11e4b931ad8ce610d886621484921238dce2118f7a3df8f8230a903a0c392b24ad95365458bce2e4a09d3fecbe232e82ce3d74ce73398ffa37386b6123849240ecc2a3d782ce8d987f9373c6b612384920f98f3a2118f823df8c4a30a8ca20d2a87e2f387fa3738b2e9c78cba8cf8eea4859c4e75c82ce0ae82c62bba90236b8e0e315900379a8c593fec6b60f988463e08f7a312839611e9002121900a3fea7569c7867a3d7500b3ce8c2a33a8eba6bc87fa2f88c329c78a7232e50032118c4a0f9839611e86b63e08f7a126829e33aa7563d7c8d67644ceb3ce9001339c6b60f98f3a2118f823de8f7e312830a0c38ce60e5847a33a8cd2126a9460a782864028cefa4fa8d693c950e213950533ac8460f986b61fe8c4a0e5847a3cea8663de8f7e30a8be27f78c329c78cba80a9b5629c8daa300898a3a68d2a3b78cea19e8d7a31594f5339c8463de8f7e3e08c2a4a994d612494de4aa884e2f3a09e5348b9382b8eea75ca5551adc3e60f68f7a30a86b60f48b923398cee1d78f0276d8f5e40e8fea5d1503b1208fee3fa9abd3d7cfee0c68f5e3fa95c53d7c4823fa968d33bc7e20f94ce71f88ed23b28f7a0f48c2a1d796e21208fee6af4b933e08f7a0f986b60f483da30a88521f8875e2e48eca6e84b932148f823de86b60f483da30a875e3c09db62e4831a3fa963d2e4cf823fa99d91adc3e60f68f823de8c2a1ad87e23fa97962e49e2a3c08efe9bc8d5e1d79dc278783d61509c312e4cec26e88bda1d7a19a9d59e451adcc4a0f9a3f63e08f7a30a88521ada7561f8875e3c096e278a475f2f6a0ad1adc85231283e68fd83863ce88463de8c3a30a8ca21f587e20e19e0e42b875e78a8f029de8efe9bc8d5e35a8bda82b97b60cb9dc27879e22428865a40e86821a186b614f9d351d7cec25b8a4ce2f690c6866454f0c39d9a2009d8d0f9cf823de873e0f9884633b401b00f801a23983469aa43e715388463de8f8230a83e61d78b923399fe62618dce3ba8f5e12096b64bd92f285d4f5f30a88460f9875e2e48ce637380e22168f822cb936a21189863e09d7261f4dcf868a19a3b788e63589c2ea1f834d339cb921538f820f68c4a3398fea5c24ce721187f211bc37e120846d2e4c3da3e08dcd1d7c54e1d78f825c1475f03888463128c2a2e4846e0df875e7f987f11d7c3da3e0875e3394b930f68f822e48dcf3fb99dd339cfee6744b933e08482675875f0f68f82871953d0f9c0e2216854e3e08f7a1cf88460f68c4a2df875e339846e373879a0f987f23d78be27c68b923b49875373cb7e3128846339846e11e8b7a21188d63f184327a683e61fc829e2f88499339cc4a3e083da15380e2216875e) (ReplayFast.packedGroup 6 0x5554cdb27191e28784ccf1e587e92d2c08e63f43af1ed83da32b84028a89082466907e41a90760638c2a2f88f261588cba2a88c763de8f6a3238a5a8f189c623ca91e477830a2d283ad2e9c31a0c3955129dc00e8e246f31528172169a88670a43e702383e60f686f27099a3d1bccfe668e43e71ed83da32b808e30a83e62f9a1fea5ba21232e992629d8ae61008f7a30a9722681a13239e80e21bc9a2d29dcc7630e9a0a5c8947a84c9d6a06380e26879d826d2989a3a388b229d90510f9d9261ed83da32b84020238c2a0f98cba2e98ae22b68cd92e9cc2a2e99fa68cf808e6829a1e33394792e9cc2a02383da1ed8cae10083e632e8cc23da8ba62bb8cdb555830e31da2e6334da0603e94792e9caf612195561008c76495907641f906a6828ba6688a7e25c64ba7323830e10089c64778b5e95e9a450f9cba62f3a2ee554834a0c383e5333cc8e09187b60f68cae1008c763da8aae8a889c641da05e4778e6a6d6848e69687f132bc08e3e099b12e4c30e03e91c1234cbd6158c5623ba8f65210c3d212748333e0808e3df8c4a124849a22d83963398cd211e8eba0a1a9460a78012a4f9c291edc08e59447b30c5964d158cd62357a19913fc40231ca05e41da2250f9cf0263d9db50f6da4a023c08e64a808e30a83e60f68fee87f99190f6c08e5b5808e0f683e65878fee0389f8e424909a413991a41e83f630a8be6a5b8cba2a894468a8990e9749fa6644990a07aa4a25df44fb0929c550f9c7ea0f6c3da02399250f6c3da3e0808e0f9a7d65b543e70f688462618f8202387e23ce8f7a3df8c4a30e8c2a328839611ea8664e983e62f88cba8028ba229d8daa80a8d2a6cf8c026d5a5fa3b78e9a35e867a31596ca17b976d0f9c8463348fee639884e61343db0f683e63fb87e202384fa6468f3a0e5a866261808e3de8f7e2f88b928028c327678daa34a8dce865952513ec08e30a848e1248be232ea33e5df82c6642a14e54943e70f68f820238f6a30a88b622c87e212384922f88cba2b88aee0a898525b5961e63a9526644990e325a2d631d83f607d89c64249b2647643db3e0808e3128f6a30aa3f67f99e123ec88b21f89e263fb952263996d2613835e101a12a42491362048642210408f0f683e6023856213f84fa1fa46e783988d113ec6e60f683e6023856213f8c2a1a78b7e1ef83961f184921238cba0b384fa53f95e277896a51a7cf263e08f7a3df8c4a30e8c2a328869e22d88b21ee84921238be28028cba8cf8c320b182ce0ae8ae22bb87b21ed88320d188063d98b6e3154833002800e2568592937a72a17d8cad1edc7b6002800e2568592937a72a17d8f66973a7651edc3468d488062498f662dba91e97e90011ecc02200b80120c1895a164834a6a7a4de9caa8d6972a7bd1a7cc3a32887d6339869e1248cea12346e73e083da0f9808e15884fe3de873e3aea7561eb87b61ec802200b801276786e63fb883253e830e57748332618f2630a8be232e8c3229c8daa2569fa62bc81ca5ee942661095e113fc8320f48f823de8fb21f8873e2b38f263d18f7e30e8c2a3288f9e0f790ba3d6a07a2db8cda3fb8ce27949c4a7a29e8236485360298cee12088be18084fe47c90d24518ccd33bd7821c4978d338c75276c9d8676a9c2236285360298d3e47c860219388be1179d01336df1671a9f0e7a98d8a14d80a679c8d3e47c86023354acf2fc8f263de8f7e30e8ca23d983c67d1880520ccf7a3e083d276788327cc875a3369f0920ccf263de8f8230e8ca21f883c642e8f521cf89867c28daa1d49e7612b8d7a86e456302385620f483da20c85632b383da3fb85620f98f7a30a8ce27678ff633b9f3234c8f013fdd68e0c39585338cace0f683e615887f23388b9235d4cef3df8c2a3b08ed23e59f2a33ba3327108bce89d8a1295ba5a63834cef0d2968675f957920ccf7a30a8831338cce25d64acf0f685620f98ace33887f222d9759338d692778958d2b3c3da0238f7a30a83d220cc75e33b46b78bda4c23f645633fa83d9023c3da3fa83da0f9808e15886b6312a3f630a87f28848fee5a346b73e08f7a312a3f61cf8f7e3da8c2a3fb8fea1fca3263ec88ba88498ba6789992647a1e27c58cd677545630f68fea0f683e602385621ad8fee5d4909e53aa0420d28ff91adcfee31d8f7a3da8c2a3fa83f67789e123ec9e261ad925e84c8ace5619abe664875e22c830a62e842a41da00244c88329224acf427a04255e46b73e099e24279541158c08e0f68fea5a4408f0f983da023856230a9fe61ad8f6a7848fb27898fee56fa132101962222c87e258394ca9c090928009136452881218488d91adcf82432456330a9fe60f983da2b383e61ad83d9023c3e60f6808e10d8562338408f0f683e63fb8c2a7f98ff6158925e778a13202387e2560408f7848c2a7f98f7a3e0873e22f998254b8bda02397813fdde123fb8c2a7f98f7a3e09702778953a1f88bf21cf88be023978d338cc2a7f98acf312a3f63df8f82)) (q (ReplayFast.packedGroup 4 0x625a1761419e261f58a569bd9a190bfc3da1ed8cae100925641f91c68f7906a0238cce008830e00f8f7a3df8c2a0f9801a34a8c3a3289fc268b8bd60bf83ae0c39d668039dca816a76a0d680da5a89dc2937a0e61509c350ebcc4a8fd80e10bfc3e62f58cae1ed808e0088cce3c98c3a3288492803835a2e88daa2528952696995a2ac9951006d3820068bbe8bb937900fc4ba12d9352a1f9d8e7599d9a200849222d9d9d008c08e0f983da33887b632b840230a9fe6495907e471a3de46f803e0c3911a0088be23338f2631d8c3a328a2e60bf869e2e8935286e8daa2528986654884603e9de251584865b942ff02383e60f68ce21ed8cae1008c2a7f9925641f91c68f791be00f90768008be232e8cce0d6a2322f182fe86e84be6549fa68cf8ada655945665683ae65744bf7f983961ef848e261a33e3a297169c0988d0bfd3724d4a33e0e5848d00fc3da1ed8cae0f98ce20c3840230a9fe6495907e4468022471a3de2f88cce3c98c760238c3a3288cf2158a5fa0d2995e76ba2e61a78f9642c97a21da8526761402330a8be232e8f2630e8ca212e870e3ae86b6008803e0bf88462e8898636a8a721d9876286e895a3b084be97e8dda25f8d81338c08e) (ReplayFast.packedGroup 3 0x1cf87123d18f7e3128c2a8c989867c2847a21c84327a983d20f78ace2019c6a12f9f0e029853679c8d8e34f91f10f6c3da32b8b4a023a1325c844bf4858b6d0ebcb4a0f9801a0f68cae0238c2a87f97221f8a13203842ff1ba9c5500fc542770401b0068b49008ddde4309e1d006c08e555802233383e63c987b60f68cae100808e30a830e495801a41f91c68f788d20d2995e20c9d65006c08e1ed8cae0f68cce008830e00f8c2a10083e60068f260bf996220c840249590768008f7a3df8d2a0c38c763e08c4a3108f6a6d69b62759a3f6477a7565c79de20d7843a9c08846))))) (ReplayFast.packedGroup 2 0x5077888f9678a44337218f9671f43e72f3a56d0f6d0762d58dfd0ebc00a8ed408f0c397f5006c3e6006808e0eb87e265943af0eb8b4a0f9801a2fc8f263e08cae3de8f7e30e8ca21e587121cf83da0df84323ec88ba7c586e67a98cd6707443330e8ca22fc837e4808f823de8796))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14524141822477),(1,8208973690593318),(6,66975412),(8,4494256556348096553),(15,11291496567305),(19,22859012653),(25,6056748940984852495),(35,1659192255990739473),(39,17478118047287),(42,15421264446095),(43,15418840658063),(56,93238),(60,8670640976530582),(65,4761187166361750532),(66,591164467545044962530333),(67,88108),(69,7505286945907333),(75,26883465353),(76,19662509981209),(77,8952251351343631),(83,14039614823044),(88,7261954095783558),(90,27702433451),(93,8987504601816591),(94,31329689737),(95,4205392174315573398),(96,8706577226096265),(103,8319551822711436),(109,3500891359399975558),(110,1894291770786889143430),(115,27425579149),(116,32677152940),(117,33350341350),(119,11969020128410137),(124,30922333351),(126,1967304210646059524),(128,3500504125148569220),(129,3500961728144154244),(132,15489718362759),(142,14179607584911),(143,5174290599591316502),(144,15971281560105),(156,14038137638532),(185,20438914697),(186,16385488820878),(188,24981040671),(189,12390349482628),(190,14592735267477),(191,8174203805127206),(192,16791481903653),(193,12252775786643),(199,203411527983025379720301572),(200,62750375),(201,31871062573),(202,7612284111496840),(207,1811046918475095534096),(210,28501422229),(211,4602448570858699938),(213,19246962976785),(218,15487026937497),(219,10071468406488602),(221,30783392300),(224,4439367835569164935),(227,6838365632402564),(233,37587527688),(235,24199113351),(236,1551522721221557243621905),(237,31855302285),(238,26883205769),(239,4259152724754768524),(246,19597012516381),(249,4403444866954113170),(250,7931629024918680),(259,11016496292491),(263,1127235968512134779421),(264,38125447180),(265,17139791915668),(268,16799263422984),(270,19657937923086),(271,19662099985430),(272,10068167992557082),(273,3876957338484241),(274,1172956300338697876497),(282,11016497343630),(283,15487425393817),(284,13078217176206),(285,30253593233),(286,13078081645710),(295,16791486146613),(296,31864998442),(303,16868810254501),(304,917867026478157557998724),(305,20075359784997),(306,1025597568214206517764),(307,10280715588487684),(310,25681284751),(311,11407237869474308),(312,30646815364),(313,30648912516),(314,15490522110117),(318,5849956720320013),(319,577144725770896227449369),(320,11971292036370964),(321,32811073661),(323,24473325190),(324,30917876903),(325,30915776134),(326,30917873286),(327,15829952974470),(339,1644827881931090967065),(340,66968787),(341,4295746193206367394),(342,10492233332577802),(343,1164148172610763511306),(346,31854512684),(352,12805221734026),(353,16105367754923),(354,16103756617354),(355,16105367230090),(356,16105367754378),(386,8636626986706594),(389,16314881100296),(392,4295286040600321071),(393,33344805934),(405,2787442124183145030158),(429,4402315050629652),(433,23098318353),(439,1443935918967503377),(441,595841864647711284180635286),(444,3158299949107268109),(446,4312491818902959254),(454,31317642895),(455,34124104220),(456,16449638321798),(462,4439367833563511960),(464,16654588274322),(465,16655125145234),(466,12116950012453),(469,3176526769721464333),(471,4476100595317551764),(483,7755433906367141),(487,21311373730854),(488,8174887218729511),(489,4472477100292633),(492,7463492050235925),(496,26881365641),(511,13081304183950),(514,34290103983),(515,17139791915541),(518,6732746084398735),(519,4006951489216804523),(520,16455824425693),(523,25550480554),(528,8597240910524981),(541,11689812091492881),(542,12803062398519),(545,4155541796699674),(546,105667),(547,4474699276319),(548,17140733536921),(549,12875151531693),(560,16241463466028),(563,164667),(564,17144227412181),(574,10071464107324433),(575,11406618723912196),(576,5840366359381545476),(577,242182544929079690695019524),(583,16798347274957),(584,14872049166469),(585,4494255456309579973),(586,14595962014357),(587,31326309001),(588,15696547383940),(589,31865277069),(592,50155151),(595,486905852586452683133096068),(598,15833181032070),(604,1155104911853104697926),(608,4439755275991616150),(609,34290916542),(614,32132126375),(623,8178263236616840),(626,2254899684729696790),(629,2198916836179791387780),(630,16451657373322),(632,3507137474295722448453),(639,142874867941064337879630255497736),(642,4511953607518947994),(643,4511953607518925965),(648,22280833894933),(649,3446882592060413062),(653,16245767637132),(656,23801450149),(662,11686650724760081),(663,3083782787208475611695),(664,1984368699292531217),(665,11759150042456590),(666,11759150042745870),(669,24199113355),(671,2273263210943633775766),(672,8811239142405263),(673,605631542721451687497252506),(675,16383207118022),(676,14321487285390),(677,16383207117966),(678,16383207115918),(679,16383071587470),(682,24202298039885),(690,2356470166655635893391),(695,16383071298190),(705,65076801),(708,66711616),(713,11970670340647492),(714,1660426737913969177),(715,17141404632728),(716,11970670339852308),(717,32805067465),(718,2181927297017459737),(719,16797136153241),(720,16796599290004),(721,16797136160916),(726,1126911498020117295633),(730,4494256074919088309),(740,2572105193628172),(742,31332601481),(745,7469540847139349),(746,3418735993173004),(750,24202299085329),(763,8986473002528409),(765,1090054354851257924121),(766,23380213643801),(767,38150093332),(768,4602520039787431074),(769,11757294752402446),(770,1018473647945519507741355025),(771,1608465942420143176698900),(774,310071218169265385156247110810),(775,15212553781407),(780,17281662946454),(789,8174891275718697),(790,8315629569382440),(801,4439649723683007655),(814,30256771280),(815,15491464773785),(816,30256771232),(817,30256767136),(818,30255718560),(820,13763239490057),(822,77443275807929715609308138584602),(823,46488621),(831,12117758003340),(838,3811435706829984263705),(843,3699789372880132742),(844,4476100939863124116),(845,2864291548500549974553),(848,4277660736071227532),(853,2960444330364965),(859,16241464002700),(861,33344780865),(870,2153215047963650632836),(880,16267907648),(881,553523470874360902855172),(883,17141944658580),(884,213845),(890,28097992845),(891,65131208),(892,15491462938257),(899,17556546373836),(900,8354875116201114),(902,8425243860378778),(905,17273598859435),(906,27291900075),(907,7931148401453193),(919,8354738478354604),(920,62232748),(921,8317003689433134),(925,25168269057070),(935,34154060974),(936,16448965138058),(937,34274623127),(938,31721608356),(939,3091922545385173437460),(941,23801698953),(943,1182864974000693092902050),(949,2291252187905562),(950,7009926146103710212),(951,17556950864097),(960,33350330548),(962,16383207119558),(975,4169151857939541654),(976,66711776),(978,4006810751185267846),(979,13237654550507049),(983,12114509200916),(993,8847113526539938),(994,2347050046295766572186),(996,2092666194026312209),(1002,13449173917031486),(1003,17139791922840),(1006,34291182830),(1007,34291182782),(1008,34291178686),(1009,34290130110),(1010,17557085609150),(1014,11056491107476509),(1023,23666968716),(1025,520199608588817691063318),(1027,7298155903778819076),(1028,32124522121),(1029,16447756640399),(1030,4261094912966170),(1031,44980010032),(1032,221977),(1033,1118156606040701152273),(1034,207625),(1035,166669),(1036,16377527948815),(1043,217873),(1044,17555464748174),(1045,3241229961411097),(1046,923853091921182337554),(1047,28506688165),(1050,215833),(1052,308780019142127994553352335880),(1054,213789),(1057,219933),(1058,221981),(1059,1750498386051349014),(1064,7825802243693735),(1065,6556816813358623),(1068,15835331120791),(1070,8670639495398041),(1071,31318429318),(1073,51734693),(1077,3417358248720916),(1082,217903),(1093,213813),(1094,215861),(1095,2092913248068461588),(1096,222005),(1097,211767),(1099,215863),(1100,211771),(1101,213819),(1104,30253596313),(1105,208751),(1111,31856875685),(1113,3699591022661129),(1114,203589),(1115,8989156283858585),(1116,207685),(1117,208709),(1119,8989155071188135),(1120,215881),(1121,217929),(1123,1154455548669112645151),(1124,213837),(1126,217933),(1127,219981),(1128,211791),(1130,2995146320525849),(1131,217935),(1132,5984022775561750540),(1133,1206513730503194565161998),(1137,215893),(1139,2236207379969595496098),(1141,15491049798800),(1142,7516303143849202714),(1143,7444245549811274778),(1145,295536007888346133676176406),(1146,3092084745824228636189),(1147,199535),(1149,215929),(1150,201581),(1151,17548607042193),(1153,34290891963),(1154,34290890303),(1156,220001),(1157,64309909),(1158,2995145783654937),(1160,17072685155993),(1163,16039071025805),(1165,16447085301389),(1166,12806296000167),(1169,6204154116071471),(1170,11980291465769),(1171,5849081983510),(1172,10527769371115054),(1173,10000958728975385),(1174,19527753808410),(1175,2254794960011542045),(1176,1015996634260212034577),(1178,1182384384219665763208324),(1179,4087236653235737),(1180,10915890115400217),(1181,3876132708717076),(1182,19733912238618),(1183,7982875423769),(1185,213885),(1186,3241227008094740),(1189,211839),(1190,4087445898672666),(1205,58820161),(1206,7516303142908367898),(1215,34279874207),(1216,17556538482335),(1223,1154455513346898949663),(1225,17555459489951),(1226,2068796686128627630120),(1233,21998972981777),(1234,16240926607500),(1235,17139791925941),(1237,15486490066577),(1238,17555458441375),(1239,34273575071),(1240,14642206966562318),(1243,24460156455),(1255,34273574542),(1257,32126883471),(1259,17555458440846),(1260,6168281612890769),(1261,17546996429457),(1273,10281332988987908),(1292,7568867561991580686),(1298,8740317004098064),(1302,32002907849),(1304,37732252720),(1316,7259957199126031),(1318,66648697),(1324,8739901734449167),(1346,7049264363806857),(1348,7444102815021820438),(1356,15487029034641),(1403,1929939551627153536543),(1405,16798885462741),(1407,4060747981552436888),(1408,3826243863183645724),(1410,7262022815260301),(1417,8950866227009601),(1447,25682068111),(1451,7982875949593),(1452,739295472194643307537),(1454,3176173276195987983),(1462,4475042307978095134),(1466,1145809341412098976260),(1469,8949636802314815),(1476,33480354509),(1483,4582212389222514231),(1505,4370911592200213),(1513,34150055976),(1515,17070915092520),(1516,2153197033565141429910),(1532,2272956331818542517910),(1534,4404105247473181),(1535,7261129466519695),(1537,2713670806944273),(1538,5849088801305),(1541,30253331089),(1543,31734471363),(1548,4403485692672529),(1549,19596876460564),(1551,5438644695569),(1554,17548074113195),(1557,603065874758944771600034824),(1558,45162545),(1560,27418237485),(1561,4473986359383850527),(1572,3717098077903404559),(1575,19251265810964),(1577,8952247060037678),(1578,7893275889402417),(1584,8952247060038190),(1590,11703798749709),(1591,4473986771714353718),(1592,17075375810732),(1595,595922200399177536163624086),(1597,17070931634752),(1600,62246572),(1601,33341663349),(1609,65103924),(1613,12806283623967),(1616,16240655538221),(1617,4474127646628019743),(1627,11704364718605),(1628,16240655489573),(1630,12186470390404),(1633,11839114382980),(1635,20304695940),(1638,16039741299332),(1639,45173397),(1640,51726893),(1668,17488086629452),(1676,1626381703966952278029),(1677,8143080477519510),(1684,2051487103507346297478),(1685,33342016),(1686,34288004767),(1703,3970782161138698901),(1724,14179604701327),(1726,1021971353252540728807465),(1728,11496591528580),(1732,15346490696233),(1733,34150086721),(1736,4406372991777305),(1740,24473325193),(1741,30915776137),(1746,8986886527348377),(1747,30916562575),(1748,6556824353924638),(1749,62738063),(1753,23379345966),(1754,8737700825825841),(1756,2182526809497419281),(1757,4439438616642011806),(1759,17205419656858),(1760,8139638313653380),(1764,223),(1767,15348109232169),(1768,4475042715193865269),(1772,12814753958238252),(1773,8212340430670980),(1774,31317904009),(1793,2887238926039522824),(1796,3176173414194881038),(1799,58809390),(1801,65061440),(1803,32808217241),(1807,4474265143097881),(1808,32808217284),(1809,23128252557),(1812,27425327757),(1814,62212749),(1817,8174478953074735),(1826,19533124090380),(1829,1921636923615767436297),(1831,34274628767),(1832,17556945861792),(1833,9856644067895313),(1837,8315216172442157),(1840,8315629294608429),(1844,2003438906652758532),(1857,9857682921242137),(1860,7930873915980952),(1861,2301059710283233208500),(1862,14521590422153),(1866,31721605260),(1878,12874072276625),(1879,4474266358397465),(1880,34290890399),(1883,10067203499766801),(1884,2356454091250584870562),(1885,1090054038398067554841),(1886,2290613476235426321),(1888,2253878925622256140),(1890,59091537),(1893,5439181568529),(1902,5849485163033),(1903,4438239664030698134),(1905,1659615914115740684),(1907,16447354001037),(1908,2291251243922446),(1912,4402314240342553),(1913,4259643996797228708),(1914,2994731587219985),(1915,4293278463206120998),(1916,19251265810961),(1918,17139791915673),(1920,28666364179473),(1931,2291252187905565),(1932,8987432653242008),(1934,595841901650061528238465161),(1935,29220562311753),(1936,5851894027407908),(1938,7659361836674353164),(1939,16241461893165),(1941,8601230929619021),(1942,1959072183070367490191),(1944,16455824940206),(1946,4259643996797229732),(1956,34290890415),(1959,1755617066013845118505),(1960,7330053753970733),(1973,8777844836616836),(1991,8317831820646974),(1992,25146241683),(1997,7331837231013965),(2000,1533938089839831048),(2009,14038809516682),(2010,9998689913027089),(2011,4475501975794968216),(2012,8811378329066123),(2013,19670830431773),(2014,15491464534688),(2015,10844765995952660),(2016,6731987746365065),(2017,32939009701),(2018,17548607307414),(2019,19662508932637),(2020,17075374771400),(2021,1016519721563463126084),(2022,25543124622),(2023,147225),(2024,8984890031817887),(2025,59087561),(2026,34288008379),(2027,8949629261741599),(2028,15489718391438),(2029,16383207117454),(2030,27836912270),(2031,30253355662),(2033,174877),(2034,30253334161),(2035,7118946850904203),(2036,16934033518239),(2037,17271987721866),(2038,16454879108267),(2040,17141402517137),(2041,33479309472),(2042,16935246204054),(2043,6132545448337944),(2044,16311526184591),(2047,17209448298143),(2048,211743),(2049,21998972984849),(2052,2355930438593145549965),(2053,1660423021819081236),(2054,3243013714489876),(2055,51730597),(2056,16317171194027),(2057,27432946341),(2058,32130567823),(2060,30115954241),(2061,15147331818117),(2062,30915776143),(2063,19732832203793),(2064,59091616),(2065,33348768484),(2066,32139233480),(2067,7931148401453197),(2068,4187377981426866377),(2071,3811454284453059009050),(2072,8847524773337740),(2073,29767351151624),(2074,62215845),(2075,17205419664531),(2076,6838640511356036),(2077,32140282028),(2079,16933634019990),(2080,4600932475718939798),(2081,25682059407),(2082,31871062732),(2083,21650549392),(2084,4261573797884436),(2085,472901975265379155712518),(2086,34291150495),(2087,32808217236),(2088,31319214733),(2089,31319215759),(2090,20493313791503),(2091,4476100595728869524),(2092,64309897),(2094,30118296093),(2095,16449637537418),(2096,32140284588),(2097,31871060013),(2098,4494256625884433558),(2100,33348244198),(2101,19257708261908),(2102,31586864777),(2103,66942647),(2104,17486885510315),(2105,8142874722520726),(2106,15489718099083),(2107,28642218644),(2108,8987709010697890),(2109,8812473942105246),(2110,15487432736409),(2111,147229),(2112,19734845469716),(2113,3241436388276756),(2116,19252876425753),(2117,34291176167),(2118,30255718605),(2119,174873),(2120,8601357005334),(2121,26881104521),(2122,19662509981206),(2123,15973171958408),(2124,8597867883039),(2125,738988346640030768140),(2126,2125489689980095513754),(2127,33319350337),(2128,11839114384521),(2129,6836921315431556),(2130,2310120247737570400922),(2132,4087232216705032),(2133,34156376129),(2134,5066204208534424598),(2135,11970670339856969),(2137,32944531124),(2138,2995972832768534),(2139,4494221511301360290),(2140,34154072750),(2141,4602202692570930850),(2142,31870799048),(2143,32140284616),(2144,12117487982636),(2145,9893142582298644),(2146,146201),(2147,16455825729186),(2148,19528694905364),(2151,31871062700),(2152,16797136956052),(2153,16796599294612),(2154,14252096437905),(2155,17556546614943),(2156,8385981639841295),(2157,34289608370),(2158,8989294401258658),(2160,8777913827689634),(2162,14252498297486),(2163,10106032023692310),(2164,30252806801),(2165,31320004773),(2166,7931631042380433),(2167,15695473642133),(2168,5660817893913029149),(2170,19252869607958),(2171,19251257945105),(2172,4406372983910934),(2173,8989020060222626),(2174,4602483407068946082),(2175,30256742041),(2177,5282237079677338658),(2178,30252810385),(2179,3500503712831706249),(2181,4406372983911449),(2183,8811239547181722),(2185,9998691797842457),(2186,25146769038),(2190,28367211157),(2191,8314938057857574),(2194,34291184318),(2195,21998971149865),(2196,11548799724179985),(2197,10915891057019926),(2198,8326479104029),(2199,31322885766),(2201,11360360534662),(2202,36648003592),(2203,960818779090141325320),(2204,10033050050370572),(2205,16317309628629),(2206,19536353966618),(2207,9859944751049745),(2209,30917873295),(2211,15491462935185),(2214,164637),(2215,7982875423254),(2216,19526673773585),(2218,8953967344704665),(2219,8809174867466906),(2222,55314775088),(2223,5849081983496),(2224,38269123632),(2228,19527755381273),(2229,19662107328025),(2230,7930873647545496),(2231,15487029034649),(2233,3238958593222664),(2234,17548607307417),(2235,4404105247472154),(2236,31333126309),(2237,19533124090388),(2238,30252831392),(2239,2273154701721233337481),(2240,10106306902643738),(2241,8670227180917398),(2242,10915272581729305),(2243,17553176739999),(2244,14389256466569),(2245,10464724849286),(2246,8318658069502604),(2247,11757019469455886),(2248,12599194104974),(2249,13078217176217),(2250,26488166565),(2251,19662106279450),(2252,59091664),(2254,16039743163012),(2255,30256763537),(2256,276136600307031751799606276),(2257,23932512403),(2259,33479303328),(2260,3970782161138690180),(2261,4583586235468821134),(2262,6836922120737924),(2263,19589218446350),(2264,19657938711054),(2268,14595962014345),(2269,11757088458445326),(2270,19257708261896),(2271,14252096430734),(2272,5911824443227778568),(2273,17075374246100),(2276,13081841052814),(2277,4367592540483716258),(2278,11839786261130),(2279,5984022775290934796),(2280,7514824228755220492),(2281,4087720776577558),(2282,171807),(2283,1206513730503195504684046),(2287,34290103967),(2288,7047339143139972),(2289,2254563516436635204108),(2290,17557083483807),(2291,8318657665533965),(2292,17141943347913),(2293,8847524772546700),(2294,15147331783189),(2295,23381421615641),(2296,30256763552),(2297,491939214894153164399112),(2301,17548070436506),(2302,7514824228755220497),(2304,19251257944081),(2305,10104240880494604),(2306,14538715573272081),(2307,38401764895),(2308,8177644745035333),(2310,28507736741),(2311,34291184366),(2312,3500961729889246852),(2313,917894696594268122326148),(2314,22967089928777),(2315,8318658068952716),(2316,14595962014349),(2317,16995225774216),(2318,16454879106703),(2321,17556546614959),(2323,33350340276),(2326,8595174071757341),(2329,19662099986966),(2330,16313948932740),(2331,4602202692574348450),(2333,10068163423644689),(2336,15692245060237),(2337,19661701529105),(2338,19661701529102),(2342,38267547167),(2343,17141262008990),(2344,4902736169602916878),(2346,16103756617357),(2349,11841933744778),(2354,9857678894709273),(2357,23376050819604),(2358,19253279076884),(2359,8213862748890262),(2360,4439755275993715350),(2362,8736602387934743),(2363,3100489518952980),(2364,12117487982637),(2367,15487425658510),(2369,17556546639550),(2371,1182753896725525078029450),(2372,9859949053882897),(2374,19662099986969),(2375,30251761809),(2377,13081846046381),(2378,11759150178277902),(2379,14038137640073),(2381,4406369501080095),(2382,12254120585269),(2384,13081841319566),(2386,185125),(2387,4601779719627169442),(2388,7259957204163206),(2389,4602061611485199522),(2390,15147331820165),(2391,13975596903566),(2392,2051487103508289498246),(2394,29712021162),(2396,4403268670215775896),(2399,2649236575264828042257),(2400,16454885153966),(2401,11976529173545),(2402,15147331832453),(2403,14041762306692),(2404,27417975433),(2406,8988400770710690),(2407,34279878319),(2410,2309849961116699009165),(2411,14592727389828),(2412,3416945937627673),(2414,16448965138603),(2416,2309849960698873192589),(2417,24204364429),(2419,32930617509),(2420,30255718093),(2421,4902736442195976712),(2422,32125834919),(2426,17556679805063),(2427,12116667159079),(2429,13764335571590),(2430,17144229513944),(2432,31328406153),(2433,32140282060),(2434,14250078461599),(2437,32123213455),(2438,10280714513697293),(2439,14321487269511),(2440,10280714513697289),(2442,17140310936708),(2443,501494122758100917425156),(2445,29968112265),(2447,2236333553466789681826),(2448,62766766),(2449,32125836455),(2450,32140284639),(2451,66699328),(2452,31320530087),(2454,14173290421807),(2458,31320526473),(2459,8385998717784711),(2460,31320526470),(2461,32125832838),(2462,31322889383),(2463,32929827469),(2465,10317281478887464),(2466,4131889198145559180),(2467,30254925972),(2468,14680488693217812),(2469,1533515126030744089),(2470,2995145789423133),(2471,595841864647957296680346758),(2472,2273263210943626161295),(2475,24204364425),(2476,33348770537),(2477,28097992841),(2478,8988394725660298),(2479,12599194369678),(2480,17556665624210),(2483,8316592448919611),(2484,10103422970268686),(2485,34291178679),(2487,11978433175173),(2491,4295322396969738382),(2497,4294124750164023974),(2498,8388202044415633),(2499,32930613892),(2501,1130808009035187422317710),(2502,17075360851621),(2503,34288008375),(2504,33350342356),(2505,10464725373572),(2507,31869474987),(2508,31856872068),(2509,8809174861949587),(2511,23667754636),(2512,16311525660298),(2513,27295046827),(2514,595841864647958124672128132),(2515,7931148401453188),(2516,7825802244218023),(2518,6132957785692806),(2519,16312200418959),(2520,33347183241),(2522,59853461),(2527,32930613901),(2529,15416541872689),(2530,7516303142908893722),(2531,30256766665),(2532,738988346639628114956),(2533,8989219360169615),(2536,1984404021099373068),(2537,8319272912771754),(2538,15489718126728),(2541,5984022706571452940),(2543,4185544745760657452),(2544,11757019470257695),(2545,16315023724741),(2546,34288006839),(2547,15406064755217),(2550,8326479101469),(2551,17553177796269),(2552,4406368689469977),(2553,8174891275718684),(2554,2273262788112292355734),(2555,6415529569189407),(2556,3700035871123251848),(2557,2356471999337510821538),(2558,8737021468),(2559,3970782161124006538),(2560,32124524711),(2561,9998689912501265),(2562,17548612034221),(2564,8318657934729868),(2565,34291150511),(2567,23117988401),(2568,19526677969434),(2570,11976548844081),(2571,813190677333598021649),(2572,6591526751773324),(2575,7329364009095217),(2577,34288006831),(2578,5911824375046506504),(2581,49903267),(2583,3100492473055769),(2584,2713461426762260),(2585,16930540701334),(2586,2623840927136948959770),(2587,19536353981981),(2588,14592731589266),(2590,8600133716494996),(2596,31998188233),(2597,23102513681),(2601,16383072362129),(2602,6556259136856593),(2603,7224499296082059),(2604,10068167992557078),(2606,14536653850295825),(2607,17143954774676),(2608,3736205401867753608),(2609,66634304),(2611,16868814727348),(2612,11013382742541),(2614,16868808157349),(2616,34290916539),(2619,2254899825121440793),(2620,17133067337782),(2625,34290130107),(2626,15487425393294),(2627,32943220404),(2630,64309892),(2633,12599999937680),(2635,28367202948),(2636,12805221734031),(2637,31320001156),(2638,31320001161),(2640,17548610459295),(2641,16105367754383),(2644,17140329846928),(2645,33348244172),(2647,10947106513543),(2648,8601357005320),(2651,30256738961),(2652,30251761297),(2654,17274131786894),(2659,61190865)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29940,get4 s29940 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29940 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d383f6079886631f8aa29e4818e559445f4cf92be7fb93f2758910a54f80e221292c2346956631f9fe6117845a4074d1b44280e2758953e212840231a8d19407dfee038953e21292c254693f22f88f26328a5d27e9956e55881ee4078e6a3ee8c3a1b9951a1c194fe13c9d21407c1ee212901d4b0c0e25468be21c194fe45f9e9d4afd33e4fc9e92441953e038840221292be12394e67f9a32e31f909278095654afd1060389e9254f884a10092c24af8be23c98c6a22e93023778fc63ef856239a8c2a3108eee97e8cba53f8ede2a886e23008d62771a3ce530501f4078a654cfd33e0c48bb6758936a44280e20d9a4da493906a61f9466454885aa2a88d94dadd620c48bb62f88f2622e91064c08fc63ef888a3a28e8230a8c4232e80e20d9a4da8a7924e4198ec24da907a3b787621088d623008d5a05c8a3e2bd533b4ce93c1504e2c2496533b1ba94d2532a0de4ce91aa76e886661f533b1ba946e5049339532d46e50494ca48188463fb94d776e975d51bd41251b9412481884676e974d534d4127a49106532c0e24868366493970551bd74e46a99dd504c49a3c9a3be4d780e20d9924e4cc99dd1bac6ea5049d622f884867f2a9724e08cca7289fe62a888b630aa41e39a946e54f94c355b956256495663dc841d52ee41e3b7a116528e582379546f7f98c2a9078e6a2ed831251ba2d241f906a93680e151bd9ce66f927667154131ba94124d4941256054533458e99504cf268ef945250494570d9924e4cc54530c48bb63c9a3be677a2d241f906a936941344280e1482c21a87246eb1ba94122f89382514973a2f8938255991aa4869dba4829939514cbe24e09106837973a2f8938255991aa76e886661c541350494234ce974d504d32e4f0d35256053832bba1194dee2c2864535b8b0a2251bad33e539933e4d495822f88f260fd935a1ba860254f95924978f72549937a55b8ae232e8c2a3ef87de22f537b110908642446eb4cf935a0fd8c964d4958231a8b0a546910654f95920388f727e3909242191da55b89c23a386e94d6de92837951a0389f8e800914a89394fd4d4cfee564533f2ed932e4cf93525c1975e100a2ee1f796d54d4d70660280e1441c8b2441533f4cb83122ed9e9283796c2038a4da41a915289396a54cecfee5d753333fb99ed4cbc3f631a8bb60c4a0154c8ce8e911531b22e931787f8c2e11b4d1b0639dc5301c1ee3238bca9448ab624f90624688c0634652f783f9f8d4bce5122129461307c4822f988b6307a3f64d6a90a8a38c3e80a9b494bac1ee29952cb100842d0fac3ea8f852c71219d594adc80a2dea1194acdfa66984cb768b9ac63fa9ac91bed35e22d83963ce8ae632da09a6968c4a1be8c31462e06646252af96385ed09cc00a09c52ab2b68cc94a9caf632e52673c9923397e8e0d48ae49a7225227100a821487d06a0d54e2707a893e2ad91b52d2ce2690745832d2858293c520f11f935d480c00e16451f31f98019478c11a3794ce3006a41d1b0c6c233851c32a7888946fcd2a394a7a52b2c7263e08ac946ce0de3d041bb0d7886691941af06b81b9467c566727513f062842144edaca3fb9a2d3a9cea67e2510f3e08a85442c8b6441c7de3774a871048ca622aa3be2a19fa9440c4828c3a1fd43fe31e90491b12a0c78e2a050fb17f90fa17a4c5b4348c5a17f90fb89da72d316ce6231650e305a881d1f4c7ce1f497f11e3e0261e350df1f287c65fc4a839629a9e9c3a8790fbcbe6120837e0fb427f03ea26a09f41630328b823138a8205850db1d0849d434e4f217a976d2e9c086a4d47b32e987b253150cf5e990ce5fa8fe25f450cf3f58fee5f550cb30b883d430de8e7c185b273e50af7b9862a74b459b7709df61669e092a3c8ea23b8a8e222503b40e810d42ac72a81b509f054858d423cc628575087323a78940edcc240e90861679cf1421dee240ec5ba1689ccd186c61a7a545bf72d85bd335c16611a45bf335903a16f9a3140edcba16a9cc9402c00e96b5003101a3029034ffb35ea4813fdc6be09b82567254fe757894fe5e497de6c897c53edccf28e14f5329d82f69434ebf159810d3aece8a3cda44539ec35e2ef908d38ace9e85ca05137fc9ba2bd4cef33b97dd377cf260068fbd341ccf2341a555362cc423ec8a9d360e03e7dd4cef5f38fee5ea4ceb6bc9e59339cc728414ce31b59775335dcb679b9eca1699cdd333c18e421919e8e7a2a132bc84e1b4a2c12dbd9465bb884a5c245871b894a5106c58a38a85861068c4d2d2e7529ef4a872e18a852b3dc42877a09d2acc31a4969fc69354a57351806223f4a27177a01d25fc5a66e1493312da0be3af44632f58ba1030cd963828e963ed8fb29928d6211880c20568a0a981446335889822e88dde2f589329f1a6de1188a09254cba2030c0c228948333598de1201d89a6328fea63148032fa89b51eddb6662647632228e9a9538e911cfcef686846eb2b8a7091a7dc4224789122bd45633de8f7e85da555) (ReplayFast.packedGroup 6 0x1b7d7629a6921a64b87e6565445f05183db6c58fee3f59add051c45e05186de1ff83f649690768008ab20068b1e253a81627d886675b944a0f649f727d845e634925e620494f9a6845e05189f665198de0f647ff117814625387fe2c78f025d684826419e292acc6de117814627d894e1ff8b1e874848a3c09e2a3b49ba26a684022aca51e69e49f71b787fe2538f5e4b0845e5d646df051845e64941471ff87da051458335d9ae5157c3f67e3a0fea014147038845e6b9894e27d85823898146157845e6019759157c45e529414725381461179a8d051c45e2db87fe2f98f9e31a8b0a7e9a11a97494a667a975a69b8aa252c9aae1008f723259f8e0dc8bae49893621b7a57e40091da39a907a3c381463f1842e22f8602774855e098a3e5389c45e5299ae61ff837e120a1fe30b846a07691422a8931a1178e2606399ea722927689c4e2787f8c7e6a3458325387fe117a1d21229816a5b8476947888a3088c2e2a8832a5d699ea6b99a8e6ab918e69b432b1228be6328837e4eda95e11a840e0a382a60a683ee0ca83361e0804237ba73e16049f725380e21ff8f5e117975a11787fe3d789f631a8be63e38f820fd9f8e0dc9092800907a452842e3899a8e063943e8939429389dfa697494a669b9aae2eb8e263c3a57d3e3c8a6529975a7ea83f60dc885e39a8e8e6ab9d964989a8e7e99a6d27dc7fe3d7845e31aa1d2122981611da51e2a8975a6b99a8e6ab9a6e32583f67e389c623d90924b691923e389f549dc45e6da50d32eba82d394ce5298f4f5f120a2e9253c94e1179ae5253c45e35d47ff117958e434845e2c787fe25393f23d7907641fa0024718bfa4e992765b653a71ff90d2006a8154d7dd068629259253e0de43447ff1ff90d2117a0de253975949dd1aa06e98813d7c31231aa2d210a83f65c247ff434839622d845e1ff92768269a5a312847a3d783121c185867644f5f22d831219e8f5e7675277434839622d92768269a5a3129b5611e52770e588b63ce87721f5458716197d91ffd0d21ff924f121935d1c9c8b63ce8396a1987262b2a80a7e850d3117958e43480e2117921a5d650d311790d2038980a67a51b331f8ad28c650d30c48bb61ff845e3a9848643480e252998c693686d22169461434d2764e886927274acb0e58aca88a47ff49387fe11791b25639422253d1aa67a47ff1ff924e696894e126870619ea6bd253d24e51487fe0a7935d1ffd24e696839622d8f3a1ff894e4e79b5676f494f4fc924d1ffd24e515924e696894e1ff94524e99b564d782920a18c564345457126935d514d39e493c45e253924d077cc6a87aa11e077494f8379451162c58a00384e11ffc45e1ff9456696924e4c9894e0a78499515d4561ff845e530924e22d839637b870651b821a957a1a9530cea6126829e49d47ff11794c251587fe126845e9aca04635994f61fd83963358ea953edd667858b2278a54f71268ea54ebce0a3aa47ff1178dee4eb821a86a8c4651488b61ff53af11793ae085946e530da5a1fd546f365a58281153af117946e4eb87f5253c94e86b546f365845e8118cf63a6945778c945311787f5511dd3286c9ec54e8c8aa7ea524f038958e0d9924d4e6cfc63f08b9ea5e524f515924e67852778ef894f22a8b9e8e442030809fce25350eb01c87c20724cd73a893a63354b5317b8ba617d465717ba77e17d445f1178b524da92761f9939a4e88f260068fba39a8dde2119f8e9a6909a61490ea07986565df53a30fd8f260068fba4418e8e038a69a6449d96389990e7e999094e6cf261f9801a3ee8e6a377884649d8b1e33a8bf25b5831a4e696c21b488da452914e468907a108818e5cea5d27e9973e4ba97314e6cdde2119e9244197066d486b65d7539739a8d1a3a393a24e692627e9939549dcb1e33a8f261f9801a3ee8e6a4da9446874848a605a51e49d9f8e9a6909a643991278f990949dd6d65ce973e5cc831a49d533f93897f10f6c3f60f6529b7798ea90f6d25a0f6929945bcd0a5144d1b3a3888a85d4ceb2fc8f26328837e45b84824c6914287fa9722b68c2230b8ba211a898a1f98cea0fb4b531178b5251b8d1a4cf5447506a69a511533f530933d53ae1ba90754c31f994ca5349d6253054e31b894df1b49775530c7b63fb93321b494c264a54d31f9920d532cfee52a51ff21291fd51bcb52117949e1f9991a51b98b6532974e0fd927a75b54cb51b98aa62d87e66469d6267794c3100884e504546f1f9991a483974e519e69a4da53f3006a0994f0c84e8b0520f22e8ddd2d4c45e2d48d1a483933f508933e4dac7e2038533f3fba69a64a520f2fc847e4ed8ca24839b5e9d49dde4cec7b63fb936d47fc85a61f4b531178d1a646831a47f99de31a9ada4978ed25d3920e2d480e147fd1fe5d387e664692c39a6911383780e12d4c7127df911e4448b562d495114afcc2e11a501f864a29a8934d1b1f9845d1bae11630ea4dd117c6ea4ce933e4fc92be7fb951a117848e5399fe6)) (q (ReplayFast.packedGroup 6 0x7f98c2a3ee8e6a314a0426d69aca6989aa6675a42a32389c647a421b42887d5045c1160f642032128d35045c0220278f268ef8ca60cd8b0e2f582020068dde82688ba03881163fb93321ed992a96c93520df847e1b9936e7774117038884632999de04595820df847e1b9821a77741176b6811664642031028bd63c9a3be82e8ef21f987de3d980e20ee917e08093523fb93321ed8bbe47f97de4dba24e40786ca452915a0c29126484a1a22d0879e2aa8c2a35880066ac8fbe8458de6116a07d080cb0e8efa0ba32999de9e184022129dc62368172453907a864830a8688b423098c2a239892e3588fba8458de686a89822458e9a7f6838a3478201102da863fb9a910eecbd63c98ef23d9821622e8fbe4e68c2a3128f7e3de88d286884728228d1a1e084b608386f60ad93490e4c84e4d6421b03898b613c97cd06bca9222240230278021045c7120c386b5008dfe20f68ca63c9a3be3058b0e2f5971232081ae0068dde8268fba22e83920df847e1b981163359dde139933a329837e2e88daa11f840e7f8a78678286fe06f85fa798821a2b59fba88782d6379840a00893290e4c01a82687e906bd7122f58b0e3c98ca61d384263bc9dfa0cc8b363d98fae1e08de6344a4de3658da20d383920ee845a11981ae7899c3278a9dde7709d0e72b804a35484c9305dfe20cdd13a6ae420f12c84b61a9420b3848e59051c7da038409f051809e84f414702781466ba4207082848a0df840e7f2888a88380420cd83ed06dc20e08181b6134a831216c85a653884e61b485b216884a6224b2b2af80fe9754ab37d29e7e14a9eb123ed1524d148cb2ac99a91b7e22a13dc1622e8446f2169462844445f21888d9077c312844a18a077409f05186de1178be202788fa67b9aee52a84022158b2aa0a98ca305959211b975e232a48613d9092974907a8a89a9111be1fe30ba2aa11b4c179a599ed2cac6de23e94aa02799ee0519aee1178be22ca95922cc8c165d7936a3c69f8e0dc98066a4a5d27e99ab23369a712ccc6e25f74b2b77a97dd23ec09e11786de0518b323f58b2a32b94ae63386d223e976235d936932bcb2a3f5959652b98ce32ba2d12ccc146027845e1b78b323f58b2a52b8c0e305976249787e664b4d772149e2d336cbae95f4c170df848287f8c2e782846e19c8469303c6e25f84b33051809e2ca8fd610095962eda2d28bb907e64b906a84487de0384b2b3f599f1243d3c28b448fb12087ff1c19e09140ce5207cca3628e890e8e5409f11786de051809e07c9aee52a87e664a8502a0a98ca21a87fe5d783f649e88f91ffc31a236914e87f907a31f84220639a91140c36a519975d13dd4aa5d798ca0799aee6ac8e9e08e8e6e75544ef2b48f0907cc1461b7845e0278fd603b87e664b81f2519976107cced20c693d631a836a83ea2de633884603886d2236941245383fa1ff907a4458dd29a484f6108876a1408b32352a09503bcfd652b40df2e8a0e607c409f1178be21b7814602780de56494aa0c487de64a8d765d7a22a07697de03d86e20e9906641b907a413842209e818e2a8a11a6a440df3f58c6a56594ae4f693d60c48bb61f7992e3b4a3de8bb91d2471a962305912242280de4a380f603b876a10890b63e6818a4f9409f1b781460279aee56480e252a83122188f1a84483664869062419906a5d791264a5907a454a25607784ee2ff88da3ea86bea0a8e6a228a705077d13e043409f11786de05180e23f5959652ba11241a9152077809e0eae00663341df5658312844906641e84220639a9631f818a61181720d981de23c921a5d88be22318c425f88a3203d8aa22b48ae66ad985669d41b306c81c28d6a4250d8cc7e17e8a3e28e8ae641740df408908a10a84220ff83fa061900e0d880de0ea49f72159885231c412228a2ad1b7c1461b78b2a11789f61f8848a30388c65bd9e11303e1d231a8b0a7f287e66bb8c9267b992a6a49ab203884022158f7633649f73f581461b78b2a11789f6122a1d2605847694799f25d89a9669d95ee6ad49f73f5848a1f8837ea5b89f630b821611a4b2b2ca8fd6564845e2ca8fd62f88c0e46a9d5e4e0975e6a49fca2719ab1303c6de2ca8fd667b4b2b1178be21b7814631a938267c95966a591aa2ed97622caa97223d9a751ffd14a45391263748c0d1b7c6de1f887fe11786de54c81463898eae70f95913abc45e1b795321ff975d389d59e5da8d761f7993135dc3f62ed935d1ffc6de1f88fd611786de54c814631a95965d883122eda0191b7c45e2f88c9a0518b0a1b7938203887fe1229816a5ba51e3089aee6ac9a722eb893e253975e4b18e9e9d498ca4db9ded253cf1a3249f7608fc37208f47ff1ffa9725649a922539a712acdaa2567894e69f47ff1ff886253595911ffd59e48697691b7c45e0518fd603887fe1b789f7038809e6338be24e09a9631a9fca121a9726ada34e69d89c62a8894e565a3561f981da5f8992e8dd84f20c68ed23ab494f0d9a1691ffd2c6) (ReplayFast.packedGroup 6 0x21a87de50880063c984923178ef22f58fee4cc93520388f6642981328418e7a424a0020c28aa241e914a8698b424b288da24b8172a0f40070fd8f261248ef22f587de3fb93520388f667a498ca9fb97de2ef9f8e4db86ca425a4ee44b830a001879d03bc86a3bc80220f694221f780e22179f8e424907a44d80ee7a499de6b68bd63c98f668bd8fda4ee830a1c3a1a22d0a1b630a8d62346a41d03bdf8e800914a217a786236408f1b498ad008c1160278022120a0426b28cea08d402302780220458186065808e03b820209fa82a52a838a56483f267b87de64a830e4de88da31c91526a49fa641aa40269c438b03b9aed09fe82a52a95926bb83f267b838a3bc9c4223ca09e0c2a3322a8876a2369a928fe914d080c0ee31e8be232994aa09f8f2e22b9aee0e4959267b88560809c6d0e4cb0e78e427f03b94aa6bb99ee564827e0e2c0e21e9992909fc4023bca09e0c2876a6a48c728b9820303d97dd03bcb2e080827d023c116065809e008808e0e2818603b83a63f5838a31d83aa1f798ce565992e1b483910eac38a67c43a73f5885a67c95960e98ef2827830a8bd907a45383a90e2cb2e09f40ef2cb80ee09fcc7a2c38ca63c99fe609f801a3778fba114845a3868a7e313427f31e8f262349fe62c38be23298ef23b795f6344a4de116834d023c116065809e008827e08081860e287de0fe8fd631d99f2100992e02397e10e2c2020e283fb3f595950e2c2020618fd60e299f20e9d92e038830e1c4884a1ad438b31d8ef2827830a67c84028b980f65f8427f045820200880ed080c8ba37789863bc8e8a57d8edd065c09e6b2809e09f809e008811606181960e28202525438b027920e08d4197027819609fd10a08dcfd66b34197065809e00894960458186080cc7655d80e267598ae0d991fe10086d22369dc6454818e41a9a8287b92b1065c7de027811655d820208a9fbe06542033f5809e080910a6b3420331d809e0089496045818655d81967e99a820639ace6759aa622e84023dc9c8a2ab898641d8e6a81741970278022525811606180e26759a620d9884a87b906a23e97c5061c3fa31ea1fe0fe818606583a615e8b2e31e8b0e2f88ca609f8f2e0e5889a88aa8660809fea103882a032a5723ba8f8668d8236954800e13987063ff427f31e8be252a95920e2a78ea0aa332974992a6a49a722a8830e063827d0e2d59252aa82a0ff9fa61dc8f1a218992a0c3845e0e2a65a63243ffa0a80e28cc9a726329ab20d98aa25ac43a732984120e9a60a2288f2e0e5a8662cb8c7a2c38be213083fe8f48f3e84e44c3329841215e83a698288a23cb8396a19a22a07694aa2cb8c7a2c38be27e997f21f5870e1cca5721308ec28cc89222a8830a64a97de69ca4a21d9911a41243a715e94aa5648c7a21d80e2218836664a9a920c3818e108907641f907a468906a453a4ca0e9a1ee2368b4e0959a728c7a78e6ac48772f880e23248f1a7e9a5d264a9a7275d9ab11dcd97661a9d7a65f457b3bc9c4223ca09e0c287de15e80e28cc94aa56498ca2a8876a6a4a3fa44a92725f7476b8cc8aa23bc9c4231e8be2242a5d269c9ab203e893e41c457b3bca09e0cc83422cb841222893ce130a35a15e877220b46df6bc9f990ffcc7a2f892a50fedaca065cfd6061dd6206184828109acd061dd6256586de2339d626bb8c768cc8aa231e9d620619a96063819664b830e108907e420911a41a919a0e980f603e9a769e39ab68f188762968ec2078cd561da41970638aa275887de3bc80e28279c428f183660c288f26ada3a22b6906606541874f693d68cc8aa231e8be22779fa69749a766ad80fa2f1893e41c992e0c383a68b99062419906e30483fe0fe91a241e91868dd842225d897a078818634e8905065dca669d40e72f1a3322a8830e31ea8ee9368bf60ff83fa419906e3c38f1e3c5907a46188d21088ace0658ec29a48e3a38d89f28d080e625d48cf75894ad1b7dd626b342031048ca61b74117045886a0f680220808a9227d88cd2a4ca9231794ca4cc8fee100884aa0a88da4de915a771830a484818e2ee840a83b9a712a4d4d2233c8ce515849a2a48bd63fb87b6a0a917e1c1936e7764a9312688ba4cc884a7844203008820223389f71f9801a82680e1245e1b634648cf51580e1080c2021f994d29e188ce67998be648884a1c488da45291261e784f25f448cf1f999de3dc884a64688da233a1e1080c91600889f662a8a92679958a100884a0d988da452914e454912641e906a8a8820287b9a8a648934e69a4a9331d99de47f84023dc9dc6236818e452914e6a1913241ea1e2864880e64649f73c9930222288ba3ef93ba30a88d21584917008949d21ac09e0cd46df3cb86dd1b9cb0e5c48c823e18c19045dd620f6402304584ca0279aca3f58021132c486810440f3cb8bd6086cb0e08643f321a89f50eecc2e0fca8690e2d14a453929641e8bfe3ea40230458486810809e00881166b384867f29d62a5ca0426a08f26))) (q (q (ReplayFast.packedGroup 6 0x6ec0060278cb600198c600881ba001833506ec1ba0088bce001975a4e0a5d20fd88666da94b277441bb00198c6008800606e83370e5a1563ce88b68269a5a3128f7e9a8847906ec0066a3800606e9b6a0cd83ab00194a506ec02231e8bce001975a32ea33ea5b8aa22b89a6e5639aae24f81ba07d89c69b443934e0848d0e2da8ea1897590cdc0065d68866001802276298c66a3975a079818e84d419739b92e9045c7da00640ef956a58a17c40e727180ed024ddf61819ddd023c8ea23b91c1016c56287e4023160800703987e2008800601680e60238c7a2c38be232680923bc8ee23ba833606581167f98dde006a0de8cc83ea83d848e12f82ba0a88aee2b8a6060b390fa31687d2793984a49292465fb411764b81160c395950cdc86e3f5959264a838aa17419744180923bc808e31e95966bb992e0d789ca2f183ea69d41175659aee6338c762199289023c7e25d7808e3bc81165b594e63cb8c7a7f9801a8cca0de1238fba2a88ae25c18aee39a973e3dc84fe5ce408f0458f2e31e8b0e2f88c9a0238ede0fa88d2377817f1ef817d045cfd65d840933cb8be28279c42024a0428cc8f661238aee8ce40e7001805a00880e606580e27e3a00245281164f483360e4845e6bb43932cc8c7aa5b94a90cdc0e221783f631e88923c9801a70b8fbaa5b93ce75ca82a3b54117038885e0fd8c7a3f581163b5a96e30394ad045c0e2045830a8278ee29a388e63739f8e800914a42691ae0dc885e0fd8c7a2248f260068fba8cca96e2a88336601939653888d90cdce6a3b892a275ca46e50e948e07d900694a948683b948909fcc7aa5b42032178ed5065c19631e88924c4930a3c98dde0069c2e234a96e2118fba3b8941a39aa46e75c973e5b086d207b88da298914a5ce91a27e98a665cc40e7001805a00880e60808c7a0389f8e425906a09f8336564992a932838b2f183ea69c43372178fd65659de264b427f0389f8e42691ae2cb8c7a2c38be23268f26377801a7f988d28cc83ea3ee848e2b882ba0b393823838ace57f9d7222f90e209f830a045823708d9a7109fe68e9d3a02600285f216f872260a982260b8a5e5fb42377e3909641a989e3399569039c0060168c7a2f88022080975e03894e65b593064c39fe68cc83ea12397324e08ae25ce973e323893e039420301680060088ef282783427108c7a2f8a0428cc83ea12393820ae82ce1e3a46a74a408f3bca09e0d09c4231e8be27f98ede8cc848e4e0a339016c006008809e01687e25d08be255d808e441839283782024a287de08d4203214886661d405b008809e016808e5d087e603882027a499d66b2a13264542037e3a00245298ae89397c5016c0062f880220278202023827e01683920cd823755d830e645408f08d9ac9016c0e20e28eee3b9808e09f8be20e483363268f261ce874e0fd9f8e424a00241e914a10b817201688da67586be4ea87861dd8f5a0ea88be346a41e3da900215287550eacc963ef85626f09f0a79d9f263daa1ba1b091da12a871634f84ce4008d862388e06881438b0388ede023827e2f883920cd830a3c983f67e39092800907a452842e23681721af8002675838a22f83aa30a8c7e3ee9a821a383a6a0888c10eadf8e800914a23686be0e483f6424907a10b81720fa8cc212393826a0a82204383aa3da8f7e400a08a15285f50eacfba845868e85f8de635985f10e2cf262f88c9a72889863ef848e3658c2a3da8f7e3218cba4008ae20a8854a9c5408f2f8839209f8f267a4838a0388eee02343933148c723308cba8b69a81023c3f67e39092800907a452842e05c88da1af808e52593826a08e0ea08810e1e185fd0e2cf26a4192063e0827e2f88c9a1ce8ede845838a3148c7e6a083a603883f67e39092800907a452a82210b88da04381721af83910e9cf262f8a5fa208439317f85f6135856e15c89310e2de923e08be20fa8cc232e9d1252e4337841928a54a427f2118852217920664f4203008809e5d04007080802209f800631783da5088fee377992a21190561f89351001c3da0088006080827e1258dde22c98aa1ff427f1f782030088006080942209f83da0fd801a0388fee532a41e2178e6a1119ab23b58e8ea0a427f0f682020088006027833650880e252798061029ada217801a90783f631da1064ee93be0c28ed6a2f9d7262a4203001809e080833609f8c5e53280e2601a106203840909fc0e22179f8e527a0029f3a2b9080c022508411731da10503bcaa68dd40070f6802203b811600187e250883f63fb80e21eda7ee3b586ca5f7400703b87e2001801a3c9802221a811650883f62f58fee0388dde3ee93d24f3885e19d868e3a09d724358f663b5830aa07a1a68228b51065d7623f5975d061c33a248411703b800600883da377991a1f89ada0f68f2621194220fd80e284c8ed6677880a9e140ef0f6802200181165088c5e3fb935237780ee64a41176b6974e31d9582377991a03bc84641540071f983da00880ee) (ReplayFast.packedGroup 6 0x3c3885e06e855e1c3a80a04340f703b84420088fea091831aa0a932e0088fea0c0800603d81df07799261f69591077c0223fa99ee22380e103dc0223faa0de0fd80225f798ca40680e103bc442008831a3fa82765d780223fa931a07799ee03b95928af80f63f941df4c680223faa0de56480e246781dd09dc0223fa975e0088fea091a82a0088fea31a840e11b837e120a1fe4508c2e31f8aa28c9846a21181da236914e455907a413827609e818e03699caa1b83ed11bc40e0088fea56498ca24399ed103c0223faa0de0388f5e564846e632431b15b80210c0c0ee0c0840e0c6457b4afa1fd0c0c00603b8302161874e3c0857a1209e29161c74e641457b0088fea5d7456f3fa9aed110c0ee0c6c00632d430300880ee0018cb62ec8c6a0c68ece896911e1c3874e0d28f020c040e711081f60399099158d50a38b44ff2f38c7a95681ca29da04d13ddb6a69144eb2a389d5137c8b62b244cf0159cd1130cd3a24044ab2e290b10f6c3da993447f11f93b1117c9f229544471dfa719107c2927e0441301584dd103e7da00841872f681850fec08a66643f33fc8021001cf4600143e727789fd0eaccf236643332a9841d0a8cc767da40ef03ba04108ddc125ae8256701422331e8bce17f85ee054a7fd080ceb21d740e746b80e504cd07e10840ef00880ee08d802252680ef03b848212280223d1922231e8bce08393ce52a975e04c8b3e3bd87da0388f122179f8e0dc909644b87aa080a0f267b98066a49fa69749a726dc9ab1080d36e632413303b8482083975e0fd848a52a8bce2c3801a8cc81320388b3208041332a88f3a6d2a6d63ef893a29c88b26ac949246d40ef008822200883aa03b8132091848e31e8bce0088f462f2820e4f493ce67b84020a89a9231c818e0cc80e21fc884a0fe9dc60c2a82a1cf83fd0ccc0ee08399ee10081320a89a920638c72091848e0cc9dc621383f26324333091848e0fca8290a8c0ee08399ee4f393d204c824612380223d182a203887f20cd9fa60ff9a72a0a92f10a8c132091848e1bea33104cc0220ea80220cc802203b82a231e8bce123820e5d79a9267b83f604c88522ce909264a907a8cc83ea48982ce0ae878e0e243ab3fa95910a8c0220a883331218fea52a42a32f3839103bc0ee008822308882373f79aed089e32a13a4223526802103bcc7a0088f4608d848e03b910e1c988aa1048f8231e8b0e088a21e0cc86dd03bc2361238c7a0088f46443848e22a8f821048c9a31e8b0e313a21e27380ee08986de0f9a44e3a693a103bc8aa3e084126df8c7a2f38c9a2c3a22a3ce80ee0e584f508dc4864448236027820e5648c7a2f380228cca33e4f4975e6a493ce69c8aa22b883f62179f8e6aca09242689c60c291ae8dd873e07da0f26324237027820e564820e31e80223d199268cf830e08d975d083cfea008409f2f39381008c022027800632d41bb0dca1ce7e34023083800606e802281082a21208b6e12280e25d69f8e800914a236800616142a3008a0420ea82461238006083a3322a88c7a2f381ba85599ea038840221287f24f184466a3a2a20a8907e6da906a4f283fe1038ef62449c41111d3c68558bce7e9a5d20cd888a0ff82466da88da454906a103d58e77c9a6d0ffc8ba01643fb60da1910eac0060838022810a33231e8bce06e99ea038840252984862bb8af20b382ba93a975a84a909241e87f21e39a8ea08838b43e810d083c20e001a1550a8cc72063838a236420f08382a2091802206e80060ea8f5e001824606e9b6a038975a6199e2d0eacf828108c7a12383fa2a1420f0a8824606e8022001820e0da8f8e03843430cd99250a8c2a2008a04212283a90a8c00600881ba0a8a3328108c7a0ff910e12383ea5d68ae20d09f8e42691ae6319a8e6aba7c269b43ff810a3322bb83fa12342a3810820e12294a5083c8a67ea8e8e222a0428cc8c7a2f383fe443848e0fa82ce0a882ba083a0f289d87f21e3a68a35b43ff810a3322bb833212343fb1048c7a2c38f8222aa21e1b787f2088cc9a31e8b0e1048f8231389ce27488aa6df9ffe2f382228d680428e480ca7faa5ea0cdcef62474333228841231e8f827ff9b7e228836a1048c7a2f38b0e3268f820898c4e08889d28d6a4260cc83350d0c1ba03843371caa345089df6e3e088a620d41bb027800632d802206e80060fe8335088c34224840ef88a8226088a60a22284120e58f3a3e0a7ca3aea0829e59fa20ff86921cc873639480ee0d143370cd80222f381ba001a0424e0848e045a1550ffcb0e83b8922256a7490cdc02206e833600183fb85583f32f38c7a32e935622b83963ce83f28269fd2a19801a0168ef61a743f33ce9301045cf3a22c81163ef4337008833631e800600894a65d683f66a39d968a89aae420a78e4139a6e1618b2a5f6438b453915a41e8cce8f684210cdc02231e8bce32ea96e2b8888a001958e4f1802206e975a31e8bce8558f3a22ca0de3ef805a67a801a1cf88520c28389)) (q (ReplayFast.packedGroup 6 0x14ec0520a388a274a411f01480ba74a80720a3811e133c3de78241fb014828e74a88a274a885a014c28e7c09e665788eaa74a815271885261509e9a7be886e1c69eee74c8fa619486d6014859607e886a782a8a60ae875e7bd41fb578828e79980521659f023aa9c621499e9a1509efa21b9eee3e99bae36884aa1c69baa74a8152133853a07140531b589de0a39f023aa9e665789c621499e9a1509efa21b9eee3e9871a0149efe37d8d4a74a810e07e8e4606f874e48f84ce45a8a167bc88fe03f940e0068fc11b5c28e718828e7c08eaa79995e21499e9a1509efa21b9eee3e9871a74c9d2a1b59e0a0ae9ef65a68a52414967d1b5c28e7c08eaa79995e21499e9a1509efa21b9eee3e99bae36884aa1c69baa74a815213381ca14ec00a99c87ca9c7a4e250380fe59a44cf74c9f027bd825a29494ae414948d0a3d5e20a386d6594428f74a95e2043828e06f82b350286e2594428f04395e23aa9d2a054828e1339e860ac9e5297b9e8224b9e7a221862a79f42b3043828e1339e8a6e19b8a74a807202e82b279fa5927478a52097853a1bbc2aa77044cf5788eaa74a815214f85221339eb67ae892e7ab88867ac862b2799671133dd2a578a59214f807202e84ce7d59d460909bda7d482b27d28a5259c967e2798a9a2a59fb67ce8b76309a432208a35114ec1267ed948d0acc0ba01c82b21e744cf02e9d2a01c8eaa05484b624b880e99a8da22a39b36010856619f9f9a9c796725a6963a57088827c7428f578828e7a2853a720428f57888ae0fe8da23aa871a6c49d2a0a3862a6e19e8679f9c4a74784ce79e84aa358922e1dc8de118ac71a14e9c1a71d862a0978a5221b9c6e3e988d639d88761bb43fb0fe9c4a1519e810fec53e14e9c790a3d5e222b9b1274a8eaa0a388c26e19e867129d1e37d8546095862a7a083fa36884aaa63886e79e9e763518fa623586ee43b90f247b91fa39d8e422918f964cf9e8e3d581d5230d5e222b8eaa14f853a71e886e71b88d6594428f57888ae3aa9d2a0a3868250286ce58448af790853a1489c55228c2aa782489b2578af5216c072216488f2b09a39221c0720ac81c921dd14643d486f19fa67921adfd63f09619219c9e67bc486309b825675046d350296121b49651217dd3216d9d49216e58e3aa485701c82ae66348530b2867a1c141ff1988e2221340a3028825a07f484f171a4a9212c0ba368a66a049811e26383865ec482b36b8e2248d868679a851e8378e95208c3d697d480f02e877d1ffc69a1d847f30f784991eac99280947a71f28ba11d9c9aa1d9479f663812626289a63d2477f01c82b26ed47733d589811dacd968bc47670b28b011d7ca5259f4757581966e07d95b11ced3fe52f80fa57447333d58c851b2c6ca961472b374908d1c9ca7a90e4723527a7ce68e471701ca7251c4c5961c2470f2f792a915ec37e15e46df4fb954a03f94f11b0c6c262481e607d94751b0d4165c681ee5af46b74ff94be575983e574469f56c95ae23d95b917ccd1a19da73d17bcf26a54923116fc5ee16f9fae69345ef5c89762215970516fc86e22099b1161d5fa157d67238f9695074ccfa074446f0019a45083c0fa2f1918241a820d0bdc3460bda735013c04e788446b16c9dc1110c5960898bce31ea33281093820ae82ce0c6440f0669cf10c6c5960c643f36928e3e682436b68188f6682432b001818a06694710c6de4e93ca2768084303840a361080cbda080a1a109de8d272b423f6878e6e626420f8e09ca503bcff203b4207789863677d41df3b08ec62cf8cb506edc620929d3103dc06a37140230738c8296a40070fc800600880ef3fa9ad9039e37224a83ed001c0223f780221108b0a2ec820e03b80063259aee039831a12298169479ab269c811624f80e23c4823e7e340e708380ee00183f60398319001c0ee08383020c69aee0018c1e0814007083831a6bb975e03b80f60c080067f2888a649a96e11da9723088c2e0ca40ef0838442077820e5d7831a06e80ee085c48622e821693f40ef03d820e11081ba03b827649394ee5c396c68b4884e41e914e23686ca5aa427703d820e11080e267b980a56440ef03d820e03b84424fd946a510a2d2213907a45388da1b2942d06ec0f608380ee110802252d976a56799fa12183128b4907e471a9728829a7e935962503dc20e06e80f60fd9aee09d831a874a96e9f79a92837810e03892f6a08431b03b820e52a427708381ba03d83f609d80e7874848a6329a92605a51e6ac80e669c427700880ee08381ba03d83f60c0944e51087da5178f12221942d03dc20e06e80f60da975d03dc30208381ba09d80ee03d8f5e5d742778b782071f696dd03dd4b65da93e264c80f68d541bb083844206e81df4cb959106ec20e03b81de5d781ba52a41df08380ee52d976a54c820e03b844252d976a121a97288288c906ec4863a940f77c8820503bc44231a802203b8fea4cb80f60c681ba2cc80223fa830200181dd06ec80a83780e2) (ReplayFast.packedGroup 6 0x1509c82706865271b45137a29d1e1949e75143d23a143851215ca90633ca5e9161cd8e34f8dca952a6190bfc5860bf46dba388b49193c84a1998d06146464b1f98f05161c58614a8536712462b74785aa74b4613717a0aa70645fb1909e25163dc5e7208642706428f0a398c262f8fe263545877a09c7a1499eb5118cb0e11844c77ce9c7214d9ead081c206777439313183927af862e7b944c77b49f2e18d9ea9104c552328a71e3f18b7a9d44393192863e7a542b327a9f3d0a1c5fa4d24157731825274941077cd89ee2799ce503fc0fe7af9e961909d2503fc0fe40c863675340ff7b9864e74b40a77b685aa79f40531d782b27bf80a60149fa621a8be24e09696599940a3e59f0682c9c6203f95e1014c0a60ac9efe01481067be96963e59f0621a96523f5969a82c87867188dde0c89e9a14d95e1041c2b27bf875e02988d20148d660418156812880e2bc84127bc410704180a60ac9efe73586e224a9675055cd663659baa6eb80860728036055a1ba7dc8c7a90686127bc415702181ca05281560538d966ea9bae0a18f8a31ea41a7bc8392104c62a7bd439332c9e090a1cd667eca049041c0a61b68051029c75e0ac9efe23480523aa9d2a799815235280a660782867be810621a8f462f8a11a4e0a5d228581c62669ef21659e9a97b8d8e9a184c50a1cc7e7e981523888d960a18be2846a5d233087263a48e9a3c99e921a3858e3778fbe07087e6312860e0e442877e48979029dd2a3aa81520148e221d782b27bf88d21c780a67be96963e59f0621a810607282862669e9a97b95e10a1d2e23a18ae2605a16e8cc891e5a04107002807220aa7e5029c71e0148eaa3889d2a1d78d9621a8be23c980a60418e9a1a39ca23ef82230ae8c2a32e4107029886a74a875e0ac9efe2b89ef68d382867ef886659c40a721a8052365871e0ac9efe1d785861659e663529d2a3aa815238881ca088800a004804601c808a20a9c627bc9e9a14980a698890b645c902a1049ef61c99d320418af63a68dda23241070ac9ef27188f261d78be26ea9bae0148e8e29ca7aa23096022e89d62837869e0e781e6041497b7c18f965a5492b3e58f5a7c149231a38059243d5e62439615247d61e533834a0c59d91243c4f258a490b1249e09241c58291b440b1029a09219d22e219490333b9c1e13c80e123ec52671841bb06e9cd5238cf967c148db0969d310f8e70e48086550f0c3e20f08ba1234c4ae12d8ea90acc05221a82b21c788da4b792e25a588d27a48e8a3a0963a5948fee5a282164418ede57080e285ba13258748db1c782b221a805236588d23a38e822229e924b79696594963a59f8fee3dc8c8e5a28be208591064e095c2038967284c840690389c6587909285b92da57d9681235cae252848d3584a7fa59448cf1dba1b5232ce8e22284b61a3834d1c7d6521c79695230ceaa38892991adc9f273146b31ad95a1098c2621ac453f14f852214c9e8114fde5214f9eb51edd4225c846cb1ed86ca96186ce51e47b750994de5ea47231c887b633b86ce21d48b33429d15221da723fb9a6521dd49e5329479218d89a3fa98c91b6cd6681146c7a2586c61b69771216c4ae85ba77d186c04e043460f8d68479181c60e74b8606749460f1838619098c26e0989ce91f2dd1e74e875274044eb2189c760979c19133c4ce743405313a9efe014886a5a58f967c196523d687c9208d38a80c93dd1c6c07a6c045834b5938903bc71a03b85811b8c9f227b9ef21ea9ef5184cd669da9d9201a8d460218ba6a46876e7c186127ba44eb13a886a59488225a28be24e0940a1b895e1208cfee5a544eb13a8821212c8b29c7456f2c48b0615ba1550acc2b2578457b120857913ac05235984ea12b96524b89672216969221da0262038dd653a884921dc052359a76a3d68f627958b425a596823e588767cf48830009b1d21dc86e2c89e5521bddae72689f2768486b5949692216cfea5a5484b5a6968a3f49695203e41a264a3311b5dc0e71f89f271c46b3703826a71d42570959c0e0939c1917dc5f640e4257095826272444eb014880e1b580526ee85ce13a8282047961299b86ae89786b113ac6d60149bba6e485ce359808612b81ca96490ea00b811e26a84ea59f940a59c96122ab86ae6f388490e0cc02049c12604b8bf20e046d71b58823014880f5a596521f2cfd63fb8fea5a6968a5a4a41e3b7879f1e180191dcd7aa6929556681873304084311b5c0520219c5257887321b5a41a8cea3321d7d68a5a58fee59447330148086a4d9b9235984ae3688de215587de07e471b7099a39151c54614b9eb51b5e93635986d671ca91a9da876e10c9c86708978671a46d7a4d8d6614b9eba7ab8056351a91a9da876e7b09d867a986132c88f965ba453b6fa9bca2c89b45133c25670c428f62998a107ecda23d88731047d0ae184860e7534053578828e01481fa14e811e7a6a5ee7be817a1339ef6846940a5a28ac62ae9666a24967d133c9aa133812d)))) (q (q (q (ReplayFast.packedGroup 6 0xfc03e70c45af019828a19b87050a2c0a20a243837178382720428b01984b20a282ae02e8706095c66a095428b33b81420a282b616b86fe70785da163803f00f9e1d16bc2b61bd861916adc5e71e86127209c6e37e92510e0c63e0e0439b0029985095c08e19383d9028c0a20438066829839a09581420ad9d0d0e6c06619ba64203ba6461c190be16b839a0ad80d26d7a0c9095c1420ad80a617e9df5050c06626280ed029c6f60ac40a38288066165a8023ad871e8288066829862a1658dea029825a16a8a520959e5e0508642028903e4518e763e78fa61ad86660a3425707582b665c41bb09581b9171c152173a4b5059cc4e20781663a845af3c983d9160c8da7bd44cf1339e090e0c38271b453370385ae71745234e68495141c2b678844d750d8006500440b72b824a74343835a79c310acd6120019899075d40a0019479019c06633b41071819245019c10601480060ac80667ae9e9a075853e82c84d5075c506019c2b204180520018066075853214f9f5282c83827d641d701480067bf9efa075a5ed019c2b204188d201480060198d66a4e80ee82c876e1f987de03883da13c840a7c4879a7ca9e2212488ba626440b0f68006240938a69283fe3e5849278a41d782c8409019c2b20419d2a6e7807201985226e180ee1bb806d019dd2a3aa815201c9baa7998066228806f3d58f62663a2fe04940677bf8d4a01c8dee9d8895e2679ef67bc806e27988fe45c92420199f063e58e4a22881c716581c5019cdee257899e7bc9efe352806e9d89ef627988fe45a91ba45c924226b9baa01c8d5e075a0469379f026639bb20918282019885d0acc1060ac9e9a7158546141c1067ae805200180ee3d684d70e09ec10acc1060ac84c71e8853214b9c790acc05200184c614b80ee3d682b1131defe014800603b8f5a102df060e0cf9669242b310c9a49068d02e06842a722b88fa79941f32a78afd041c63203b840a02583da3c982d67b582b280786f6170810670781f22ba82a61da80fd07cc0ee18c840a35f83da12b88e60258f260b59ed60d382b2041838213181f290742d72f58bea41741f324b875e001a01e1bd85c235f809623983da03b8f2632884ae06781f28128c2632089822679a2e0b5829e116816e85184910b5c84600182d611987b676e9dde55587e224044c730aa061102c2b204180ee0f68cee18c838228d840a2ba82ca0a9a41e10386fe170876a131875e70780066819c66171896a715440f3c9a41e19d8fbd102cc2a8f542b31c1860218c870a17080ee0f68382160875e0019a4a0ac84961418e66025a9190acc4ae0ff88ba1358ddd041c63203b83da3c981061ea888e0a982ca33b8382102875e001840e692810e0ac85c21bd80fe70747ab02587aa906a0262f49ed50acc2b2359a04a2688f5a795a76a3e58b4221b9f3e2c89a2d103c0060fc840d223c7062c08afa3a389463f189623ee41070e0863222380ee102810680790c61bd87de240a23e7ac488f102875e21d818e001888e73a496700194cd1dcc10627a46330e0828612d8cee27b870603b863225982ca0a98ad60bf87723659fd9259c6320f680ee3c989ee1c18cee0e0828628d896627587063588d968129fda26789d27ee4967a418fba9d18c2a28e463327b870633b83822638631219c2ce259477333b82fe3d683da3c98fba023801a300875e1f980061dc463318c8ab2219840918cc63210249ef0f683820a1865e198847127ad6720019a09275c2fe1c9c2c21c949d30a7896524bcc2e90b46470b282fd18cc10624b865288f86321499e8627b9cbd18cdc7e27b9c0d171c53618c43830e085c607f86fe19787f10e0c3820ab82b619185da2598ced272d7aa00195e1191c6460e049a768e80065a243831c1838219c867a1fcc3da11cc98603b43831c285da11c807233b87f224783da328870603b89a63c986ba3ef8e8e30e888a0e049a70f680ee3c98ca21c186760238fba15481262478c0111cc70633b82fe11c80ee3d5867219e8fc60f644730bf80ee3d583da26988ba3778fbe1f98c4a1268471269c496259499b0bf87f31fc8725263c2ce0b2896525bcdae976896e145498b1c1897b0f6866e199898525bc01e8378ea107ce81212b8d66365a04a3a68aea34581f1194c65271d49677779c321499dc1258c672362492b7af9e8a1499c81247d3ce4ee8fee4e1486b7478526749465379f85267ac45ab7a285aa7b945131449f5675186527c946131849c811b8c86a7ce896e71c462f18b86e121ac9622599c79219c86a88f886614a89ee7a1486b7d489ee73b415705588660949d4614a9d1d219dcbe14a9ced20ac2ae04b47277709dde14a9e1d191c2b618646337068632717462f1919d2618b9d2d191c64618e9e951c7dc4a71f85aa71746e374f9eaa18c9ed11b5df567b7864275146b77b49e7616a9f290acc4c61b586b67ae42070e4969e08141070419f4e0ac9cf11b5c4c61b585367d489f273b45730929c49144c512) (ReplayFast.packedGroup 6 0x1969109dce8e22284b6248417b786817a78240930248909093db760b841af3288fb205941433828d72395412b38284ae35c876101fc07e0508299049c0660de807a13940af23a88ee06b407f0939c91014c052012a06a0f6804a014847201f868a7fc8f8290780ed01fc08e09d83da1548ca2012805238584b633b80ee019a08a0178f269078d5a8678c0230a8c4286e85d63678a9e04980ae36782de28c83c201f83aa02d8129049c12601f8afe28c439338584b687da59aa41a75d0a6dd320949ef509dc04a01483da172847219786da03b424f735825e73a417b0979d0d050c26a0939d4102bc2c605240ab6e19baa16c9b1d014c0ee012805235c84ae0e780aa01e817a0f6814232885523c9a41e3838c2a3108c4a08285e6098a93a02b829a2a38a32300a6022248129098cf26034c07a14c40af1548ca201e806d02ac39e03b804a0148d7205e83da0e48ca21548f269078e0e30a8c4a08280aa03483da3288cee3d8801a1f980ae9fc8de693784662429c3214b9ddd02ac04a0148d7203b83da9078c2a1548ca2312820a1798f26383839e0988a1202a80d30de8ced02ac3920f6817a00680aa9da8f5a1f9842609d88ba70787220344277242827653e9495098c04a17982610e4c6aa0e49c1d0dec4c60de9e99098c26221d439f03b805201283da1778d7232885529078c2a31282090e0c8826ea437b131854671542d71679d2d098c2627189cd60999ef50a9cffe06f859a04342076e9897e6c741f328785ed068c2729d6418365b9cad052c74a770405333b80523ff817a052804a6e7805e0198d5a01c81421df8a8e0a0a1269c989ae24783da74680420dea4de53aa0d105ec1061ab9c1d050c0b299b810670740ff019805e6e79baa01b40d37a69ec618d9f01019c53e7a6a5ee7be405f0a988ae7a64053014805e0819c1d017c05219c87f1014c0fe70780fe01286ba33b80526cb9d266ca9d2e7539d1e21a8e0214a9c1a75181823568b9a0178dee8348f4226ba4de21283ca1fd405f6ca9b2e3d88f5a2e89d5221583ca1ef8d5272487ea169813e017874e98b405301480061d7405301482fe1c98999014c6ba0128d5a03482461c285e2014892a73d8b9a094814278983de019405301280d209180521c241430919bd26f3817a0608ba278680b666383ca1ef845a004839d014c5e20918d5a1ae81422e680521d989aa28081f1014c2462a680526879bd26f381ea05e81825c88ba21169e19050c0fe068814215c9cbd068c4fa731414368e85963648526717861238090e64519a5639c40d351e80d224a9e8a7b982ae1bc9cf5034c04a51e86f6033810e01480d29ad8865034c6520ab9ea1033cd5aa298ade397406726aa311014ca52687404b0f680ee3c9804a019805217d81420688985014c0ee0b583da019805217381421b6867e2614053012805200180ee69281720f68f263289a3a3178c8a019838236b9b560fe989a9918516837939e03480ce66c972211884023dc9c8a68b90762c28baa80091de2a8a48a2708a4e9879a1d0fec066012805200183da0b580ee692838236b8f264e284b21a69e923a08dde0168fbe66c885a1e0876e1f98d7e30a84029b38b465558f9649f9a2d0e0c1720018f26261a90666c838262689420474383001884a22e80e248a97210b5c04a3aa83da019814203b8f26261a41ea41867e3df9299068e90619f87ba48e41431a1896d047c11e511413b0fe9e6671885427be40a713a858271840a31029c31012c066012865a04e8142019804a290865a1bf80a6028413b36b80df25ba0e1028ccee02882960a7803d028ccee019804a1969c1e290813a02880ba6cd8db20f68ca210485529ae87ce037800e98a80ed04ec066012865a14383d9029d0be994801e9ae83d9028c7ba144404b019804a028866e6d5a64603b83da1f8939e1249e21028c382165804a0299f520289cf27b8813e0199f5e04e9c1e190863e75284da7ca413b3808602199855a4949f29029c04a6f79be201980a20a18da220ca2f22fa850619ba64642f8f2e03380dd012c06602882860298dae19b9b56991851600280d203384d21658522990804a03b83da3cb87e27b5939e12482d62fa9e1e785896a2219a05012e2f216b895e0679b2a6c79bca117813a092804a27c81a1148c066029866e6d590127179c1a14882b116bcd665ec452318e832271b44d3019a802029c066028828602985060e08cee03b83da1d7a41e3c9800600684d27b58bf22fa95560409a050e0c6fe019828b25e80ed095c08e0a240a70958066028828616b85221bd80a60e080ba01e9b3636c80ee14ce62a7b543830e0858d148c286043a01e14c82ca28d8771095c0a20958706019866619a81d610285220f645ab2508411095c06616a80ba1c184b209545ab1c2859616b80661c18602199866a16a45af0288286019850712c8da2359a0a602388320a2d4ea0f640a3028850605040a302880660a2901219b85ae0ad8cee1bf85da)) (q (ReplayFast.packedGroup 6 0x17f42830c382810eac3e279a421f0d7a27e7e7843d06dc3120234157087888a06d407707a815500ddb326be402f01d82f5007c036007800e00b839fa1592690e4d2ae17f42c70b189b10deccaa00a436f001a8c5020d3260209c9d099cc76099430314a858506bc68e06b40f71d680f507ecaa607e42ff16586c50b9c80e80942e32ab90fd0b6e92e3d442d33888931058cb8e05842af31e8d310a9c22a222a4210a5c006570429325995550a3d13a68a428b8bda18a83541fb23d8c6207e407307b8aae8de906241b9126468904e01ca52a1878279077c1de59f42830fd8301099cf72099426b4728c12792426710091dd098c7e612342572bc8475000daf60009afd093c8f60408bc6462a84907ccbc607c42430dc91e507ec93e7e541f3318831623da18674141df271931d02fd13602f41970fd8d8105ec1968ea836d055c93e2f08c960dc8f123029431037c0de692414b5ca8006572407f5bd807d050e40a3e9a8b904dcbc63d98dbe89b41270d98f12409411f0a680ff3fa80df0019695017cc6601740b72f3a03602d812102fcf7620440b702d80be7fa40d34dd80064b440cf50580064fe40af31b84062d640933d181dd023c1027d0407f01f972e65a407f64d807d020e616950407f21e96e501ccf128c2405f31b9a81012c25e09a9c0100fc266723402b00a803e012866a01c404b00a803e012805e01fa03a8368cf2343808e6d580ee0f68e5a020839217a408f80e8db203190be03480ed020c2821c587e20a0871612c9d1a98d80dd01fc02a00f86966d587f1017c02a00f805e01cdb5616a83d9017c02a00f9b5601c804a0179c5a00a803e1a580c612ca28699c8cf2343813a01690cd017c03e017802a6d5807321283d9017c04a00f802a1a08ffe35c869612ca286343805a0f640530048082436403f00f80521c1805e014803e00a9b366cc8dae36d80721898f4204785529ae82e62fb87c101cc02a01780526cd8db236d8dae02e90be6cc803e1f880d204ba3160b98bea3ffa6ba1ee90ce0a3862201c807d017c0ee00a803e262805d014c02a0a2805101fc7c61e940730909ba9014c0ee00a803e014805e0f6807202e8ca2154884a2618f2619f80d23ff80de8c5407302e868699d87e28c5871a3ff405f00f804a0f6887602981f206e4053012802a368a0d235684b20958da28348d5a3798bea12c8e0a863a64a014869a1d8882287084aa8c1403f0128092017803e17886fd00fc09201782b60ab804a7168cee00f804a024805e178802a19b866611c82be0ad80ce7869e2604d9d0d017c04a024805e0ed8072017804a0249c5a00a8e0a36b8e9a6cd807e04e8ced01cc11e707405f02483da017808e03b802a017804a71689869078cee19f80ae04e80ba01c82aa98a82a649940af12c8da23568c02379405f0129c5a0e780ee00a805e1f7a67602b8ced01fcc9e36b84b212a807d024c09200a804a03f83da11c86661bf9c1e17285de0498cee1eea67a6cc86d6150858d04ada4e0019699049de8a747864279740ff024802a03f9c1e04783da10480ee1b687ba14340ff024802a01283da11c867e22e8ffe03b8d722128552328808e12c94ea90781fa1428262006a49e0b440df02e8bf269440c338585d235c858902bc0ba04e409300a8dae0128e0a024866e3a5866e9918f3a0c88fbe03b87de006409300a80ae0128e0a3ff8d7202480c201483d9030cdae3a69b36a30409302480af36b868603740930508ffd01fe0d285fa18e3d58f628c140677129c221d49c69015c056130405f1a68ddd014cdae12c8e8e1ff402b0f68052012891e03b8cee0178876019802a1c1870a17885de3a38e8a103867a055888a3de8ab239485ed019c05e24783da01280523828d5a36580661c18e8e19d8761019c052012a0c2382a08a3658d5a0178cee03b891e0f6806671681f207085d603f80ae05e8721019c052012a17e3828d96356805e21d80ee24783da01982e23a68a7a2418d22030834d019c07e26a81b9017ccee012805e00a806671682ae0bf4067017802a33b80ee0f6805201280661bf85de27540673828e8e3a2840e19d86f630a8c4204a8646350402b0f680ee3c98cee247804a0148e0a019837a35c9c5a81a80d2396812600a80b20419c1e3a286a617ca16e233405f0f680ee3c9891e328804a0148e0a3568d96822a17e830a18e2ba8bea01786f679889062519fba8c18d223de82960d388023d687be282881a86d405f014804a85f8e0a8228aea247a18e0e7a0c23658d5a0f680ee3c98cee32882da7078e9a2419fba348834e0248ffe017841e05240937ee89464828d5a81a824e4788292024424f2ba824d0b6cd5a0b888ca1a985f20b68ffea4e8f5a23340c30b88f263828d9685fa18e3a68bea2a2a3060308802119a6de663417b3a386a21d840af0128d5a21d80ee24783da02b81060d39c1e22e849605e439f382a08a06fa0c10b8ce8e3a286a21a4812a3ff42df2c58f7a06b8fbd0a6da46) (ReplayFast.packedGroup 6 0x2c8917640d81a6001828d15ccc9e9fa456f1018809158ca1a852432f0cb804107ee42a07e91a63e5872912cc3122fe9fc644f424b3fd9c960929cd90dbcd72158412b12c9c9d02fcf9e017c05e594836e04c405f04a80be3f8805d02fc12a3f880be2694567165909d073c5960734563165a07500ec59600e43c3165a5c5043c3c204343ab0ea810d0f8c3e204344fb13e810d156e52604344eb13a810d136c4da04343930e4810d007c01e043439f0e7810d020c596020454f165a141152c596711439b1658399074c5960744547165a399008c596008422716582250d8c36204344bb12e810d06cc1b2043420b1658209150c8c60434157055810d14fc6560434533165a5c114bc5963fe452b165a4b5106c59610645271658615148c5966164517165a741144c596667450f1659979142c59640544ff165a1d5138c59697344cb16598e112cc596a50447f165a931112e832043442f9f7810d108c89604343eb165a0110eec5966ee438b1659dcd0dac59696e4357165a6ad0ccc5964574303393810d090c5e6043423f177810d083c5ce04341e3176810d070c1c204341ab170810d065c576043418716584e105ec5961c041471bd810d050c596398413706a810d04cc9a602f805d03cc0f232e40bf04a824604c8436090965215b80be6828136050850606580e21f883e9050e042823a09d04dc2425949a0a0fd84363b08136065936902fc56e2f880de04c812a09096520fd84360918c7e7e9a5d28468cc26819a1e2a8848e24f81ea050817a41d928262682a204381e202f85062c28bae8bb894e051841d02fcec231d8f6e0fd84361f9818610b8f9a05c8e32083854a15985be66c80be4d8420f9c38285078c24610d8be2330848e31d83f61f880e21128bae141a27a827413709182921238f92810850504cc12a090972215b96520788b1e0918132555a1fe15e848231f9a0a06381369649cad04dc4820fb87e64029f6672b413359481e204a81366819fa668296520638312272921e04c41370c48be231a895e04d9a1e9749a0a0da818e4348abe0838c1246589f904dc0fa0c48bb62c28ab624f823e0388f2e04d8ec2854423f3248f1a0d9a15a72941e3594850631ea33287f8aa20a4856e0788ae6681823e06283322e48ef2107423f31ea1fe0a4a3322b99a0603e8ad2687965210280de31d8aa22f38c9a08f9c4286988f20c2820e04d907e3c88f2a8bd83ba12c99b108fcc7a87f82928cc8ae668180fa2b48f468108bce2c396523268ef23b8841e2e4a31212f9c4a3d687ea71e90de0c09c55078c5060378c7a87f82928cc8aa25948246682818e08f81e268180fa0cc8ef213f85627034333710a09e23c830a083813108fc246073810d078c5068cc8ada687895e5949a0a06380de31d8c7a87f8292165823e3b08ef2107830e108907e420911a41a919a0d581e29ed423f8cc8ada6879a0a2a8a3c5017c9a601781d604a824208f9722132850508fc2425c8856ea5c9a062eb9fca687893e121a20a68289c65948c6a3248b0a2f88cc20378c2e3db83323e8823e4b1935611f99b20388292100836647942433f580dd017c12a075838a141856e2f893820378f6e3f5805e59483f609083eb4cb8291090cbe24e09a0a2c28c9660582561f89a1e68180e2271893e2eb8f1a09041f359c81f2599438b15b8c7aa5ba33281082ce0ae84360fa8be24e08a820c6c31a0e245075a0800668b41bf06f810d140de2277085b6782441338880d10f8c4120f844fb104850113ac41234b44db10491bd0e7c4120e744d3104a599131c41218344c310494e90ffc4120ff44bb1048e5106cc41206c44b310486e50b4c4120b4405b10480590d3c4120d344ab1049d71127c4123004473104a7f50e3c4120e34467104a071118c41291b443f104a16d101c41287d4347104a1b9034c41234a40431048041019c5da807403b10499023968d1e38294e9005c01632a891d00ccf3a12c84ba22d83961f54017101846212b84ba4df93420348016019843e21092ce4be83f64a7934234984ae00c8d0212e80264e38efe31d8ddea3c88468cba132424936641e88a610a933608b830a07987c9005d34212b803a00584ba0d1a53a019848d034d37e034937e4d084b612e849e1198472211882e4d9449f122843d11cd3424b384b600e801612e92ba0d1854e11940d34be80674d0803a005843e12083464b384ae00584ba0098486120929e4ae830e0349fa64dc812203e8065034c01600c80d2072818e72644631189385119d2ce4d092ba778938d118c466001846110fe04212b803a00584ba0d4843e12744674e480064bb44633f592e5117c4b612ba73e33f443f3498d023c1442733ca581107d8fe001961d073c9de0648e3e39881ce73c44134e280064b84163287a119056cc7e7de40cb058815a032822d086cf3a32883862f68219102d386101c0064b743fb2ad9a050f8c4b647342c70b189b90f6cc8289d43cb0fda40694643c3962a55a))) (q (q (ReplayFast.packedGroup 6 0x812a17e1da9e928378cf674a8eaa3a687ea05488169749f661e440a701b80623b7840a2f88c2a30e8c4a3e08f7e7f98cba0298be230a9fe63df8f823128c3a01b80623b7840a3288fb204f814e03a80f5053cca24998d5a082a17a069a4de11688bd04fcc2a7f988ba123411b892a41e812a17e1da8cf63aa868e4a64107116848d03dd29a22f8d6605f40eb32888ba116929a9378d6613040a7261a17e1da9d2a3aa929a1a483ea0548e8e2bd81c2131848d01bc0623b78f262f8806e97e8d6203a8c2a3108c4a47c9fe61c187121238be232e840a22e92fe2618af619e8a3e7e681b101bcede018840a3c98be20d38de61c1a11636788ba30a8c327f983c612340633b7840a12780ea3c98ede3768dd6102849e0d384c203483222f89fa64998ca23aa85f6015808601880a61db806e1c3891658284ce04184d5034c68e7f682d2057a0e9029cede102849e376834e03a8dd613083222f89fa64998f2632880f63aa82e6015808601887de1db806e86d89169ea80d25ff8e1e0538c4e32c80a600186d20019e9a24388e27bf40a7029947903dc1520b440eb1038705030c162499406b01a9655025e3a60c5835e76a9d8605295a214da96101fc0061d5869e58081f612d406b592964659381fa59040579df8ba63b740474fb80064fa400f00381e20219c5a1439bde00381e2021818633d83c21db80461599ba6144a67e8288b0e018905e14e9bea6ef9b466f59b2a0bb9bca03d80560e8882a6c24057237806a0158eda458404730f8c3a20f8836197884d003c00e2c38b1a019a872011406735ea90d011c00e019833208f400f2c38062417874e1e0876e1e1806608f800e6e980460019bea6f2853a6c79bbe6d1852635397a206682ee6808102416400f35c823e061800e30f8c3a03085161978835011cd7206180462c3806241784a66f2853a6c79bbe6d185262379662576813e0bb80ea040831d019cc222c380624178c3628f807d018c06601899a2018811a1e1876e35f8b0e90684ae2c68096285820e06f84ea6ea9bce01781d61b2826e245a66e6c2409704680960e0411b4318061025c0620258b0e2c687820d4406701899a20258b0e9068d7e12b8c3e30d8b1a3088a26019816e06a83be06789961c1811a19b866a155a8ae6e0411b30f811a19ea8ae160411b2e08b86046416f2c3a41a30d8c2228981e228e41132c39ba61628936096406301887820188786044411b36e8555044c53a2c3850501fcb0e14e9a826f79b1e27c9bc9018c06282c806201f811a044a2666d7407f2dc8062a4e8b863d987f9018c0622dc8b8213f89b9018cb722e089ba01884ae01fa18e30e8232a55407f2dc8b8226ea16688e807e09085f605b822908ce41e017422b2c68b161d182c905bcb1635983ce0f88dd61fba7ca017407f2c38b1aa1c806212b8c3e30e8b162c68b822e18b8a2dc816e26e89b635984fe06a823e139800a0039b5e0b387060a9822a1258caa2b682320d5883a01687460e7866e01f439f1558da21ae435730e8b8619d8fba04c42cb16c841d08acc3e30d8b8a0fb8afa08aa6ee19d84790a9c2ce1c18c3e30e848e15082a68c887e90a9cb162c687462e18b8a829969e1f587e905bc07aa4e816e2e18b727b587f905bc07a1398cf230f835606a8c3609084ae2c68112010816e6d38b822dca93a26c885230e82ca2c58b862e2870682182a60e78fca1d1807f1f5807e6f142430218b822dc8242a4d89b9090e93a9df9bea0218b0e2e18b727b59905018c0620908aea30d8c220ee8a3e1c4825a12843bb0908a1e0188aea1c485c6162425b6c7859e6ea40630eea23a30d8c221698a3e2c38b160eea8ce096856a6e982422b989de2c39b1a6db9b7a6ce813e01843bb0908ae62ba80ee1f983b9096cc3630885a628f84ae2c584ba0908ae62ba8b822dc849a09689ba37580ed126c2422ba8ae61258c3630885a628f823e2c58c3a2c38b1a126a8ce6ea85ae1b4841e150874616cdb466fa875a6ef45af001837a69098fa9169a29126c5ae12645a70908ae612b8b1a2e08b7202184ea169811226ea93616bc7e603b45a70908ae62ba83bb1269b5d090cc362e08c222dc8a2e28c89b626c83ba09045832e28b822c68581163ca1e61844b700185a616340b731e80b501dcab601d405302180510f3c4b60f340531d38051059c68e05942df3cc82dd042cc7604245ab36988b1169c8f659e45a330a90c9165cc7a9a3a04e9d3a026793810d163d9fe001965d162dba66ea85a26f745878ea8a6912ccec612c4583035804115ddf7214a424b33486dd012db866f785b66ea403f00f9c760128249094ccba4758cc5092c252705408f0d7808d080c3d28278776080403f092803d11ade0a11a9cad104c46620f404b0128ff671d404b3fd80490f3cd96104408322a80810a3ca6e276425f5b9a0de5be425b0f38499094c25e0949c09092c25a092403f725826e00f40c7031a561069cca21eb87be86d86ea12e40630188a22) (ReplayFast.packedGroup 6 0xdc00a30aa41e8928c7a308800201080523c98be232885aa00da0b2138a77e14f868e7f6805a075803e32c8235016c68e2a2815e2544037000800a30aa41e31e8be216aa24a31f80420149d2a3aa8062054a52e09c868e4a6a0de1478f5a01f400b00080521028be232e800a00d9d2a3aa8152019805a0188eaa74a8ca23b98eee1188d1a01b405b01a828e016406f4a692064388a06207406b019800200d8eaa74a800a2f88cba2818059019c00200d8eaa74a81527f980423c98fc6a41a41e3df859222e803b098801900dc0521e18ce20148be23c987860028cba7f9804200d85720f18039016c1ae3774037014878635e800200d85f609d916e12f403b0418ddd00dc0521e1a77d002c0520028786019400b6ea85520008eaa0108c3a892868e1b2400300280022f880c1002cbe29749265000c0022f8806a32e803a328800a860926628080361f991f201b8ddd00dcbe2102805201a800200e800a86092667e98f5a32e8f2697e8042328803604b8006016808e42887ea31586fa1ac408f04b8f5a1f7917e01fcc56272405b01a9fe62f88f2697e804210283fe1234037328812e5ea8c56437803619f805901bc166907400b002806b30a83a6907400b01487860028ee212f40577bc9c627be91667a6400b7f98be232e805282c8786000803a3c9a5fa1028ca2499a8ce7e983022808d0a3de8c4e1308e9a1d884521a88846015895a002a731015c0420148ec23c98be23288ba242e835a107806a015829101ac1ba5254057848926e06e941d000c0522c38b160008786a3640031548be2014840a18280423c9a5fa3089fe636ba18e4998be23088cba7e9a90e1e287e68c48002315824a001873900ecbe23c9a5fa00e40430108be24e0926601a80523288c7a8cc8ef28cfa96e01b8ae2006844216585f6907810e38882d9010cbe24e0926601a80520109d6212182167f29fe630aa41e45b84263c1878623040432f89382499806a010805674a8eaa01b8c2a892868e907406f2f89fe60ae8cb9015c042014840a35e805a015868e1e7a41d015c0522f89382499806a17d878601540432f89382499806a014840a01f806e6058ae232e8c2630a8c2e084a41e3a18e7e10f834a02388be4a69f8602585f6021852e04d80420e38305025c36a0ea408f102806e2f88ae232e8c2a9078e860148e7e10f981683787e901bc07e0148f2601b87e222fa90645b8426192406f01b80065c8807e21180a501bc06e0a4407f2f89382499806a014a24a4818dde3df87864a6406f2f8938201a80523b0806e8d38cba30a8c52907965239a807e570842645b8e6a499835e14182b259f813e2eda8b224e90923748b2623c88020b182aa0f385f501fd67e599893e04f406f2f893823c98aa22bc892601b9fe630a9652570835e785807e59ca3ae12d406f2f89382499806a0148cb20ae9d2a17d816a1e18052a36801a0b7a41d01acbe24e092660148be201ba3328d38cba0b0829e0ad84863098c2a892a41e103806a8df916e1098f063d687de1e189be22f8286337894a0f8406b2f8806e32e8c2a8928846103a41e314a34e12182c211da3324e080523b0840a3c989263d6806a034878635ea76a0c8808e02580ea1b8964103ac6e205340971079c7603a814e259810202595d903ac7b2769406b3c9a3322f88cba30aa41e3088ca236a8e8601a40d38d382b60a18e222118be212184768cc938210f808e10795c20a481f2141408f00180e901bc0522b882ce7f98c2a907840e45ba0421098f063088af20af8f262f88ca21e182867f68daa01acba20d6805245b84263c187e639a8be24e0806a001829214189ca59c9666093967d01acbe24e0806a2f893820a49a0a14197aa06d9a05014cbe23b7805201b808e30aa41e845840e0348cca94788d5034c08e30aa41e39a806e89288461038ede8458c7a30980522f893824998f260b0848a0b3829e0ad84860468dda034a37e0a1a41a200893a03d896604fc006570961259c967e0d7a8b207d89c6161411b0468006053813e533414f001966504fc0de10c8102272411b03a964259594c61cc95cd023c06e0148be28769fe501bc40a3b780522f893823c9806e3f1a906907884630a849e47c801a7f98cba2da84862b8808e03dd65203ad722029c29276e8505023c00658e80de570850659c81de599406f1028ede0148be24e0926601b8eaa17d876a3598056a5ca33e0d387de1db85a224588bd01bcede365840a3c9806e1da8d6612780d20d3406f2f880524e0926674a806e7288222892406f3b7840a2f880524e0926674a815201b8dda05c8e2236595f62118fb21a3a0be0468e9a22aa0de6058ae21fa8cba1e48c520c280a60018292570850627296720239665029d72259483ca0a4406f3658f260d383460b4406338893ad014c06e0188ede2f880a61f987e247ca41e845811a812a17e1da9e9233d8cfa74a8eaa3a6838a9748392014841d029c06e0188ede2f880a6892a41e845811a)) (q (ReplayFast.packedGroup 6 0x17408f4cb9651003cc7a8cf800d022c05e00aa1d20008c7e0a4829a022809602380de3b18fea5ab9651025c2965c8408f0278505022cdf2009408732680f1014c29a32d80865959a0e0149559021ccb63f3965a5579a12014cabe014408358b800666b407f3ce83968c1406f8be8061011dfa6009403f3e088a63af883a105a56a156880a00a8b7a00fa6c1009c07e594807e692804600a80020098cb601b840201f9556885802a000846d011c02a000802632d807e32880622f9837e440a1fe15e931a3088c7e03180e668288f67ab829a21880e213c89c9009c02a31ea1fe00a807e018a04212181d600980fa555402700a8bce020a5d28cc807e81084860758aa231e806e000808655580266c39b0671893860118b0e31d840232881da5a78456113827a4109046099907a270842a4958c4e0c299263df873e10183fe63b84d1011dc1a00aa04212181d66c18bce97480468cc402700aa0421218c7a2f38b0e00080b680d8f328f0812200980ba022833654282ad022cf3632884060d183fe2738c4e114939a388862e2014087020802a01b840201f806281084862f3a5d28cc86fa07580025558bc6021a3321be8002038840aa3b83420ff408713d82b20388c06687408301f802a8108486075a3322a88c7a01b8c763dc840201895562f180fa682a2a20f9907641f908a2d88b5e2d98266460906a4a483b2278897501fc0fe019406f037837a01b802a8ef8f3a3d780021fd406f677800200499e9019c0a60a640630539a05015ce3246c400f2f38c7a810848e027878e00340530c48051003cbce31ea332810800e0b3831900fc03e330404f0d7a1ed012ccaa04c40472b981da01780020a680fe6879a0607a972215e86fa0a481260384043000805d00dda1e001967d003ccba0ae8cc1002c036002871200382fe075400f0039cd500dc712002804200080060129d2a00d822663d8f020269f6100dc712002804a74a800600d812a010804615f845e000856e0018d7e35e85227c19cd606294820cf947d012c00600d812a010800a1c4804615f8be60008f82328a06a05080d2030832602a83da430804a20985624ad404b63d87920f5813a5eb40471178f8217d8ffe35c804622981d220e882e11c84161db8741011cffe17d804608e86c272482d674c4047050836e31f84ee03282e9008cbe60198c7a82b400f06281d5002c0420028ca23e0804200080362f980226188c7e32d800e01380462e1804a20283b5011cca23e0803601080020138152071808a151854e2f980226188c7e32d800e0e68046018806e3eda7223c0841a1f6880a14685223cc860227780023be8d5e01540631489d922c89ef1011c04605485463288f82010800200d8be6008986231f8cb6003800628384ca20988421e498fd013cbe6008986231f8cb600381623aa400f152839a00385c614a80861049f7201f84460448539011c0426188c7e00d8f823288cbe163871201185c614a858a7dc404700d80426188c7e32f858e1404043020812a12580460188042171804d011c082618812a1259b5e00d8f823288a2a14c9f72011408304a8496023808206080960dba84605e4083023a06a0208469023c08e650808305e8662a11404714a854e90d880a010c17a03a83b603540370208436123802a001804631f80360104047020802a0008f8232880ce2dc8bce32d83f610d8046062848e0019cae14c9d660c49555011c006011947e8859481033c08210d848e3308029010c042618814272c4083020812a123408300a80020018f82328808203394da5c9814a06284b25d09cae2f3802103ac49616640d71258501034cd6a030ce1683140a70008029026df0616e9cf9025dcae6369e09023de2278285ba72b407f1de82f901bdf627a385b67c1406b1648ea2941400f0038575019c33a0cb40637a480ed016c78a005801a01680023d6840e892a41e12a869a0d283d64858c5633b405b1e2801aa0587ed014c18e31c90d293588f609a40430fc8006157403f229a8563e090aa3ae8ca2108854210b8ebe156883a1cb8c3ea118d1a0dd803e051815611286a60ae80520108f261248bf232140532028b7a32e80ed00fc80a3e08542125848e2f98002229855a1cba856a118d1a0dd8e823a38e6a10b8ebe20e8c4642a8eba2e78b9609482020f483de047803e1af867a19b80d611980522bd84ba13a8361014c4960948aa20dd891a026817251e9a1e9e8972100fcffe3aa84da9ac893637f403b0fe9a1d00dc32a5018192591400b00280362bb871100dc00a31fa11a3318b7a2df8be60ad848e05e88ba3f18fbe142a979002c14200281fe61882b6013400b002803a2de8fba30a8036331403b33280370ad9861004cfea66c400b0af9861000c00201087060008042014840a1038c2a0069fe63bb83fe00e400301080521028be2000800a3088c2a31fa41e00d8ee63bb8d1a11887863c98ca274a8eaa018929a05482727f69d6283781ca36a80121f9a69d) (ReplayFast.packedGroup 5 0x66c80120e18046005803202280de180804a079841e01780420008f3a227801a0028cb60079fea08689561cd8021012c02600487960018049011c02600487960018046012c25e017404700487da00c8026123808a079815a27a818e022860227287061b39d0a0689ca900cc0de009803a180800601980821b08032685804263c8012009860208e80061b0a92674340430fd97fa4968b568d74033009803a180823a00186c20048c7a00c954e1f69d0e02f9a26000889e080821900ccbce31e80260e8848e330402700e8036004803200a8b0e2f3805e01f802500cc02a010801200a80461f69fca180804a31f8ad20178f3a00c802622d84de0148bde7eea89201f806a01e8e862c59d1a08184f9012c01200a804a01780530e58f3a00c80262f7894684ba7aa01f8c323588b16118a3c9012c01200a80461f69fca0e5860204b8bde2518ada0128f3a021404b022804a018945a85ca04638a404b0018051011c0124fc805d00ec02a0128c9a2918012180803a0098bde0e58f3a696a09a30a8c3a31298ed00ec0de00e809660c808900ec05e27a804602289ea003809600e8292123983e01b403b02583f618089ea0038a4608e808a07b80de31d8c9a32380120018be600e8e6a9f299b23dc887e9219b266ca9d3e4249136476881229286367509d262b987d100ec08a02589ea000829a29180067e9806200ea40a45ea252272401300a80e2022805e02c80020a68012018802601d8095004c0e201780020a6807201780020048be602c808a07b8ca20038c8e291860200197220df84823d7914287f93167e9857a81099b22a880de308884627a960a32d84023dc80c6271818e2c29086731810a469863694a40b3004800602d8062687802a2b6914200a805e00080b102dc05e00a895e000802602cc29a038809601cc3f640689c9004c05e0a4802a000829a001808a00380e20d980de31da1f268b8c7a2f3a332810848e0099fa69e389ea4438036063801207b88720a29c8a01c830a41d9082036a68e468919a26482e102acc7a00180923b298fd029cae6018409f03f80420a6407b02c807a7e98121026cec632d406b11f806a065a945023cbde018408b00381d5019d71a00195b5003c05e0038096009a97200a400f00380de01780660a4808e02289ea00a8476605825609f8aa200d8062141893e3708971003c00e037808f0268fea0a6400f037805e594800e107a7e2019400f02385060e884360038029026c0a6))))) (q (q (ReplayFast.packedGroup 4 0x1989a22e931600a401701780263e0800e04a8541003c02a027808a005989a0079a0a692809600680e20dc805e59483f6063922a66c8f82229802291d843a68781da3a393222e58a9e311883a0038ebd008c016626805e025801a0389a4a594801e682818e48a802266c401f022801e009c016626401f31f9a4a0178002691801a038809600999b20bca53610780320a48be6594801e02489ca42591f63d3802d00ccc7e8b5909641a804e023802f0298cb9009c05e6928096594801e008d09241e82a200f401f02583f600680e20dc805e91d843a05d9a1d006c09e017808a006955659480060459899006c09e017a0de66c9a4a025801a687983e023801e68280a6846401f3dc80ad006c05e000809e691a59e21880170019651004c246226400f09181cd002c912018400700a805e00380020a6800a10080260019722022829221f821e272400f037800a00180260049722022a486424928641e80021008c763dc800e760a2a23e6817201589e9004c03a00d400f0a680aa026400b00380de009801218080060228046002848e00596fa5b394da0c3805e759801a227834a29d83ae00b82f631e8bce08ba55a02840170228c76079841e0a08291002c006) (ReplayFast.packedGroup 2 0x1780020a680fe003802a0178002691801666c96524e180066269a4a00682926c89a2e2f284028cc83fe00286fa0cd80e2a3b841d002c00e00a805e0009a4600599b25949386001989a692808a00682926c89a2e8cc8aa20ff92fe6879a0a004818e002a3c6016a68d006c05e0039652)) (ReplayFast.packedGroup 0 0x2a)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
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
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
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
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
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
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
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
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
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
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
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
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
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
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  intro h16 h30 h56 h64 h78 h84 h92 h94 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29940 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨bk45.1.1.1.1.2.1,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1477,(R (zp true [21,25,61] [] 0 0 (by decide)) u126 126),Z1477,Z1477⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,5,6] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z161,(zb 24 2 (by decide)),Z161,Z161⟩,⟨Z979,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u84 84) u126 126),Z979,Z979⟩,⟨Z1755,(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),Z1755,Z1755⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [6,9,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z328,(zb 47 0 (by decide)),Z328,Z328⟩,⟨Z1148,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z1972,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1972,Z1972⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,47] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R Z1251 u96 96) u120 120),(zp true [14,28,47] [] 0 0 (by decide)),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R Z2101 u120 120),(zp false [3,23] [46] 0 1 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2995 u126 126),(R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 7 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z748 u16 16),(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1518,(R (R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1518,Z1518⟩,⟨bk109.1.2.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 28 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1005,(zp true [11,28,59] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk43.1.1.2.2.1.1,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.1.2.2.2.1,(R (R (zp false [6,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z352,(zb 53 4 (by decide)),Z352,Z352⟩,⟨Z1164,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1164,Z1164⟩,⟨Z1995,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u126 126),Z1995,Z1995⟩,⟨(R Z2756 u56 56),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z505,(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),Z505,Z505⟩,⟨Z1304,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1304,Z1304⟩,⟨Z2205,(zp false [9,17] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨Z3047,(R (R (zp false [29,33,54] [] 0 0 (by decide)) u30 30) u94 94),Z3047,Z3047⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 13 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z810,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z810,Z810⟩,⟨Z1588,(zp true [22,28,59] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [3,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z257,(zb 35 2 (by decide)),Z257,Z257⟩,⟨Z1089,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1089,Z1089⟩,⟨Z1866,(zp true [26,41,47] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2574,(R (R (zp false [9,17,29] [] 0 0 (by decide)) u30 30) u94 94),Z2574,Z2574⟩⟩,⟨⟨Z380,(zb 61 0 (by decide)),Z380,Z380⟩,⟨Z1186,(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1186,Z1186⟩,⟨Z2035,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2035,Z2035⟩,⟨Z2828,(R (R (zp false [17,29,51] [] 0 0 (by decide)) u30 30) u94 94),Z2828,Z2828⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1347 92),(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,bk109.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 18 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z904,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z904,Z904⟩,⟨(R Z1620 u96 96),(zp true [22,47,62] [] 0 0 (by decide)),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R Z2484 u128 128),(zp false [5,17,53] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z292,(zb 41 1 (by decide)),Z292,Z292⟩,⟨Z1122,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1122,Z1122⟩,⟨Z1890,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1890,Z1890⟩,⟨Z2648,(R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Z2648,Z2648⟩⟩,⟨⟨Z396,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z396,Z396⟩,⟨Z1203,(R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1203,Z1203⟩,⟨Z2064,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),Z2064,Z2064⟩,⟨Z2946,(R (R (zp false [18,29,57] [] 0 0 (by decide)) u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z596,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z596,Z596⟩,⟨(R u92 Z1393 92),(R (R (zp true [19,38,61] [] 0 0 (by decide)) u84 84) u126 126),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [29,30] [40] 0 0 (by decide)) u30 30) u94 94),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(m.conC 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨bk109.1.1.1.1.1,(zp true [7,14,28] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1490 u30 30),(zp true [21,28,41] [] 0 0 (by decide)),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z176,(zb 25 0 (by decide)),Z176,Z176⟩,⟨(R Z984 u84 84),(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1771,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1771,Z1771⟩,⟨bk113.1.1.2.1.1,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z333,(zb 47 4 (by decide)),Z333,Z333⟩,⟨Z1152,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1152,Z1152⟩,⟨Z1981,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z1981,Z1981⟩,⟨bk113.2.2.1.1.2.1,(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z472,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Z472,Z472⟩,⟨Z1255,(zp true [14,28,62] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [3,29] [46] 0 1 (by decide)) u30 30) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk43.2.2.2.1.2.1,(R (R (zp false [24,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 7 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z753,(zp true [7,26,28] [] 0 0 (by decide)),Z753,Z753⟩,⟨Z1575,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1575,Z1575⟩,⟨Z2329,(zp false [3,18,23] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 31 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1063,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1063,Z1063⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [6,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z357,(zb 54 5 (by decide)),Z357,Z357⟩,⟨Z1168,(R (R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u96 96) u120 120),Z1168,Z1168⟩,⟨Z2006,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),Z2006,Z2006⟩,⟨Z2779,(R (R (zp false [17,18,29] [] 0 0 (by decide)) u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1315,(zp true [14,47,59] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨bk43.2.1.1.1.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R u92 Z3082 92),(R (R (zp false [29,51,53] [] 0 0 (by decide)) u30 30) u94 94),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 14 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R (R Z826 u78 78) u96 96),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1592,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1592,Z1592⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (R (zp false [5,6,29] [] 0 0 (by decide)) u30 30) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z263,(zb 37 1 (by decide)),Z263,Z263⟩,⟨Z1094,(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1094,Z1094⟩,⟨Z1875,(zp true [26,47,59] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z384,(zb 61 5 (by decide)),Z384,Z384⟩,⟨Z1190,(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1190,Z1190⟩,⟨Z2044,(R (R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2044,Z2044⟩,⟨(R Z2834 u120 120),(zp false [18,20,23] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1358 u94 94),(R (R (R (zp true [19,28,55] [] 0 0 (by decide)) u56 56) u84 84) u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,51] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(zu 61 0 [60,57,53] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 18 5 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z926,(zp true [11,14,22] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1624,(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),Z1624,Z1624⟩,⟨bk49.1.1.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 41 5 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1128,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1128,Z1128⟩,⟨bk109.1.1.2.1.2,(zp true [28,41,47] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R Z2654 u56 56),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z400,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z400,Z400⟩,⟨Z1209,(zp true [14,25,47] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z2077,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),Z2077,Z2077⟩,⟨Z2965,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u92 Z603 92),(R (R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120) u126 126),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1404,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u126 126),Z1404,Z1404⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [29,39] [46] 0 1 (by decide)) u30 30) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R u64 (zu 63 0 [62,61,47] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(m.conC 11 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R (R Z692 u16 16) u30 30),(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1507,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1507,Z1507⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [3,9,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z189,(zb 25 5 (by decide)),Z189,Z189⟩,⟨Z990,(zp true [11,25,47] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1775,(R (zp true [25,47,61] [] 0 0 (by decide)) u126 126),Z1775,Z1775⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,18,23] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z340,(zb 48 4 (by decide)),Z340,Z340⟩,⟨Z1156,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨Z1986,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1986,Z1986⟩,⟨bk113.2.2.1.2.2.1,(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z483,(R (zp true [19,22] [32] 0 0 (by decide)) u84 84),Z483,Z483⟩,⟨Z1279,(R (R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1279,Z1279⟩,⟨Z2175,(zp false [6,23] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 11 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z764,(zp true [7,26,62] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1579,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1579,Z1579⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 33 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1068,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1068,Z1068⟩,⟨Z1849,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1849,Z1849⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z365,(zb 57 3 (by decide)),Z365,Z365⟩,⟨Z1178,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1178,Z1178⟩,⟨Z2020,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2020,Z2020⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [17,20,53] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R (R Z1328 u28 28) u30 30),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,⟨bk43.2.1.1.1.2.1,(R (R (R (zp false [15,29] [46] 0 0 (by decide)) u16 16) u30 30) u94 94),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨(R u92 Z3098 92),(R (R (zp false [29,53,57] [] 0 0 (by decide)) u30 30) u94 94),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 14 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,47,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1612,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1612,Z1612⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z270,(zb 38 0 (by decide)),Z270,Z270⟩,⟨Z1099,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),Z1099,Z1099⟩,⟨Z1880,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1880,Z1880⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [9,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z388,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),Z388,Z388⟩,⟨Z1194,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1194,Z1194⟩,⟨Z2049,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2049,Z2049⟩,⟨(R Z2838 u120 120),(zp false [18,23,51] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z565,(R (R (zp true [38,55] [16] 1 0 (by decide)) u56 56) u120 120),Z565,Z565⟩,⟨(R Z1382 u28 28),(R (R (zp true [19,31,41] [] 0 0 (by decide)) u84 84) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2241 107),(zp false [18,30] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u64 (zu 62 0 [63,58,54] (by decide)) 64)⟩⟩,⟨⟨⟨Z148,(zb 20 4 (by decide)),Z148,Z148⟩,⟨(R Z932 u84 84),(zp true [11,14,47] [] 0 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [25,28,31] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z307,(zb 42 5 (by decide)),Z307,Z307⟩,⟨Z1137,(R (R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u56 56) u78 78) u84 84) u120 120),Z1137,Z1137⟩,⟨Z1949,(zp true [28,47,59] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R (R Z2676 u84 84) u120 120),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z405,(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),Z405,Z405⟩,⟨Z1218,(zp true [14,26,28] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z2084,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2084,Z2084⟩,⟨Z2975,(R (R (zp false [20,29,53] [] 0 0 (by decide)) u30 30) u94 94),Z2975,Z2975⟩⟩,⟨⟨Z609,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z609,Z609⟩,⟨(R u92 Z1449 92),(R (R (R (zp true [19,55,62] [] 0 0 (by decide)) u56 56) u84 84) u120 120),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk107.2.1.2.2.2.2,(R (R (zp false [29,53] [46] 0 1 (by decide)) u30 30) u94 94),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 5 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R (R Z697 u16 16) u30 30),(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z1514 u94 94),(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.2.1.1.2.2.2,(R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨(R Z193 u84 84),(zb 28 0 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z996,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z996,Z996⟩,⟨Z1781,(R (zp true [25,61,62] [] 0 0 (by decide)) u126 126),Z1781,Z1781⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z348,(zb 51 5 (by decide)),Z348,Z348⟩,⟨Z1160,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z1991,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1991,Z1991⟩,⟨Z2734,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨Z495,(zp true [22,28] [32] 0 0 (by decide)),Z495,Z495⟩,⟨Z1292,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1292,Z1292⟩,⟨Z2180,(zp false [6,30] [46] 0 1 (by decide)),Z2180,Z2180⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 11 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z774,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z774,Z774⟩,⟨Z1583,(zp true [22,28,37] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk45.2.1.2.1.1,(R (R (zp false [3,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z247,(zb 33 4 (by decide)),Z247,Z247⟩,⟨Z1077,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1077,Z1077⟩,⟨Z1858,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1858,Z1858⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z375 u16 16),(zb 59 2 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1182,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1182,Z1182⟩,⟨Z2028,(R (R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2028,Z2028⟩,⟨(R Z2809 u56 56),(R (R (zp false [17,24,29] [] 0 0 (by decide)) u30 30) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u92 Z1336 92),(R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk45.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 17 3 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1616,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1616,Z1616⟩,⟨Z2476,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2476,Z2476⟩⟩,⟨⟨Z283,(zb 38 4 (by decide)),Z283,Z283⟩,⟨Z1107,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1107,Z1107⟩,⟨Z1884,(R (R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1884,Z1884⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [9,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z392,(zp true [11,28] [16] 1 0 (by decide)),Z392,Z392⟩,⟨Z1198,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z1198,Z1198⟩,⟨Z2054,(R (R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2054,Z2054⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1388 92),(R (R (R (zp true [19,31,61] [] 0 0 (by decide)) u84 84) u96 96) u126 126),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.2.1.2.2.1.1,(zp false [23,30] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨Z154,(zb 23 1 (by decide)),Z154,Z154⟩,⟨Z941,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z941,Z941⟩,⟨Z1731,(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),Z1731,Z1731⟩,⟨bk113.1.1.1.2.1,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z318,(zb 44 3 (by decide)),Z318,Z318⟩,⟨Z1144,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1144,Z1144⟩,⟨Z1962,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1962,Z1962⟩,⟨(R (R Z2680 u84 84) u120 120),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,28] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1227 u56 56),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2093,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z2093,Z2093⟩,⟨Z2988,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u94 94),Z2988,Z2988⟩⟩,⟨⟨Z618,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z618,Z618⟩,⟨(R (R u92 Z1462 92) u96 96),(zp true [21,25,35] [] 0 0 (by decide)),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨bk107.2.2.1.1.1,(zp false [30,39] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 0 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1487 u30 30),(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z162,(zb 24 3 (by decide)),Z162,Z162⟩,⟨Z980,(zp true [11,21,22] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1756,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1756,Z1756⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z329,(zb 47 1 (by decide)),Z329,Z329⟩,⟨Z1149,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z1973,(R (R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1973,Z1973⟩,⟨bk49.2.1.2.2.1,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z455,(R (R (zp true [14,55] [16] 0 0 (by decide)) u56 56) u120 120),Z455,Z455⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨Z2102,(R (R (zp false [3,29] [40] 0 0 (by decide)) u30 30) u94 94),Z2102,Z2102⟩,⟨(R Z2997 u126 126),(R (R (zp false [23,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z35,(zb 7 1 (by decide)),Z35,Z35⟩,⟨(R Z749 u16 16),(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1572,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1572,Z1572⟩,⟨bk109.1.2.1.1.2,(zp false [3,17,23] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(m.conC 5 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1008,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1008,Z1008⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,28,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [6,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z353,(zb 53 5 (by decide)),Z353,Z353⟩,⟨Z1165,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),Z1165,Z1165⟩,⟨Z1996,(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1996,Z1996⟩,⟨(R Z2757 u56 56),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [25,41] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1305,(zp true [14,41,59] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨Z2206,(R (R (zp false [9,29] [40] 1 0 (by decide)) u30 30) u94 94),Z2206,Z2206⟩,⟨Z3052,(R (R (zp false [29,33,57] [] 0 0 (by decide)) u30 30) u94 94),Z3052,Z3052⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 13 4 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z812,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z812,Z812⟩,⟨Z1589,(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),Z1589,Z1589⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R (zp false [3,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z258,(zb 35 3 (by decide)),Z258,Z258⟩,⟨Z1090,(zp true [11,47,59] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1869,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1869,Z1869⟩,⟨Z2575,(R (R (zp false [9,18,29] [] 0 0 (by decide)) u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z381,(zb 61 1 (by decide)),Z381,Z381⟩,⟨Z1187,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z2038,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2038,Z2038⟩,⟨Z2830,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u96 96) u120 120),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 Z1348 92),(R (R (R (zp true [19,26,55] [] 0 0 (by decide)) u56 56) u84 84) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [17,29] [40] 1 0 (by decide)) u30 30) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk109.2.2.1.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 18 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z906,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z906,Z906⟩,⟨(R Z1621 u96 96),(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R Z2485 u128 128),(R (R (zp false [5,18,29] [] 0 0 (by decide)) u30 30) u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R Z294 u78 78),(zb 41 2 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1124,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1124,Z1124⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2649 u56 56),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z397,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z397,Z397⟩,⟨Z1204,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1204,Z1204⟩,⟨Z2067,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2067,Z2067⟩,⟨Z2958,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u92 Z597 92),(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1394 92),(R (R (R (zp true [19,41,55] [] 0 0 (by decide)) u56 56) u84 84) u120 120),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp false [29,30] [40] 1 0 (by decide)) u30 30) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 0 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨bk109.1.1.1.2.2.2,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1503,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1503,Z1503⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,6,23] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z178,(zb 25 1 (by decide)),Z178,Z178⟩,⟨(R Z985 u84 84),(zp true [11,22,28] [] 0 0 (by decide)),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1772,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1772,Z1772⟩,⟨bk113.1.2.1.1.1,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z334,(m.conC 10 (by decide)),Z334,Z334⟩,⟨Z1153,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u126 126),Z1153,Z1153⟩,⟨Z1982,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1982,Z1982⟩,⟨bk113.2.2.1.1.1,(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z475,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z475,Z475⟩,⟨Z1267,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1267,Z1267⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.1.2.2.2,(R (R (zp false [24,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 9 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z755,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z755,Z755⟩,⟨Z1576,(R (zp true [22,25,61] [] 0 0 (by decide)) u126 126),Z1576,Z1576⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [3,18,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 31 3 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1064,(R (R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1064,Z1064⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,30,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z359,(m.conC 9 (by decide)),Z359,Z359⟩,⟨Z1173,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u96 96) u126 126),Z1173,Z1173⟩,⟨Z2012,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z2012,Z2012⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [17,18,51] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1316,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1316,Z1316⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u92 Z3087 92),(R (R (zp false [29,51,54] [] 0 0 (by decide)) u30 30) u94 94),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 14 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R (R Z827 u78 78) u96 96),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1609,(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),Z1609,Z1609⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,6,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z265,(zb 37 2 (by decide)),Z265,Z265⟩,⟨Z1095,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1095,Z1095⟩,⟨Z1876,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1876,Z1876⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,23,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z385,(zb 62 0 (by decide)),Z385,Z385⟩,⟨Z1191,(R (R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u126 126),Z1191,Z1191⟩,⟨Z2046,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2046,Z2046⟩,⟨(R Z2835 u120 120),(R (R (zp false [18,20,29] [] 0 0 (by decide)) u30 30) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [35,55] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1360,(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),Z1360,Z1360⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,23] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩⟩,⟨⟨⟨Z139,(zb 20 0 (by decide)),Z139,Z139⟩,⟨Z927,(zp true [11,14,28] [] 0 0 (by decide)),Z927,Z927⟩,⟨(R u64 Z1634 64),(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.1.1.2.2.1,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 42 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1131,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1131,Z1131⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2662,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩⟩,⟨⟨Z401,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z401,Z401⟩,⟨Z1212,(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1212,Z1212⟩,⟨Z2079,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2079,Z2079⟩,⟨Z2968,(R (R (zp false [20,29,33] [] 0 0 (by decide)) u30 30) u94 94),Z2968,Z2968⟩⟩,⟨⟨(R u92 Z605 92),(R (R (zp true [55,62] [16] 0 0 (by decide)) u56 56) u120 120),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1412,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp false [29,51] [40] 1 0 (by decide)) u30 30) u94 94),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R u64 (zu 63 0 [62,61,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 2 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z693 u16 16),(R (R (R (zp true [7,19,55] [] 0 0 (by decide)) u56 56) u84 84) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1509,(zp true [21,37,41] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk109.1.2.2.2.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 26 0 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z992,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z992,Z992⟩,⟨Z1778,(R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1778,Z1778⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [6,18,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z343,(zb 48 5 (by decide)),Z343,Z343⟩,⟨Z1157,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1157,Z1157⟩,⟨Z1988,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1988,Z1988⟩,⟨bk113.2.1.2.2.2.2,(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z484,(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),Z484,Z484⟩,⟨Z1281,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1281,Z1281⟩,⟨Z2176,(R (R (zp false [6,29] [40] 0 0 (by decide)) u30 30) u94 94),Z2176,Z2176⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 11 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z767,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z767,Z767⟩,⟨Z1580,(zp true [22,26,59] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 33 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1070,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1070,Z1070⟩,⟨Z1850,(R (R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1850,Z1850⟩,⟨bk113.1.2.1.2.2.1,(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z366,(zb 57 4 (by decide)),Z366,Z366⟩,⟨Z1179,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1179,Z1179⟩,⟨Z2021,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2021,Z2021⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u94 94),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R Z1330 u28 28) u30 30),(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,30] [40] 1 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 17 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1613,(R (zp true [22,31,62] [] 0 0 (by decide)) u96 96),Z1613,Z1613⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z272,(zb 38 1 (by decide)),Z272,Z272⟩,⟨Z1101,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨Z1881,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z1881,Z1881⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [9,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z389,(zp true [11,14] [16] 1 0 (by decide)),Z389,Z389⟩,⟨Z1195,(R (R (R (zp true [14,19,55] [] 0 0 (by decide)) u56 56) u84 84) u120 120),Z1195,Z1195⟩,⟨Z2050,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2050,Z2050⟩,⟨Z2839,(R (R (zp false [18,24,29] [] 0 0 (by decide)) u30 30) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R Z1383 u28 28),(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2242,(R (R (zp false [20,29] [40] 1 0 (by decide)) u30 30) u94 94),Z2242,Z2242⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩⟩,⟨⟨⟨Z150,(zb 20 5 (by decide)),Z150,Z150⟩,⟨(R Z933 u84 84),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [25,28,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.2.2.2.1,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z308,(zb 44 0 (by decide)),Z308,Z308⟩,⟨Z1140,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84) u126 126),Z1140,Z1140⟩,⟨Z1955,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1955,Z1955⟩,⟨(R (R Z2677 u84 84) u120 120),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z406,(R (R (zp true [13,61] [16] 1 0 (by decide)) u78 78) u126 126),Z406,Z406⟩,⟨(R Z1223 u56 56),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2086,(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2086,Z2086⟩,⟨Z2976,(R (R (zp false [20,29,54] [] 0 0 (by decide)) u30 30) u94 94),Z2976,Z2976⟩⟩,⟨⟨(R u92 Z610 92),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1455 92),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u84 84) u126 126),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨bk107.2.1.2.2.1.2,(R (R (zp false [29,54] [40] 1 0 (by decide)) u30 30) u94 94),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 5 5 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z724,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z724,Z724⟩,⟨(R Z1515 u94 94),(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z194,(zb 28 1 (by decide)),Z194,Z194⟩,⟨Z999,(zp true [11,28,41] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1782,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1782,Z1782⟩,⟨bk49.1.2.2.1.1,(zp false [6,23,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z349,(zb 53 0 (by decide)),Z349,Z349⟩,⟨Z1161,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z1992,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1992,Z1992⟩,⟨Z2742,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z2742,Z2742⟩⟩,⟨⟨Z499,(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),Z499,Z499⟩,⟨Z1293,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1293,Z1293⟩,⟨Z2202,(zp false [6,54] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 13 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z775,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z775,Z775⟩,⟨Z1584,(zp true [22,28,41] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.2.2.1.2.1,(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩⟩,⟨⟨Z249,(zb 33 5 (by decide)),Z249,Z249⟩,⟨Z1078,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1078,Z1078⟩,⟨Z1859,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1859,Z1859⟩,⟨bk113.2.1.1.1.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z377 u16 16),(m.conC 8 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1183,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u78 78) u126 126),Z1183,Z1183⟩,⟨Z2029,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2029,Z2029⟩,⟨(R Z2811 u56 56),(R (R (zp false [17,29,30] [] 0 0 (by decide)) u30 30) u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R u92 Z1337 92),(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u56 56) u84 84) u120 120),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk45.2.2.2.2.1.2⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 17 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1617,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1617,Z1617⟩,⟨Z2479,(zp false [5,17,20] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z285,(zb 38 5 (by decide)),Z285,Z285⟩,⟨Z1108,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1108,Z1108⟩,⟨Z1885,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Z1885,Z1885⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [9,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z393,(zp true [11,28] [32] 0 1 (by decide)),Z393,Z393⟩,⟨Z1199,(zp true [14,22,26] [] 0 0 (by decide)),Z1199,Z1199⟩,⟨Z2056,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2056,Z2056⟩,⟨bk113.2.2.2.2.1.2,(R (R (zp false [18,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zp true [41,62] [32] 0 1 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 Z1389 92),(R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.2.1.2.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨Z158,(zb 23 5 (by decide)),Z158,Z158⟩,⟨Z953,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z953,Z953⟩,⟨Z1742,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z1742,Z1742⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z320,(zb 44 4 (by decide)),Z320,Z320⟩,⟨(R Z1145 u94 94),(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1964,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),Z1964,Z1964⟩,⟨bk49.2.2.1.1.2.2,(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,28] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1230,(zp true [14,26,62] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨(R Z2098 u120 120),(zp false [3,5] [40] 1 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2992,(R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u96 96),(zp true [21,25,37] [] 0 0 (by decide)),(R (R u92 (R Z1464 u84 84) 92) u96 96),(R (R u92 (R Z1464 u84 84) 92) u96 96)⟩,⟨bk45.1.2.2.2.2.1,(zp false [30,51] [40] 1 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(zb 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨bk109.1.1.1.2.1,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1488 u30 30),(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,5,23] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z164,(zb 24 4 (by decide)),Z164,Z164⟩,⟨Z981,(zp true [11,21,25] [] 0 0 (by decide)),Z981,Z981⟩,⟨Z1768,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1768,Z1768⟩,⟨bk113.1.1.2.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z331,(zb 47 2 (by decide)),Z331,Z331⟩,⟨Z1150,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨Z1975,(R (R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1975,Z1975⟩,⟨bk113.2.2.1.2.1,(R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z459,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),Z459,Z459⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(zp true [14,28,59] [] 0 0 (by decide)),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp false [3,29] [40] 1 0 (by decide)) u30 30) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2998 u126 126),(R (R (zp false [24,29,30] [] 0 0 (by decide)) u30 30) u94 94),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 7 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z750,(zp true [7,25,59] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1573,(zp true [22,25,28] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [3,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 31 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1042,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1042,Z1042⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z354,(zb 54 0 (by decide)),Z354,Z354⟩,⟨Z1166,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1166,Z1166⟩,⟨Z1999,(R (R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u96 96) u120 120) u126 126),Z1999,Z1999⟩,⟨(R Z2760 u56 56),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1306,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1306,Z1306⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R u64 Z3063 64),(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 13 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z821,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z821,Z821⟩,⟨Z1590,(zp true [22,28,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z261,(zb 35 5 (by decide)),Z261,Z261⟩,⟨Z1091,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1091,Z1091⟩,⟨Z1870,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1870,Z1870⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,18,33] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z382,(m.conC 7 (by decide)),Z382,Z382⟩,⟨Z1188,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1188,Z1188⟩,⟨Z2041,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2041,Z2041⟩,⟨Z2831,(R (R (zp false [17,29,54] [] 0 0 (by decide)) u30 30) u94 94),Z2831,Z2831⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u96 96) u120 120),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1349 92),(R (R (zp true [19,26,61] [] 0 0 (by decide)) u84 84) u126 126),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [17,29] [46] 0 1 (by decide)) u30 30) u94 94),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk109.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 18 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z907,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z907,Z907⟩,⟨(R Z1622 u96 96),(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R Z2486 u128 128),(zp false [5,20,23] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z295 u78 78),(zb 41 3 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1125,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),Z1125,Z1125⟩,⟨bk109.1.1.2.1.1,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R Z2650 u56 56),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z398,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z398,Z398⟩,⟨Z1206,(zp true [14,25,28] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨(R Z2072 u56 56),(R (R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2959,(zp false [20,23,53] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1395 92),(R (R (zp true [19,41,61] [] 0 0 (by decide)) u84 84) u126 126),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [29,33] [40] 1 0 (by decide)) u30 30) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 5 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1504,(zp true [21,28,62] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨(R u45 Z2312 45),(R (R (zp false [3,6,29] [] 0 0 (by decide)) u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z185,(zb 25 2 (by decide)),Z185,Z185⟩,⟨(R Z986 u84 84),(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1773,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1773,Z1773⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z335,(zb 47 5 (by decide)),Z335,Z335⟩,⟨Z1154,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨Z1983,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z1983,Z1983⟩,⟨bk113.2.2.2.1.1,(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z478,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z478,Z478⟩,⟨Z1275,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1275,Z1275⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [24,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 9 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z756,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z756,Z756⟩,⟨Z1577,(zp true [22,26,28] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk45.2.2.1.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 31 4 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1065,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1065,Z1065⟩,⟨Z1833,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1833,Z1833⟩,⟨bk113.1.2.2.1.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z360,(zb 57 0 (by decide)),Z360,Z360⟩,⟨Z1175,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1175,Z1175⟩,⟨Z2017,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z2017,Z2017⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [17,20,23] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z512,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z512,Z512⟩,⟨Z1317,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1317,Z1317⟩,⟨bk43.1.2.2.1.2.1,(R (R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u30 30) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u92 Z3093 92),(R (R (zp false [29,51,57] [] 0 0 (by decide)) u30 30) u94 94),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩⟩,⟨⟨⟨Z87,(zb 14 3 (by decide)),Z87,Z87⟩,⟨(R (R Z829 u78 78) u96 96),(zp true [7,41,59] [] 0 0 (by decide)),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1610,(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (R (zp false [5,9,29] [] 0 0 (by decide)) u30 30) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z267,(zb 37 3 (by decide)),Z267,Z267⟩,⟨Z1096,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),Z1096,Z1096⟩,⟨Z1877,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1877,Z1877⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [9,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z386,(m.conC 6 (by decide)),Z386,Z386⟩,⟨Z1192,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1192,Z1192⟩,⟨Z2047,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),Z2047,Z2047⟩,⟨(R Z2836 u120 120),(R (R (zp false [18,23,29] [] 0 0 (by decide)) u30 30) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [37,55] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1371,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u84 84) u126 126),Z1371,Z1371⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [18,29] [40] 1 0 (by decide)) u30 30) u94 94),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(R (zl 61 0 [60,57,53,45,29] (by decide)) u30 30)⟩⟩,⟨⟨⟨Z141,(zb 20 2 (by decide)),Z141,Z141⟩,⟨(R Z930 u84 84),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,23,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z300,(zb 42 2 (by decide)),Z300,Z300⟩,⟨Z1133,(R (R (zp true [13,19,41] [] 0 0 (by decide)) u78 78) u84 84),Z1133,Z1133⟩,⟨Z1939,(zp true [28,41,59] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2668,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z2668,Z2668⟩⟩,⟨⟨Z402,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z402,Z402⟩,⟨Z1213,(zp true [14,25,59] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2080,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2080,Z2080⟩,⟨Z2970,(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u94 94),Z2970,Z2970⟩⟩,⟨⟨(R u92 Z607 92),(R (R (zp true [55,62] [32] 0 0 (by decide)) u56 56) u120 120),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1442 92),(R (R (R (zp true [19,55,59] [] 0 0 (by decide)) u56 56) u84 84) u120 120),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.2.1.2.1.1,(R (R (zp false [29,51] [46] 0 1 (by decide)) u30 30) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 3 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R Z694 u16 16) u30 30),(R (zp true [7,19,59] [] 0 0 (by decide)) u84 84),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1510,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1510,Z1510⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨(R Z191 u84 84),(zb 26 1 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z993,(zp true [11,26,41] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1779,(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2521 113),(zp false [6,18,30] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z346,(zb 51 1 (by decide)),Z346,Z346⟩,⟨Z1158,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u126 126),Z1158,Z1158⟩,⟨Z1989,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1989,Z1989⟩,⟨bk113.2.1.2.2.2.1,(R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z488,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),Z488,Z488⟩,⟨Z1286,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1286,Z1286⟩,⟨Z2177,(R (R (zp false [6,29] [40] 1 0 (by decide)) u30 30) u94 94),Z2177,Z2177⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 11 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z772,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),Z772,Z772⟩,⟨Z1581,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),Z1581,Z1581⟩,⟨bk45.2.1.2.1.2.2,(R (R (zp false [3,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 33 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1071,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1071,Z1071⟩,⟨Z1853,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1853,Z1853⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z369,(zb 57 5 (by decide)),Z369,Z369⟩,⟨Z1180,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1180,Z1180⟩,⟨Z2022,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z2022,Z2022⟩,⟨Z2787,(zp false [17,23,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R (R Z1333 u28 28) u30 30),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(m.sepC 60 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 17 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1614,(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),Z1614,Z1614⟩,⟨Z2435,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩⟩,⟨⟨Z276,(zb 38 2 (by decide)),Z276,Z276⟩,⟨Z1102,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1882,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1882,Z1882⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [9,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z390,(zp true [11,14] [32] 0 1 (by decide)),Z390,Z390⟩,⟨Z1196,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u84 84) u126 126),Z1196,Z1196⟩,⟨Z2051,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2051,Z2051⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [18,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1385 u28 28),(R (R (R (R (zp true [19,31,55] [] 0 0 (by decide)) u56 56) u84 84) u96 96) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u94 94),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z151,(zb 22 3 (by decide)),Z151,Z151⟩,⟨Z934,(zp true [11,14,59] [] 0 0 (by decide)),Z934,Z934⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.1.2.1,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z309,(zb 44 1 (by decide)),Z309,Z309⟩,⟨(R Z1142 u94 94),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1956,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1956,Z1956⟩,⟨(R Z2678 u84 84),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨(R Z1224 u56 56),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2088,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),Z2088,Z2088⟩,⟨Z2986,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u30 30) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R (zp true [19,61,62] [] 0 0 (by decide)) u84 84) u126 126),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨bk107.2.1.1.2.2.2,(R (R (zp false [29,57] [40] 1 0 (by decide)) u30 30) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [61,59,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 6 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z746 u16 16),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1516 u94 94),(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 28 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1001,(zp true [11,28,47] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1784,(zp true [26,28,37] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [6,24,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z350,(zb 53 1 (by decide)),Z350,Z350⟩,⟨Z1162,(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1162,Z1162⟩,⟨Z1993,(R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1993,Z1993⟩,⟨Z2751,(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),Z2751,Z2751⟩⟩,⟨⟨Z500,(zp true [22,41] [32] 0 0 (by decide)),Z500,Z500⟩,⟨Z1301,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1301,Z1301⟩,⟨Z2203,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z2203,Z2203⟩,⟨bk107.2.2.2.2.2.1,(R (R (zp false [29,33,51] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 13 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z776,(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z776,Z776⟩,⟨Z1585,(zp true [22,28,47] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.2.2.1.1.1,(R (R (zp false [3,29,51] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z255,(zb 35 0 (by decide)),Z255,Z255⟩,⟨Z1082,(zp true [11,41,59] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1862,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1862,Z1862⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(m.conC 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1184,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1184,Z1184⟩,⟨Z2032,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z2032,Z2032⟩,⟨(R Z2812 u56 56),(R (R (zp false [17,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1341,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u126 126),Z1341,Z1341⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk109.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 17 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1618,(zp true [22,47,59] [] 0 0 (by decide)),Z1618,Z1618⟩,⟨(R Z2482 u128 128),(zp false [5,17,23] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z286,(zb 39 2 (by decide)),Z286,Z286⟩,⟨Z1111,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨Z1887,(zp true [28,35,47] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2626,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨Z394,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Z394,Z394⟩,⟨Z1200,(zp true [14,22,28] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z2058,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2058,Z2058⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [18,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z593,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),Z593,Z593⟩,⟨(R u92 Z1391 92),(R (R (R (zp true [19,37,55] [] 0 0 (by decide)) u56 56) u84 84) u120 120),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk43.2.1.2.2.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z159,(zb 24 0 (by decide)),Z159,Z159⟩,⟨Z958,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z958,Z958⟩,⟨Z1744,(R (zp true [25,31,47] [] 0 0 (by decide)) u96 96),Z1744,Z1744⟩,⟨bk113.1.1.1.2.2.2,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z321,(zb 44 5 (by decide)),Z321,Z321⟩,⟨(R Z1146 u94 94),(R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1965,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1965,Z1965⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R Z1248 u84 84) u96 96),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨(R Z2099 u120 120),(zp false [3,17] [46] 0 1 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2993 u126 126),(R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u96 96),(zp true [21,25,41] [] 0 0 (by decide)),(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R u92 (R Z1465 u84 84) 92) u96 96)⟩,⟨bk45.1.2.2.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(zb 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 0 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨bk109.1.1.1.1.2,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1489 u30 30),(zp true [21,28,35] [] 0 0 (by decide)),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z172,(zb 24 5 (by decide)),Z172,Z172⟩,⟨(R Z983 u84 84),(zp true [11,21,28] [] 0 0 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1769,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1769,Z1769⟩,⟨bk113.1.1.2.1.2.1,(R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z332,(zb 47 3 (by decide)),Z332,Z332⟩,⟨Z1151,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z1979,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z1979,Z1979⟩,⟨bk113.2.2.1.1.2.2,(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z471,(R (R (zp true [14,55] [32] 0 0 (by decide)) u56 56) u120 120),Z471,Z471⟩,⟨Z1254,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [3,29] [46] 0 0 (by decide)) u30 30) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2999,(R (R (zp false [24,29,51] [] 0 0 (by decide)) u30 30) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 7 3 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z752,(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),Z752,Z752⟩,⟨Z1574,(zp true [22,25,47] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u109 Z2328 109),(zp false [3,17,51] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 31 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1044,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1044,Z1044⟩,⟨bk107.1.1.2.2.1.1,(zp true [26,28,62] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [6,29,54] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z356,(m.conC 3 (by decide)),Z356,Z356⟩,⟨Z1167,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1167,Z1167⟩,⟨Z2000,(R (R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z2000,Z2000⟩,⟨Z2770,(zp false [17,18,23] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z509,(R (zp true [25,61] [32] 0 1 (by decide)) u126 126),Z509,Z509⟩,⟨Z1307,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1307,Z1307⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R Z3076 u28 28),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 14 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R (R Z824 u78 78) u96 96),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1591,(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,6,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z262,(zb 37 0 (by decide)),Z262,Z262⟩,⟨Z1093,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1093,Z1093⟩,⟨Z1873,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1873,Z1873⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [9,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z383,(zb 61 2 (by decide)),Z383,Z383⟩,⟨Z1189,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨Z2043,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2043,Z2043⟩,⟨Z2833,(R (R (zp false [17,29,57] [] 0 0 (by decide)) u30 30) u94 94),Z2833,Z2833⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1353,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1353,Z1353⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R u64 (zu 61 0 [60,63,53] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 18 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z908,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z908,Z908⟩,⟨(R Z1623 u96 96),(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R Z297 u78 78),(zb 41 4 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1127,(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84) u96 96),Z1127,Z1127⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R Z2653 u56 56),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z399,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),Z399,Z399⟩,⟨Z1207,(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),Z1207,Z1207⟩,⟨Z2076,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2076,Z2076⟩,⟨Z2962,(R (R (zp false [20,24,29] [] 0 0 (by decide)) u30 30) u94 94),Z2962,Z2962⟩⟩,⟨⟨Z602,(R (R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120) u126 126),Z602,Z602⟩,⟨Z1403,(R (R (R (zp true [19,47,55] [] 0 0 (by decide)) u56 56) u84 84) u120 120),Z1403,Z1403⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [29,39] [40] 1 0 (by decide)) u30 30) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R u64 (zu 63 0 [62,61,59] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 10 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z676,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z676,Z676⟩,⟨Z1506,(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1506,Z1506⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zb 25 4 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z988,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z988,Z988⟩,⟨Z1774,(zp true [25,47,59] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [6,17,29] [] 0 0 (by decide)) u30 30) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z336,(zb 48 2 (by decide)),Z336,Z336⟩,⟨Z1155,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1155,Z1155⟩,⟨Z1985,(R (R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1985,Z1985⟩,⟨bk113.2.2.1.2.2.2,(R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z481,(zp true [14,62] [32] 0 1 (by decide)),Z481,Z481⟩,⟨Z1278,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1278,Z1278⟩,⟨Z2155,(R (R (zp false [5,29] [40] 1 0 (by decide)) u30 30) u94 94),Z2155,Z2155⟩,⟨bk43.2.2.1.2.2.1,(R (R (zp false [29,30,33] [] 0 0 (by decide)) u30 30) u94 94),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 9 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z758,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z758,Z758⟩,⟨Z1578,(zp true [22,26,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk45.2.1.2.2.2.2,(R (R (zp false [3,20,29] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 11 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1067,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1067,Z1067⟩,⟨Z1837,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1837,Z1837⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z363,(zb 57 2 (by decide)),Z363,Z363⟩,⟨Z1176,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1176,Z1176⟩,⟨Z2018,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z2018,Z2018⟩,⟨(R Z2783 u120 120),(R (R (zp false [17,20,29] [] 0 0 (by decide)) u30 30) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1327,(R (R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1327,Z1327⟩,⟨bk43.1.2.2.1.1,(R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30) u94 94),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u92 Z3094 92),(R (R (zp false [29,53,54] [] 0 0 (by decide)) u30 30) u94 94),(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩⟩,⟨⟨⟨Z88,(zb 14 4 (by decide)),Z88,Z88⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1611,(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),Z1611,Z1611⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z268,(zb 37 4 (by decide)),Z268,Z268⟩,⟨Z1098,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1098,Z1098⟩,⟨Z1879,(R (R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1879,Z1879⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z387,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),Z387,Z387⟩,⟨Z1193,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u126 126),Z1193,Z1193⟩,⟨Z2048,(zp true [37,59,62] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R Z2837 u120 120),(zp false [18,23,30] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z559,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z559,Z559⟩,⟨(R Z1381 u28 28),(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [18,29] [46] 0 1 (by decide)) u30 30) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨Z146,(zb 20 3 (by decide)),Z146,Z146⟩,⟨(R Z931 u84 84),(zp true [11,14,41] [] 0 0 (by decide)),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [25,26,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z305,(zb 42 3 (by decide)),Z305,Z305⟩,⟨Z1134,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),Z1134,Z1134⟩,⟨Z1943,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1943,Z1943⟩,⟨(R Z2675 u120 120),(R (R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z403,(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),Z403,Z403⟩,⟨Z1215,(R (zp true [14,25,61] [] 0 0 (by decide)) u126 126),Z1215,Z1215⟩,⟨Z2082,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2082,Z2082⟩,⟨Z2971,(R (R (zp false [20,29,51] [] 0 0 (by decide)) u30 30) u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u92 Z608 92),(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1443 92),(R (R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u56 56) u84 84) u120 120) u126 126),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [29,53] [40] 1 0 (by decide)) u30 30) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 5 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R (R Z695 u16 16) u30 30),(R (R (zp true [7,19,61] [] 0 0 (by decide)) u84 84) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1513 u94 94),(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨(R Z192 u84 84),(zb 26 2 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z995,(zp true [11,26,47] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1780,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1780,Z1780⟩,⟨Z2522,(R (R (zp false [6,20,29] [] 0 0 (by decide)) u30 30) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z347,(zb 51 4 (by decide)),Z347,Z347⟩,⟨Z1159,(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z1990,(R (R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1990,Z1990⟩,⟨Z2731,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z2731,Z2731⟩⟩,⟨⟨Z489,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),Z489,Z489⟩,⟨Z1287,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1287,Z1287⟩,⟨Z2178,(R (R (zp false [6,29] [46] 0 1 (by decide)) u30 30) u94 94),Z2178,Z2178⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 11 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z773,(zp true [7,28,62] [] 0 0 (by decide)),Z773,Z773⟩,⟨Z1582,(zp true [22,26,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk45.2.1.2.1.2.1,(R (R (zp false [3,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z244,(zb 33 3 (by decide)),Z244,Z244⟩,⟨Z1076,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1076,Z1076⟩,⟨Z1856,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1856,Z1856⟩,⟨bk113.1.2.2.2.1,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z372,(m.conC 2 (by decide)),Z372,Z372⟩,⟨Z1181,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1181,Z1181⟩,⟨Z2025,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2025,Z2025⟩,⟨Z2807,(zp false [17,23,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u92 Z1335 92),(R (R (R (zp true [19,21,55] [] 0 0 (by decide)) u56 56) u84 84) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2225 43),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk45.2.2.2.2.1.1⟩⟩,⟨⟨⟨Z113,(zb 17 2 (by decide)),Z113,Z113⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1615,(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1615,Z1615⟩,⟨(R Z2457 u16 16),(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z277,(zb 38 3 (by decide)),Z277,Z277⟩,⟨Z1105,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z1883,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1883,Z1883⟩,⟨bk113.2.1.1.1.2.2,(R (R (zp false [9,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z391,(zp true [11,22] [32] 0 0 (by decide)),Z391,Z391⟩,⟨Z1197,(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1197,Z1197⟩,⟨Z2053,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2053,Z2053⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [18,29,33] [] 0 0 (by decide)) u30 30) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 Z1387 92),(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [23,29] [46] 0 1 (by decide)) u30 30) u94 94),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(zu 62 1 [60,58,30] (by decide))⟩⟩,⟨⟨⟨Z152,(zb 23 0 (by decide)),Z152,Z152⟩,⟨Z936,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z936,Z936⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [25,28,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u49 Z2505 49),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z310,(zb 44 2 (by decide)),Z310,Z310⟩,⟨(R Z1143 u94 94),(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1959,(R (R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1959,Z1959⟩,⟨(R (R Z2679 u84 84) u120 120),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1225 u56 56),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2090,(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2090,Z2090⟩,⟨Z2987,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u94 94),Z2987,Z2987⟩⟩,⟨⟨Z613,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z613,Z613⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u96 96),(R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u92 (R Z1461 u84 84) 92) u96 96),(R (R u92 (R Z1461 u84 84) 92) u96 96)⟩,⟨bk107.2.1.1.2.2.1,(zp false [30,33] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u64 (zu 63 0 [61,47,31] (by decide)) 64)⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 6 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z747 u16 16),(zp true [7,22,59] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1517 u94 94),(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 28 4 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1002,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1002,Z1002⟩,⟨bk43.1.1.2.1.2.2,(zp true [26,28,41] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u30 30) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z351,(zb 53 2 (by decide)),Z351,Z351⟩,⟨Z1163,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1163,Z1163⟩,⟨Z1994,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z1994,Z1994⟩,⟨Z2754,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z2754,Z2754⟩⟩,⟨⟨Z501,(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),Z501,Z501⟩,⟨Z1302,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1302,Z1302⟩,⟨Z2204,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z2204,Z2204⟩,⟨bk107.2.2.1.2.2.1,(R (R (zp false [29,33,53] [] 0 0 (by decide)) u30 30) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 13 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z808,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z808,Z808⟩,⟨Z1586,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1586,Z1586⟩,⟨bk109.2.1.2.2.2.2,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u30 30) u94 94),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z256,(zb 35 1 (by decide)),Z256,Z256⟩,⟨Z1083,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1083,Z1083⟩,⟨Z1864,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1864,Z1864⟩,⟨bk113.1.2.1.2.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z379 u16 16),(m.conC 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1185,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1185,Z1185⟩,⟨Z2034,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z2034,Z2034⟩,⟨Z2827,(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1342,(R (R (R (zp true [19,25,55] [] 0 0 (by decide)) u56 56) u84 84) u120 120),Z1342,Z1342⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk109.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 18 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z883,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z883,Z883⟩,⟨(R Z1619 u96 96),(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨Z2483,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u30 30) u94 94),Z2483,Z2483⟩⟩,⟨⟨Z289,(zb 41 0 (by decide)),Z289,Z289⟩,⟨Z1114,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨Z1888,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1888,Z1888⟩,⟨Z2628,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨Z395,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),Z395,Z395⟩,⟨Z1201,(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),Z1201,Z1201⟩,⟨Z2062,(zp true [41,47,59] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z2942,(R (R (zp false [18,29,54] [] 0 0 (by decide)) u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1392 92),(R (R (zp true [19,37,61] [] 0 0 (by decide)) u84 84) u126 126),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [24,29] [40] 1 0 (by decide)) u30 30) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128)⟩⟩,⟨⟨⟨Z160,(zb 24 1 (by decide)),Z160,Z160⟩,⟨Z959,(R (R (R (zp true [11,19,55] [] 0 0 (by decide)) u56 56) u84 84) u120 120),Z959,Z959⟩,⟨Z1754,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1754,Z1754⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z323,(m.conC 4 (by decide)),Z323,Z323⟩,⟨(R Z1147 u94 94),(R (R (zp true [13,21,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1967,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1967,Z1967⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(zp true [14,28,41] [] 0 0 (by decide)),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨(R Z2100 u120 120),(zp false [3,23] [40] 1 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2994 u126 126),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1466,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1466,Z1466⟩,⟨bk45.2.1.1.1.1,(zp false [30,57] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 0 2 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
